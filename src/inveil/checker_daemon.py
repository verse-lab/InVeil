"""The driver's checker service: one process per driver, serving every package.

Agents' MCP servers (`checker_server --socket`) reach it over one Unix
socket, the driver over another, its own; both speak newline-delimited JSON:

- request ``{"id", "package", "role", "tool", "arguments", "env"?}``;
- reply ``{"id", "result"}`` or ``{"id", "error"}``;
- ``{"cancel": id}`` cancels a pending request of the same connection.

The daemon owns one `CheckerService` per package, each writing its records to
the package's evidence store (`inveil.ledger.EvidenceStore`), which no
sandboxed agent turn can read or write; so a record cannot be forged by writing
files, and it outlives the daemon. Anyone can connect to the agents' socket
(an agent's sandbox must, to reach it), so what a caller declares is checked
where it matters:

- the ``driver`` role is served only on the driver's socket, in a private
  directory of its own that no agent turn can reach: the sandbox lets an agent
  connect to the agents' socket alone (macOS: srt's ``allowUnixSockets``;
  Linux: no other socket is in its mount namespace);
- any other caller's stage limits (``env``) are capped at the daemon's
  (`checker_server.checker_env`), and each record keeps the limits it ran with;
- at most `checker_server.MAX_CONCURRENT_CHECKS` checks run at once across
  packages, the driver's own aside.

The author and judge roles keep the judge reviewing; they are not a security
boundary.

A job lives as long as the connection that started it: when an agent's MCP
server exits, the daemon kills the checks it left running, as the standalone
server does on stdin EOF. The driver's `CheckerClient` holds one connection
per thread, so its jobs live until it closes. A driver ``check`` that finds
the package's last job still running (an agent turn's server may not have
closed its connection yet) waits for it, up to
`checker_server.HANDOVER_SECONDS`, before refusing.
"""
from __future__ import annotations

import argparse
import asyncio
import itertools
import json
import math
import os
import secrets
import shutil
import signal
import socket as sockets
import subprocess
import sys
import tempfile
import threading
import time
from contextlib import suppress
from dataclasses import dataclass
from functools import partial
from pathlib import Path

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inveil.checker_server import (
    MAX_REVIEW_SECONDS,
    CheckerService,
    JobLimit,
    cancel_job,
    clamp_minutes,
    configured_limits,
    job_wall_seconds,
)
from inveil.refinement_budget import COMPILE_MINUTES_ENV, DEFAULT_COMPILE_MINUTES, compilation_seconds

#: Longest message line either side accepts.
LINE_LIMIT = 16 * 1024 * 1024
#: macOS caps a Unix socket path at 104 bytes.
SOCKET_PATH_LIMIT = 100
LOG_NAME = 'checker-daemon.log'
#: How long a driver call waits beyond the job's own hard bound
#: (`job_wait_seconds`): for the package's previous job to end
#: (`checker_server.HANDOVER_SECONDS`), and for the reply.
RUN_MARGIN_SECONDS = 120
#: How long a driver call that ran out of time waits for its job's cancellation.
CANCEL_SECONDS = 30
#: How much of its log a daemon that failed to start is reported with.
LOG_TAIL_LINES = 20
#: The driver's request, for no package, that an agent turn will run
#: unsandboxed: from then on, every record the daemon writes reads unprotected.
UNSANDBOXED_TOOL = 'unsandboxed'
#: The driver's socket of each daemon this process serves or started, by the
#: agents' socket path, for the `CheckerClient`s it makes.
_DRIVER_SOCKETS: dict[str, str] = {}
#: The compile allowance, in seconds, of each daemon this process started, by
#: socket path: what its jobs get on top of their search budget.
_COMPILE_SECONDS: dict[str, float] = {}


def job_wait_seconds(socket: Path | str, max_seconds: float, *, kind: str = 'refinement',
                     env: dict[str, str] | None = None) -> float:
    """How long a driver call waits on a check job of ``kind`` that it limits
    to ``max_seconds`` of search: the daemon's hard bound for that job
    (`checker_server.job_wall_seconds`, compile allowance included), plus
    `RUN_MARGIN_SECONDS`. The allowance is the one the daemon at ``socket`` was
    started with, lowered by ``env`` (the call's budget overrides) as the daemon
    caps them (`checker_server.checker_env`). Any wait on a job, initial call
    and later ``continue_check`` replies together, must last at least this long,
    or the driver gives up on a job that is still within its limits."""
    configured = _COMPILE_SECONDS.get(str(Path(socket)), compilation_seconds()) / 60
    raw = (env or {}).get(COMPILE_MINUTES_ENV)
    minutes = float(clamp_minutes(raw, configured)) if raw is not None else configured
    return job_wall_seconds(kind, max_seconds, minutes * 60) + RUN_MARGIN_SECONDS


def _clean(value: object) -> str:
    """One log field on one line: newlines and control characters escaped."""
    return json.dumps(str(value), ensure_ascii=False)[1:-1]


class DaemonError(RuntimeError):
    """The daemon refused or failed a call."""


def encode(message: dict) -> bytes:
    return json.dumps(message, ensure_ascii=False).encode() + b'\n'


class CheckerDaemon:
    """``limits``: the stage limits other callers stay within
    (default: this process's environment). ``max_jobs``: checks run at once.
    ``sandboxed``: whether the driver's agent turns all run in the agent
    sandbox (`CheckerService`), until the driver says otherwise
    (`UNSANDBOXED_TOOL`)."""

    def __init__(self, log: Path | None = None, *,
                 limits: dict[str, float] | None = None, max_jobs: int | None = None,
                 sandboxed: bool = False) -> None:
        self.services: dict[Path, CheckerService] = {}
        #: What every record of this daemon names as its service.
        self.service_id = secrets.token_hex(16)
        self.sandboxed = sandboxed
        self.handlers: set[asyncio.Task] = set()
        self.log = log
        self.limits = dict(limits) if limits is not None else configured_limits()
        from inveil.debug_runtime import settings as debug_settings

        if max_jobs is None and debug_settings():
            max_jobs = 2
        self.job_limit = JobLimit(max_jobs) if max_jobs is not None else JobLimit()
        #: Jobs' private directories: the checker's snapshot and outputs, out of
        #: every package (mode 0700).
        self.scratch = Path(tempfile.mkdtemp(prefix='inveil-daemon-'))

    def authorize(self, role: object, driver: bool) -> str:
        """The role a request runs as; ``driver`` only on the driver's socket."""
        role = 'author' if role is None else role
        if role == 'driver' and not driver:
            raise ValueError("the driver role is served only on the driver's socket")
        if not isinstance(role, str):
            raise ValueError('role must be a role name')
        return role

    def service(self, package: object) -> CheckerService:
        if not isinstance(package, str) or not package:
            raise ValueError('package must be the path of an inference package')
        path = Path(package).expanduser().resolve()
        service = self.services.get(path)
        if service is None:
            if not (path / 'inference.json').is_file():
                raise ValueError(f'{path} is not an inference package (no inference.json)')
            service = self.services[path] = CheckerService(
                path, sandboxed=self.sandboxed, service=self.service_id, limits=self.limits, scratch=self.scratch,
                job_limit=self.job_limit)
            # A lifted run's nested target realises its traces on its original package's service.
            service.peers = lambda other: self.service(str(other))
        return service

    def unsandboxed(self) -> dict:
        """An agent turn will run unsandboxed: no record from now on is protected."""
        self.sandboxed = False
        for service in self.services.values():
            service.unsandboxed()
        return {'sandboxed': False}

    def _log(self, message: dict, outcome: str, started: float) -> None:
        if self.log is None:
            return
        fields = (message.get('role', 'author'), message.get('tool'), message.get('package'), outcome)
        line = (f"{time.strftime('%Y-%m-%dT%H:%M:%S')} {' '.join(_clean(f) for f in fields)} "
                f"{time.monotonic() - started:.1f}s\n")
        with suppress(OSError), self.log.open('a') as stream:
            stream.write(line)

    async def connection(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter, *,
                         driver: bool = False) -> None:
        me = asyncio.current_task()
        assert me is not None
        self.handlers.add(me)
        pending: dict[object, asyncio.Task] = {}
        cancelled: set[object] = set()
        owned: list[tuple[CheckerService, str]] = []
        lock = asyncio.Lock()

        async def send(message: dict) -> None:
            async with lock:
                writer.write(encode(message))
                await writer.drain()

        async def handle(request_id: object, message: dict) -> None:
            started = time.monotonic()
            try:
                role = self.authorize(message.get('role'), driver)
                tool = message.get('tool')
                if not isinstance(tool, str):
                    raise ValueError('tool must be a tool name')
                if tool == UNSANDBOXED_TOOL and role == 'driver':
                    reply = {'id': request_id, 'result': self.unsandboxed()}
                else:
                    service = self.service(message.get('package'))
                    result = await service.call(tool, message.get('arguments'), role=role, env=message.get('env'))
                    from inveil.debug_runtime import event as debug_event

                    debug_event('checker_request', daemon_pid=os.getpid(), role=role, tool=tool,
                                package=message.get('package'),
                                job_id=result.get('job_id') if isinstance(result, dict) else None)
                    if (tool in ('check', 'check_proof') and isinstance(result, dict)
                            and result.get('state') == 'running'):
                        owned.append((service, result['job_id']))
                    reply = {'id': request_id, 'result': result}
            except asyncio.CancelledError:
                # Python 3.10 has no Task.cancelling(): treat every cancellation as this request's.
                if request_id in cancelled or getattr(asyncio.current_task(), 'cancelling', lambda: 1)():
                    self._log(message, 'cancelled', started)
                    raise
                # Not this request's cancellation (work it awaited was cancelled): answer, or the caller waits forever.
                reply = {'id': request_id, 'error': 'the work this call waited on was cancelled'}
            except Exception as exc:
                reply = {'id': request_id, 'error': str(exc) or type(exc).__name__}
            self._log(message, 'error' if 'error' in reply else 'ok', started)
            with suppress(ConnectionError, RuntimeError):
                await send(reply)

        try:
            while True:
                try:
                    line = await reader.readline()
                except (ValueError, ConnectionError):
                    break
                if not line:
                    break
                try:
                    message = json.loads(line)
                except ValueError:
                    message = None
                if not isinstance(message, dict):
                    await send({'id': None, 'error': 'invalid JSON request'})
                    continue
                if 'cancel' in message:
                    task = pending.get(message['cancel'])
                    if task is not None:
                        cancelled.add(message['cancel'])
                        task.cancel()
                    continue
                request_id = message.get('id')
                if not isinstance(request_id, (int, str)) or request_id in pending:
                    await send({'id': request_id if isinstance(request_id, (int, str)) else None,
                                'error': 'each request needs a fresh integer or string id'})
                    continue
                task = asyncio.create_task(handle(request_id, message))
                pending[request_id] = task

                def discard_task(done: asyncio.Task, key: object = request_id) -> None:
                    if pending.get(key) is done:
                        pending.pop(key, None)

                task.add_done_callback(discard_task)
        finally:
            remaining = list(pending.values())
            for task in remaining:
                task.cancel()
            await asyncio.gather(*remaining, return_exceptions=True)
            jobs = [service.jobs[job_id] for service, job_id in owned if not service.jobs[job_id].done()]
            for job in jobs:
                cancel_job(job)
            await asyncio.gather(*jobs, return_exceptions=True)
            writer.close()
            self.handlers.discard(me)

    async def close(self) -> None:
        handlers = list(self.handlers)
        for task in handlers:
            task.cancel()
        await asyncio.gather(*handlers, return_exceptions=True)
        for service in self.services.values():
            await service.close()
        shutil.rmtree(self.scratch, ignore_errors=True)

    async def serve(self, path: Path, stop: asyncio.Event, driver_path: Path | None = None) -> None:
        """Serve the agents on ``path``, and the driver on ``driver_path`` (in a
        private directory no agent turn can reach; without one, no call runs
        as the driver), until ``stop`` is set, then kill every job."""
        servers = []
        for where in (driver_path, path):
            if where is None:
                continue
            if len(str(where)) > SOCKET_PATH_LIMIT:
                raise ValueError(f'socket path is longer than {SOCKET_PATH_LIMIT} characters: {where}')
            if where.exists():
                with sockets.socket(sockets.AF_UNIX, sockets.SOCK_STREAM) as probe:
                    try:
                        probe.connect(str(where))
                    except OSError:
                        where.unlink()
                    else:
                        raise ValueError(f'another checker daemon serves {where}')
            # The driver's first: the agents' socket accepting means both do.
            handler = partial(self.connection, driver=where == driver_path)
            servers.append(await asyncio.start_unix_server(handler, path=str(where), limit=LINE_LIMIT))
            os.chmod(where, 0o600)
        if driver_path is not None:
            # A client in this process (a daemon served from a thread) finds the driver's socket here.
            _DRIVER_SOCKETS[str(path)] = str(driver_path)
        # The checks this process starts hide the sockets from the Lean they confine (`lean_sandbox`).
        from inveil.lean_sandbox import SOCKETS_ENV

        known = [part for part in os.environ.get(SOCKETS_ENV, "").split(os.pathsep) if part]
        ours = [str(where.parent) for where in (path, driver_path) if where is not None]
        os.environ[SOCKETS_ENV] = os.pathsep.join(dict.fromkeys([*known, *ours]))
        # ... and the compile allowance its jobs get (`CheckerService.limits`).
        _COMPILE_SECONDS[str(path)] = self.limits.get(COMPILE_MINUTES_ENV, DEFAULT_COMPILE_MINUTES) * 60
        try:
            await stop.wait()
        finally:
            if driver_path is not None and _DRIVER_SOCKETS.get(str(path)) == str(driver_path):
                del _DRIVER_SOCKETS[str(path)]
            _COMPILE_SECONDS.pop(str(path), None)
            for server in servers:
                server.close()
            await self.close()
            for where in (path, driver_path):
                if where is not None:
                    with suppress(FileNotFoundError):
                        where.unlink()


def _native_setup() -> None:
    from inveil.simulation import warm_native

    # The driver's daemon finds it built (`driver._warm_native`); another reports nothing.
    warm_native()


async def run(path: Path, state_dir: Path | None = None, parent: int | None = None,
              driver_path: Path | None = None, sandboxed: bool = False) -> None:
    log = None
    if state_dir is not None:
        state_dir.mkdir(parents=True, exist_ok=True)
        log = state_dir / LOG_NAME
    daemon = CheckerDaemon(log, sandboxed=sandboxed)
    # A confined check cannot build what every native checker links into the
    # checkout (`inveil.lean_sandbox`): build it here, once, unconfined (it is
    # the project's own code). Until it is built, native checks run interpreted.
    threading.Thread(target=_native_setup, name='native-setup', daemon=True).start()
    loop = asyncio.get_running_loop()
    stop = asyncio.Event()
    for sig in (signal.SIGTERM, signal.SIGINT):
        loop.add_signal_handler(sig, stop.set)

    async def orphaned() -> None:
        # A driver that dies without stopping the daemon must not leave it, and its checks, running.
        while os.getppid() == parent:
            await asyncio.sleep(1)
        stop.set()

    watcher = asyncio.create_task(orphaned()) if parent is not None else None
    try:
        await daemon.serve(path, stop, driver_path)
    finally:
        if watcher is not None:
            watcher.cancel()


class Connection:
    """The MCP shim's side of the socket: concurrent calls, replies matched by id."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self.reader: asyncio.StreamReader | None = None
        self.writer: asyncio.StreamWriter | None = None
        self.listener: asyncio.Task | None = None
        self.pending: dict[int, asyncio.Future] = {}
        self.ids = itertools.count(1)

    async def _open(self) -> asyncio.StreamWriter:
        if self.writer is None or self.writer.is_closing():
            self.reader, self.writer = await asyncio.open_unix_connection(str(self.path), limit=LINE_LIMIT)
            self.listener = asyncio.create_task(self._listen(self.reader))
        return self.writer

    async def _listen(self, reader: asyncio.StreamReader) -> None:
        try:
            while line := await reader.readline():
                message = json.loads(line)
                future = self.pending.pop(message.get('id'), None)
                if future is not None and not future.done():
                    future.set_result(message)
        except (ValueError, ConnectionError):
            pass
        finally:
            for future in self.pending.values():
                if not future.done():
                    future.set_exception(ConnectionError('the checker daemon closed the connection'))
            self.pending.clear()
            if self.writer is not None:
                self.writer.close()

    async def call(self, package: Path, role: str, tool: str, arguments: dict,
                   env: dict[str, str] | None = None) -> dict:
        writer = await self._open()
        request_id = next(self.ids)
        future = asyncio.get_running_loop().create_future()
        self.pending[request_id] = future
        message = {'id': request_id, 'package': str(package), 'role': role, 'tool': tool,
                   'arguments': arguments, **({'env': env} if env else {})}
        writer.write(encode(message))
        await writer.drain()
        try:
            reply = await future
        except asyncio.CancelledError:
            self.pending.pop(request_id, None)
            with suppress(Exception):
                writer.write(encode({'cancel': request_id}))
                await writer.drain()
            raise
        if 'error' in reply:
            raise DaemonError(reply['error'])
        return reply['result']

    async def close(self) -> None:
        if self.writer is not None:
            self.writer.close()
            with suppress(Exception):
                await self.writer.wait_closed()
        if self.listener is not None:
            self.listener.cancel()
            await asyncio.gather(self.listener, return_exceptions=True)


class _Channel:
    """One connection of a `CheckerClient`, used by one thread."""

    def __init__(self, sock: sockets.socket) -> None:
        self.sock: sockets.socket | None = sock
        self.buffer = bytearray()

    def close(self) -> None:
        sock, self.sock = self.sock, None
        if sock is not None:
            # Wake another driver's thread blocked in recv before closing its
            # descriptor; close alone need not interrupt a pending socket read.
            with suppress(OSError):
                sock.shutdown(sockets.SHUT_RDWR)
            sock.close()
            self.buffer.clear()

    def send(self, message: dict) -> None:
        if self.sock is None:
            raise ConnectionError('the client closed this connection')
        self.sock.settimeout(None)
        self.sock.sendall(encode(message))

    def receive(self, deadline: float | None) -> dict:
        while b'\n' not in self.buffer:
            sock = self.sock
            if sock is None:
                raise ConnectionError('the client closed this connection')
            left = None if deadline is None else deadline - time.monotonic()
            if left is not None and left <= 0:
                raise TimeoutError
            # On some platforms closing a socket from another thread does not
            # wake the timed recv/select already in progress, even after
            # shutdown. Poll the shared closed state within a bounded interval.
            sock.settimeout(.25 if left is None else min(left, .25))
            try:
                chunk = sock.recv(1 << 16)
            except TimeoutError as exc:
                if deadline is not None and time.monotonic() >= deadline:
                    raise TimeoutError from exc
                continue
            if not chunk:
                self.close()
                raise ConnectionError('the checker daemon closed the connection')
            self.buffer += chunk
        line, _, rest = bytes(self.buffer).partition(b'\n')
        self.buffer = bytearray(rest)
        return json.loads(line)


class CheckerClient:
    """The driver's blocking client, safe to share between threads.

    Each thread gets a connection of its own, opened by its first call and
    kept open, so concurrent calls do not wait on each other. A job lives as
    long as the connection that started it: a job a thread's call leaves
    running (an agent role's ``check`` with ``review_after``) stays alive until the client
    closes, which closes every thread's connection.
    """

    def __init__(self, path: Path | str, *, timeout: float | None = None) -> None:
        #: The agents' socket, which names the daemon (`job_wait_seconds`).
        self.socket = Path(path)
        self.timeout = timeout
        #: Where the calls go: the driver's socket of a daemon this process
        #: started or serves (any role is served there), else the agents'.
        self.endpoint = Path(_DRIVER_SOCKETS.get(str(self.socket), self.socket))
        self._local = threading.local()
        self._channels: list[_Channel] = []
        self._ids = itertools.count(1)
        self._lock = threading.Lock()
        self._closed = False

    def __enter__(self) -> CheckerClient:
        return self

    def __exit__(self, *exc: object) -> None:
        self.close()

    def close(self) -> None:
        """Close every thread's connection; the daemon then kills the jobs
        they left running. A later call opens a new connection."""
        with self._lock:
            channels, self._channels = self._channels, []
        for channel in channels:
            channel.close()

    def release(self) -> None:
        """Close the calling thread's connection, as a thread that ends must:
        `close` alone reaches it otherwise. A later call opens a new one."""
        channel = getattr(self._local, 'channel', None)
        if channel is not None:
            channel.close()

    def shutdown(self) -> None:
        """Permanently refuse new calls and wake all driver threads on stop."""
        with self._lock:
            self._closed = True
        self.close()

    def _channel(self) -> _Channel:
        with self._lock:
            if self._closed:
                raise ConnectionError('the checker client has shut down')
        channel = getattr(self._local, 'channel', None)
        if channel is None or channel.sock is None:
            connection = sockets.socket(sockets.AF_UNIX, sockets.SOCK_STREAM)
            try:
                connection.connect(str(self.endpoint))
            except OSError:
                connection.close()
                raise
            channel = self._local.channel = _Channel(connection)
            with self._lock:
                if self._closed:
                    channel.close()
                    raise ConnectionError('the checker client has shut down')
                self._channels = [c for c in self._channels if c.sock is not None] + [channel]
        return channel

    def call(self, package: Path | str, role: str, tool: str, arguments: dict | None = None, *,
             timeout: float | None = None, env: dict[str, str] | None = None) -> dict:
        """Run one tool as ``role`` and return its result; raises `DaemonError`
        when the daemon refuses, and TimeoutError (after cancelling the call)
        when ``timeout`` seconds pass first. ``env`` sets the job's budget
        variables, as the shim forwards an agent's.

        A driver ``check`` (or ``check_proof``) returns the job's terminal
        result: the daemon replies at the job's review interval with the job
        still running (`checker_server.review_interval`, which applies to every
        caller), and the driver, which has no agent to review it, keeps waiting
        on the same job (``continue_check``) within the one ``timeout``. A job
        left running would fail the caller's record lookup and refuse the
        connection's next check."""
        limit = timeout if timeout is not None else self.timeout
        deadline = None if limit is None else time.monotonic() + limit
        result = self._request(package, role, tool, arguments or {}, env, deadline, limit)
        if role != 'driver' or tool not in ('check', 'check_proof'):
            return result
        while isinstance(result, dict) and result.get('state') == 'running' and 'job_id' in result:
            job_id = result['job_id']
            left = None if deadline is None else deadline - time.monotonic()
            try:
                if left is not None and left <= 0:
                    raise TimeoutError(f'{tool} did not finish within {limit} s')
                wait = MAX_REVIEW_SECONDS if left is None else max(1, min(MAX_REVIEW_SECONDS, math.ceil(left)))
                result = self._request(package, role, 'continue_check', {'job_id': job_id, 'review_after': wait},
                                       None, deadline, limit, name=tool, cancel=False)
            except (TimeoutError, KeyboardInterrupt, SystemExit):
                # Stop the job by its id, once. Cancelling the continue_check
                # request instead would miss a request the daemon has not
                # started yet, and a second cancel would cut the job's own
                # cancellation short before it records the run.
                with suppress(DaemonError, OSError, TimeoutError, ConnectionError):
                    self._request(package, role, 'cancel_check', {'job_id': job_id}, None,
                                  time.monotonic() + CANCEL_SECONDS, CANCEL_SECONDS)
                raise
        return result

    def _request(self, package: Path | str, role: str, tool: str, arguments: dict, env: dict[str, str] | None,
                 deadline: float | None, limit: float | None, *, name: str | None = None,
                 cancel: bool = True) -> dict:
        """One request and its reply, by ``deadline``; a call that times out
        or is interrupted is cancelled unless ``cancel`` is false (the caller
        then stops the work itself). ``name`` is the tool a timeout names (the
        original ``check`` of a ``continue_check``)."""
        channel = self._channel()
        with self._lock:
            request_id = next(self._ids)
        channel.send({'id': request_id, 'package': str(Path(package).resolve()), 'role': role,
                      'tool': tool, 'arguments': arguments, **({'env': env} if env else {})})
        try:
            while (reply := channel.receive(deadline)).get('id') != request_id:
                pass  # the late reply of a call that timed out
        except (TimeoutError, KeyboardInterrupt, SystemExit) as exc:
            # An interrupted initial `check` may already own a job whose id
            # has not reached the caller; cancelling the request stops it too.
            if cancel:
                with suppress(OSError):
                    channel.send({'cancel': request_id})
            if isinstance(exc, TimeoutError):
                raise TimeoutError(f'{name or tool} did not finish within {limit} s') from None
            raise
        if 'error' in reply:
            raise DaemonError(reply['error'])
        return reply['result']

    def unsandboxed(self) -> None:
        """Tell the daemon an agent turn will run unsandboxed (`UNSANDBOXED_TOOL`)."""
        self.call('', 'driver', UNSANDBOXED_TOOL)

    def run(self, package: Path | str, check_name: str, *, role: str = 'driver', minutes: float | None = None,
            depth: int | None = None, seed: int | None = None, classify_depth: int | None = None,
            timeout_seconds: float, env: dict[str, str] | None = None, gate: bool = False,
            debug_audit: bool = False, wall_seconds: float | None = None) -> dict:
        """Run a declared check to completion and return its record, with its
        validity and currency. ``timeout_seconds`` is the job's search budget;
        compilation has the daemon's separate allowance on top, and the call
        waits for both (`job_wait_seconds`). The check runs as long as the job's
        check limit allows (the driver's, from ``env``). Raises `DaemonError`
        when the run finished but left no record (its ledger could not be written)."""
        arguments: dict = {'check': check_name}
        for key, value in (('minutes', minutes), ('depth', depth), ('seed', seed), ('classify_depth', classify_depth)):
            if value is not None:
                arguments[key] = value
        if role == 'driver':
            arguments['max_seconds'] = timeout_seconds
        if wall_seconds is not None:
            arguments['wall_seconds'] = wall_seconds
        if gate:
            arguments['gate'] = True
        if debug_audit:
            arguments['debug_audit'] = True
        summary = self.call(package, role, 'check', arguments,
                            timeout=job_wait_seconds(self.socket, timeout_seconds, env=env), env=env)
        record = self.call(package, role, 'inspect_run', {'run_id': summary['job_id']})['record']
        if record is None:
            reason = summary.get('ledger_error') or 'no record of it is in the ledger'
            raise DaemonError(f"run {summary['job_id']} of {check_name} was not recorded: {reason}")
        return record


@dataclass
class DaemonHandle:
    socket: Path
    process: subprocess.Popen
    #: Holds the socket; removed when the daemon stops.
    directory: Path
    #: The driver's socket, in a private directory of its own; removed when the daemon stops.
    driver_socket: Path | None = None
    tree_mark: str | None = None

    def __enter__(self) -> DaemonHandle:
        return self

    def __exit__(self, *exc: object) -> None:
        self.stop()

    def stop(self, timeout: float = 10) -> None:
        """Stop the daemon; it kills the checks still running."""
        self._terminate(timeout)
        if self.driver_socket is not None and _DRIVER_SOCKETS.get(str(self.socket)) == str(self.driver_socket):
            del _DRIVER_SOCKETS[str(self.socket)]
            _COMPILE_SECONDS.pop(str(self.socket), None)
        shutil.rmtree(self.directory, ignore_errors=True)
        if self.driver_socket is not None:
            shutil.rmtree(self.driver_socket.parent, ignore_errors=True)

    def _terminate(self, timeout: float = 10) -> None:
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
        if self.tree_mark is not None:
            # A hung daemon may have needed SIGKILL, bypassing its own finally
            # blocks. Its checks have separate process groups; their inherited
            # mark also reaches native workers and detached descendants.
            from .agents.sandbox import WRAP_ENV
            from .agents.turn import _kill_marked, _tree_marks
            _kill_marked({WRAP_ENV: self.tree_mark})
            _tree_marks.discard(self.tree_mark)


def log_tail(log: Path, lines: int = LOG_TAIL_LINES) -> str:
    try:
        return '\n'.join(log.read_text(errors='replace').splitlines()[-lines:])
    except OSError:
        return ''


def start_daemon(state_dir: Path | None = None, *, timeout: float = 30,
                 limits: dict[str, float] | None = None, sandboxed: bool = False) -> DaemonHandle:
    """Start the checker daemon; even a stop during startup tears down its tree.
    ``sandboxed``: whether every agent turn of the run is sandboxed (`CheckerDaemon`)."""
    from .agents.sandbox import WRAP_ENV
    from .agents.turn import _kill_marked, _tree_marks

    mark = secrets.token_hex(16)
    _tree_marks.add(mark)
    try:
        return _start_daemon(state_dir, timeout=timeout, limits=limits, tree_mark=mark, sandboxed=sandboxed)
    except BaseException:
        # Also covers interruption before its handle is returned: its
        # environment identifies the child even in that window.
        _kill_marked({WRAP_ENV: mark})
        _tree_marks.discard(mark)
        raise


def _start_daemon(state_dir: Path | None, *, timeout: float,
                  limits: dict[str, float] | None, tree_mark: str, sandboxed: bool = False) -> DaemonHandle:
    """Start a daemon for this process and wait until its socket accepts.

    The agents' socket lives in a fresh directory under /tmp (a Unix socket
    path must be short), the driver's in another, which no agent turn can
    reach (`CheckerDaemon.serve`); the log goes to ``state_dir``, or next to
    the agents' socket. A daemon that
    fails to start is reported with the end of its log, which is kept.
    ``limits`` (stage-limit env name -> minutes) caps other callers' checks;
    by default the daemon takes them from this process's environment.
    """
    from inveil.debug_runtime import settings as debug_settings

    debug = debug_settings()
    socket_base = Path(debug['journal']).parent / 'sockets' if debug else Path('/tmp')
    socket_base.mkdir(mode=0o700, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='vi-', dir=socket_base))
    path = directory / 'c.sock'
    driver_path = Path(tempfile.mkdtemp(prefix='vi-d-', dir=socket_base)) / 'd.sock'
    state = (state_dir or directory).resolve()
    state.mkdir(parents=True, exist_ok=True)
    log = state / LOG_NAME
    argv = [sys.executable, '-I', str(Path(__file__).resolve()), '--socket', str(path),
            '--state-dir', str(state), '--parent', str(os.getpid()), '--driver-socket', str(driver_path),
            *(['--sandboxed'] if sandboxed else [])]
    with log.open('ab') as stream:
        from .agents.sandbox import WRAP_ENV
        env = {**os.environ, **{name: f'{value:g}' for name, value in (limits or {}).items()}}
        env[WRAP_ENV] = tree_mark
        process = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=stream,
                                   start_new_session=True, env=env)
    handle = DaemonHandle(path, process, directory, driver_path, tree_mark)
    _DRIVER_SOCKETS[str(path)] = str(driver_path)
    _COMPILE_SECONDS[str(path)] = compilation_seconds(env)

    def failed(reason: str) -> RuntimeError:
        handle._terminate()
        _DRIVER_SOCKETS.pop(str(path), None)
        if driver_path.parent != directory:
            shutil.rmtree(driver_path.parent, ignore_errors=True)
        _COMPILE_SECONDS.pop(str(path), None)
        if state_dir is None:
            # The log lives beside the socket: keep it for the one who reads the error.
            with suppress(OSError):
                path.unlink()
        else:
            shutil.rmtree(directory, ignore_errors=True)
        tail = log_tail(log)
        return RuntimeError(f'{reason}; its log is {log}' + (f', ending:\n{tail}' if tail else ' (empty)'))

    try:
        deadline = time.monotonic() + timeout
        while True:
            if process.poll() is not None:
                raise failed(f'the checker daemon exited with {process.returncode}')
            with sockets.socket(sockets.AF_UNIX, sockets.SOCK_STREAM) as probe:
                try:
                    probe.connect(str(path))
                    return handle
                except OSError:
                    pass
            if time.monotonic() > deadline:
                raise failed(f'the checker daemon did not start within {timeout} s')
            time.sleep(.05)
    except (KeyboardInterrupt, SystemExit):
        handle.stop()
        raise


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description='Checker service shared by one driver process.')
    parser.add_argument('--socket', type=Path, required=True)
    parser.add_argument('--state-dir', type=Path, help='where to write the request log')
    parser.add_argument('--parent', type=int, help='exit once this process is no longer the parent')
    parser.add_argument('--driver-socket', type=Path,
                        help="where to serve the driver (in a private directory no agent can reach)")
    parser.add_argument('--sandboxed', action='store_true',
                        help="every agent turn of the driver's run is sandboxed: its records are protected")
    args = parser.parse_args(argv)
    asyncio.run(run(args.socket, args.state_dir, args.parent, args.driver_socket, args.sandboxed))


if __name__ == '__main__':
    main()
