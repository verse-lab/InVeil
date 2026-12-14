"""Run a command with output pipes of its own, and copy them to ours.

The agent sandbox puts this in front of the agent CLI, inside the sandbox
(`inveil.agents.sandbox.wrap`). sandbox-runtime (srt) is a Node program, and
the CLI inherits srt's standard output and error: the same open file
description, flags included. Node switches a pipe to non-blocking mode when
it first touches ``process.stdout`` or ``process.stderr``, and srt does that
at its first proxied connection (Node's ``Readable.pipe`` compares its
destination with both), that is, while the CLI runs. From then on a line
longer than the pipe holds fails with EAGAIN at the CLI: Codex panics (exit
101) with the line cut at 64 KiB.

Here the command writes to blocking pipes that nothing else holds, and the
relay copies them to the inherited descriptors, waiting whenever one is full.
Standard output and error that are one pipe stay one pipe, so their order is
kept; a terminal or a file is passed on as it is. The command keeps the
environment and standard input; the relay exits as the command did (with its
status, or by its signal), passes on the signals that stop it, and stops
reading shortly after the command exits even when something it started still
holds the pipe open.

Usage: ``python -I stdio_relay.py PROGRAM [ARGUMENT...]``. Standard library only.
"""

from __future__ import annotations

import os
import select
import signal
import stat
import subprocess
import sys
import time

#: Once the command has exited, how long its output may keep arriving.
DRAIN_SECONDS = 2.0
#: The signals passed on to the command.
FORWARDED = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)
_CHUNK = 1 << 16


class _Stream:
    """A pipe from the command to one of our descriptors."""

    def __init__(self, target: int) -> None:
        self.target = target
        self.read, self.write = os.pipe()
        self.open = True

    def close(self) -> None:
        if self.open:
            self.open = False
            os.close(self.read)

    def put(self, data: bytes) -> None:
        """Write all of ``data`` to the target, waiting while it is full."""

        view = memoryview(data)
        while view:
            try:
                view = view[os.write(self.target, view) :]
            except BlockingIOError:
                select.select([], [self.target], [])
            except OSError:
                # Nobody reads the target any more: the command, writing on,
                # meets the broken pipe it would have met writing there itself.
                self.close()
                return


def _relayed(fd: int) -> tuple[int, int] | None:
    """The identity of descriptor ``fd`` when it is a pipe or socket, else None."""

    try:
        status = os.fstat(fd)
    except OSError:
        return None
    if stat.S_ISFIFO(status.st_mode) or stat.S_ISSOCK(status.st_mode):
        return status.st_dev, status.st_ino
    return None


def main(argv: list[str]) -> int:
    if not argv:
        os.write(2, b"usage: stdio_relay.py PROGRAM [ARGUMENT...]\n")
        return 2
    out, err = _relayed(1), _relayed(2)
    streams: dict[int, _Stream] = {}
    if out is not None:
        streams[1] = _Stream(1)
    if err is not None:
        streams[2] = streams[1] if err == out else _Stream(2)
    try:
        if not streams:
            os.execvp(argv[0], argv)
        child = subprocess.Popen(
            argv,
            stdout=streams[1].write if 1 in streams else None,
            stderr=streams[2].write if 2 in streams else None,
        )
    except OSError as error:
        try:
            os.write(2, f"stdio_relay: {argv[0]}: {error.strerror}\n".encode())
        except OSError:
            pass
        return 127 if isinstance(error, FileNotFoundError) else 126
    pipes = list({id(stream): stream for stream in streams.values()}.values())
    for stream in pipes:
        os.close(stream.write)
    # Only the command reads its standard input.
    null = os.open(os.devnull, os.O_RDONLY)
    os.dup2(null, 0)
    os.close(null)

    stopped_by: int | None = None

    def forward(signum: int, _frame: object) -> None:
        nonlocal stopped_by
        stopped_by = stopped_by or signum
        try:
            child.send_signal(signum)
        except OSError:
            pass

    for signum in FORWARDED:
        signal.signal(signum, forward)
    deadline: float | None = None
    while any(stream.open for stream in pipes):
        if deadline is None and child.poll() is not None:
            deadline = time.monotonic() + DRAIN_SECONDS
        left = None if deadline is None else deadline - time.monotonic()
        if left is not None and left <= 0:
            break
        ready, _, _ = select.select([stream.read for stream in pipes if stream.open], [], [],
                                    0.2 if left is None else min(left, 0.05))
        for stream in pipes:
            if stream.open and stream.read in ready:
                chunk = os.read(stream.read, _CHUNK)
                if chunk:
                    stream.put(chunk)
                else:
                    stream.close()
    status = child.wait()
    if stopped_by is not None:
        # Some CLIs catch TERM and return zero. Preserve the operator's stop
        # across the relay so the driver cannot interpret that as a crash or
        # successful completion and start another invocation/stage.
        status = -stopped_by
    for signum in FORWARDED:
        signal.signal(signum, signal.SIG_DFL)
    if status < 0:
        # Die of the same signal, so that whoever waits for us sees what the command did.
        signal.signal(-status, signal.SIG_DFL)
        os.kill(os.getpid(), -status)
        return 128 - status
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
