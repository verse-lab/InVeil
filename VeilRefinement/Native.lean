import VeilRefinement.Simulate
import VeilRefinement.TracePattern
import VeilRefinement.Result
import Std.Time

/-! Compiled execution of finite refinement checks, the way Veil's
`#model_check` compiles its searches.

`#check_refinement NAME CFG` runs `NAME.check CFG` in one of three ways, chosen
by the option `refinement.execution`:

* `handoff` (the default): the interpreted run starts at once, while a native
  checker is emitted as C, then built (with Veil's `veilModelCheckBuild` Lake
  script) in the background. Once the checker is built, the interpreted run is
  stopped (a walk run only once the checker has started walking, so that the
  checker's start takes nothing from the walks' time) and the checker runs the
  check, which ends where the interpreted run's would have: a walk's time limit,
  `refinement.deadline` or
  `refinement.timeLimitMs` (a breadth-first search stopped there reports
  `budget_exhausted`, no verdict, and how far it got). If the interpreted run
  ends first, a verdict or a violation, the build is killed and that result
  stands.
* `native`: the checker only, once it is built.
* `interpreted`: the interpreter only, as `#eval NAME.check CFG` would.

Whatever runs, the result is the JSON `NAME.check` returns, with an `execution`
object saying what produced it (`mode`), the build (`build`, `build_ms`,
`build_error`), when the interpreted run handed over (`handoff_ms`) and the
total time (`wall_ms`). Handoff falls back to the interpreted run when a build
or binary fails. An explicit native request reports `native_unavailable`. Native
compilation has a separate bounded allowance; its search clock starts afterward.

The checker restarts the search rather than continuing the interpreted one:
a breadth-first search keeps its seen set in the interpreter's memory, and a
walk run restarts at walk 0 with the same seed (`Execution.seed`), so its walks
are the interpreted run's walks followed by more. Re-running the first walks
costs about a tenth of the time the interpreter spent on them, and the result
then comes from a single run: its counts, coverage and walk indices need no
merging, and a counterexample's `trace_index` is its walk's index in the seed's
stream either way.

A walk run's interpreted walks go on until the checker has started walking, so
the two can overlap; once both have ended, `pickWalkResult` decides. A violation
from either wins (of two, the earlier walk in the seed's stream, which is what
one run would have reported); otherwise the checker's result, unless it walked
nothing before the time limit (a loaded machine can take seconds to start it):
then the result is the interpreted walks, cut there, with
`native_checked_nothing` in `execution`. An interpreted verdict reached before
the checker started walking stands, as one reached before the build ended does.

The generated program links the whole import closure of the checked file, meta
imports included: a file that is not a Lean `module` initializes all of its
imports, so Veil's `executionImports` (runtime imports only) would leave
initializers of meta imports unresolved. Its build folder, named after a hash of
its C and of the modules it links, lives in `refinement.buildDir`: not in
Veil's `.lake/model_checker_builds`, which Veil prunes down to one folder after
each of its own compiled runs. The build still holds Veil's `build.lock`, since
both build the same object files of the imported modules.

Lake runs in the workspace this library was built in (`refinement.workspace`),
wherever Lean was started. A sandboxed agent's own checks, where the checkout
is read-only, build in its scratch directory instead (`scratchBuildEnv`).

The build folders hold programs this process runs: they must not be writable
by anyone who should not run code as this user. And `#check_refinement` runs
only a check the `refinement` command declared (`refinementChecks`), never an
arbitrary `IO` value named `NAME.check`. -/

namespace Veil.ModelChecker.Refinement.Native
open Lean Elab Command Term Veil.ModelChecker Veil.ModelChecker.Concrete

register_option refinement.execution : String := {
  defValue := "handoff"
  descr := "How `#check_refinement` runs a check: `handoff` (interpreted at once, compiled once \
    the native checker is built), `native` (the native checker only) or `interpreted`" }

register_option refinement.buildDir : String := {
  defValue := ""
  descr := "Directory of the native checkers' build folders; empty: `.lake/refinement_builds` \
    in the working directory" }

register_option refinement.buildCache : String := {
  defValue := ""
  descr := "Directory of built native checkers this run may read but not write (a confined run of \
    the checker's): a checker it holds, built from the same C, runs as it is; others are built in \
    `refinement.buildDir`, which the checker publishes into it afterwards" }

register_option refinement.maxStoredBuilds : Nat := {
  defValue := 4
  descr := "How many build folders `refinement.buildDir` keeps: the most recently used, and any in use" }

register_option refinement.buildLock : String := {
  defValue := ""
  descr := "Directory whose `build.lock` the native builds take; empty: Veil's, in the workspace's \
    `.lake/model_checker_builds` (or the scratch build directory, see `scratchBuildEnv`)" }

register_option refinement.workspace : String := {
  defValue := ""
  descr := "The Lake workspace native checkers are built in; empty: the one this library was built in" }

register_option refinement.deadline : Nat := {
  defValue := 0
  descr := "Searches end by this wall-clock time, in ms since the Unix epoch (walks, if their time \
    limit has not ended them before; a breadth-first search reports how far it got); 0: none" }

register_option refinement.timeLimitMs : Nat := {
  defValue := 0
  descr := "Searches end this many ms after the check starts, as at `refinement.deadline`; 0: no limit" }

register_option refinement.coverageStallMs : Nat := {
  defValue := 0
  descr := "Walks end (`coverage_stall`) once no action, and no (action, observed class) pair, was \
    taken for the first time in this many ms; 0: never. Set by the caller, not by a check's Config" }

register_option refinement.walkCeilingMs : Nat := {
  defValue := 0
  descr := "An auto session gives no walk step a longer share than this many ms; 0: no ceiling. \
    Set by the caller" }

register_option refinement.compileDeadline : Nat := {
  defValue := 0
  descr := "Native compilation, build-lock waits included, ends by this wall-clock time, in ms since \
    the Unix epoch, moved later by the search time of an enclosing session (`compileBudget`); 0 (not \
    given): `defaultCompileMs` of compilation from the command's start, less what this process \
    compiled before it" }

register_option refinement.searchStartedFile : String := {
  defValue := ""
  descr := "Internal signal for the caller's separate compilation watchdog: written when the \
    compilation phase ends, by a search starting or by native compilation running out of time" }

def markSearchStarted (opts : Options) : IO Unit := do
  let path := refinement.searchStartedFile.get opts
  unless path.isEmpty do IO.FS.writeFile path "searching"

elab "#with_refinement_search " "in " body:command : command => do
  let opts ← getOptions
  markSearchStarted opts
  let now ← Std.Time.Timestamp.now
  let milliseconds := refinement.timeLimitMs.get opts
  let opts := if milliseconds == 0 then opts else
    let relative := now.toMillisecondsSinceUnixEpoch.val.toNat + milliseconds
    let absolute := refinement.deadline.get opts
    opts.set `refinement.deadline (if absolute == 0 then relative else min absolute relative)
  withScope (fun s => { s with opts }) <| elabCommand body

structure CompilationClock where
  spent : Nat := 0
  active : Nat := 0
  since : Nat := 0
  deriving Inhabited

initialize compilationClock : IO.Ref CompilationClock ← IO.mkRef {}

def compilationMs : IO Nat := do
  let clock ← compilationClock.get
  let now ← IO.monoMsNow
  return clock.spent + (if clock.active == 0 then 0 else now - clock.since)

def beginCompilation : IO Unit := do
  let now ← IO.monoMsNow
  compilationClock.modify fun c => { c with
    active := c.active + 1
    since := if c.active == 0 then now else c.since }

def endCompilation : IO Unit := do
  let now ← IO.monoMsNow
  compilationClock.modify fun c => { c with
    active := c.active - 1
    spent := c.spent + (if c.active == 1 then now - c.since else 0) }

/-- The search clock of an enclosing auto session (`#refinement_session_begin`):
its `IO.monoMsNow` start and `compilationMs` then; none outside a session. -/
initialize sessionSearchClock : IO.Ref (Option (Nat × Nat)) ← IO.mkRef none

/-- The search time an enclosing session has spent: its wall time less its
native compilation (0 outside a session). -/
def sessionSearchMs : IO Nat := do
  let some (start, baseline) ← sessionSearchClock.get | return 0
  return (← IO.monoMsNow) - start - ((← compilationMs) - baseline)

def unavailable (reason : String) : Json := Json.mkObj [
  ("result", "native_unavailable"), ("reason", toJson reason), ("coverage", toJson (0 : Nat))]

register_option refinement.workers : Nat := {
  defValue := 0
  descr := "Native search workers; 0 uses the available cores" }

register_option refinement.concurrent : Bool := {
  defValue := false
  descr := "Internal: allow the auto scheduler to overlap independent checks" }

register_option refinement.debugHandoff : Bool := {
  defValue := false
  descr := "Debug pipeline only: retain a completed interpreted result until native build is ready, \
    then rerun the same scope natively within the original deadline" }

register_option refinement.startWorkers : Nat := {
  defValue := 0
  descr := "Internal: initially active walk partitions; 0 activates all" }

register_option refinement.releaseCoreFile : String := {
  defValue := ""
  descr := "Internal: use all walk cores from the next batch after BMC releases its core" }

/-- Run a process to its end, unless `cancel` is set first: it and its children
are then killed and the result is `none`. Its output is read as it comes, so a
full pipe never stalls it. On POSIX, a new process group lets `kill` stop the
compiler children too. A shell watcher closes that group when this process
dies: a build in a new session would otherwise survive the caller's timeout. -/
def runProcess (args : IO.Process.SpawnArgs) (cancel : IO.CancelToken) :
    IO (Option (UInt32 × String × String)) := do
  -- Save stdin on fd 3: dash can replace a background job's fd 0 with
  -- /dev/null even with `<&0`, which would stop the group as soon as it starts.
  let args := if System.Platform.isWindows then args else
    { args with
      cmd := "/bin/sh"
      setsid := true
      args := #["-c", "exec 3<&0\n(while IFS= read -r line; do :; done; kill -TERM -$$) <&3 3<&- >/dev/null 2>&1 &\nexec 3<&-\nexec \"$@\"",
                "inveil-native", args.cmd] ++ args.args }
  -- The child's standard input stays open while it runs: a generated checker
  -- watches it to exit when this process is gone.
  let child ← IO.Process.spawn { args with stdin := .piped, stdout := .piped, stderr := .piped }
  let outTask ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  -- `tryWait` reaps the child once it has exited: no `wait` after it.
  let mut code := none
  repeat
    code ← child.tryWait
    if code.isSome then break
    if ← cancel.isSet then
      child.kill
      let _ ← child.wait
      break
    IO.sleep 20
  let out := (← IO.wait outTask).toOption.getD ""
  let err := (← IO.wait errTask).toOption.getD ""
  return code.map (·, out, err)

/-! ## The generated checker -/

/-- What a generated checker is told on its command line. -/
structure Args where
  workers : Nat := 1
  startWorkers : Nat := 0
  releaseCoreFile : String := ""
  workerIndex : Option Nat := none
  traceBound : Option Nat := none
  walkLimitFile : String := ""
  /-- Exit as soon as standard input closes: the process that started it is gone. -/
  watchStdin : Bool := false
  /-- Stop the search at this `IO.monoMsNow`: where the interpreted run would
  have stopped. The clock is the system's, shared with the process that started
  this one, so the time this process takes to start is not searched again. -/
  deadline : Option Nat := none
  /-- Search for at most this many ms from the start (for a run by hand). -/
  timeLimitMs : Option Nat := none
  /-- The seed of a configuration that names none (`Execution.seed`). -/
  seed : Option Nat := none
  /-- A walk worker writes the hashes of the distinct states it saw here
  (`Execution.seenFile`). -/
  seenFile : String := ""
  /-- `Execution.phaseFile`. -/
  phaseFile : String := ""
  /-- `Execution.coverageStallMs`; a parallel run's parent decides it over all workers. -/
  coverageStallMs : Nat := 0
  /-- `Execution.coverageFile` and `Execution.stopFile`, of a walk worker. -/
  coverageFile : String := ""
  stopFile : String := ""
  /-- Created when the search starts (after the shared preflight of parallel
  walks): a handoff stops the interpreted walks then (`coordinate`). -/
  startedFile : String := ""

def Args.parse (args : Args) : List String → Args
  | "--start-workers" :: n :: rest => { args with startWorkers := n.toNat?.getD 0 }.parse rest
  | "--release-core-file" :: file :: rest => { args with releaseCoreFile := file }.parse rest
  | "--workers" :: n :: rest => { args with workers := max 1 (n.toNat?.getD 1) }.parse rest
  | "--trace-bound" :: n :: rest => { args with traceBound := n.toNat? }.parse rest
  | "--worker-index" :: n :: rest => { args with workerIndex := n.toNat? }.parse rest
  | "--walk-limit-file" :: file :: rest => { args with walkLimitFile := file }.parse rest
  | "--watch-stdin" :: rest => { args with watchStdin := true }.parse rest
  | "--deadline-mono-ms" :: n :: rest => { args with deadline := n.toNat? }.parse rest
  | "--time-limit-ms" :: n :: rest => { args with timeLimitMs := n.toNat? }.parse rest
  | "--seed" :: n :: rest => { args with seed := n.toNat? }.parse rest
  | "--seen-file" :: file :: rest => { args with seenFile := file }.parse rest
  | "--phase-file" :: file :: rest => { args with phaseFile := file }.parse rest
  | "--coverage-stall-ms" :: n :: rest => { args with coverageStallMs := n.toNat?.getD 0 }.parse rest
  | "--coverage-file" :: file :: rest => { args with coverageFile := file }.parse rest
  | "--stop-file" :: file :: rest => { args with stopFile := file }.parse rest
  | "--started-file" :: file :: rest => { args with startedFile := file }.parse rest
  | _ :: rest => args.parse rest
  | [] => args

private def isWalkHit (json : Json) : Bool :=
  json.getObjValD "result" == .str "refinement_violation" || json.getObjValD "result" == .str "found_violation" ||
    json.getObjValD "result" == .str "inconclusive_relation" || TracePattern.isHit json

private def natField (json : Json) (name : String) : Nat :=
  (json.getObjValAs? Nat name).toOption.getD 0

/-- Merge disjoint walk-index partitions. The earliest failing index, rather
than whichever process returned first, determines the counterexample. -/
def mergeWalkResults (rows : Array Json) (workers : Nat) : Json := Id.run do
  if rows.any TracePattern.isResult then
    return TracePattern.merge rows workers
  let mut result := rows.back?.getD (Json.mkObj [("error", "no worker result")])
  let mut traces := 0
  let mut ambiguous := 0
  let mut steps := 0
  let mut elapsed := 0
  let mut counts : Array Nat := #[]
  let mut coverage : Std.HashMap String Nat := {}
  let mut checked : Std.HashMap String Nat := {}
  let mut classes : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut reached : Array Json := #[]
  -- The windows the workers drew from (`Window.usedJson`): the states each drew at, summed.
  let mut windows : Array (String × Json) := #[]
  for row in rows do
    for w in (row.getObjValAs? (Array Json) "sampled_windows").toOption.getD #[] do
      let name := (w.getObjValD "window").compress
      let drawn := natField w "states_drawn_at"
      windows := match windows.findIdx? (·.1 == name) with
        | some i => windows.modify i fun (n, old) => (n, old.setObjVal! "states_drawn_at"
            (toJson (natField old "states_drawn_at" + drawn)))
        | none => windows.push (name, w)
    if isWalkHit row && (!isWalkHit result || natField row "trace_index" < natField result "trace_index") then
      result := row
    if !isWalkHit result &&
        (!((row.getObjValD "error").isNull) || row.getObjValD "result" == .str "cancelled") then
      result := row
    if !isWalkHit result && (result.getObjValD "error").isNull &&
        result.getObjValD "result" != .str "cancelled" &&
        (row.getObjValD "termination_reason").getObjValD "kind" == .str "time_limit" then
      result := row
    traces := traces + natField row "traces_run"
    ambiguous := ambiguous + natField row "ambiguous_steps"
    steps := steps + natField row "steps"
    elapsed := max elapsed (natField row "elapsed_ms")
    let more := ((row.getObjValD "depth_histogram").getObjValAs? (Array Nat) "counts").toOption.getD #[]
    counts := (List.range (max counts.size more.size)).toArray.map fun i =>
      counts[i]?.getD 0 + more[i]?.getD 0
    for (field, taken) in [("action_coverage", true), ("transitions_checked", false)] do
      if let .obj entries := row.getObjValD field then
        for (name, value) in entries.toList do
          let n := value.getNat?.toOption.getD 0
          if taken then coverage := coverage.insert name (coverage.getD name 0 + n)
          else checked := checked.insert name (checked.getD name 0 + n)
    if let .obj entries := row.getObjValD "transition_classes" then
      for (name, perClass) in entries.toList do
        let mut perAction := classes.getD name {}
        if let .obj perClass := perClass then
          for (cls, value) in perClass.toList do
            perAction := perAction.insert cls (perAction.getD cls 0 + value.getNat?.toOption.getD 0)
        classes := classes.insert name perAction
    let limits := ((row.getObjValD "search_scope").getObjValAs? (Array Json) "reachedActionLimits").toOption.getD #[]
    for limit in limits do
      unless reached.contains limit do reached := reached.push limit
  -- Worker-only checkpoints must never appear in the public result.
  if let .obj fields := result then
    result := Json.mkObj (fields.toList.filter (fun (key, _) => key != "walk_checkpoints"))
  reached := reached.qsort (fun a b => a.compress < b.compress)
  -- Shared preflight failures have no walk counters. Preserve their schema
  -- instead of manufacturing a histogram or turning them into worker errors.
  if (result.getObjValD "depth_histogram").isNull then
    return result.setObjVal! "workers" (toJson workers)
  let histogram := (result.getObjValD "depth_histogram").setObjVal! "counts" (toJson counts)
  let scope := (result.getObjValD "search_scope").setObjVal! "reachedActionLimits" (toJson reached)
  unless (result.getObjValD "steps").isNull do result := result.setObjVal! "steps" (toJson steps)
  unless (result.getObjValD "sampled_windows").isNull do
    result := result.setObjVal! "sampled_windows" (Json.arr ((windows.qsort (·.1 < ·.1)).map (·.2)))
  return [("workers", toJson workers), ("traces_run", toJson traces), ("elapsed_ms", toJson elapsed),
    ("ambiguous_steps", toJson ambiguous),
    ("depth_histogram", histogram), ("action_coverage", Json.mkObj (coverage.toList.map fun (k,v) => (k, toJson v))),
    ("transitions_checked", Json.mkObj (checked.toList.map fun (k,v) => (k, toJson v))),
    ("transition_classes", Json.mkObj (classes.toList.map fun (k, m) =>
      (k, Json.mkObj (m.toList.map fun (cls, v) => (cls, toJson v))))),
    ("search_scope", scope)].foldl (fun j (k,v) => j.setObjVal! k v) result

/-- Clip a failing batch to the winning walk's exact serial prefix. A worker
can finish later walks before another worker reports its earlier violation;
those speculative walks must not inflate the public counters. -/
private def clipWalkResult (row : Json) (limit : Nat) : Json := Id.run do
  if (row.getObjValD "walk_checkpoints").isNull then return row
  let checkpoints := (row.getObjValAs? (Array Json) "walk_checkpoints").toOption.getD #[]
  let selected := checkpoints.foldl (fun acc point =>
    if natField point "index" <= limit then some point else acc) none
  let mut result := row
  for field in ["traces_run", "ambiguous_steps", "depth_histogram", "action_coverage", "transitions_checked", "transition_classes",
      "search_scope"] do
    let value := match selected with
      | some point => point.getObjValD field
      | none => match field with
        | "traces_run" | "ambiguous_steps" => toJson (0 : Nat)
        | "depth_histogram" =>
          let histogram := row.getObjValD field
          let counts := (histogram.getObjValAs? (Array Nat) "counts").toOption.getD #[]
          histogram.setObjVal! "counts" (toJson (counts.map (fun _ => (0 : Nat))))
        | "search_scope" => (row.getObjValD field).setObjVal! "reachedActionLimits" (toJson (#[] : Array Json))
        | "transition_classes" => match row.getObjValD field with
          | .obj fields => Json.mkObj (fields.toList.map (fun (key, _) => (key, Json.mkObj [])))
          | _ => Json.mkObj []
        | _ => match row.getObjValD field with
          | .obj fields => Json.mkObj (fields.toList.map (fun (key, _) => (key, toJson (0 : Nat))))
          | _ => Json.mkObj []
    result := result.setObjVal! field value
  return result

/-- Whether (walk, step) `a` comes before `b` in the seeded walk order. -/
private def before (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- A worker's row with its walks past the stall point clipped away: a
violation found there is one the single process never reached. Its counters
stay; what a violation adds goes. -/
private def withoutViolation (row : Json) : Json := Id.run do
  if !isWalkHit row then return row
  let kept := ["mode", "seed", "traces_run", "workers", "elapsed_ms", "max_steps", "depth_histogram",
    "action_coverage", "transitions_checked", "transition_classes", "search_scope", "observation_paths_checked",
    "walk_checkpoints", "ambiguous_steps",
    "distinct_states_capped"]
  let mut out := Json.mkObj [("result", "no_violation_found"),
    ("termination_reason", Json.mkObj [("kind", "trace_limit")])]
  for key in kept do
    unless (row.getObjValD key).isNull do out := out.setObjVal! key (row.getObjValD key)
  return out

/-- Bounded batches retain at most 256 checkpoints per worker. This gives exact
prefix counts after a violation without replaying all walks or retaining a
history for an entire long run. Core allocation can change between batches
without omitting or repeating an index in the global seeded stream. -/
def parallelWalks (cfg : Config) (args : Args) (deadline : Option Nat) (seed : Nat) : IO Json :=
  IO.FS.withTempDir fun directory => do
    let limitFile := directory / "walk-limit"
    let start ← IO.monoMsNow
    let executable ← IO.appPath
    let initial := if args.startWorkers == 0 then args.workers else min args.workers (max 1 args.startWorkers)
    let mut firstWorkers : Option Nat := none
    let mut maxWorkers := initial
    let mut offset := 0
    let mut batches : Array Json := #[]
    -- The stall rule over all workers: each writes the hashes of the states it
    -- saw; their union, and the steps of all, decide it between batches.
    let tracking := cfg.stallSteps != 0
    let mut seen : Std.HashSet UInt64 := {}
    let mut overflow := false
    let mut steps := 0
    let mut lastNew := 0
    let mut stall : Option Json := none
    let mut timedOut := false
    -- The coverage stall over all workers: each writes the (action, observed
    -- class) pairs it took whenever they grow; their union grows or not, and
    -- the parent, by its own clock, stops the workers once it has not for
    -- `coverageStallMs` (their stop file, read before each walk).
    let stallMs := args.coverageStallMs
    let stopFile := directory / "coverage-stop"
    let coverageLines := fun (indices : Array Nat) => indices.foldlM (init := #[]) fun out index => do
      let text ← try IO.FS.readFile (directory / s!"coverage-{index}") catch _ => pure ""
      return out ++ (text.splitOn "\n").filter (!·.isEmpty)
    let mut pairs : Std.HashSet String := {}
    let mut lastNewMs := start
    let mut stalledAt : Option Nat := none
    repeat
      let released ← if args.releaseCoreFile.isEmpty then pure true else
        (System.FilePath.mk args.releaseCoreFile).pathExists
      let count := if released then args.workers else initial
      if firstWorkers.isNone then firstWorkers := some count
      maxWorkers := max maxWorkers count
      let bound := if cfg.numTraces == 0 then offset + count * 256 else min cfg.numTraces (offset + count * 256)
      IO.FS.writeFile limitFile ""
      let cancel ← IO.CancelToken.new
      let mut tasks := #[]
      let mut rows := #[]
      let mut earliest : Option Nat := none
      try
        for index in [offset:min bound (offset + count)] do
          let argv := #["--watch-stdin", "--workers", toString count,
                        "--worker-index", toString index, "--trace-bound", toString bound,
                        "--walk-limit-file", limitFile.toString, "--seed", toString seed] ++
            (if tracking then #["--seen-file", (directory / s!"seen-{index}").toString] else #[]) ++
            (if stallMs != 0 then #["--coverage-file", (directory / s!"coverage-{index}").toString,
                                    "--stop-file", stopFile.toString] else #[]) ++
            (match deadline with | some d => #["--deadline-mono-ms", toString d] | none => #[])
          let task ← IO.asTask (prio := .dedicated) <| runProcess {
            cmd := executable.toString, args := argv, env := #[("LEAN_NUM_THREADS", some "1")] } cancel
          tasks := tasks.push (index, task)
        let mut finished : Std.HashSet Nat := {}
        let mut nextLook := 0
        while finished.size < tasks.size do
          let now ← IO.monoMsNow
          if stallMs != 0 && stalledAt.isNone && now ≥ nextLook then
            nextLook := now + 1000
            for line in ← coverageLines (tasks.map (·.1)) do
              unless pairs.contains line do
                pairs := pairs.insert line
                lastNewMs := now
            if earliest.isNone && coverageStalled stallMs now lastNewMs then
              stalledAt := some now
              IO.FS.writeFile stopFile ""
          for (index, task) in tasks do
            if finished.contains index || !(← IO.hasFinished task) then continue
            let some (code, out, err) ← IO.ofExcept (← IO.wait task)
              | throw (IO.userError "walk worker cancelled")
            if code != 0 then throw (IO.userError s!"walk worker {index} failed: {err}")
            let json ← IO.ofExcept (Json.parse out.trimAscii.toString)
            rows := rows.push json
            finished := finished.insert index
            if isWalkHit json then
              let n := natField json "trace_index"
              if earliest.isNone || n < earliest.getD n then
                earliest := some n
                let temp := limitFile.toString ++ ".next"
                IO.FS.writeFile temp (toString n)
                IO.FS.rename temp limitFile
          if finished.size < tasks.size then IO.sleep 10
      finally
        cancel.set
        for (_, task) in tasks do discard <| IO.wait task
      if stallMs != 0 then
        -- What the batch's workers took after the parent last looked.
        let now ← IO.monoMsNow
        for line in ← coverageLines ((List.range' offset (min bound (offset + count) - offset)).toArray) do
          unless pairs.contains line do
            pairs := pairs.insert line
            lastNewMs := now
      if tracking then
        -- Replay the stall rule as one process applies it to the same seeded
        -- walks (`Simulate.simulate`): walk by walk in index order, from where
        -- each state was first seen; a violating walk is not checked for it.
        overflow := overflow || rows.any (·.getObjValD "distinct_states_capped" == .bool true)
        let mut first : Std.HashMap UInt64 (Nat × Nat) := {}
        let mut lengths : Std.HashMap Nat Nat := {}
        for index in [offset:min bound (offset + count)] do
          let file := directory / s!"seen-{index}"
          if ← file.pathExists then
            let words := bytesWords (← IO.FS.readBinFile file)
            for k in [0:words.size / 3] do
              let (h, walk, step) := (words[3 * k]!, words[3 * k + 1]!.toNat, words[3 * k + 2]!.toNat)
              unless seen.contains h do
                match first[h]? with
                | some seenAt => if before (walk, step) seenAt then first := first.insert h (walk, step)
                | none => first := first.insert h (walk, step)
            IO.FS.removeFile file
          let walks := directory / s!"seen-{index}.walks"
          if ← walks.pathExists then
            let words := bytesWords (← IO.FS.readBinFile walks)
            for k in [0:words.size / 2] do
              lengths := lengths.insert words[2 * k]!.toNat words[2 * k + 1]!.toNat
            IO.FS.removeFile walks
        let found := first.toArray.qsort fun (_, a) (_, b) => before a b
        let mut k := 0
        let mut walk := offset
        while walk < bound do
          let some length := lengths[walk]? | break
          let before := steps
          while h : k < found.size do
            let (hash, (seenIn, step)) := found[k]
            if seenIn != walk then break
            k := k + 1
            unless overflow do
              if seen.size ≥ stallStateCap then
                overflow := true
                seen := {}
              else
                seen := seen.insert hash
                lastNew := before + step
          steps := steps + length
          if earliest == some walk then break
          if !overflow && stalled cfg.stallSteps steps lastNew then
            stall := some (stalledJson seen.size steps lastNew)
            -- One process stops after this walk: whatever the workers found
            -- beyond it, a violation included, it would not have walked.
            rows := rows.map (withoutViolation <| clipWalkResult · walk)
            earliest := none
            break
          walk := walk + 1
      if let some limit := earliest then rows := rows.map (clipWalkResult · limit)
      batches := batches.push (mergeWalkResults rows count)
      let traceLimited := rows.all fun r => (r.getObjValD "termination_reason").getObjValD "kind" == .str "trace_limit"
      if !traceLimited || stall.isSome || stalledAt.isSome || (cfg.numTraces != 0 && bound >= cfg.numTraces) then break
      if coverageStalled stallMs (← IO.monoMsNow) lastNewMs then
        stalledAt := some (← IO.monoMsNow)
        break
      if deadline.isSome && (← IO.monoMsNow) >= deadline.getD 0 then
        -- Its batches ended at their bounds, but the run ended at its deadline.
        timedOut := true
        break
      offset := bound
    let mut result := mergeWalkResults batches maxWorkers
    -- The bounds of the run, not of a batch, which bounds its workers' walks itself.
    unless (result.getObjValD "search_scope").isNull do
      result := result.setObjVal! "search_scope" ((result.getObjValD "search_scope").setObjVal! "config" cfg.boundsJson)
    if timedOut && (result.getObjValD "termination_reason").getObjValD "kind" == .str "trace_limit" then
      result := result.setObjVal! "termination_reason" (Json.mkObj [("kind", "time_limit")])
    if tracking then
      result := (result.setObjVal! "steps" (toJson steps)).setObjVal! "distinct_states"
        (toJson (if overflow then stallStateCap else seen.size))
      if overflow then result := result.setObjVal! "distinct_states_capped" (toJson true)
      if let some reason := stall then
        if (result.getObjValD "termination_reason").getObjValD "kind" == .str "trace_limit" then
          result := result.setObjVal! "termination_reason" reason
    if let some stoppedAt := stalledAt then
      let kind := (result.getObjValD "termination_reason").getObjValD "kind"
      if !isWalkHit result && (kind == .str "coverage_stall" || kind == .str "trace_limit") then
        let taken := match result.getObjValD "action_coverage" with
          | .obj entries => entries.toList
          | _ => []
        let fired := taken.filter fun (_, v) => v.getNat?.toOption.getD 0 != 0
        result := result.setObjVal! "termination_reason"
          (coverageStallJson stallMs (stoppedAt - lastNewMs) fired.length taken.length pairs.size)
    return ((result.setObjVal! "initial_workers" (toJson (firstWorkers.getD initial))).setObjVal! "partition_workers" (toJson maxWorkers))
      |>.setObjVal! "elapsed_ms" (toJson ((← IO.monoMsNow) - start))

/-- Exit once standard input reaches its end: the parent died or closed the pipe
(as Veil's compiled checker does). -/
def exitWhenParentDies : IO Unit := do
  let _ ← (← IO.getStdin).readToEnd
  IO.Process.forceExit 2

/-- The entry point of a generated checker: run `check cfg` and print its result
as one line of JSON. -/
def nativeMain (check : Config → Execution → IO Json) (cfg : Config) (argv : List String) : IO Unit := do
  let args := ({} : Args).parse argv
  if args.watchStdin then
    let _ ← IO.asTask (prio := .dedicated) exitWhenParentDies
  let start ← IO.monoMsNow
  let configDeadline := if cfg.mode == .simulate && cfg.timeLimit != 0 then some (start + cfg.timeLimit * 1000) else none
  let timeDeadline := match configDeadline, args.timeLimitMs.map (start + ·) with
    | some d, some e => some (min d e)
    | d, e => d <|> e
  let deadline := match args.deadline, timeDeadline with
    | some d, some e => some (min d e)
    | d, e => d <|> e
  -- Nothing cancels this run but its deadline: without one, the search may poll
  -- as rarely as Veil's does; with one, it stops within half a second of it.
  let seed ← if cfg.seed != 0 then pure cfg.seed else match args.seed with
    | some s => pure s
    | none => freshSeed
  let searching : IO Unit := unless args.startedFile.isEmpty do
    try IO.FS.writeFile args.startedFile "" catch _ => pure ()
  let json ← if args.workers > 1 && cfg.mode == .simulate && args.workerIndex.isNone then
      let original ← check cfg { deadline, seed := some seed, native := true, preflightOnly := true,
                                 phaseFile := args.phaseFile }
      if original.getObjValD "result" == .str "preflight_ok" then
        writePhase args.phaseFile "random walks"
        searching
        pure ((← parallelWalks cfg args deadline seed).setObjVal! "initial_state_obligation"
          (original.getObjValD "initial_state_obligation"))
      else pure original
    else
      let cfg := match args.traceBound with
        | some bound => { cfg with numTraces := bound, timeLimit := 0 }
        | none => cfg
      searching
      check cfg {
      deadline
      seed := some seed
      pollMs := if deadline.isSome then 500 else 60000
      workers := args.workers
      native := true
      workerIndex := args.workerIndex.getD 0
      walkLimitFile := args.walkLimitFile
      captureWalks := args.traceBound.isSome
      seenFile := args.seenFile
      skipPreflight := args.workerIndex.isSome
      phaseFile := args.phaseFile
      coverageStallMs := args.coverageStallMs
      coverageFile := args.coverageFile
      stopFile := args.stopFile }
  IO.println json.compress
  (← IO.getStdout).flush
  -- As Veil's checker does: skip freeing the search's data structures one by one.
  IO.Process.forceExit 0

/-! ## Emitting and building it -/

/-- Every module the environment imports, transitively, meta imports included. -/
def allImports (env : Environment) : CoreM (Array Name) := do
  let mut pending := env.imports.map (·.module)
  let mut visited : NameSet := {}
  let mut out := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    out := out.push name
    let deps ← if let some idx := env.getModuleIdx? name then
      pure env.header.moduleData[idx]!.imports
    else
      let (data, _) ← readModuleData (← findOLean name)
      pure data.imports
    pending := pending ++ deps.map (·.module)
  return out.qsort Name.quickLt

/-- Elaborate `main` in a throwaway environment and emit the C module of it and
of everything it uses. As Veil's own (private) `generateCCode` does. -/
def emitMainEntry (entry : Term) : CommandElabM String := withoutModifyingEnv do
  if (← getEnv).contains `main then
    throwError "the file declares `main`, which the native checker needs"
  liftCoreM Compilation.compileRuntimeInitializers
  liftTermElabM <| Term.withoutErrToSorry <|
      withOptions (·.setBool `compiler.postponeCompile false) do
    let ty ← mkArrow (mkApp (mkConst ``List [0]) (mkConst ``String))
      (mkApp (mkConst ``IO) (mkConst ``Unit))
    let e ← Term.elabTermEnsuringType entry (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    addAndCompile <| .defnDecl {
      name := `main, levelParams := [], «type» := ty, value := e
      hints := .opaque, «safety» := .safe }
  liftCoreM <| Compilation.emitCWithRuntimeInitializers `main

/-- Emit the refinement check entry using the shared native compiler. -/
def emitMain (check cfg : Term) : CommandElabM String := do
  emitMainEntry (← `(fun (args : List String) =>
    Veil.ModelChecker.Refinement.Native.nativeMain (fun c e => $check c e) $cfg args))

/-- One generated checker: its C, the modules it links, and its build folder. -/
structure Program where
  cCode : String
  imports : Array Name
  /-- Authenticated modules the bundler compiled outside the Lake workspace. -/
  cachedModules : Array (String × String) := #[]
  /-- The checked file; the build script looks up its package's options by it. -/
  source : System.FilePath
  /-- `refinement.buildDir`. -/
  baseDir : System.FilePath
  folder : System.FilePath
  /-- Where Lake runs the build: the workspace whose object files it links. -/
  workspace : System.FilePath
  /-- The directory of the `build.lock` the build holds. -/
  lockDir : System.FilePath
  /-- How many build folders `baseDir` keeps. -/
  keep : Nat
  /-- `folder` is a built checker of `refinement.buildCache`, run as it is (`build` builds nothing). -/
  prebuilt : Bool := false

def Program.binary (p : Program) : System.FilePath :=
  (p.folder / "ModelCheckerMain").addExtension System.FilePath.exeExtension

private def hex16 (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The environment variable that names the scratch build directory of a
sandboxed agent's own checks. The agent sandbox sets it for the agent's
processes, where the checkout (its `.lake` and Veil's `build.lock` included) is
read-only, and the checker daemon never has it: the daemon's checkers are
built where no agent can write. Under it, checks build in that directory, take
the `build.lock` there and keep `scratchMaxStoredBuilds` folders (unless the
options say otherwise); Lake only reads the prebuilt object files of the
imported modules (`inveil native-setup`), and a build that would have to make
one fails, falling back to the interpreted run. The checker is built and run
by the agent's own sandboxed process, like the interpreter running its code. -/
def scratchBuildEnv : String := "INVEIL_SCRATCH_BUILD_DIR"
/-- How many folders a scratch build directory keeps: each holds a checker of about 110 MB. -/
def scratchMaxStoredBuilds : Nat := 2

/-- The environment variable that sets `refinement.maxStoredBuilds` where the options
leave it unset: for a run, such as a test suite, whose checks build more checkers
than the default keeps, so that they do not evict each other's and rebuild them. -/
def maxStoredBuildsEnv : String := "INVEIL_NATIVE_MAX_BUILDS"

/-- The Lake workspace this library was built in: the nearest directory above its
compiled `VeilRefinement.Native` that holds a Lake configuration, wherever Lean
was started (a check run from a target's directory still builds in the
checkout); the working directory if there is none. -/
def libraryWorkspace : IO System.FilePath := do
  let cwd ← IO.currentDir
  let olean ← try findOLean `VeilRefinement.Native catch _ => return cwd
  let mut dir := (if olean.isAbsolute then olean else cwd / olean).parent
  while let some here := dir do
    if (← (here / "lakefile.lean").pathExists) || (← (here / "lakefile.toml").pathExists) then
      return here
    dir := here.parent
  return cwd

/-- Emit the checker of `check cfg` and name its build folder: two 64-bit hashes of
its C and its modules, so that different programs do not share a folder. -/
def prepareEntry (entry : Term) : CommandElabM Program := do
  let cCode ← emitMainEntry entry
  let imports ← liftCoreM <| allImports (← getEnv)
  let cachedModules ← match ← IO.getEnv "INVEIL_NATIVE_MODULES" with
    | none => pure #[]
    | some value => IO.ofExcept <| (Json.parse value).bind (fromJson? (α := Array (String × String)))
  let opts ← getOptions
  let cwd ← IO.currentDir
  let resolve := fun (dir : String) => let dir : System.FilePath := ⟨dir⟩
    if dir.isAbsolute then dir else cwd / dir
  let file : System.FilePath := ← getFileName
  let source := if file.isAbsolute then file else cwd / file
  let workspace ← if (refinement.workspace.get opts).isEmpty then libraryWorkspace
    else pure (resolve (refinement.workspace.get opts))
  let scratch := (← IO.getEnv scratchBuildEnv).filter (!·.isEmpty)
  let dir := refinement.buildDir.get opts
  let (baseDir, scratch) := if !dir.isEmpty then (resolve dir, none) else match scratch with
    | some s => (resolve s, some (resolve s))
    | none => (workspace / ".lake" / "refinement_builds", none)
  let lock := refinement.buildLock.get opts
  let lockDir := if !lock.isEmpty then resolve lock
    else scratch.getD (workspace / ".lake" / "model_checker_builds")
  let fromEnv := (← IO.getEnv maxStoredBuildsEnv).bind String.toNat?
  let keep := match fromEnv with
    | some n => if opts.contains `refinement.maxStoredBuilds then refinement.maxStoredBuilds.get opts else n
    | none => refinement.maxStoredBuilds.get opts
  let keep := if scratch.isSome then min keep scratchMaxStoredBuilds else keep
  let mut linkedHash := hash cachedModules
  for (_, path) in cachedModules do
    linkedHash := mixHash linkedHash (hash (← IO.FS.readBinFile path))
  let key := hex16 (mixHash (hash cCode) (hash imports)) ++
    hex16 (mixHash (hash ("refinement\n" ++ cCode)) linkedHash)
  let program : Program :=
    { cCode, imports, cachedModules, source, baseDir, folder := baseDir / s!"check_{key}", workspace, lockDir, keep }
  let cache := refinement.buildCache.get opts
  if cache.isEmpty then return program
  -- A checker the read-only cache holds, built from this very C, runs as it is.
  let cached := { program with folder := resolve cache / s!"check_{key}", prebuilt := true }
  let sameC ← try pure ((← IO.FS.readFile (cached.folder / "ModelCheckerMain.c")) == cCode) catch _ => pure false
  return if sameC && (← cached.binary.pathExists) then cached else program

/-- Prepare a refinement check with the shared authenticated build machinery. -/
def prepare (check cfg : Term) : CommandElabM Program := do
  prepareEntry (← `(fun (args : List String) =>
    Veil.ModelChecker.Refinement.Native.nativeMain (fun c e => $check c e) $cfg args))

/-- The last `n` characters of `s`: the end of a build log says what failed. -/
private def tail (s : String) (n : Nat := 3000) : String :=
  if s.length ≤ n then s else "…" ++ (s.drop (s.length - n)).toString

/-- Build `p` with Veil's `veilModelCheckBuild` Lake script in `p.workspace`,
holding the build lock in `p.lockDir` (Veil's, but for a scratch build).
`p.folder` is marked as in use by `instanceId` first (`releaseBuildFolder` ends
that), so that no prune deletes it before its checker has run. `none` when
cancelled; an error says why the build failed. -/
def build (p : Program) (instanceId : Nat) (cancel : IO.CancelToken) :
    IO (Option (Except String Unit)) := try
  if p.prebuilt then
    -- Its `use.lock`, opened to read, held shared: the checker prunes the cache past it
    -- (`releaseBuildFolder` ends that). The run says which cached checker it used.
    try
      let lock ← IO.FS.Handle.mk (p.folder / "use.lock") .read
      discard <| lock.tryLock (exclusive := false)
      Compilation.buildFolderUses.modify (·.insert instanceId lock)
    catch _ => pure ()
    IO.FS.createDirAll p.baseDir
    IO.FS.writeFile (p.baseDir / s!"cache-used-{p.folder.fileName.getD ""}") ""
    return some (.ok ())
  let some () ← Compilation.withBuildLock p.baseDir cancel
      (Compilation.useBuildFolder instanceId p.folder) | return none
  let lake ← Compilation.getLakeExecutable
  let built ← Compilation.withBuildLock p.lockDir cancel do
    Compilation.writeBuildInputs p.folder p.cCode p.imports
    IO.FS.writeFile (p.folder / "cached-modules.json") (toJson p.cachedModules).compress
    let script := if p.cachedModules.isEmpty then "veilModelCheckBuild" else "inveilRefinementBuild"
    runProcess { cmd := lake.toString, cwd := some p.workspace,
                 args := #["script", "run", script, p.source.toString, p.folder.toString] }
      cancel
  let some (some (code, out, err)) := built | return none
  if code != 0 then
    return some (.error s!"the native build exited with {code}:\n{tail (out ++ err)}")
  unless ← p.binary.pathExists do
    return some (.error s!"the native build left no checker at {p.binary}")
  return some (.ok ())
catch e => return some (.error s!"the native build failed: {e}")

/-- Run a built checker; its result, or why there is none. `none` when cancelled. -/
def runChecker (p : Program) (args : Array String) (cancel : IO.CancelToken) :
    IO (Option (Except String Json)) := try
  let some (code, out, err) ← runProcess { cmd := p.binary.toString, args := #["--watch-stdin"] ++ args }
    cancel | return none
  if code != 0 then
    return some (.error s!"the native checker exited with {code}:\n{tail err}")
  return some <| match Json.parse out.trimAscii.toString with
    | .ok json => .ok json
    | .error e => .error s!"the native checker printed no JSON ({e}):\n{tail out 1000}"
catch e => return some (.error s!"the native checker could not run: {e}")

/-! ## Running a check -/

inductive Strategy where
  | handoff | native | interpreted
  deriving BEq, Repr

def Strategy.ofString? : String → Option Strategy
  | "handoff" => some .handoff
  | "native" => some .native
  | "interpreted" => some .interpreted
  | _ => none

def Strategy.name : Strategy → String
  | .handoff => "handoff"
  | .native => "native"
  | .interpreted => "interpreted"

/-- What ran, for the result's `execution` object. -/
structure Report where
  requested : Strategy
  /-- What produced the result: `interpreted` or `native`. -/
  mode : String := "interpreted"
  /-- `skipped` (interpreted only), `cancelled` (the interpreted run ended first),
  `failed` or `ok`. -/
  build : String := "skipped"
  emitMs : Option Nat := none
  buildMs : Option Nat := none
  /-- When the native checker took over from the interpreted run, from the start. -/
  handoffMs : Option Nat := none
  /-- Walks the interpreted run finished before it handed over (the checker ran them again). -/
  interpretedWalks : Option Json := none
  interpretedWorkRedone : Bool := false
  /-- The checker of a handed-over walk run walked nothing before the time
  limit, so the result is the interpreted walks (`coordinate`). -/
  nativeCheckedNothing : Bool := false
  debugTelemetry : Bool := false
  buildError : Option String := none
  nativeError : Option String := none

def Report.toJson (r : Report) (wallMs : Nat) : Json :=
  Json.mkObj <| [("requested", Json.str r.requested.name), ("mode", Json.str r.mode),
      ("build", Json.str r.build), ("wall_ms", Lean.toJson wallMs)] ++
    (if r.debugTelemetry then [("interpreted_work_redone", Lean.toJson r.interpretedWorkRedone)] else []) ++
    (if r.nativeCheckedNothing then [("native_checked_nothing", Lean.toJson true)] else []) ++
    [("emit_ms", r.emitMs.map Lean.toJson), ("build_ms", r.buildMs.map Lean.toJson),
      ("handoff_ms", r.handoffMs.map Lean.toJson), ("interpreted_walks", r.interpretedWalks),
      ("build_error", r.buildError.map Json.str), ("native_error", r.nativeError.map Json.str)].filterMap
      fun (k, v) => v.map (k, ·)

def isFailure (j : Json) : Bool :=
  j.getObjValD "result" == .str "refinement_violation" ||
    j.getObjValD "result" == .str "found_violation" ||
    j.getObjValD "result" == .str "native_unavailable" || j.getObjValD "error" != .null

/-- A time-limited walk run that checked nothing, neither a whole walk nor a
step: what `Result.normalize` reports as `budget_exhausted`. -/
def walkCheckedNothing (j : Json) : Bool :=
  if TracePattern.isResult j then
    j.getObjValD "result" == .str "pattern_not_found" &&
      (j.getObjValD "termination_reason").getObjValD "kind" == .str "time_limit" &&
      natField j "traces_run" == 0 && j.getObjValD "best_prefixes" == .arr #[]
  else
    j.getObjValD "result" == .str "no_violation_found" &&
      (Result.normalize j).getObjValD "result" == .str "budget_exhausted"

/-- An interpreted walk run, as reported once both runs of a handoff have ended:
one stopped by the handoff is a run its time limit cut there. -/
def interpretedWalksCut (j : Json) : Json :=
  if j.getObjValD "result" == .str "cancelled" then
    let status := if TracePattern.isResult j then
        let prefixes := (j.getObjValAs? (Array Json) "best_prefixes").toOption.getD #[]
        if prefixes.any (fun p => natField p "matched" == natField j "pattern_length") then "pattern_matched"
        else "pattern_not_found"
      else "no_violation_found"
    (j.setObjVal! "result" status).setObjVal! "termination_reason" (Json.mkObj [("kind", "time_limit")])
  else j

/-- What a handed-over walk run reports once the checker (`native`, its result)
and the interpreted run (`interp`; none if it did not end in time) have
both ended, the interpreted walks having gone on beside the checker: none for
the checker's result, else the interpreted run's (`interpretedWalksCut`).

A violation from either wins. Of two, the one at the earlier walk (`trace_index`,
its walk's index in the seed's stream; the checker's on a tie), as one run of
the stream would have stopped there. Otherwise the checker's result, whatever it
is: its walks were the interpreted ones followed by more. Only if it checked
nothing (`walkCheckedNothing`) and the interpreted run did is the result the
interpreted walks. -/
def pickWalkResult (native : Json) (interp : Option Json) : Option Json := do
  let walked := interpretedWalksCut (← interp)
  if isWalkHit walked then
    if isWalkHit native && natField native "trace_index" ≤ natField walked "trace_index" then none
    else some walked
  else if walkCheckedNothing native && !walkCheckedNothing walked then some walked
  else none

/-- A debug exercise must preserve a discovered failure. Only successful or
handoff-cancelled work may be discarded to repeat the same check natively. -/
def debugMayRepeat (j : Json) : Bool :=
  !isFailure j && ["no_violation_found", "equal", "equal_within_budget", "cancelled"].any
    (fun status => j.getObjValD "result" == .str status)

/-- Report a result as a message: an error for a violation when `violationIsError`. -/
def logResult (violationIsError : Bool) (j : Json) : CommandElabM Unit :=
  if violationIsError && isFailure j then
    logError m!"{j.pretty}\nRefinement check failed (see diagnostics above)"
  else logInfo m!"{j.pretty}"

private unsafe def evalConfigUnsafe (cfg : Term) : TermElabM Config := do
  let e ← Term.elabTermEnsuringType cfg (some (mkConst ``Config))
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr Config (mkConst ``Config) (← instantiateMVars e)

/-- The value of a `Config` term. -/
@[implemented_by evalConfigUnsafe]
opaque evalConfig (cfg : Term) : TermElabM Config

private unsafe def evalCheckUnsafe (check : Term) : TermElabM (Config → Execution → IO Json) := do
  let ty ← mkArrow (mkConst ``Config) (← mkArrow (mkConst ``Execution)
    (mkApp (mkConst ``IO) (mkConst ``Json)))
  let e ← Term.elabTermEnsuringType (← `(fun (c : Config) (e : Execution) => $check c e)) (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr (Config → Execution → IO Json) ty (← instantiateMVars e)

/-- The interpreted form of `NAME.check`. -/
@[implemented_by evalCheckUnsafe]
opaque evalCheck (check : Term) : TermElabM (Config → Execution → IO Json)

/-- The `IO.monoMsNow` of a wall-clock time in ms since the Unix epoch (0: none). -/
def monoDeadline (epochMs : Nat) : IO (Option Nat) := do
  if epochMs == 0 then return none
  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
  return some ((← IO.monoMsNow) + (Int.ofNat epochMs - now).toNat)

/-- The native-compilation allowance of a command that is not given
`refinement.compileDeadline`: 30 minutes, as a caller's default allowance
(`INVEIL_COMPILE_MINUTES`). -/
def defaultCompileMs : Nat := 30 * 60 * 1000

/-- Whether a command's native compilation is out of time, as a test to poll.
The bound is fixed once, when the command starts (`commandStart`, an
`IO.monoMsNow`); a poll reads only the monotonic clock and the session's.

- Given `refinement.compileDeadline` (the end of the caller's compilation
  allowance, less the reserve every Lean deadline keeps for reporting): that
  time, later by the search time the enclosing session has spent, which is not
  compilation. Elaboration in this process counts, as it does for the caller's
  watchdog.
- Not given: `defaultCompileMs` from the command's start, less the native
  compilation this process did before it, so that a process's compilation stays
  bounded as a whole. -/
def compileBudget (opts : Options) (commandStart : Nat) : IO (IO Bool) := do
  match ← monoDeadline (refinement.compileDeadline.get opts) with
  | some at_ => return do return at_ + (← sessionSearchMs) ≤ (← IO.monoMsNow)
  | none =>
    let at_ := commandStart + (defaultCompileMs - (← compilationMs))
    return do return at_ ≤ (← IO.monoMsNow)

/-- How long a stopped interpreted run may take to end before the checker starts
anyway: a walk stops within a step, a search within `handoffPollMs` and a state. -/
def stopWaitMs : Nat := 3000
/-- How often an interpreted search that may be handed over polls its cancel token. -/
def handoffPollMs : Nat := 200
/-- A walk run with less time than this left is not handed over: the checker
could walk less in it than the interpreter already has. -/
def minHandoffMs : Nat := 2000

/-- Wait until `done` or `cancel`; whether it is done. -/
def waitUntil (cancel : IO.CancelToken) (done : IO Bool) (timeoutMs : Option Nat := none) : IO Bool := do
  let start ← IO.monoMsNow
  repeat
    if ← done then return true
    if ← cancel.isSet then return false
    if let some t := timeoutMs then
      if (← IO.monoMsNow) - start ≥ t then return false
    IO.sleep 20
  return false

/-- The checks of this process that have not ended, numbered in the order of
their commands (`nextCheck`). A check starts once every check before it has
ended, so that the checks of a file run one at a time, as `#eval`s do (each with
its build beside it): searches of several checks do not share the memory and the
cores, and a walk's time limit is its own. -/
initialize pendingChecks : IO.Ref (Array Nat) ← IO.mkRef #[]
initialize nextCheck : IO.Ref Nat ← IO.mkRef 0
initialize activeChecks : IO.Ref (Std.HashMap Nat (String × IO.CancelToken)) ← IO.mkRef {}

def hasActive (key : String) : IO Bool := do
  return (← activeChecks.get).toList.any (fun (_, name, _) => name == key)

def cancelActive : IO Unit := do
  for (_, _, token) in (← activeChecks.get).toList do token.set

/-- One `#check_refinement`, once its turn has come and its checker is emitted
(`program`; none when `interpreted`): run as the module docstring says, then log
the result. Runs in a snapshot task of the command; `cancel` (the command's)
stops everything, and then nothing is logged. -/
def coordinate (strategy : Strategy) (violationIsError : Bool) (config : Config)
    (interpretCheck : Config → Execution → IO Json) (deadline timeLimitMs seed : Option Nat)
    (program : Option (Except String Program)) (emitMs : Nat) (cancel : IO.CancelToken) (resultKey : String := "")
    (workers : Nat := 1) (startWorkers : Nat := 0) (releaseCoreFile : String := "")
    (post : Json → Json := id) : CommandElabM Unit := do
  let start ← IO.monoMsNow
  let searchOptions ← getOptions
  -- The command started when emitting the checker did.
  let compileOver ← compileBudget searchOptions (start - emitMs)
  -- Tiny BFS should still end immediately; the walk exercises the handoff.
  let forceHandoff := refinement.debugHandoff.get (← getOptions) && config.mode == .simulate
  -- The search's end is fixed now, so the native checker stops where the interpreted run would have:
  -- `refinement.deadline` or `refinement.timeLimitMs`, and a walk's own time limit.
  let earliest := fun (a b : Option Nat) => match a, b with
    | some d, some e => some (min d e)
    | d, e => d <|> e
  let limit := if config.mode == .simulate && config.timeLimit != 0 then some (start + config.timeLimit * 1000)
    else none
  let runDeadline := earliest (earliest limit deadline) (timeLimitMs.map (start + ·))
  let phaseFile := refinement.searchStartedFile.get searchOptions
  let coverageStallMs := if config.mode == .simulate then refinement.coverageStallMs.get searchOptions else 0
  let base : Execution := { deadline := runDeadline, seed, phaseFile, coverageStallMs }
  let interpret := interpretCheck config
  let r : Report := { requested := strategy, emitMs := program.map fun _ => emitMs, debugTelemetry := forceHandoff }
  let finish (r : Report) (json : Option Json) : CommandElabM Unit := do
    if let some json := json then
      let json := post (Result.normalize json)
      let mut report := r.toJson ((← IO.monoMsNow) - start)
      for field in ["workers", "initial_workers", "partition_workers"] do
        let value := json.getObjValD field
        if value != .null then report := report.setObjVal! field value
      let json := json.setObjVal! "execution" report
      Result.publish resultKey json
      logResult violationIsError json
  -- A new interpreted run (`interpreted` or `native`, or after the checker
  -- failed), with what is left of the time; the command's cancellation stops it.
  let fresh : IO Json := do
    markSearchStarted searchOptions
    let (id, _) ← allocProgressInstance (.modelCheck {})
    interpret { base with progress := some (id, cancel) }
  let some program := program | do
    let json ← if strategy == .native then pure (unavailable "native checker was not emitted") else fresh
    finish r (some json)
  -- The run's own progress instance and cancel token: stopping it stops nothing else.
  let (instanceId, interpCancel) ← allocProgressInstance (.modelCheck {})
  let interpreted? ← if strategy == .handoff then
      markSearchStarted (← getOptions)
      some <$> IO.asTask (prio := .dedicated)
        (interpret { base with progress := some (instanceId, interpCancel), pollMs := handoffPollMs })
    else pure none
  -- The interpreted result: the running one's, once it ends, or a new run's.
  let interpretedResult : IO (Option Json) := do
    match interpreted? with
    | some t =>
      unless ← waitUntil cancel (IO.hasFinished t) do
        interpCancel.set
        return none
      some <$> IO.ofExcept (← IO.wait t)
    | none => some <$> fresh
  let fallback (r : Report) (warning : String) : CommandElabM Unit := do
    if strategy == .native then
      markSearchStarted searchOptions  -- the compilation phase is over: no search follows
      finish r (some (unavailable warning))
    else
      logWarning m!"{warning}; the result is the interpreted run's (see `execution`)"
      finish r (← interpretedResult)
  let program ← match program with
    | .ok p => pure p
    | .error e =>
      fallback { r with build := "failed", buildError := some e } "the native checker could not be emitted"
      return
  let compiling ← IO.mkRef (strategy == .native)
  if strategy == .native then
    compilationClock.modify fun c => { c with spent := c.spent + emitMs }
    beginCompilation
  let finishCompilation : IO Unit := do
    if ← compiling.modifyGet fun active => (active, false) then endCompilation
  try
    let buildCancel ← IO.CancelToken.new
    let buildStart ← IO.monoMsNow
    let building ← IO.asTask (prio := .dedicated) (build program instanceId buildCancel)
    let interpDone : IO Bool := match interpreted? with
      | some t => IO.hasFinished t
      | none => pure false
    unless ← waitUntil cancel (do
      let now ← IO.monoMsNow
      return (!forceHandoff && (← interpDone)) || (← IO.hasFinished building) ||
        (← compileOver) ||
        (forceHandoff && runDeadline.any (· ≤ now))) do
      interpCancel.set
      buildCancel.set
      let _ ← IO.wait building
      return
    if !(← IO.hasFinished building) && (← compileOver) then
      -- End the compilation phase before stopping the build: the caller's
      -- watchdog then bounds what is left by the run's own time limit.
      markSearchStarted searchOptions
      buildCancel.set
      discard <| IO.wait building
      finishCompilation
      fallback { r with build := "cancelled", buildMs := some ((← IO.monoMsNow) - buildStart) }
        "native compilation budget exhausted"
      return
    finishCompilation
    if (!forceHandoff && (← interpDone)) ||
        (forceHandoff && runDeadline.any (· ≤ (← IO.monoMsNow))) then
      -- The interpreted run ended first: its verdict stands.
      buildCancel.set
      let _ ← IO.wait building
      finish { r with build := "cancelled" } (← interpretedResult)
      return
    let r := { r with buildMs := some ((← IO.monoMsNow) - buildStart) }
    match (← IO.wait building).toOption.join with
    | some (.ok ()) => pure ()
    | some (.error e) =>
      fallback { r with build := "failed", buildError := some e } "the native checker could not be built"
      return
    | none =>
      fallback { r with build := "failed", buildError := some "the build was cancelled" }
        "the native checker could not be built"
      return
    let r := { r with build := "ok" }
    -- Hand over only with time left to search.
    let now ← IO.monoMsNow
    let runDeadline := if strategy == .native then
        earliest (earliest deadline (timeLimitMs.map (now + ·)))
          (if config.mode == .simulate && config.timeLimit != 0 then some (now + config.timeLimit * 1000) else none)
      else runDeadline
    if strategy == .native then markSearchStarted (← getOptions)
    if interpreted?.isSome && (runDeadline.map (· - now)).any (· < minHandoffMs) then
      finish r (← interpretedResult)
      return
    let args := #["--workers", toString workers, "--start-workers", toString startWorkers,
                  "--release-core-file", releaseCoreFile] ++
      (match runDeadline with | some d => #["--deadline-mono-ms", toString d] | none => #[]) ++
      (match seed with | some s => #["--seed", toString s] | none => #[]) ++
      (if phaseFile.isEmpty then #[] else #["--phase-file", phaseFile]) ++
      (if coverageStallMs == 0 then #[] else #["--coverage-stall-ms", toString coverageStallMs])
    if let some t := interpreted? then
      if config.mode == .simulate then
        -- Walks: the interpreted run walks on until the checker has started walking.
        -- The checker's start (seconds on a loaded machine) then takes nothing from
        -- the walks' time, and if the checker walks nothing in what is left, the
        -- result is the interpreted walks rather than no evidence at all.
        IO.FS.withTempDir fun directory => do
          let started := directory / "searching"
          let nativeCancel ← IO.CancelToken.new
          let native ← IO.asTask (prio := .dedicated)
            (runChecker program (args ++ #["--started-file", started.toString]) nativeCancel)
          let stopAll : IO Unit := do
            nativeCancel.set
            interpCancel.set
            discard <| IO.wait native
          unless ← waitUntil cancel (do
              return (← started.pathExists) || (← IO.hasFinished native) ||
                (!forceHandoff && (← IO.hasFinished t))) do
            stopAll
            return
          let handoff ← IO.monoMsNow
          interpCancel.set
          -- What the interpreted run ended with, once it has (`stopWaitMs` after it was stopped).
          let readInterpreted : IO (Option Json) := do
            if ← waitUntil cancel (IO.hasFinished t) (some stopWaitMs) then
              return some (← IO.ofExcept (← IO.wait t))
            return none
          let r := { r with handoffMs := some (handoff - start) }
          if (← IO.hasFinished t) && !(← IO.hasFinished native) && !(← started.pathExists) then
            if let some json ← readInterpreted then
              if json.getObjValD "result" != .str "cancelled" && (!forceHandoff || !debugMayRepeat json) then
                -- It ended before the checker started walking: its verdict stands, and
                -- the checker is stopped, unless it ended (with a result) meanwhile.
                nativeCancel.set
                match ← IO.ofExcept (← IO.wait native) with
                | some (.ok native) =>
                  match pickWalkResult native (some json) with
                  | some walked => finish { r with nativeCheckedNothing := walkCheckedNothing native } walked
                  | none => finish { r with mode := "native" } (TracePattern.mergeHandoff native (some json))
                | _ => finish { r with handoffMs := none } json
                return
          unless ← waitUntil cancel (IO.hasFinished native) do
            stopAll
            return
          let interpJson ← readInterpreted
          let r := { r with interpretedWalks := interpJson.bind fun j => (j.getObjVal? "traces_run").toOption,
                            interpretedWorkRedone := (interpJson.bind fun j =>
                              (j.getObjValD "traces_run").getNat?.toOption).getD 0 > 0 }
          let some ran ← IO.ofExcept (← IO.wait native) | return
          match ran with
          | .ok json =>
            match pickWalkResult json interpJson with
            | some walked => finish { r with nativeCheckedNothing := walkCheckedNothing json } walked
            | none => finish { r with mode := "native" } (TracePattern.mergeHandoff json interpJson)
          | .error e =>
            -- The interpreted run's own end (a verdict, or its time limit) stands; else a new run.
            if let some json := interpJson then
              if json.getObjValD "result" != .str "cancelled" then
                finish { r with nativeError := some e } json
                return
            logWarning m!"the native checker failed; the result is a new interpreted run's (see `execution`)"
            finish { r with nativeError := some e } (← fresh)
        return
    let handoff ← IO.monoMsNow
    interpCancel.set
    let mut interpretedWalks : Option Json := none
    let mut interpretedWorkRedone := false
    if let some t := interpreted? then
      if ← waitUntil cancel (IO.hasFinished t) (some stopWaitMs) then
        let json ← IO.ofExcept (← IO.wait t)
        if json.getObjValD "result" != .str "cancelled" && (!forceHandoff || !debugMayRepeat json) then
          -- It ended while being stopped: its verdict stands.
          finish r json
          return
        interpretedWalks := (json.getObjVal? "traces_run").toOption
        interpretedWorkRedone := (json.getObjValD "traces_run").getNat?.toOption.getD 0 > 0
      else if ← cancel.isSet then
        return
      -- Otherwise it is left to stop at its next look at its cancel token.
    let some ran ← runChecker program args cancel | return
    match ran with
    | .ok json =>
      finish { r with mode := "native", interpretedWalks, interpretedWorkRedone,
                      handoffMs := if interpreted?.isSome then some (handoff - start) else none } json
    | .error e =>
      if strategy == .native then
        finish { r with nativeError := some e } (some (unavailable e))
      else
        logWarning m!"the native checker failed; the result is a new interpreted run's (see `execution`)"
        finish { r with nativeError := some e } (← fresh)
  finally
    finishCompilation
    Compilation.releaseBuildFolder instanceId
    try Compilation.pruneBuildFolders program.baseDir program.keep
    catch _ => pure ()

/-- `#check_refinement`: run `check cfg` (`check` is a refinement's `NAME.check`)
as `refinement.execution` says, and log its result, through `post`, what the
command adds that only this process knows. The checker is emitted now; the check
runs in a snapshot task of the command, in its turn (`pendingChecks`). -/
def elabCheck (check cfg : Term) (post : Json → Json := id) : CommandElabM Unit := do
  let opts ← getOptions
  let violationIsError := veil.violationIsError.get opts
  let workers ← if refinement.workers.get opts == 0 then Veil.getNumCores
    else pure (refinement.workers.get opts)
  let some strategy := Strategy.ofString? (refinement.execution.get opts)
    | throwError "refinement.execution must be handoff, native or interpreted, not {refinement.execution.get opts}"
  let config ← liftTermElabM <| evalConfig cfg
  let interpretCheck ← liftTermElabM <| evalCheck check
  let deadline ← monoDeadline (refinement.deadline.get opts)
  let timeLimitMs := match refinement.timeLimitMs.get opts with | 0 => none | n => some n
  let seed ← if config.mode == .simulate && config.seed == 0 then some <$> freshSeed else pure none
  let emitStart ← IO.monoMsNow
  let program ← if strategy == .interpreted then pure none else
    some <$> try .ok <$> prepare check cfg
      catch e => pure (.error s!"emitting C failed: {← e.toMessageData.toString}")
  let emitMs := (← IO.monoMsNow) - emitStart
  let cancel ← IO.CancelToken.new
  let ticket ← nextCheck.modifyGet fun n => (n, n + 1)
  let act ← Command.wrapAsyncAsSnapshot (cancelTk? := cancel) fun () => do
    try
      if refinement.concurrent.get opts || (← waitUntil cancel (return (← pendingChecks.get).all (· ≥ ticket))) then
        coordinate strategy violationIsError config interpretCheck deadline timeLimitMs seed program emitMs
          cancel (Result.refinement.resultKey.get opts) workers
          (refinement.startWorkers.get opts) (refinement.releaseCoreFile.get opts) post
    finally
      pendingChecks.modify (·.filter (· != ticket))
      activeChecks.modify (·.erase ticket)
  -- Nothing between these two can throw: the ticket always ends.
  pendingChecks.modify (·.push ticket)
  activeChecks.modify (·.insert ticket (Result.refinement.resultKey.get opts, cancel))
  let task ← BaseIO.asTask (act ()) (prio := .dedicated)
  Command.logSnapshotTask { stx? := none, cancelTk? := cancel, task }

end Veil.ModelChecker.Refinement.Native
