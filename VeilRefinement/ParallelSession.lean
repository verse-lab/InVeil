import VeilRefinement.Session

/-! The concurrent schedule keeps a symbolic task beside native walk workers.
Only the trusted Python bundler emits these commands. All declarations were
already imported; task snapshots share that environment.

Every step ends inside the session's deadline, and the report is written at
most `reportGraceMs` after it, inside the reserve the caller keeps for it
(`refinement_budget.LEAN_REPORT_SECONDS`): a quick session is a hard limit. -/

namespace Veil.ModelChecker.Refinement.Session
open Lean Elab Command

structure RunningStep where
  name : String
  mode : String
  workers : Nat
  start : Nat
  epoch : Nat
  share : Nat
  /-- The row of a step not run (`coveredRow`): it keeps its place in the schedule. -/
  skipped : Option Json := none
  /-- A BMC step capped as the sequential schedule caps it (`bmcShare`). -/
  capped : Bool := false
  /-- A walk's minimum share, in milliseconds (`walkShare`); 0: none. -/
  minimum : Nat := 0

initialize runningSteps : IO.Ref (Array RunningStep) ← IO.mkRef #[]
initialize symbolicCancel : IO.Ref (Option IO.CancelToken) ← IO.mkRef none
initialize coreReleaseFile : IO.Ref String ← IO.mkRef ""

def runningRows : IO (Array Json) := do
  let plans ← runningSteps.get
  let now ← IO.monoMsNow
  let mut rows := #[]
  for plan in plans do
    if let some row := plan.skipped then
      rows := rows.push row
      continue
    let completed ← Result.latest plan.name
    let finish := (← Result.finishedAt plan.name).getD now
    let mut overlap := #[]
    for other in plans do
      let otherEnd := (← Result.finishedAt other.name).getD now
      if other.skipped.isNone && other.name != plan.name && other.start < finish && plan.start < otherEnd then
        overlap := overlap.push other.name
    let result := completed.getD (Json.mkObj [])
    let execution := match result.getObjValD "execution" with | .obj o => Json.obj o | _ => Json.mkObj []
    let workers := (result.getObjValAs? Nat "workers").toOption.getD plan.workers
    let execution := (execution.setObjVal! "workers" (toJson workers)).setObjVal! "concurrent_with" (toJson overlap)
    let row := Json.mkObj [("check", toJson plan.name), ("mode", toJson plan.mode),
      ("started_at_ms", toJson plan.epoch), ("share_ms", toJson plan.share), ("search_ms", toJson (finish - plan.start))]
    let row := if plan.capped then row.setObjVal! "bmc_cap_ms" (toJson plan.share) else row
    let row := if plan.minimum > 0 then row.setObjVal! "minimum_ms" (toJson plan.minimum) else row
    -- A step still searching has no result yet: not a `cancelled` one, which a
    -- reader would take for a search that was stopped.
    rows := rows.push <| match completed with
      | some _ => (row.setObjVal! "state" "completed").setObjVal! "result" (result.setObjVal! "execution" execution)
          |>.setObjVal! "finished_at_ms" (toJson (plan.epoch + finish - plan.start))
      | none => (((row.setObjVal! "state" "running").setObjVal! "result" Json.null).setObjVal! "pending" (toJson true))
          |>.setObjVal! "execution" execution
  return rows

/-- What is searching now, for the progress phase: BMC is named only while it runs. -/
def parallelPhase : IO String := do
  let mut bmc := false
  let mut walk := false
  for plan in (← runningSteps.get) do
    if plan.skipped.isNone && (← Result.latest plan.name).isNone then
      if plan.mode == "bmc" then bmc := true
      if plan.mode == "walk" then walk := true
  return if bmc && walk then "BMC and walk workers running concurrently"
    else if bmc then "BMC running" else if walk then "walk workers running" else "between searches"

def firstParallelFailure : IO (Option (String × Json)) := do
  let mut earliest : Option (Nat × String × Json) := none
  for plan in (← runningSteps.get) do
    if let some result ← Result.latest plan.name then
      if Native.isFailure result && !isInconclusiveBmc plan.mode result then
        let finished := (← Result.finishedAt plan.name).getD 0
        if earliest.isNone || finished < earliest.get!.1 then
          earliest := some (finished, plan.name, result)
  return earliest.map (fun (_, name, result) => (name, result))

def parallelProgress (phase : String) : CommandElabM Unit := do
  let some current ← state.get | return
  saveProgress { current with steps := current.steps ++ (← runningRows) } phase

def stopParallel : IO Unit := do
  if let some token ← symbolicCancel.get then token.set
  Native.cancelActive

def noteParallelFailure : CommandElabM Bool := do
  let some (name, result) ← firstParallelFailure | return false
  let some current ← state.get | return false
  state.set (some { current with
    stopped := true
    foundBy := some name
    result := (result.getObjValAs? String "result").toOption.getD "error" })
  stopParallel
  return true

def stepOptions (name : String) (share workers : Nat) : CommandElabM Options := do
  let now ← Std.Time.Timestamp.now
  let deadline := now.toMillisecondsSinceUnixEpoch.val.toNat + share
  return (← getOptions).set `refinement.deadline deadline |>.set `refinement.resultKey name
    |>.set `refinement.workers workers |>.setBool `refinement.concurrent true
    |>.setBool `veil.violationIsError false

def planStep (name mode : String) (share workers : Nat) (capped := false) (minimum := 0) :
    CommandElabM Unit := do
  let epoch ← Std.Time.Timestamp.now
  let plan : RunningStep := {
    name, mode, workers, share, capped, minimum, start := ← IO.monoMsNow
    epoch := epoch.toMillisecondsSinceUnixEpoch.val.toNat }
  runningSteps.modify (·.push plan)

elab "#refinement_parallel_begin" : command => do
  runningSteps.set #[]
  symbolicCancel.set none
  coreReleaseFile.set ""

/-- How long after the session's deadline the report may still wait for native
searches to stop: within the caller's reserve. -/
def reportGraceMs : Nat := 1000

/-- `capped` 1: BMC ends where the sequential schedule ends it (`bmcShare`), as
a quick session's does; 0: it may use what is left of the session. -/
syntax "#refinement_parallel_bmc " str str num " in " command : command

elab_rules : command
  | `(#refinement_parallel_bmc $name:str $file:str $capped:num in $command:command) => do
    let some current ← state.get | throwError "no active refinement session"
    if current.stopped then return
    let remaining := current.deadline - (← clockNow current)
    let capped := capped.getNat != 0
    let share := if capped then bmcShare current remaining else remaining
    if share == 0 then
      let epoch ← Std.Time.Timestamp.now
      runningSteps.modify (·.push {
        name := name.getString, mode := "bmc", workers := 0, share := 0, start := ← IO.monoMsNow
        epoch := epoch.toMillisecondsSinceUnixEpoch.val.toNat, skipped := some (bmcStarvedRow name.getString) })
      state.set (some { current with bmcSkipReason := some "no_time_left" })
      parallelProgress s!"skipped {name.getString}: no time left"
      return
    planStep name.getString "bmc" share 1 capped
    coreReleaseFile.set file.getString
    let opts ← stepOptions name.getString share 1
    let token ← IO.CancelToken.new
    symbolicCancel.set (some token)
    let act ← Command.wrapAsyncAsSnapshot (cancelTk? := token) fun () => do
      try
        withScope (fun scope => { scope with opts }) <| elabCommand command
        if (← Result.latest name.getString).isNone then
          let result ← if (← token.isSet) then pure (Json.mkObj [("result", "cancelled")]) else
            pure (Json.mkObj [("error", "BMC produced no result")])
          Result.publish name.getString result
      catch e =>
        let result ← if (← token.isSet) then pure (Json.mkObj [("result", "cancelled")]) else
          pure (Json.mkObj [("error", toJson (← e.toMessageData.toString))])
        Result.publish name.getString result
      finally
        IO.FS.writeFile file.getString "done"
    let task ← BaseIO.asTask (act ()) (prio := .dedicated)
    Command.logSnapshotTask { stx? := none, cancelTk? := token, task }
    parallelProgress (← parallelPhase)

/-- `#refinement_parallel_walk NAME WORKERS REMAINING MINIMUM LATER_MINIMUM in CMD`: the walk's
share as `#refinement_session_step` computes it (`walkShare`). -/
syntax "#refinement_parallel_walk " str num num num num " in " command : command

elab_rules : command
  | `(#refinement_parallel_walk $name:str $workers:num $remaining:num $minimum:num $laterMinimum:num
      in $command:command) => do
    let some current ← state.get | throwError "no active refinement session"
    if current.stopped || (← noteParallelFailure) then return
    if let some cover := exhaustiveCover current name.getString then
      let epoch ← Std.Time.Timestamp.now
      runningSteps.modify (·.push {
        name := name.getString, mode := "walk", workers := 0, share := 0, start := ← IO.monoMsNow
        epoch := epoch.toMillisecondsSinceUnixEpoch.val.toNat, skipped := some (coveredRow name.getString cover) })
      parallelProgress s!"skipped {name.getString}: covered by {cover.1}"
      return
    let share ← walkCeiling (walkShare (current.deadline - (← clockNow current)) remaining.getNat minimum.getNat
      laterMinimum.getNat)
    let symbolic := (← runningSteps.get).find? (fun plan => plan.mode == "bmc" && plan.skipped.isNone)
    let bmcRunning ← match symbolic with
      | some bmc => do pure (← Result.latest bmc.name).isNone
      | none => pure false
    let count := max 1 workers.getNat
    planStep name.getString "walk" share count (minimum := minimum.getNat)
    -- The walk stops a little before its share ends, to report within it: the
    -- last walk's share ends at the session's deadline.
    let walkMs := share - min 1000 (share / 10)
    let opts ← stepOptions name.getString walkMs count
    let opts := if Native.refinement.execution.get opts == "native" then
        opts.set `refinement.deadline (0 : Nat) |>.set `refinement.timeLimitMs walkMs
      else opts
    let releaseFile ← coreReleaseFile.get
    let opts := opts.set `refinement.startWorkers (if bmcRunning then max 1 (count - 1) else 0)
      |>.set `refinement.releaseCoreFile (if bmcRunning then releaseFile else "")
    try
      withScope (fun scope => { scope with opts }) <| elabCommand command
    catch e =>
      Result.publish name.getString (Json.mkObj [("error", toJson (← e.toMessageData.toString))])
    if (← get).messages.hasErrors && (← Result.latest name.getString).isNone then
      Result.publish name.getString (Json.mkObj [("error", "walk command contains Lean errors")])
    if !(← Native.hasActive name.getString) && (← Result.latest name.getString).isNone then
      Result.publish name.getString (Json.mkObj [("error", "walk produced no result")])
    let start ← clockNow current
    repeat
      if ← noteParallelFailure then break
      if (← Result.latest name.getString).isSome then break
      if (← clockNow current) >= min (start + share) current.deadline then
        Native.cancelActive
        Result.publish name.getString (Json.mkObj [("result", "budget_exhausted"),
          ("termination_reason", Json.mkObj [("kind", "time_limit")])])
        break
      parallelProgress (← parallelPhase)
      IO.sleep 50
    parallelProgress "between walk batches"

/-- Emit the nonce-delimited result directly before exiting the dedicated
session process. This also interrupts a solver still inside a native query
after another worker found a violation. The trusted bundler imports compiled,
checked declaration modules before starting any asynchronous search. -/
elab "#refinement_parallel_result " begin:str finish:str output:str : command => do
  repeat
    let some current ← state.get | throwError "no active refinement session"
    if current.stopped || (← noteParallelFailure) then break
    let mut allDone := true
    for plan in (← runningSteps.get) do
      if plan.skipped.isNone && (← Result.latest plan.name).isNone then allDone := false
    if allDone || (← clockNow current) >= current.deadline then break
    parallelProgress "waiting for symbolic completion"
    IO.sleep 50
  stopParallel
  let token ← IO.CancelToken.new
  let some current ← state.get | throwError "no active refinement session"
  let grace := current.deadline + reportGraceMs - (← clockNow current)
  discard <| Native.waitUntil token (return (← Native.pendingChecks.get).isEmpty) (some (min 5000 grace))
  -- The session has been stopped and its process is about to exit: only now
  -- is a step that never finished a cancelled one.
  for plan in (← runningSteps.get) do
    if plan.skipped.isNone && (← Result.latest plan.name).isNone then
      Result.publish plan.name (Json.mkObj [("result", "cancelled"),
        ("termination_reason", Json.mkObj [("kind", "session_stopped")])])
  let some current ← state.get | throwError "no active refinement session"
  let steps := current.steps ++ (← runningRows)
  let json := Json.mkObj [("kind", "refinement_auto"), ("result", toJson current.result),
    ("found_by", toJson current.foundBy), ("steps", Json.arr steps),
    ("bmc_skip_reason", toJson current.bmcSkipReason),
    ("elapsed_ms", toJson ((← clockNow current) - current.start)),
    ("compile_ms", toJson ((← Native.compilationMs) - current.compileBaseline)),
    ("elaborations", toJson (1 : Nat)),
    ("scheduling", "bfs_then_concurrent_bmc_walks")] |>.mergeObj (Json.mkObj (incompleteFields current))
  saveProgress { current with steps } "done"
  -- Command IO is buffered by Lean's logger. Write the nonce-delimited result
  -- to the caller's private temporary directory before exiting, rather than
  -- losing it with the log buffer or waiting for a blocked symbolic task.
  IO.FS.writeFile output.getString (begin.getString ++ "\n" ++ json.compress ++ "\n" ++ finish.getString ++ "\n")
  liftIO <| IO.Process.forceExit 0

end Veil.ModelChecker.Refinement.Session
