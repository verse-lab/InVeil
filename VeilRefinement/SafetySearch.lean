import VeilRefinement.Frontend
import VeilHarness

/-! # The safety search of one finite instance, compiled

`#safety_search { sorts } { theory }` runs the search `#model_check` runs, Veil's
`findReachableThen`, on the current module with the given types and theory,
the way `#check_refinement` runs a refinement check
(`Native.elabCheck`): interpreted, compiled to a native checker, or both in
turn (`refinement.execution`), on `refinement.workers` workers natively, within
`refinement.deadline` and `refinement.timeLimitMs`, its result with an
`execution` object saying what produced it.

It checks what `#model_check` checks on the module, with the same search:

* the module's invariant clauses (`safety`, `invariant`, `trusted invariant`:
  `Module.invariants`), its assumptions, its state constraints and its
  termination property;
* stopping at the first violating state, assertion failure or deadlock;
* the fingerprints and the seen set `#model_check` uses by default; and, run
  interpreted, its parallel configuration (as many sub-tasks as cores).

Its result is what `#harness_model_check_result` prints after `#model_check`:
the search's result as JSON, with the assertion sources of a failed assertion
(`enrichJsonWithAssertions`, read in this process), and the
search statistics from `modelCheckResultWithMetrics`; plus `workers` and how
long the search ran (`elapsed_ms`); less the places of the module's
declarations in the file (`sources`), which `#model_check` reports for the
infoview. A search its deadline stopped
reports `validationTimeCut` of its last completed layer instead, as
`#harness_validation_budget` does. The same snapshot is
written, every 100 ms, to `snapshotFile` beside the run's phase file
(`refinement.searchStartedFile`), for a caller that has to kill the run before
it reports: an interpreted search sees its deadline only between two layers. -/

namespace Veil.ModelChecker.Refinement
open Lean Elab Command Veil.ModelChecker Veil.ModelChecker.Concrete

/-- Where a safety search keeps the snapshot of its progress, beside its phase file. -/
def snapshotFile (phaseFile : String) : String := phaseFile ++ ".cut.json"

/-- Write `json` to `path` whole: a reader sees the old file or the new one. -/
def writeWhole (path : String) (json : Json) : IO Unit := do
  try
    IO.FS.writeFile (path ++ ".tmp") json.compress
    IO.FS.rename (path ++ ".tmp") path
  catch _ => pure ()

/-- Run `search` (`findReachableThen` on one instance, its result as JSON, with
a parallel configuration, a progress instance and a cancel token) on what
`exec` gives: its progress instance (made one of a model check with the action
labels `labels`), its deadline, its workers natively, its phase file. -/
def runSafetySearch (labels : List String) (threshold : Nat)
    (search : Option ParallelConfig → Nat → IO.CancelToken → IO Json) (exec : Execution) : IO Json := do
  let details : ProgressDetails := .modelCheck { allActionLabels := labels }
  let (instanceId, cancel) ← match exec.progress with
    | some (id, token) => do
      if let some refs ← getProgressRefs id then refs.progressRef.modify ({ · with details })
      pure (id, token)
    | none => allocProgressInstance details
  let workers ← if exec.native then pure exec.workers else getNumCores
  let parallel : ParallelConfig := { numSubTasks := workers, thresholdToParallel := threshold }
  let (timedOut, done) := (← IO.mkRef false, ← IO.mkRef false)
  -- The deadline stops the search as a handoff request does (`Checker.stopAt`): the
  -- caller's token stays its own, and setting it is how the caller stops the run.
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← done.get) && !(← cancel.isSet) do
      unless exec.phaseFile.isEmpty do
        writeWhole (snapshotFile exec.phaseFile) (validationTimeCut (← getProgress instanceId))
      if let some deadline := exec.deadline then
        if (← IO.monoMsNow) ≥ deadline then
          timedOut.set true
          requestHandoff instanceId
          return
      IO.sleep 100
  let start ← IO.monoMsNow
  let task ← IO.asTask (prio := .dedicated) (search (some parallel) instanceId cancel)
  -- Natively, a search its deadline stopped reports at once, as the refinement search
  -- does (`bfs`): `nativeMain` exits once it has printed, ending the layer still running.
  if exec.native then
    while !(← IO.hasFinished task) && !(← timedOut.get) do
      IO.sleep 20
  let found ← if exec.native && !(← IO.hasFinished task) then pure (Json.mkObj [("result", "cancelled")])
    else IO.ofExcept (← IO.wait task)
  done.set true
  let elapsed := (← IO.monoMsNow) - start
  let progress ← getProgress instanceId
  let json ← if found.getObjValD "result" == .str "cancelled" then
      pure (if ← timedOut.get then validationTimeCut progress else found)
    else
      let metrics := match progress.details with | .modelCheck metrics => metrics | _ => {}
      pure (modelCheckResultWithMetrics found metrics)
  if (← timedOut.get) && !exec.phaseFile.isEmpty then
    writeWhole (snapshotFile exec.phaseFile) json
  finishProgress instanceId json
  return (json.setObjVal! "workers" (toJson workers)).setObjVal! "elapsed_ms" (toJson elapsed)

/-- Search the current module on the given types and theory as
`#model_check` does. Run inside the module after `#gen_spec`. -/
syntax "#safety_search " term:max (term:max)? : command

elab_rules : command
  | `(#safety_search $instTerm:term $[$thTerm:term]?) => do
    let current ← getCurrentModule
    let mod := (findExportedModule? (← getEnv) current.name).getD current
    let thTerm ← thTerm.elim `({}) pure
    requireFiniteFields mod "#safety_search"
    withModelInstance instTerm thTerm fun ns => do
      let qualify := fun n => mkIdent (`_root_ ++ mod.name ++ n)
      let q := fun n => mkIdent (`_root_ ++ ns ++ n)
      let clauses ← mod.invariants.mapM fun a =>
        `(SafetyProperty.mk (name := $(quote a.name)) (property := fun th st => $(qualify a.name) th st))
      -- As `#model_check` names them for its progress (`ExecutionWorkflow.actionLabelNames`).
      let labels := ExecutionWorkflow.actionLabelNames mod
      let search := q `safetySearch
      let full := ns ++ `safetySearch
      elabCommand (← `(def $search (_cfg : Config := {}) (exec : Execution := {}) : IO Json :=
        let _ : Hashable $(q `State) := $(q `stateHash)
        let _ : Display $(q `State) := $(q `stateDisplay)
        let _ : Display $(q `Theory) := $(q `theoryDisplay)
        let _ : Display $(q `Label) := $(q `labelDisplay)
        let params := { $(q `params) with
          invariants := [$clauses,*]
          earlyTerminationConditions := [EarlyTerminationCondition.foundViolatingState,
            EarlyTerminationCondition.assertionFailed, EarlyTerminationCondition.deadlockOccurred] }
        runSafetySearch $(quote labels) $(quote Veil.defaultThresholdToParallel)
          (fun parallel instanceId cancel =>
            findReachableThen (σₕ := Nat) (ShardOf := $(mkCIdent ``TreeMapShard) Nat) $(q `model).system
              (fun _ => $(q `model).pickSource) params parallel instanceId cancel (fun result => pure (toJson result)))
          exec))
      modifyEnv (refinementChecks.addEntry · full)
      let sources := extractAssertionSources (← globalEnv.get).assertions (← getFileMap)
      Native.elabCheck search (← `({}))
        (post := fun json => enrichJsonWithAssertions json sources)

end Veil.ModelChecker.Refinement
