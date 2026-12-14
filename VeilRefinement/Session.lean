import VeilRefinement.Frontend
import VeilRefinement.Symbolic
import VeilRefinement.Cache

/-! All searches of an auto check run in this one imported environment. Search
shares start after declaration elaboration, and unused shares pass forward. -/

namespace Veil.ModelChecker.Refinement.Session
open Lean Elab Command

register_option refinement.progressFile : String := {
  defValue := ""
  descr := "Internal progress/result file of a refinement session" }

structure State where
  start : Nat
  deadline : Nat
  total : Nat
  count : Nat
  compileBaseline : Nat := 0
  steps : Array Json := #[]
  /-- (walk, bfs, why): the walk checks nothing the bfs check does not
  (`#refinement_session_covered_by`), once that bfs explores every state. -/
  coveredBy : Array (String × String × String) := #[]
  stopped : Bool := false
  foundBy : Option String := none
  result : String := "no_violation_found"
  /-- Why the schedule ran no BMC: `no_bmc_check_declared`, or `no_time_left`
  when earlier steps left it no share. -/
  bmcSkipReason : Option String := none
  /-- The verdict check (`#refinement_session_verdict`): a step of it that ends
  with neither a pass nor a violation stops the session, `incomplete`. -/
  verdict : Option String := none
  /-- The verdict step that gave no verdict, and its result. -/
  incomplete : Option Json := none

initialize state : IO.Ref (Option State) ← IO.mkRef none

def clockNow (current : State) : IO Nat := do
  return (← IO.monoMsNow) - ((← Native.compilationMs) - current.compileBaseline)

/-- A failed symbolic encoding is diagnostic evidence, never a reason to
discard finite exploration or random walks. It must not be memoized as unknown. -/
def isInconclusiveBmc (mode : String) (result : Json) : Bool :=
  mode == "bmc" && result.getObjValD "kind" == .str "refinement_bmc" &&
    result.getObjValD "result" == .str "error" && result.getObjValD "status" == .str "error"

def saveProgress (current : State) (phase : String) : CommandElabM Unit := do
  let path := refinement.progressFile.get (← getOptions)
  unless path.isEmpty do
    let json := Json.mkObj [("phase", toJson phase), ("steps", Json.arr current.steps),
      ("bmc_skip_reason", toJson current.bmcSkipReason), ("elapsed_ms", toJson ((← IO.monoMsNow) - current.start)), ("elaborations", toJson (1 : Nat))]
    let temp := path ++ ".tmp"
    IO.FS.writeFile temp json.compress
    IO.FS.rename temp path

elab "#refinement_session_begin " milliseconds:num count:num : command => do
  Native.markSearchStarted (← getOptions)
  let now ← IO.monoMsNow
  let deadline ← Native.monoDeadline (Native.refinement.deadline.get (← getOptions))
  let deadline := min (now + milliseconds.getNat) (deadline.getD (now + milliseconds.getNat))
  let current : State := {
    start := now
    deadline
    total := deadline - now
    count := count.getNat
    compileBaseline := ← Native.compilationMs }
  Native.sessionSearchClock.set (some (current.start, current.compileBaseline))
  state.set (some current)
  saveProgress current "starting searches"

/-- Names the session's verdict check: if a step of it ends with neither a pass
nor a violation (`observation_path_failed`, `budget_exhausted`, …), nothing
after it would change what the round needs, a criterion the verdict can run
on, so the session stops there, `incomplete`. Only the trusted bundler emits it. -/
elab "#refinement_session_verdict " name:str : command => do
  let some current ← state.get | throwError "no active refinement session"
  state.set (some { current with verdict := some name.getString })

/-- The session result's account of a verdict step that gave no verdict, if one did. -/
def incompleteFields (current : State) : List (String × Json) :=
  match current.incomplete with
  | some row => [("incomplete", row)]
  | none => []

/-- Declares that the schedule has no BMC step. Only the trusted bundler emits it. -/
elab "#refinement_session_no_bmc" : command => do
  let some current ← state.get | throwError "no active refinement session"
  let current := { current with bmcSkipReason := some "no_bmc_check_declared" }
  state.set (some current)
  saveProgress current "starting searches"

/-- BMC's share when `remaining` of the session is left: it runs until a fifth
of the session is spent (a tenth more per bfs after the first), the shares the
budget study found best (`refinement_budget`). A quick concurrent schedule caps
BMC the same way, so that it ends where the sequential one ends it. -/
def bmcShare (current : State) (remaining : Nat) : Nat :=
  let bfsCount := current.steps.foldl (fun n row =>
    if row.getObjValD "mode" == .str "bfs" then n + 1 else n) (0 : Nat)
  let bmcUntil := min current.total (current.total * (bfsCount + 1) / 10)
  remaining - (current.total - bmcUntil)

/-- A walk's share when `remaining` of the session is left for `walks` walks,
this one included: each walk gets its `minimum` first (a criterion's minutes;
`later` is the sum of the later walks' minimums) and they split the rest
evenly; when the minimums do not fit, each gets its part of `remaining` in
proportion to its minimum. With no minimum, an even split. -/
def walkShare (remaining walks minimum later : Nat) : Nat :=
  let total := minimum + later
  if total == 0 then remaining / max 1 walks
  else if remaining ≥ total then minimum + (remaining - total) / max 1 walks
  else remaining * minimum / total

/-- `share`, cut to the session's walk ceiling (`refinement.walkCeilingMs`; 0: none). -/
def walkCeiling (share : Nat) : CommandElabM Nat := do
  let ceiling := Native.refinement.walkCeilingMs.get (← getOptions)
  return if ceiling == 0 then share else min share ceiling

/-- The row of a BMC step left no share by the steps before it. -/
def bmcStarvedRow (name : String) : Json := Json.mkObj [("check", toJson name), ("mode", "bmc"),
  ("state", "skipped"), ("bmc_skip_reason", "no_time_left")]

/-- Why the refinement declarations `walk` and `bfs` define the same check, if
they do: equal but for their names. `R` (the state map, over both instances'
states) and `R.check` (both executable instances and the abstract
equality) must be the same terms once the walk's name is replaced by the
bfs's; a part that is not (an auxiliary declaration of its own, another
instance constant with the same arguments) makes them different. -/
def sameRefinement (walk bfs : Ident) : CommandElabM (Option String) := do
  let resolve (id : Ident) := liftCoreM <| realizeGlobalConstNoOverload id
  let (w, b) := (← resolve walk, ← resolve bfs)
  let (wc, bc) := (← resolve (mkIdent (walk.getId ++ `check)), ← resolve (mkIdent (bfs.getId ++ `check)))
  let declared := refinementChecks.getState (← getEnv)
  unless declared.contains wc && declared.contains bc do return none
  let relations := relationalChecks.getState (← getEnv)
  if relations.contains wc || relations.contains bc then return none
  if w == b then return some s!"the same refinement {b}"
  let env ← getEnv
  let rename (e : Expr) : Expr := e.replace fun
    | .const n us => if n == w then some (.const b us) else none
    | _ => none
  let same (x y : Name) : Bool := match env.find? x, env.find? y with
    | some cx, some cy => cx.levelParams == cy.levelParams && rename cx.type == cy.type &&
        (cx.value?.map rename) == cy.value? && cx.value?.isSome
    | _, _ => false
  return if same w b && same wc bc then
    some s!"{w} and {b}, the same refinement (both instances, the state map) under two names" else none

/-- Why the walk check whose Config is `walkCfg` checks nothing that the bfs
check with `bfsCfg` would not, on one refinement: the same action map, no action
limit on either, and every observation path of the walk among the bfs's
(observation paths only add obligations; they restrict no step). The depth and
the walk-only fields (mode, time, traces, steps, seed) are left out: they only
shorten or stop walks, and a bfs that explored every reachable state was cut by
no depth bound. -/
def sameObligations (walkCfg bfsCfg : Config) : Bool :=
  walkCfg.actionMap == bfsCfg.actionMap && walkCfg.actionLimits.isEmpty && bfsCfg.actionLimits.isEmpty &&
    walkCfg.observationPaths.all bfsCfg.observationPaths.contains

/-- Declares that the walk check `walk` (refinement `walkR`, Config `walkCfg`)
may be covered by the bfs check `bfs` (`bfsR`, `bfsCfg`), from the same source:
the trusted bundler emits it, in their source's context. It is recorded only
when the two define the same check (`sameRefinement`, `sameObligations`); a part
that cannot be compared leaves the walk to run. A walk of another instance,
smaller or larger, always runs: a smaller instance's executions need not be
executions of a larger one (a guard over all nodes, a quorum computed from a
size, a theory table indexed by size), so neither covers the other. -/
elab "#refinement_session_covered_by " walk:str bfs:str walkR:ident bfsR:ident
    walkCfg:term:max bfsCfg:term:max : command => do
  let some current ← state.get | throwError "no active refinement session"
  let why ← try
      let same ← sameRefinement walkR bfsR
      let configs ← liftTermElabM do pure (← Native.evalConfig walkCfg, ← Native.evalConfig bfsCfg)
      pure (if sameObligations configs.1 configs.2 then same else none)
    catch _ => pure none
  if let some why := why then
    state.set (some { current with coveredBy := current.coveredBy.push (walk.getString, bfs.getString, why) })

/-- A completed bfs step covering `walk` (`#refinement_session_covered_by`) that
explored every reachable state of their instance, with no action limit: every
state a walk can reach was checked, with all its transitions. The bfs's name and
why it covers the walk. -/
def exhaustiveCover (current : State) (walk : String) : Option (String × String) :=
  current.coveredBy.findSome? fun (w, bfs, why) =>
    if w != walk then none else
    current.steps.findSome? fun row =>
      let result := row.getObjValD "result"
      if row.getObjValD "check" == .str bfs && row.getObjValD "state" == .str "completed" &&
          result.getObjValD "result" == .str "no_violation_found" &&
          (result.getObjValD "termination_reason").getObjValD "kind" == .str "explored_all_reachable_states" &&
          (result.getObjValD "search_scope").getObjValD "actionLimits" == Json.arr #[] then
        some (bfs, why)
      else none

/-- The row of a walk not run because `bfs` covers it (`exhaustiveCover`). -/
def coveredRow (walk : String) (cover : String × String) : Json := Json.mkObj [("check", toJson walk),
  ("mode", "walk"), ("state", "skipped"), ("covered_by", toJson cover.1),
  ("reason", toJson s!"{cover.1} explored every reachable state of {cover.2}, with the same action map, \
    no action limit and the walk's observation paths: a walk can reach no state and take no step it did not check")]

/-- `#refinement_session_step NAME MODE LATER WALKS MINIMUM LATER_MINIMUM in CMD`: a walk's
`MINIMUM` and the later walks' `LATER_MINIMUM` are milliseconds (`walkShare`; 0: none). -/
syntax "#refinement_session_step " str str num num num num " in " command : command

elab "#refinement_session_reuse " name:str value:str : command => do
  let some current ← state.get | throwError "no active refinement session"
  if current.stopped then return
  let result ← IO.ofExcept (Json.parse value.getString)
  unless result.getObjValD "result" == .str "unknown" do
    throwError "only an authenticated BMC unknown may be reused"
  let row := Json.mkObj [("check", toJson name.getString), ("mode", "bmc"), ("state", "completed"),
    ("status", "unknown"), ("result", result), ("share_ms", toJson (0 : Nat)),
    ("search_ms", toJson (0 : Nat)), ("reused", toJson true)]
  let current := { current with steps := current.steps.push row }
  state.set (some current)
  saveProgress current "reused earlier BMC unknown; continuing searches"

elab_rules : command
  | `(#refinement_session_step $name:str $mode:str $later:num $walks:num $minimum:num $laterMinimum:num
      in $command:command) => do
    let some current ← state.get | throwError "no active refinement session"
    if current.stopped then return
    if mode.getString == "walk" then
      if let some cover := exhaustiveCover current name.getString then
        let current := { current with steps := current.steps.push (coveredRow name.getString cover) }
        state.set (some current)
        saveProgress current s!"skipped {name.getString}: covered by {cover.1}"
        return
    let now ← clockNow current
    let remaining := current.deadline - now
    let share := if later.getNat == 0 then remaining else
      if mode.getString == "bfs" then min remaining (current.total / 10) else
      if mode.getString == "bmc" then bmcShare current remaining else
      walkShare remaining (walks.getNat + 1) minimum.getNat laterMinimum.getNat
    let share ← if mode.getString == "walk" then walkCeiling share else pure share
    if share == 0 then
      let bmc := mode.getString == "bmc"
      let current := { current with
        result := "budget_exhausted"
        bmcSkipReason := if bmc then some "no_time_left" else current.bmcSkipReason
        steps := current.steps.push (if bmc then bmcStarvedRow name.getString else Json.mkObj [
          ("check", toJson name.getString), ("mode", toJson mode.getString), ("state", "skipped")]) }
      state.set (some current)
      saveProgress current "search budget exhausted"
      return
    let epoch ← Std.Time.Timestamp.now
    let deadline := epoch.toMillisecondsSinceUnixEpoch.val.toNat + share
    let start ← IO.monoMsNow
    saveProgress current s!"step {current.steps.size + 1} of {current.count}: {name.getString} ({mode.getString})"
    let opts := (← getOptions).set `refinement.deadline deadline |>.set `refinement.resultKey name.getString
    let opts := if mode.getString != "bmc" && Native.refinement.execution.get opts == "native" then
        opts.set `refinement.deadline (0 : Nat) |>.set `refinement.timeLimitMs share
      else opts
    -- Each solver query is also capped by the remaining absolute deadline.
    let opts := opts.setBool `veil.violationIsError false
    withScope (fun scope => { scope with opts }) <| elabCommand command
    let cancel ← IO.CancelToken.new
    discard <| Native.waitUntil cancel (return (← Native.pendingChecks.get).isEmpty)
    let elapsed := (← IO.monoMsNow) - start
    let result ← Result.latest name.getString
    let result := result.getD (Json.mkObj [("error", "the session step produced no result")])
    let status := (result.getObjValAs? String "result").toOption.getD "error"
    let inconclusive := isInconclusiveBmc mode.getString result
    let violation := !inconclusive && Native.isFailure result
    let failed := !inconclusive && result.getObjValD "error" != .null
    let noVerdict := !violation && !failed && current.verdict == some name.getString &&
      status != "no_violation_found"
    let row := Json.mkObj [("check", toJson name.getString), ("mode", toJson mode.getString),
      ("state", "completed"), ("status", toJson status), ("result", result),
      ("started_at_ms", toJson (deadline - share)), ("finished_at_ms", toJson (deadline - share + elapsed)),
      ("share_ms", toJson share), ("search_ms", toJson elapsed)]
    let row := if minimum.getNat > 0 then row.setObjVal! "minimum_ms" (toJson minimum.getNat) else row
    let current := { current with
      steps := current.steps.push row
      stopped := violation || failed || noVerdict
      result := if violation then status else if failed then "stopped" else if noVerdict then "incomplete"
        else current.result
      foundBy := if violation || failed then some name.getString else current.foundBy
      incomplete := if noVerdict then some (Json.mkObj [("check", toJson name.getString), ("result", toJson status),
        ("termination_reason", result.getObjValD "termination_reason")]) else current.incomplete }
    state.set (some current)
    saveProgress current "between searches"

elab "#refinement_session_result" : command => do
  let some current ← state.get | throwError "no active refinement session"
  let json := Json.mkObj [
    ("kind", "refinement_auto"), ("result", toJson current.result),
    ("found_by", toJson current.foundBy), ("steps", Json.arr current.steps),
    ("bmc_skip_reason", toJson current.bmcSkipReason),
    ("elapsed_ms", toJson ((← clockNow current) - current.start)),
    ("compile_ms", toJson ((← Native.compilationMs) - current.compileBaseline)),
    ("elaborations", toJson (1 : Nat))] |>.mergeObj (Json.mkObj (incompleteFields current))
  logInfo m!"{json.pretty}"
  saveProgress current "done"

end Veil.ModelChecker.Refinement.Session
