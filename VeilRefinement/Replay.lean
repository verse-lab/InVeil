import VeilRefinement.Simulate
import Veil.Core.Tools.LivenessMC.LivenessMC

/-!
# Replaying a recorded trace

A trace is the JSON a check records for a counterexample (`Trace.toJsonWithPicks`):
`{"theory", "states": [{"index", "fields", "transition", "choices"?, "failing"?}]}`.
`replay` re-executes it on a finite instance, step by step, and refuses it at the
first step that is not an execution of that instance. Its input is untrusted
(an agent may propose a trace): the shape is validated and the length bounded;
the first state must be one of the instance's initial states (one `init`
produces, not merely a state satisfying the constraints); every step must be a
transition of the instance's system with the recorded label to exactly the
recorded state; every state must satisfy the instance's state constraints, as
the checks require. The theory, states and labels are compared through the JSON
traces show them by (`Display`), which is how the trace records them.

Two readings of a replayed trace are built on it: the refinement obligation at
each step (`refinement`: where the projected concrete steps stop being abstract
steps), and the invariant clauses at each state (`clauses`). Neither is a
verdict of a check; the driver replays a counterexample itself before it
believes one.
-/

namespace Veil.ModelChecker.Refinement.Replay
open Lean Veil.ModelChecker Veil.ModelChecker.Concrete

/-- The longest trace replayed: a longer one is refused before any step. -/
def maxStates : Nat := 100000

/-- One recorded state after the first: the label of the step into it, the
state, and whether it is the post-state of a failing step. -/
structure Recorded where
  label : Json
  fields : Json
  failing : Bool

/-- The recorded theory (if any), the first state and the steps, or why the JSON
is not a trace. -/
def parse (input : Json) : Except String (Option Json × Json × Array Recorded) := do
  let .obj _ := input | throw "a trace is a JSON object"
  let states ← match input.getObjValD "states" with
    | .arr states => pure states
    | _ => throw "a trace has an array `states`"
  if states.size > maxStates then throw s!"a trace has at most {maxStates} states"
  let some first := states[0]? | throw "a trace has at least its initial state"
  let recordedTheory := match input.getObjVal? "theory" with | .ok t => some t | .error _ => none
  let mut steps := #[]
  for h : i in [:states.size] do
    let state := states[i]
    let .obj _ := state | throw s!"state {i} is not an object"
    if let .ok index := state.getObjValAs? Nat "index" then
      if index != i then throw s!"state {i} says it is state {index}"
    let fields ← match state.getObjVal? "fields" with
      | .ok fields => pure fields
      | .error _ => throw s!"state {i} has no `fields`"
    let label ← match state.getObjVal? "transition" with
      | .ok label => pure label
      | .error _ => throw s!"state {i} has no `transition`"
    let failing ← match state.getObjValD "failing" with
      | .null => pure false
      | .bool b => pure b
      | _ => throw s!"state {i}: `failing` is a boolean"
    if i == 0 then
      if label != .str "after_init" then throw "state 0's transition is `after_init`"
      if failing then throw "state 0 cannot be failing"
    else
      if failing && i + 1 != states.size then throw s!"only the last state can be failing, not state {i}"
      steps := steps.push { label, fields, failing }
  return (recordedTheory, first.getObjValD "fields", steps)

/-- A replayed trace: its first state, its steps (pre-state, label,
post-state), and, for a trace that ends failing, whether that last step is a
success of the system (`true`: what fails there is the check's obligation) or
one of its assertion failures, with the failure's error. -/
structure Replayed (σ κ : Type) where
  first : σ
  steps : Array (σ × κ × σ)
  failing : Option (Bool × Int) := none

def Replayed.states (r : Replayed σ κ) : Array σ := #[r.first] ++ r.steps.map (·.2.2)

/-- Re-execute ``input`` on the instance ``c``; the first step it is not an
execution of, and why, otherwise. Step 0 is the initial state. -/
def replay {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] (c : Model ρ σ κ) (input : Json) :
    Except (Nat × String) (Replayed σ κ) := do
  let (recordedTheory, initial, steps) ← (parse input).mapError ((0, ·))
  if let some t := recordedTheory then
    if t != Display.display c.th then throw (0, "the trace's theory is not the instance's")
  -- A trace of an instance outside the module's assumptions shows nothing about the module.
  let unmet := c.params.violatedAssumptions c.th
  unless unmet.isEmpty do throw (0, s!"the instance's theory violates the module's assumptions: {unmet}")
  let some first := c.system.initStates.find? (fun s => Display.display s == initial)
    | throw (0, "the first state is not an initial state of the instance")
  unless c.params.satisfiesConstraints c.th first do
    throw (0, "the first state violates the instance's state constraints")
  let mut current := first
  let mut out : Replayed σ κ := { first, steps := #[] }
  for h : i in [:steps.size] do
    let step := steps[i]
    let index := i + 1
    let ts := c.system.tr c.th current
    let success := ts.successes.find? fun (label, post) =>
      Display.display label == step.label && Display.display post == step.fields
    match success with
    | some (label, post) =>
      unless c.params.satisfiesConstraints c.th post do
        throw (index, "this state violates the instance's state constraints")
      if step.failing then out := { out with failing := some (true, 0) }
      out := { out with steps := out.steps.push (current, label, post) }
      current := post
    | none =>
      let failure := if step.failing then ts.failures.find? (fun f =>
          Display.display f.label == step.label && Display.display f.state == step.fields) else none
      match failure with
      | some f =>
        out := { out with steps := out.steps.push (current, f.label, f.state), failing := some (false, f.error) }
      | none =>
        let enabled := ts.successes.any fun (label, _) => Display.display label == step.label
        throw (index, if enabled then "no transition with this label reaches the recorded state"
          else "no transition with this label is enabled in the state before")
  return out

/-- Evaluate the declared formula on the single infinite run obtained by repeating
the submitted loop. Enabled atoms use all legal successors of the original state. -/
def checkLasso {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] [DecidableEq σ]
    (c : Model ρ σ κ) (p : Veil.LivenessMC.LivenessProperty ρ σ κ)
    (invariants : List (SafetyProperty ρ σ)) (input : Json) (loopStart : Nat) : Json := Id.run do
  let refuse := fun (reason : String) =>
    Json.mkObj [("kind", "temporal_replay"), ("result", "replay_refused"), ("reason", toJson reason)]
  let r ← match replay c input with
    | .error (i, reason) => return refuse s!"state {i}: {reason}"
    | .ok r => pure r
  let some (entry, _, _) := r.steps[loopStart]? | return refuse "the loop needs at least one step"
  let some (_, _, last) := r.steps.back? | return refuse "empty loop"
  if r.failing.isSome || last ≠ entry then return refuse "the closing transition must return to the loop entry"
  let params := { c.params with invariants }
  for st in r.states do
    unless (violatedInvariantNames params c.th st).isEmpty do
      return refuse "a state violates an invariant assumed by the temporal theorem"
  -- The theorem interprets ⟨a⟩ as a relation on state pairs. Several labels
  -- can realise the same pair. Enabled a quantifies over all action successors.
  let word := r.steps.map fun (pre, _, post) =>
    let outcomes := (c.system.tr c.th pre).successes
    let taken := outcomes.foldl (init := (∅ : Std.HashSet Nat)) fun atoms (lbl, next) =>
      if next = post then atoms.union (p.edgeLabel lbl) else atoms
    (p.stateLabel c.th pre (outcomes.map Prod.fst), taken)
  let step : Lasso.LSys.StepFn Nat Nat := fun i =>
    let (stateAtoms, edgeAtoms) := word[i]!
    (#[(edgeAtoms, if i + 1 == word.size then loopStart else i + 1)], stateAtoms)
  match Lasso.modelCheckDijkstraOfStep p.φ [0] step with
  | .empty _ => return refuse "the temporal goal holds on the submitted lasso"
  | .nonEmpty .. => return Json.mkObj [("kind", "temporal_replay"), ("result", "temporal_violation")]

def refused (kind : String) (step : Nat) (reason : String) : Json :=
  Json.mkObj [("kind", toJson kind), ("result", "replay_refused"), ("step", toJson step), ("reason", toJson reason)]

/-- Replay ``input`` and read the refinement obligation along it: whether the
projection of the first state is an abstract initial state, and of each step an
abstract step its action's policy allows (`stepMatches`). The first step where
it is not is the `divergence`, with what the abstract side could do there; a
trace that ends in a concrete assertion failure diverges there too. -/
def refinement {ρ σ κ η α κa : Type} [Display ρ] [Display σ] [Display κ] [Display α] [Display κa]
    (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool) (cfg : Config)
    (input : Json) : Json := Id.run do
  let replayed ← match replay c input with
    | .error (step, reason) => return refused "refinement_replay" step reason
    | .ok r => pure r
  let initial := project replayed.first
  let mut rows : Array Json := #[]
  let mut divergence : Json := .null
  unless a.system.initStates.any (equal initial ·) do
    divergence := Json.mkObj [("step", toJson (0 : Nat)), ("obligation", Json.str "initial"),
      ("projected_state", Display.display initial), ("abstract_initial_states", Display.display a.system.initStates)]
  let last := replayed.steps.size
  for h : i in [:replayed.steps.size] do
    let (preState, label, postState) := replayed.steps[i]
    let pre := project preState
    let post := project postState
    let p := policy cfg (c.kind label)
    let assertion := match replayed.failing with
      | some (false, error) => if i + 1 == last then some error else none
      | _ => none
    let successors := Thunk.mk fun _ => (a.system.tr a.th pre).successes
    let matched := assertion.isNone && stepMatches successors a.kind p pre post equal
    rows := rows.push (Json.mkObj [("step", toJson (i + 1)), ("action", toJson (c.kind label)),
      ("abstract_match", toJson matched)])
    if !matched && divergence.isNull then
      let base : List (String × Json) := [("step", toJson (i + 1)), ("concrete_action", Display.display label),
        ("projected_pre_state", Display.display pre), ("projected_post_state", Display.display post)]
      divergence := Json.mkObj <| match assertion with
        | some error => base ++ [("obligation", Json.str "assertion"),
            -- `replay` runs the system itself, not the check's wrapper: the error is the raw id.
            ("exception_id", toJson error)]
        | none => base ++ [("obligation", Json.str "step"), ("action_policy", toJson (reprStr p)),
            ("permitted_abstract_actions", toJson (a.names.filter (allows p))),
            ("abstract_outcomes", Json.arr ((a.system.tr a.th pre).successes.map fun (l, s) =>
              Json.mkObj [("action", Display.display l), ("state", Display.display s)]).toArray)]
  return Json.mkObj [("kind", "refinement_replay"), ("result", "replayed"),
    ("states", toJson (last + 1)), ("steps", Json.arr rows), ("divergence", divergence),
    ("ends_failing", toJson replayed.failing.isSome)]

/-- Replay ``input`` on ``c`` and read ``clauses`` at each state: the first
state where one fails, and which (`violation`), and the first where one of
``safeties``, the module's `safety` clauses, fails (`safety_violation`). When
`safetyAtEnd` is set, check the designated safety clauses at the last state.
A trace that ends in an assertion failure reports its error. -/
def clauses {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] (c : Model ρ σ κ)
    (clauses : List (SafetyProperty ρ σ)) (input : Json) (safeties : List Name := [])
    (safetyAtEnd : Bool := false) : Json := Id.run do
  let replayed ← match replay c input with
    | .error (step, reason) => return refused "model_replay" step reason
    | .ok r => pure r
  let params := { c.params with invariants := clauses }
  let states := replayed.states
  -- An assertion failure's state is where the action stopped, mid-way: no
  -- transition reaches it, so no clause is read there.
  let reached := if replayed.failing matches some (false, _) then states.pop else states
  let mut violation : Json := .null
  let mut firstUnsafe : Json := .null
  for h : i in [:reached.size] do
    let failed := violatedInvariantNames params c.th reached[i]
    if !failed.isEmpty && violation.isNull then
      violation := Json.mkObj [("state", toJson i), ("clauses", toJson failed)]
    let violated := failed.filter (safeties.contains ·)
    unless violated.isEmpty || (safetyAtEnd && i + 1 != reached.size) do
      firstUnsafe := Json.mkObj [("state", toJson i), ("clauses", toJson violated)]
      break
  let assertion := match replayed.failing with
    | some (false, error) => Json.mkObj [("state", toJson (states.size - 1)), ("exception_id", toJson error)]
    | _ => .null
  return Json.mkObj [("kind", "model_replay"), ("result", "replayed"),
    ("states", toJson states.size), ("violation", violation), ("safety_violation", firstUnsafe),
    ("assertion_failure", assertion)]

/-- Maximum number of concrete states retained for walk coverage. -/
private def walkCoverageLimit : Nat := 100000

/-- Seeded random walks on ``c`` (walk `i` from `walkSeed seed i`), each from
an initial state the constraints allow, of at most ``maxSteps`` steps, until a
state violates one of ``clauses`` (`found_violation`, with the trace up to it),
a step fails an assertion (`assertion_failure`: a model error, not a
violation of its property), ``numTraces`` walks (0: no limit) or the
``deadline`` (an `IO.monoMsNow`). States leaving the constraints are not
entered. The trace is in the format `replay` reads. -/
def walkSafety {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] (c : Model ρ σ κ)
    (clauses : List (SafetyProperty ρ σ)) (seed numTraces maxSteps deadline : Nat)
    (identity : Option (Hashable σ × DecidableEq σ) := none) : IO Json := do
  let params := { c.params with invariants := clauses }
  let _ : Hashable σ := (identity.map Prod.fst).getD ⟨fun _ => 0⟩
  let _ : BEq σ := ⟨fun a b => match identity with
    | some (_, equal) => @decide (a = b) (equal a b)
    | none => false⟩
  let remember (seen : Std.HashSet σ) (state : σ) :=
    if identity.isSome && seen.size < walkCoverageLimit then seen.insert state else seen
  let report (fields : List (String × Json)) (seen : Std.HashSet σ) (traces steps visits : Nat) :=
    Json.mkObj ([("kind", Json.str "safety_walk"), ("seed", toJson seed), ("traces_run", toJson traces),
      ("steps", toJson steps), ("state_visits", toJson visits)] ++ fields ++
      if identity.isSome then [("distinct_states", toJson seen.size),
        ("distinct_states_capped", toJson (seen.size == walkCoverageLimit))] else [])
  let stopped (reason : String) := [("result", Json.str "no_violation_found"),
    ("termination_reason", Json.mkObj [("kind", toJson reason)])]
  -- An instance outside the module's assumptions shows nothing about the module.
  let unmet := c.params.violatedAssumptions c.th
  unless unmet.isEmpty do
    return report [("result", "instance_violates_assumptions"), ("assumptions", toJson unmet)] {} 0 0 0
  let initial := c.system.initStates.filter (c.params.satisfiesConstraints c.th)
  if initial.isEmpty then
    return report (stopped "no_initial_states") {} 0 0 0
  let traceJson (first : σ) (steps : Array (Step σ κ)) (failing : Option (Step σ κ)) : Json :=
    Trace.toJsonWithPicks ({ «theory» := c.th, initialState := first, steps, failingStep := failing } : Trace ρ σ κ) {}
  let mut traces := 0
  let mut stepsTaken := 0
  let mut visits := 0
  let mut seen : Std.HashSet σ := {}
  repeat
    if numTraces != 0 && traces ≥ numTraces then
      return report (stopped "trace_limit") seen traces stepsTaken visits
    if (← IO.monoMsNow) ≥ deadline then
      return report (stopped "time_limit") seen traces stepsTaken visits
    let (start, gen) := randNat (mkStdGen (walkSeed seed traces)) 0 (initial.length - 1)
    let mut gen := gen
    let some first := initial[start]? | break
    visits := visits + 1
    seen := remember seen first
    let mut current := first
    let mut steps : Array (Step σ κ) := #[]
    let bad := violatedInvariantNames params c.th first
    unless bad.isEmpty do
      return report [("result", "found_violation"), ("clauses", toJson bad),
        ("trace", traceJson first steps none), ("trace_index", toJson traces)] seen traces stepsTaken visits
    for _ in [0:maxSteps] do
      -- Within a walk too: one long walk must not run past the deadline.
      if stepsTaken % 64 == 63 && (← IO.monoMsNow) ≥ deadline then
        return report (stopped "time_limit") seen traces stepsTaken visits
      let ts := c.system.tr c.th current
      if let f :: _ := ts.failures then
        return report [("result", "assertion_failure"),
          ("exception_id", toJson f.error), ("trace_index", toJson traces),
          ("trace", traceJson first steps (some { transitionLabel := f.label, nextState := f.state }))]
          seen traces stepsTaken visits
      let next := ts.successes.filter fun (_, post) => c.params.satisfiesConstraints c.th post
      if next.isEmpty then break
      let (i, gen') := randNat gen 0 (next.length - 1)
      gen := gen'
      let some (label, post) := next[i]? | break
      steps := steps.push { transitionLabel := label, nextState := post }
      stepsTaken := stepsTaken + 1
      visits := visits + 1
      seen := remember seen post
      current := post
      let bad := violatedInvariantNames params c.th post
      unless bad.isEmpty do
        return report [("result", "found_violation"), ("clauses", toJson bad),
          ("trace", traceJson first steps none), ("trace_index", toJson traces)] seen traces stepsTaken visits
    traces := traces + 1
  return Json.null

/-- The most states `realise` expands. -/
def maxExpansions : Nat := 200000

/-- The most realisations `realise` returns, and the most steps in a row it
lets the projection stay on one abstract state. -/
def maxRealisations : Nat := 8
def maxStutter : Nat := 8

/-- A trace in the format `replay` reads: ``first``, then each step's label and post-state. -/
def traceJson {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] (th : ρ) (first : σ) (steps : List (κ × σ)) : Json :=
  let recorded : Steps σ κ := steps.toArray.map fun (label, post) => { transitionLabel := label, nextState := post }
  let t : Trace ρ σ κ := { «theory» := th, initialState := first, steps := recorded }
  t.toJsonWithPicks {}

/-- Realise the abstract trace ``input`` (untrusted: it is first replayed on the
abstract instance `a`) in the concrete instance `c`: concrete executions whose
projections follow it, each concrete step leaving the projection on the
current abstract state (at most `maxStutter` steps in a row) or moving it to
the next. Depth first from every concrete initial state that projects to its
first state, to a state on the trace's last abstract state that violates one
of the concrete instance's `safety` clauses (`Model.properties`; with none, any
state there), at most `maxRealisations` times; at most `maxExpansions`
states, or until ``deadline`` (an `IO.monoMsNow`; 0: none). A realisation is a
candidate only: the replay on the concrete model is what certifies it. -/
def realise {ρ σ κ η α κa : Type} [Display ρ] [Display σ] [Display κ] [Hashable σ] [Display η] [Display α]
    [Display κa] (c : Model ρ σ κ) (a : Model η α κa) (project : σ → α) (equal : α → α → Bool)
    (input : Json) (deadline : Nat)
    (related : σ → α → Bool := fun s a => equal (project s) a) : IO Json := do
  let result (r : String) (fields : List (String × Json)) : Json :=
    let head : List (String × Json) := [("kind", Json.str "realisation"), ("result", Json.str r),
      ("concrete_instance", Json.mkObj [("sorts", toJson c.description), ("theory", toJson c.theoryDescription)])]
    Json.mkObj (head ++ fields)
  let abstractStates ← match replay a input with
    | .error (step, reason) =>
      return result "abstract_trace_refused" [("step", toJson step), ("reason", toJson reason)]
    | .ok r => pure r.states
  let some first := abstractStates[0]? | return result "abstract_trace_refused" [("reason", "no states")]
  let last := abstractStates.size - 1
  let checked := { c.params with invariants := c.properties }
  let goal (s : σ) : Bool := c.properties.isEmpty || !(violatedInvariantNames checked c.th s).isEmpty
  let starts := c.system.initStates.filter fun s =>
    c.params.satisfiesConstraints c.th s && related s first
  -- (abstract position, steps on it in a row, first state, state, steps newest first)
  let mut stack : List (Nat × Nat × σ × σ × List (κ × σ)) := starts.map fun s => (0, 0, s, s, [])
  let mut seen : Std.HashSet (Nat × UInt64) := {}
  let mut found : Array Json := #[]
  let mut expanded := 0
  let mut deepest := 0
  let mut cut := false
  while true do
    let some (i, run, s₀, s, steps) := stack.head? | break
    stack := stack.tail
    if i == last && goal s then
      found := found.push (traceJson c.th s₀ steps.reverse)
      if found.size ≥ maxRealisations then break
      continue
    if expanded ≥ maxExpansions || (deadline != 0 && (← IO.monoMsNow) ≥ deadline) then
      cut := true
      break
    expanded := expanded + 1
    deepest := max deepest i
    for (label, post) in (c.system.tr c.th s).successes do
      unless c.params.satisfiesConstraints c.th post do continue
      -- A relation can relate one concrete state to both abstract states, and only
      -- the stutter may lead on: keep both branches, the move searched first.
      let stay := run < maxStutter && (abstractStates[i]?.map (related post)).getD false
      let move := (abstractStates[i + 1]?.map (related post)).getD false
      for (j, r) in (if stay then [(i, run + 1)] else []) ++ (if move then [(i + 1, 0)] else []) do
        unless seen.contains (j, hash post) do
          seen := seen.insert (j, hash post)
          stack := (j, r, s₀, post, (label, post) :: steps) :: stack
  let common := [("expanded", toJson expanded), ("abstract_states", toJson abstractStates.size)]
  if !found.isEmpty then return result "realised" ([("realisations", Json.arr found)] ++ common)
  if cut then return result "budget_exhausted" ([("deepest_abstract_state", toJson deepest)] ++ common)
  return result "not_realisable" ([("deepest_abstract_state", toJson deepest),
    ("reason", if starts.isEmpty then "no concrete initial state projects to the trace's first state"
      else "no concrete execution follows the trace past its deepest abstract state")] ++ common)

/-- The most states `reachCti` keeps. -/
def maxReachStates : Nat := 1000000

/-- The most successors with the CTI's label `reachCti` returns a trace to. -/
def maxCtiSteps : Nat := 8

/-- Whether a counterexample to induction is reachable on the instance `c`:
a breadth-first search from the initial states the constraints allow, each
state (by its hash) once, for a state whose view (``view``) is the CTI's
pre-state ``pre``; from it, the CTI's step, a transition labelled ``label``
(`"initializer"`: the state itself, a CTI of an initial state). It ends there
(`reached`, with a trace in the format `replay` reads for each successor
with that label, at most `maxCtiSteps`: an action that picks has several),
when every reachable state was seen (`not_found`), or at `maxReachStates`
or ``deadline`` (an `IO.monoMsNow`; 0: none: `budget_exhausted`), both
checked while the initial states are taken and while a state is expanded
too. A reached CTI is a candidate only: the replay on the concrete model
says what it violates. -/
def reachCti {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ] [Hashable σ] (c : Model ρ σ κ)
    (view : σ → Json) (pre label : Json) (deadline : Nat) : IO Json := do
  let result (r : String) (fields : List (String × Json)) : Json :=
    let head : List (String × Json) := [("kind", Json.str "cti_reach"), ("result", Json.str r)]
    Json.mkObj (head ++ fields)
  let unmet := c.params.violatedAssumptions c.th
  unless unmet.isEmpty do
    return result "instance_violates_assumptions" [("assumptions", toJson unmet)]
  -- (state, its parent's index and the label into it)
  let mut nodes : Array (σ × Option (Nat × κ)) := #[]
  let mut seen : Std.HashSet UInt64 := {}
  let spent := fun (size : Nat) => do
    return size ≥ maxReachStates || (deadline != 0 && (← IO.monoMsNow) ≥ deadline)
  for s in c.system.initStates do
    if ← spent nodes.size then
      return result "budget_exhausted" [("visited", toJson nodes.size)]
    unless c.params.satisfiesConstraints c.th s do continue
    unless seen.contains (hash s) do
      seen := seen.insert (hash s)
      nodes := nodes.push (s, none)
  let rebuild (nodes : Array (σ × Option (Nat × κ))) (last : Nat) : Option (σ × List (κ × σ)) := Id.run do
    let mut steps : List (κ × σ) := []
    let mut j := last
    for _ in [0:nodes.size] do
      let some (s, parent) := nodes[j]? | return none
      match parent with
      | none => return some (s, steps)
      | some (p, l) =>
        steps := (l, s) :: steps
        j := p
    return none
  let mut head := 0
  let mut cut := false
  while head < nodes.size do
    if ← spent nodes.size then
      cut := true
      break
    let some (s, _) := nodes[head]? | break
    let index := head
    head := head + 1
    let successes := (c.system.tr c.th s).successes
    if view s == pre then
      let some (first, steps) := rebuild nodes index
        | return result "error" [("reason", "no path to the state")]
      if label == .str "initializer" then
        return result "reached" [("traces", toJson [traceJson c.th first steps]), ("depth", toJson steps.length)]
      match (successes.filter (fun (l, _) => Display.display l == label)).take maxCtiSteps with
      | [] =>
        return result "step_not_enabled" [("depth", toJson steps.length),
          ("reason", "the pre-state is reachable, but no transition with the CTI's label leaves it")]
      | stepping =>
        let traces := stepping.map fun (l, post) => traceJson c.th first (steps ++ [(l, post)])
        return result "reached" [("traces", toJson traces), ("depth", toJson steps.length)]
    for (l, post) in successes do
      if nodes.size ≥ maxReachStates then break
      unless c.params.satisfiesConstraints c.th post do continue
      unless seen.contains (hash post) do
        seen := seen.insert (hash post)
        nodes := nodes.push (post, some (index, l))
  if cut then return result "budget_exhausted" [("visited", toJson nodes.size)]
  return result "not_found" [("visited", toJson nodes.size)]

end Veil.ModelChecker.Refinement.Replay
