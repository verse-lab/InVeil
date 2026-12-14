import VeilRefinement.Replay

/-! Relational forward simulation. The search carries one abstract state, choosing
stutter before a named successor. Only the concrete state contributes to its
fingerprint; the outer BudgetState still contributes the action counters.

The lifted models below reuse the ordinary BFS and walk drivers, including their
budgets, native workers and pick recovery. `none` is a failed matching obligation,
not an abstract state. A recovered failing trace is checked with every abstract
candidate before a violation is reported. -/

namespace Veil.ModelChecker.Refinement.Relational
open Lean Veil.ModelChecker Veil.ModelChecker.Concrete

structure Relation (σ α : Type) where
  clauses : List (Name × (σ → α → Bool))

def Relation.holds (r : Relation σ α) (c : σ) (a : α) : Bool :=
  r.clauses.all fun (_, p) => p c a

def Relation.failed (r : Relation σ α) (c : σ) (a : α) : List Name :=
  r.clauses.filterMap fun (n, p) => if p c a then none else some n

structure State (σ α : Type) where
  concrete : σ
  carried : Option α
  ambiguousSteps : Nat := 0
  firstAmbiguous : Option Nat := none
  depth : Nat := 0
  ambiguous : Bool := false

instance [Hashable σ] : Hashable (State σ α) where
  hash s := hash s.concrete

instance [Display σ] : Display (State σ α) where
  display s := Display.display s.concrete

/-- Equality deduplication, never fingerprint equality. -/
def unique (equal : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun out x => if out.any (equal x) then out else out ++ [x]) []

/-- Candidate order is semantic: retaining the carried state comes first. -/
def candidates (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (p : ActionMatch) (post : σ) (before : α) : List α :=
  unique equal <| (if p.allowsStutter && r.holds post before then [before] else []) ++
    ((a.system.tr a.th before).successes.filterMap fun (l, s) =>
      if allows p (a.kind l) && r.holds post s then some s else none)

def initial (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool) (s : σ) : State σ α :=
  let xs := unique equal (a.system.initStates.filter (r.holds s))
  { concrete := s, carried := xs.head?, firstAmbiguous := if xs.length > 1 then some 0 else none }

def advance (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (cfg : Config) (kind : Name) (pre : State σ α) (post : σ) : State σ α :=
  let xs := pre.carried.map (candidates a r equal (policy cfg kind) post) |>.getD []
  let ambiguous := xs.length > 1
  { concrete := post, carried := xs.head?, depth := pre.depth + 1, ambiguous
    ambiguousSteps := pre.ambiguousSteps + if ambiguous then 1 else 0
    firstAmbiguous := pre.firstAmbiguous.or (if ambiguous then some (pre.depth + 1) else none) }

def liftProperty (p : SafetyProperty ρ σ) : SafetyProperty ρ (State σ α) where
  name := p.name
  property th s := p.property th s.concrete
  decidable th s := p.decidable th s.concrete

/-- The source and the pick source choose precisely the same carried states,
without storing a concrete path at every BFS node. Veil recovers its first
representative by replaying recorded transition positions, not by inverting a
fingerprint (`Concrete.TraceRecovery.rebuildFrom`). -/
def concrete (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α)
    (equal : α → α → Bool) (cfg : Config) (states : List (State σ α)) : Model ρ (State σ α) κ :=
  let next := advance a r equal cfg
  { c with
    system := {
      initStates := states
      tr := fun th pre =>
        let ts := c.system.tr th pre.concrete
        { successes := ts.successes.map fun (l, s) => (l, next (c.kind l) pre s)
          failures := ts.failures.map fun f =>
            { f with state := { pre with concrete := f.state } } } }
    pickSource := {
      initStates := (c.pickSource.initStates.zip states).map fun ((_, p), s) => (s, p)
      tr := fun pre =>
        let ts := c.pickSource.tr pre.concrete
        { successes := ts.successes.map fun (l, s) => (l, next (c.kind l.label) pre s)
          failures := ts.failures.map fun f =>
            { f with state := { pre with concrete := f.state } } } }
    params := { c.params with
      invariants := c.params.invariants.map liftProperty
      stateConstraints := c.params.stateConstraints.map liftProperty
      terminating := liftProperty c.params.terminating }
    properties := c.properties.map liftProperty }

/-- Scan abstract initial states under the same deadline as the search.
Keep one choice per concrete initial state, including placeholders for excluded
states so the pick source's positions stay aligned. -/
def preflight [Display ρ] [Display σ] [Display κ] [Display α]
    (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (instanceId : Nat) (cancel : IO.CancelToken) (exec : Execution) :
    IO (Except Json (List (State σ α) × Json)) := do
  let start ← IO.monoMsNow
  for (side, bad) in [("Concrete", c.params.violatedAssumptions c.th), ("Abstract", a.params.violatedAssumptions a.th)] do
    unless bad.isEmpty do return .error (Json.mkObj [("error", toJson s!"{side} theory assumptions failed: {bad}")])
  updateStatus instanceId "initial-state obligation: enumerating the initial states"
  writePhase exec.phaseFile "initial-state obligation: enumerating the initial states"
  let initialStates := c.system.initStates
  let total := (initialStates.filter (c.params.satisfiesConstraints c.th)).length
  let mut checked := 0
  let mut states := []
  let mut reported := 0
  for s in initialStates do
    if ← cancel.isSet then return .error (Json.mkObj [("result", "cancelled")])
    let now ← IO.monoMsNow
    if exec.deadline.any (now ≥ ·) then
      return .error (Json.mkObj [("result", "budget_exhausted"), ("phase", "initial_state_obligation"),
        ("termination_reason", Json.mkObj [("kind", "time_limit")]), ("elapsed_ms", toJson (now - start)),
        ("initial_state_obligation", initialJson checked total a.system.initStates.length 0)])
    if !c.params.satisfiesConstraints c.th s then
      states := { concrete := s, carried := none } :: states
      continue
    if now ≥ reported + 1000 then
      reported := now
      updateStatus instanceId (initialPhase checked total)
      writePhase exec.phaseFile (initialPhase checked total)
    let chosen := initial a r equal s
    if chosen.carried.isNone then
      return .error (Json.mkObj [("result", "refinement_violation"), ("obligation", "initial"),
        ("concrete_state", Display.display s), ("ambiguous_steps", toJson (0 : Nat)),
        ("abstract_outcomes", toJson (a.system.initStates.map fun t =>
          Json.mkObj [("state", Display.display t), ("failed_clauses", toJson (r.failed s t))])),
        ("trace", Trace.toJsonWithPicks ({ «theory» := c.th, initialState := s, steps := #[] } : Trace ρ σ κ) {}),
        ("elapsed_ms", toJson ((← IO.monoMsNow) - start))])
    states := chosen :: states
    checked := checked + 1
  return .ok (states.reverse, initialJson checked total a.system.initStates.length 0)

/-- Search label metadata lets Veil's existing statistics count ambiguous
outgoing steps, without changing fingerprints or storing paths. -/
structure Marked (κ : Type) where
  label : κ
  ambiguous : Bool

instance [Display κ] : Display (Marked κ) where
  display l := Json.mkObj [("label", Display.display l.label), ("relation_ambiguous", toJson l.ambiguous)]

instance {T : Type → Type} [LabelTable κ T] : LabelTable (Marked κ) (fun β => T (β × β)) where
  replicate x := LabelTable.replicate (κ := κ) (x, x)
  modify l f := LabelTable.modify l.label fun (x, y) => if l.ambiguous then (x, f y) else (f x, y)
  zipWith f := LabelTable.zipWith (κ := κ) fun (x, y) (u, v) => (f x u, f y v)
  toList t := (LabelTable.toList (κ := κ) t).flatMap fun (l, x, y) => [(⟨l, false⟩, x), (⟨l, true⟩, y)]

def mark (c : Model ρ (State σ α) κ) : Model ρ (State σ α) (Marked κ) :=
  { c with
    kind := fun l => c.kind l.label
    system := { c.system with tr := fun th s =>
      let ts := c.system.tr th s
      { successes := ts.successes.map fun (l, s) => (⟨l, s.ambiguous⟩, s)
        failures := ts.failures.map fun f => { f with label := ⟨f.label, false⟩ } } }
    pickSource := { c.pickSource with tr := fun s =>
      let ts := c.pickSource.tr s
      { successes := ts.successes.map fun (l, s) => ({ l with label := ⟨l.label, s.ambiguous⟩ }, s)
        failures := ts.failures.map fun f => { f with label := { f.label with label := ⟨f.label.label, false⟩ } } } } }

def unmark (t : Trace ρ σ (Marked κ)) : Trace ρ σ κ where
  «theory» := t.theory
  initialState := t.initialState
  steps := t.steps.map fun s => { s with transitionLabel := s.transitionLabel.label }
  failingStep := t.failingStep.map fun s => { s with transitionLabel := s.transitionLabel.label }

/-- `none` has no transitions and never equals a real abstract state. -/
def abstractModel (a : Model η α κa) : Model η (Option α) κa :=
  let prop (p : SafetyProperty η α) : SafetyProperty η (Option α) := {
    name := p.name, property := fun th s => s.any (p.holdsOn th), decidable := fun _ _ => inferInstance }
  { a with
    system := {
      initStates := a.system.initStates.map some
      tr := fun th s => match s with
        | none => ⟨[], []⟩
        | some s =>
          let ts := a.system.tr th s
          { successes := ts.successes.map fun (l, s) => (l, some s)
            failures := ts.failures.map fun f => { f with state := some f.state } } }
    pickSource := {
      initStates := a.pickSource.initStates.map fun (s, p) => (some s, p)
      tr := fun s => match s with
        | none => ⟨[], []⟩
        | some s =>
          let ts := a.pickSource.tr s
          { successes := ts.successes.map fun (l, s) => (l, some s)
            failures := ts.failures.map fun f => { f with state := some f.state } } }
    params := { a.params with
      invariants := a.params.invariants.map prop
      stateConstraints := a.params.stateConstraints.map prop, terminating := prop a.params.terminating }
    properties := a.properties.map prop }

def optionEqual (equal : α → α → Bool) : Option α → Option α → Bool
  | some x, some y => equal x y
  | _, _ => false

def uncarry (t : Trace ρ (State σ α) κ) : Trace ρ σ κ where
  «theory» := t.theory
  initialState := t.initialState.concrete
  steps := t.steps.map fun s => { s with nextState := s.nextState.concrete }
  failingStep := t.failingStep.map fun s => { s with nextState := s.nextState.concrete }

inductive Confirmation where
  | violation (step : Nat)
  | matched
  | capped (step : Nat)

/-- Recheck a concrete execution with all candidates, including all initial
candidates. Check the cap while building each frontier, never truncate it and
then infer a violation from the truncated frontier. Step 0 is initialization. -/
def confirm (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (cfg : Config) (first : σ) (steps : Array (κ × σ)) (cap : Nat) : Confirmation := Id.run do
  let mut states := unique equal (a.system.initStates.filter (r.holds first))
  if states.length > cap then return .capped 0
  if states.isEmpty then return .violation 0
  for h : i in [:steps.size] do
    let (label, post) := steps[i]
    let mut next := []
    for before in states do
      for candidate in candidates a r equal (policy cfg (c.kind label)) post before do
        unless next.any (equal candidate) do
          next := candidate :: next
          if next.length > cap then return .capped (i + 1)
    if next.isEmpty then return .violation (i + 1)
    states := next
  return .matched

/-- All attempted stutters/successors, with the failed relation clauses. -/
def outcomes [Display α] [Display κa] (a : Model η α κa) (r : Relation σ α)
    (p : ActionMatch) (post : σ) (before : α) : Json :=
  toJson <| (if p.allowsStutter then [Json.mkObj [("outcome", "stutter"),
      ("state", Display.display before), ("failed_clauses", toJson (r.failed post before))]] else []) ++
    ((a.system.tr a.th before).successes.filterMap fun (l, s) =>
      if allows p (a.kind l) then some (Json.mkObj [("outcome", "success"),
        ("action", Display.display l), ("state", Display.display s),
        ("failed_clauses", toJson (r.failed post s))]) else none)

def diagnose [Display ρ] [Display σ] [Display κ] [Display α] [Display κa]
    (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (cfg : Config) (fp : Json) (kind : ViolationKind) (t : Trace ρ (State σ α) κ) (picks : TracePicks) : Json := Id.run do
  let plain := uncarry t
  match kind, t.failingStep with
  | .assertionFailure 0, some failed =>
    let pre := t.lastState
    let steps := (plain.steps.push { transitionLabel := failed.transitionLabel, nextState := failed.nextState.concrete }).map fun s => (s.transitionLabel, s.nextState)
    let result := if pre.firstAmbiguous.isNone then Confirmation.violation steps.size
      else confirm c a r equal cfg plain.initialState steps cfg.relationCap
    let base := [("trace", plain.toJsonWithPicks picks), ("state_fingerprint", fp),
      ("first_ambiguous_step", toJson pre.firstAmbiguous), ("ambiguous_steps", toJson pre.ambiguousSteps),
      ("carried_abstract_state", pre.carried.map Display.display |>.getD .null),
      ("concrete_pre_state", Display.display pre.concrete),
      ("concrete_post_state", Display.display failed.nextState.concrete),
      ("concrete_action", Display.display failed.transitionLabel),
      ("abstract_outcomes", pre.carried.map (outcomes a r (policy cfg (c.kind failed.transitionLabel))
        failed.nextState.concrete) |>.getD (.arr #[]))]
    return Json.mkObj <| base ++ match result with
      | .violation step => [("result", "refinement_violation"), ("obligation", "step"),
          ("confirmed", toJson true), ("step", toJson step)]
      | .matched => [("result", "inconclusive_relation"), ("reason", "another abstract history matches this trace")]
      | .capped step => [("result", "inconclusive_relation"), ("reason", "relation replay candidate cap exceeded"),
          ("step", toJson step), ("candidate_cap", toJson cfg.relationCap)]
  | .assertionFailure e, _ =>
    return toJson (ModelCheckingResult.foundViolation fp (.assertionFailure (decodeException e))
      (some plain) picks : ModelCheckingResult ρ σ κ Json)
  | kind, _ =>
    return toJson (ModelCheckingResult.foundViolation fp kind (some plain) picks : ModelCheckingResult ρ σ κ Json)

/-- How the map observed a step from the carried `before` to the carried
`after` (`matchClass`, on the relation's candidates). -/
def stepClass (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (p : ActionMatch) (post : σ) (before after : α) : Name :=
  if equal before after then
    if p.allowsStutter then stutterClass
    else (((a.system.tr a.th before).successes.find? fun (l, s) =>
      allows p (a.kind l) && r.holds post s && equal s after).map (unchangedClass <| a.kind ·.1)).getD .anonymous
  else (((a.system.tr a.th before).successes.find? fun (l, s) =>
    allows p (a.kind l) && r.holds post s && equal s after).map (a.kind ·.1)).getD .anonymous

/-- Replay an observation path with the carried-state choice. A greedy failure
is confirmed with all histories before it can be a path failure (`true`: it is
inconclusive instead). -/
def checkPath [Display σ] [Display κ] (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α)
    (equal : α → α → Bool) (cfg : Config) (path : ObservationPath) :
    Except (PathFailure × Bool) PathClasses := do
  let first ← (pathInitial path (c.system.initStates.filter (c.params.satisfiesConstraints c.th))).mapError (·, false)
  let mut current := first
  let mut carried := (initial a r equal first).carried
  let mut steps := #[]
  let mut classes := []
  for (step, i) in path.steps.zipIdx do
    let (label, post) ← (pathTransition c i step current).mapError (·, false)
    steps := steps.push (label, post)
    let p := policy cfg step.act
    let next := carried.bind fun before => (candidates a r equal p post before).head?
    match carried, next with
    | some before, some after => classes := classes ++ [(step.act, stepClass a r equal p post before after)]
    | _, _ =>
      match confirm c a r equal cfg first steps cfg.relationCap with
      | .violation _ => throw (⟨i, "no permitted abstract action/stutter satisfies the relation", []⟩, false)
      | .matched => throw (⟨i, "another abstract history matches this observation path", []⟩, true)
      | .capped _ => throw (⟨i, "observation path candidate cap exceeded", []⟩, true)
    carried := next
    current := post
  return classes

def replay [Display ρ] [Display σ] [Display κ] [Display α] [Display κa]
    (c : Model ρ σ κ) (a : Model η α κa) (r : Relation σ α) (equal : α → α → Bool)
    (cfg : Config) (input : Json) : Json := Id.run do
  let replayed ← match Replay.replay c input with
    | .error (step, reason) => return Replay.refused "refinement_replay" step reason
    | .ok r => pure r
  let steps := replayed.steps.map fun (_, l, s) => (l, s)
  let result := confirm c a r equal cfg replayed.first steps cfg.relationCap
  let divergence := match result with
    | .matched => Json.null
    | .violation step => Json.mkObj [("step", toJson step),
        ("obligation", if step == 0 then "initial" else "step")]
    | .capped step => Json.mkObj [("step", toJson step), ("obligation", "candidate_cap")]
  let divergence := match replayed.failing with
    | some (false, error) => Json.mkObj [("step", toJson steps.size),
        ("obligation", "assertion"), ("exception_id", toJson error)]
    | _ => divergence
  let mut current := initial a r equal replayed.first
  let mut rows := #[]
  for h : i in [:steps.size] do
    let (l, s) := steps[i]
    current := advance a r equal cfg (c.kind l) current s
    rows := rows.push (Json.mkObj [("step", toJson (i + 1)), ("action", toJson (c.kind l)),
      ("abstract_match", toJson current.carried.isSome),
      ("carried_abstract_state", current.carried.map Display.display |>.getD .null)])
  return Json.mkObj [("kind", "refinement_replay"),
    ("result", match result with | .capped _ => "inconclusive_relation" | _ => "replayed"),
    ("states", toJson (steps.size + 1)), ("steps", Json.arr rows), ("divergence", divergence),
    ("ends_failing", toJson replayed.failing.isSome), ("ambiguous_steps", toJson current.ambiguousSteps)]

end Veil.ModelChecker.Refinement.Relational
