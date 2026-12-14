import Veil

/-! Per-path action budgets and an optional depth bound, as a wrapper around an
enumerable system. Search-only bookkeeping is kept in the state, so a state
reached with different remaining budgets is explored once per budget. -/

namespace Veil.ModelChecker.Refinement
open Lean Veil.ModelChecker

abbrev System (ρ σ κ : Type) (th : ρ) :=
  EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th

/-- A state with the per-action counts and depth of the path that reached it. -/
structure BudgetState (σ : Type) where
  state : σ
  counts : List Nat
  depth : Nat := 0
  deriving Inhabited

/-- The depth is left out: a breadth-first search first reaches a state at its
least depth, which leaves the most depth budget, so later copies add nothing. -/
instance [Hashable σ] : Hashable (BudgetState σ) where
  hash s := mixHash (hash s.state) (hash s.counts)

/-- Bound each listed action kind independently on each path; unlisted kinds are
unlimited. `depth` bounds the number of steps on each path. -/
structure Budget where
  limits : List (Name × Nat) := []
  depth : Option Nat := none

namespace Budget

def initial (b : Budget) (s : σ) : BudgetState σ := ⟨s, List.replicate b.limits.length 0, 0⟩

def atBound (b : Budget) (s : BudgetState σ) : Bool := b.depth.any (s.depth >= ·)

def allowed (b : Budget) (kind : Name) (s : BudgetState σ) : Bool :=
  (b.limits.zip s.counts).all fun ((name, bound), count) => kind != name || count < bound

def advance (b : Budget) (kind : Name) (s : BudgetState σ) (post : σ) : BudgetState σ :=
  ⟨post, (b.limits.zip s.counts).map fun ((name, _), count) =>
      if kind == name then count + 1 else count,
    if b.depth.isSome then s.depth + 1 else 0⟩

/-- Names of the limits exhausted at `s`. -/
def exhausted (b : Budget) (s : BudgetState σ) : List Name :=
  (b.limits.zip s.counts).filterMap fun ((name, bound), count) =>
    if count >= bound then some name else none

/-- Drop the transitions the budget forbids at `s`, assertion failures included,
and carry the budget into the post-states. Positions of the remaining transitions
keep their relative order, so a pick source wrapped the same way stays aligned. -/
@[inline] def restrict (b : Budget) (kind : l → Name) (s : BudgetState σ)
    (ts : Transitions l Int σ) : Transitions l Int (BudgetState σ) :=
  if b.atBound s then ⟨[], []⟩ else
  { successes := ts.successes.filterMap fun (label, post) =>
      if b.allowed (kind label) s then some (label, b.advance (kind label) s post) else none
    failures := ts.failures.filterMap fun f =>
      if b.allowed (kind f.label) s then
        some { label := f.label, error := f.error, state := b.advance (kind f.label) s f.state }
      else none }

def system (b : Budget) (kind : κ → Name) {th : ρ} (sys : System ρ σ κ th) :
    System ρ (BudgetState σ) κ th where
  initStates := sys.initStates.map b.initial
  tr := fun th s => b.restrict kind s (sys.tr th s.state)

def pickSource (b : Budget) (kind : κ → Name) (src : PickSource σ κ) :
    PickSource (BudgetState σ) κ where
  initStates := src.initStates.map fun (s, picks) => (b.initial s, picks)
  tr := fun s => b.restrict (fun l => kind l.label) s (src.tr s.state)

def liftProperty (p : SafetyProperty ρ σ) : SafetyProperty ρ (BudgetState σ) where
  name := p.name
  property th s := p.property th s.state
  decidable th s := p.decidable th s.state

/-- Search parameters over budgeted states. A state at the depth bound, or with a
successful transition that only the budget blocks, is not a deadlock; a true
protocol deadlock still is. -/
def params (b : Budget) (kind : κ → Name) {th₀ : ρ} (sys : System ρ σ κ th₀)
    (params : SearchParameters ρ σ) : SearchParameters ρ (BudgetState σ) where
  assumptions := params.assumptions
  invariants := params.invariants.map liftProperty
  stateConstraints := params.stateConstraints.map liftProperty
  earlyTerminationConditions := params.earlyTerminationConditions
  terminating := {
    name := params.terminating.name
    property := fun th s => b.atBound s || params.terminating.holdsOn th s.state ||
      (sys.tr th s.state).successes.any fun (label, post) =>
        !b.allowed (kind label) s && params.satisfiesConstraints th post
    decidable := fun _ _ => inferInstance }

/-- `s` sits at the depth bound and the budget would otherwise let one of its
transitions through, successful or failing: the bound cut the search here. -/
def cutAtBound (b : Budget) (kind : κ → Name) {th₀ : ρ} (sys : System ρ σ κ th₀)
    (params : SearchParameters ρ σ) (th : ρ) (s : BudgetState σ) : Bool :=
  b.atBound s &&
    let ts := sys.tr th s.state
    ts.successes.any (fun (label, post) => b.allowed (kind label) s && params.satisfiesConstraints th post) ||
    ts.failures.any fun f => b.allowed (kind f.label) s && params.satisfiesConstraints th f.state

/-- Name of the invariant that stops the search at the first state the depth bound cut. -/
def depthCutName : Name := `_refinement_depth_bound_reached

/-- An invariant that fails exactly at the states where the depth bound cut the
search. Veil checks invariants on dequeued states and searches breadth first,
so when it fails every transition within the bound has already been checked. -/
def depthProbe (b : Budget) (kind : κ → Name) {th₀ : ρ} (sys : System ρ σ κ th₀)
    (params : SearchParameters ρ σ) : SafetyProperty ρ (BudgetState σ) where
  name := depthCutName
  property th s := b.cutAtBound kind sys params th s = false
  decidable _ _ := inferInstance

end Budget

/-- Forget the budget bookkeeping of a trace. -/
def Trace.unbudget (t : Trace ρ (BudgetState σ) κ) : Trace ρ σ κ where
  «theory» := t.theory
  initialState := t.initialState.state
  steps := t.steps.map fun s => { transitionLabel := s.transitionLabel, nextState := s.nextState.state }
  failingStep := t.failingStep.map fun s => { transitionLabel := s.transitionLabel, nextState := s.nextState.state }

end Veil.ModelChecker.Refinement
