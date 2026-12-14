import Veil

namespace TlapsBench

open Veil

/-- The state sequence of a TLA+ specification `Init /\ [][Next]_vars`. -/
def behavior {ρ σ label : Type} (system : RelationalTransitionSystem ρ σ label)
    (th : ρ) (states : Nat → σ) : Prop :=
  system.assumptions th ∧ system.init th (states 0) ∧
    ∀ n, system.next th (states n) (states (n + 1)) ∨ states n = states (n + 1)

/-- Restrict the transition relation to selected labels and non-stuttering moves. -/
def nonstutteringAction {ρ σ label : Type}
    (system : RelationalTransitionSystem ρ σ label) (th : ρ)
    (selected : label → Prop) (before after : σ) : Prop :=
  before ≠ after ∧ ∃ step, selected step ∧ system.tr th before step after

/-- TLA+ weak fairness. The action given here already excludes stuttering. -/
def weaklyFair {σ : Type} (step : σ → σ → Prop) (states : Nat → σ) : Prop :=
  (∃ start, ∀ n ≥ start, ∃ after, step (states n) after) →
    ∀ start, ∃ n ≥ start, step (states n) (states (n + 1))

end TlapsBench
