import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«spanning-tree-spanning-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Spanning

section
open Classical Spanning

variable (proc : Type)
  [Inhabited proc]

local notation "OriginalSystem" => relationalTransitionSystem proc

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SpanningTreeSpanningChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      SntMsg th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Spanning.HeadCorrect proc th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that SpanningTreeSpanningChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Spanning.
#chain_audit SpanningTreeSpanningChainSafety certificate Spanning
end
