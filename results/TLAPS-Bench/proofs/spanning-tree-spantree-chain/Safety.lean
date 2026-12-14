import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«spanning-tree-spantree-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SpanTree

section
open Classical SpanTree

variable (node : Type)
  [Inhabited node]

local notation "OriginalSystem" => relationalTransitionSystem node

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SpanningTreeSpantreeChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ NoThrow th s := by
  intro th s reached
  have inv := SpanTree.HeadCorrect node th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that SpanningTreeSpantreeChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SpanTree.
#chain_audit SpanningTreeSpantreeChainSafety certificate SpanTree
end
