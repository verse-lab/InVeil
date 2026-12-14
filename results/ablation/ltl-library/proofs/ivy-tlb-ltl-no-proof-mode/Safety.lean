import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«ltl-library».proofs.«ivy-tlb-ltl-no-proof-mode».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ivyTLB

section
open Classical ivyTLB

variable (processor pmap pageEntry pcLabel : Type)
  [Inhabited processor] [Inhabited pmap] [Inhabited pageEntry]
  [Inhabited pcLabel]
  [pcLabelLabels : pcLabel_EnumClass pcLabel]

local notation "OriginalSystem" => relationalTransitionSystem processor pmap pageEntry pcLabel

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem IvyTlbLtlNoProofModeSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      NoError th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ivyTLB.HeadCorrect processor pmap pageEntry pcLabel th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that IvyTlbLtlNoProofModeSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ivyTLB.
#chain_audit IvyTlbLtlNoProofModeSafety certificate ivyTLB
end
