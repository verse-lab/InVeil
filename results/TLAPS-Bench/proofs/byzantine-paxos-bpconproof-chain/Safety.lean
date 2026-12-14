import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«byzantine-paxos-bpconproof-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ByzpaxosBPConProof

section
open Classical ByzpaxosBPConProof

variable (value bacc ballot bquorum wquorum vbset : Type)
  [Inhabited value] [Inhabited bacc] [Inhabited ballot]
  [Inhabited bquorum] [Inhabited wquorum] [Inhabited vbset]

local notation "OriginalSystem" => relationalTransitionSystem value bacc ballot bquorum wquorum
  vbset

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ByzantinePaxosBpconproofChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ByzpaxosBPConProof.HeadCorrect value bacc ballot bquorum wquorum vbset th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that ByzantinePaxosBpconproofChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ByzpaxosBPConProof.
#chain_audit ByzantinePaxosBpconproofChainSafety certificate ByzpaxosBPConProof
end
