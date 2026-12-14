import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«ltl-library».proofs.«alternating-bit-protocol-ltl-no-proof-mode».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem IvyAlternatingBit

section
open Classical IvyAlternatingBit

variable (value index : Type)
  [Inhabited value] [Inhabited index]

local notation "OriginalSystem" => relationalTransitionSystem value index

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem AlternatingBitProtocolLtlNoProofModeSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ReceiverValuesFromSender th s ∧ NoThrow th s := by
  intro th s reached
  have inv := IvyAlternatingBit.HeadCorrect value index th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that AlternatingBitProtocolLtlNoProofModeSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for IvyAlternatingBit.
#chain_audit AlternatingBitProtocolLtlNoProofModeSafety certificate IvyAlternatingBit
end
