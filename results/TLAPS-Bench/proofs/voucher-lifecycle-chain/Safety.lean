import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«voucher-lifecycle-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ByihiveVoucherLifeCycle

section
open Classical ByihiveVoucherLifeCycle

variable (voucher vStateT vlcStateT : Type)
  [Inhabited voucher] [Inhabited vStateT] [Inhabited vlcStateT]
  [vStateTLabels : vStateT_EnumClass vStateT]
  [vlcStateTLabels : vlcStateT_EnumClass vlcStateT]

local notation "OriginalSystem" => relationalTransitionSystem voucher vStateT vlcStateT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem VoucherLifecycleChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ByihiveVoucherLifeCycle.HeadCorrect voucher vStateT vlcStateT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that VoucherLifecycleChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ByihiveVoucherLifeCycle.
#chain_audit VoucherLifecycleChainSafety certificate ByihiveVoucherLifeCycle
end
