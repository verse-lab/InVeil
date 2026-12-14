import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.Frontend
import VeilChain
import ShrinkVCPremises

/-! Translation of VoucherLifeCycle_proof/VoucherLifeCycle.tla
    (with VoucherLifeCycle_proofDefs.tla and VoucherLifeCycle_proof.tla).
    Target: `Spec_TypeOK_Consistent == VSpec => []Inv`. -/

veil module ByihiveVoucherLifeCycle

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANT V
type voucher
enum vStateT = {phantom, valid, redeemed, cancelled}
enum vlcStateT = {vlcInit, working, done}

function vState : voucher → vStateT
function vlcState : voucher → vlcStateT

#gen_state

after_init {
  vState V := phantom
  vlcState V := vlcInit
}

action Issue (v : voucher) {
  require vState v = phantom
  require vlcState v = vlcInit
  vState v := valid
  vlcState v := working
}

-- Transfer(v) == vState[v] = "valid" /\ UNCHANGED <<vState, vlcState>>
action Transfer (v : voucher) {
  require vState v = valid
}

action Redeem (v : voucher) {
  require vState v = valid
  require vlcState v = working
  vState v := redeemed
  vlcState v := done
}

action Cancel (v : voucher) {
  require vState v = valid
  require vlcState v = working
  vState v := cancelled
  vlcState v := done
}

-- Inv == VTypeOK /\ VConsistent. VTypeOK is exactly the enum sorts of
-- `vState` and `vlcState`; VConsistent remains.
safety [Inv]
  ∀ v, (vlcState v = done ∧ (vState v = redeemed ∨ vState v = cancelled)) ∨
       (vlcState v = vlcInit ∧ vState v = phantom) ∨
       (vlcState v = working ∧ vState v = valid)

-- The build's draft invariant
-- Draft invariant for version 0 (the target). Each clause is one conjunct-pair of
-- the safety clause `Inv`, stated as an equivalence between the two state fields.
-- Every action writes vState and vlcState of one voucher together, guarded by both.

-- phantom in vState exactly when vlcInit in vlcState (left only by Issue)
invariant [phantom_iff_vlcInit] ∀ V, vState V = phantom ↔ vlcState V = vlcInit

-- valid in vState exactly when working in vlcState (entered by Issue, left by Redeem/Cancel)
invariant [valid_iff_working] ∀ V, vState V = valid ↔ vlcState V = working

-- done in vlcState exactly when vState is a final state (entered by Redeem/Cancel)
invariant [done_iff_final] ∀ V, vlcState V = done ↔ (vState V = redeemed ∨ vState V = cancelled)
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/voucher-lifecycle-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ByihiveVoucherLifeCycle
