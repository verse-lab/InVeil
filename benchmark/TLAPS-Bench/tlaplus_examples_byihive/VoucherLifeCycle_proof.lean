import VeilRefinement.Frontend

/-! Translation of VoucherLifeCycle_proof/VoucherLifeCycle.tla
    (with VoucherLifeCycle_proofDefs.tla and VoucherLifeCycle_proof.tla).
    Target: `Spec_TypeOK_Consistent == VSpec => []Inv`. -/
veil module ByihiveVoucherLifeCycleConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end ByihiveVoucherLifeCycleConcrete
