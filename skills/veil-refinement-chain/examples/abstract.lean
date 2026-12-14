import CntC
import CntA
import CntBad
import VeilChain.Step

/-! `abstract_type`: the counter's `Nat` as an abstract sort, with `Nat` as the instance. Each
update and the initial value are the instantiated terms on the nose; the order's laws on the
instance are separate proof leaves. The second step increments by two and reports the
mismatch at the update. -/

#chain_step ToAbstract : CntC => CntA
  kind abstract_type
  sort_map tm := Nat
  state_map s => { t := s.t }
  theory_map _th => { zero := 0, succ := (· + 1), le := fun a b => decide (a ≤ b) }
  action_map
    Inc => Inc

#chain_step TwoSteps : CntC => CntBad
  kind abstract_type
  sort_map tm := Nat
  state_map s => { t := s.t }
  theory_map _th => { zero := 0, succ := (· + 1), le := fun a b => decide (a ≤ b) }
  action_map
    Inc => Inc
