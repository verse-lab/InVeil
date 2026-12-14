refinement_map PaxosRefinement {
  sorts value := value
  theory_map th => { inValue := th.inValue }
  state_map c => { chosen := fun v => decide (th.inValue v ∧ ∃ b q, th.inQuorum q ∧
    ∀ a, th.member a q → c.msg2b a b v) }
}
