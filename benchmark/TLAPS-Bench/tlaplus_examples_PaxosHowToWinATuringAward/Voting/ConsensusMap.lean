refinement_map ConsensusRefinement {
  sorts value := value
  theory_map th => { isValue := th.isValue }
  state_map c => { chosen := fun v => decide (th.isValue v ∧ ∃ b, b ≠ th.noBallot ∧
    ∃ q, th.isQuorum q ∧ ∀ a, th.member a q → c.vote a b v) }
}
