refinement_map VT3 {
  sorts value := value
  state_map c => { chosen := fun v => decide (∃ q, th.isQuorum q ∧
    ∃ b, ∀ a, TLA.FinSet.mem a q → th.hasVote c.current a b v) }
}
