theorem executableAssumptions (n : Nat) :
    Assumptions (ρ := Theory (Fin (n + 1))) (Fin (n + 1)) {} := by
  exact ⟨0, rfl⟩
