-- The source instance has two model values and no theory bindings.
theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2)) (Fin 2) {} := by
  exact ⟨0, rfl⟩
