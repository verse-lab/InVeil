-- The theory has no immutable fields. The model fixes phase as an enum.
theorem executableAssumptions (n : Nat) :
    Assumptions (ρ := Theory (Fin (n + 1)) phase_IndT)
      (Fin (n + 1)) phase_IndT {} := by
  trivial
