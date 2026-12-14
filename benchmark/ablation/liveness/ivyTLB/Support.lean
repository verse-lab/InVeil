-- Veil supplies the executable instances for Fin and the generated pcLabel enum.
-- The protocol has no immutable fields, so the executable theory is empty.
theorem executableAssumptions (processors maps entries : Nat) :
    Assumptions
      (ρ := Theory (Fin (processors + 1)) (Fin (maps + 1)) (Fin (entries + 1)) pcLabel_IndT)
      (Fin (processors + 1)) (Fin (maps + 1)) (Fin (entries + 1)) pcLabel_IndT {} := by
  trivial
