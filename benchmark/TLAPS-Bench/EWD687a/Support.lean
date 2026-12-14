-- The TLC graph uses a→b, a→c and b→c in this order.
def configuredTheory : Theory (Fin 3) := {
  leader := 0
  edge := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2)
  outsideUp := none
}

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 3)) (Fin 3) configuredTheory := by
  constructor <;> decide
