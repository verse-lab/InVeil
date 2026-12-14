def configuredTheory : Theory (Fin 2) where
  isValue _ := true

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2)) (Fin 2) configuredTheory := by
  trivial
