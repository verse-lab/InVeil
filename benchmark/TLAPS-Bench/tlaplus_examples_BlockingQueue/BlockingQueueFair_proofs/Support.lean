def configuredTheory : Theory (Fin 2) (Fin 2) := { bufCapacity := 1 }

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2) (Fin 2)) (Fin 2) (Fin 2) configuredTheory := by
  simp [Assumptions, producers_nonempty, consumers_nonempty, buf_capacity_positive, configuredTheory, readFrom]
