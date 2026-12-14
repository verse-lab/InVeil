def configuredTheory : Theory (Fin 3) :=
  { root := 0, rootInProc := true, nbrs := fun i j => decide (i.val + 1 = j.val) }

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 3)) (Fin 3) configuredTheory := by
  trivial
