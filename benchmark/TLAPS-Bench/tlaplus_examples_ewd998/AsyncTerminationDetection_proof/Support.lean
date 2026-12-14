def configuredTheory : Theory (Fin 2) :=
  { numNodes := 2
    indexOf := Fin.val
    nodeAt := fun i => if h : i < 2 then ⟨i, h⟩ else 0 }

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2)) (Fin 2) configuredTheory := by
  simp [Assumptions, configuredTheory, readFrom, n_positive, index_range, index_section,
    index_retraction]
  intro i hi
  simp [hi]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 2)) (Fin 2) configuredTheory) :=
  ⟨executableAssumptions⟩
