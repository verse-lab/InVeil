abbrev Node := Fin 3
abbrev ConfiguredTheory := Theory Node colorT_IndT

def configuredTheory : ConfiguredTheory where
  numNodes := 3
  nodeIndex := Fin.val
  zeroNode := 0
  lastNode := 2
  previousNode i := ⟨i.val - 1, by omega⟩

theorem executableAssumptions : Assumptions (ρ := ConfiguredTheory) Node colorT_IndT configuredTheory := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro k hk
  exact ⟨⟨k, hk⟩, rfl⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) Node colorT_IndT configuredTheory) :=
  ⟨executableAssumptions⟩
