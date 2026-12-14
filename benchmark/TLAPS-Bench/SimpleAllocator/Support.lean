abbrev ConfiguredTheory := Theory (Fin 2) (Fin 2)

def configuredTheory : ConfiguredTheory where
  Clients := fun _ => true
  Resources := fun _ => true
  numResources := 2
  resourceIdx r := r.val

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 2) configuredTheory :=
  ⟨by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 2) configuredTheory) :=
  ⟨configuredAssumptions⟩
