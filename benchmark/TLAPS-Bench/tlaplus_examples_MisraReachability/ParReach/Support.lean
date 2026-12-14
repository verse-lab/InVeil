-- Match the same complete three-node graph as the sequential instance.
def configuredTheory : Theory (Fin 3) (Fin 2) pcT_IndT where
  root := 0
  succ _ _ := True
  reachable _ := True
  distance n := if n = 0 then 0 else 1

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 3) (Fin 2) pcT_IndT) (Fin 3) (Fin 2) pcT_IndT
      configuredTheory := by
  refine ⟨by rfl, fun _ _ _ _ => rfl, ?_⟩
  intro y _ hy
  refine ⟨0, by rfl, by rfl, ?_⟩
  simp [hy]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 3) (Fin 2) pcT_IndT) (Fin 3) (Fin 2) pcT_IndT
      configuredTheory) :=
  ⟨executableAssumptions⟩
