-- A finite validation instance with nondeterministic payload updates in both phases.
def configuredTheory : Theory (Fin 2) phase_IndT where
  xInit _ := true
  xAct _ _ _ := true

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 2) phase_IndT) (Fin 2) phase_IndT configuredTheory := by
  trivial
