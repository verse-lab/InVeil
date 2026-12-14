theorem executableAssumptions (n : Nat) :
    Assumptions (ρ := Theory (Fin (n + 1)) vStateT_IndT vlcStateT_IndT)
      (Fin (n + 1)) vStateT_IndT vlcStateT_IndT {} := by
  trivial
