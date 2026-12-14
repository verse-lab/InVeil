-- The initial bit is picked as Bool in the protocol and needs no custom enumeration.
theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 2)) (Fin 2) {} := by
  trivial
