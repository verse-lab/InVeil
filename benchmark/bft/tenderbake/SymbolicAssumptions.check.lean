-- Splice after Support.lean to check that the reported interpretation is excluded.
section

local instance (priority := 10000) :
    TenderbakeOps (Fin 5) (Config (Fin 5)) (Local (Fin 5)) (List (Block (Fin 5)))
      (Event (Fin 5)) (Finset (Event (Fin 5))) (Proposal (Fin 5))
      (Finset (Proposal (Fin 5))) (Finset (Preendorsement (Fin 5))) :=
  { tenderbakeConcreteOps (node := Fin 5) with
    initBaker := fun c p => { initLocal p c.proposer with phase := .E }
    advanceBaker := fun _ p s =>
      { s with blockchain := ({ genesis with proposer := some p } : Block (Fin 5)) :: s.blockchain } }

theorem rejectsReportInitialPhase :
    ¬ initialBaker (ρ_sub := concreteReader) (configuredTheory 0) := by
  intro laws
  exact Phase.noConfusion ((laws (configuredConfig 0) (configuredProposer 1 1)).2.2.1 rfl)

theorem rejectsReportAdvanceWithoutVotes :
    ¬ advanceChain (ρ_sub := concreteReader) (configuredTheory 0) := by
  intro laws
  have h := laws (configuredConfig 0) 2 (initLocal 2 configuredProposer)
  have lengths := congrArg List.length h
  change 2 = 1 at lengths
  omega

end
