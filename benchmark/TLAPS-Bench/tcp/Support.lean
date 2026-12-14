abbrev configuredSorts (peerType : Type) : Instantiation :=
  { peer := peerType, msgSeq := List msgT_IndT }

abbrev ConfiguredTheory := Theory (Fin 2) stateT_IndT msgT_IndT (List msgT_IndT)

def configuredTheory : ConfiguredTheory := {}

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory)
      (Fin 2) stateT_IndT msgT_IndT (List msgT_IndT) configuredTheory := by
  refine ⟨TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.ext,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last,
    TLA.LawfulTSeq.len_subSeq, TLA.LawfulTSeq.len_subSeq_empty, TLA.LawfulTSeq.nth_subSeq, ?_⟩
  exact ⟨0, 1, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory)
      (Fin 2) stateT_IndT msgT_IndT (List msgT_IndT) configuredTheory) :=
  ⟨configuredAssumptions⟩
