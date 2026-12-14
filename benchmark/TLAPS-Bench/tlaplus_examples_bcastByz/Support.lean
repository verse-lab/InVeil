abbrev ProcSet (α : Type) [Ord α] := OrdList α

instance {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (ProcSet α) := TLA.FinSet.ofLawfulTSet

abbrev configuredSorts (α : Type) [Ord α] : Instantiation where
  proc := α
  pset := ProcSet α

abbrev ConfiguredTheory := Theory (Fin 4) (ProcSet (Fin 4)) pcT_IndT

def configuredTheory : ConfiguredTheory where
  nN := 4
  tT := 1
  fF := 1
  allProcs := ⟨[0, 1, 2, 3], by decide⟩

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 4) (ProcSet (Fin 4)) pcT_IndT configuredTheory := by
  have L := @TLA.FinSet.ofLawfulTSet_lawful (Fin 4) (ProcSet (Fin 4)) _ _
  refine ⟨L.mem_empty, L.mem_insert, L.mem_inter, L.mem_union, L.mem_diff, L.card_nonneg,
    L.card_empty, L.card_insert, L.card_union, L.card_diff, L.card_le_of_subset,
    by decide, ?_, ?_⟩
  · change ∀ p : Fin 4, OrdList.sortedContains p [0, 1, 2, 3] = true
    decide
  · rfl

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 4) (ProcSet (Fin 4)) pcT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩
