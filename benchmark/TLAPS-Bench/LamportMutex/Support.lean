abbrev Queue := List Msg
abbrev configuredSorts (α : Type) : Instantiation where
  proc := α
  msgSeq := Queue

abbrev ConfiguredTheory := Theory (Fin 2) Queue

def configuredTheory : ConfiguredTheory where
  nProcs := 2
  maxClock := 4
  procNumber a := (a.val : Int) + 1
  boundClocks := true

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) Queue configuredTheory := by
  refine ⟨by decide, by decide, by decide, ?_, by decide,
    TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.ext,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last,
    TLA.LawfulTSeq.len_tail, ?_⟩
  · intro i hmin hmax
    change i ≤ 2 at hmax
    refine ⟨⟨(i - 1).toNat, by omega⟩, ?_⟩
    change ((i - 1).toNat : Int) + 1 = i
    omega
  · intro s i hlo hhi
    exact TLA.LawfulTSeq.nth_tail s i (by omega) hlo (by omega)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) Queue configuredTheory) :=
  ⟨configuredAssumptions⟩
