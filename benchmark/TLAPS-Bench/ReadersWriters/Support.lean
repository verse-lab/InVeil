abbrev configuredSorts (α : Type) : Instantiation where
  actor := α
  waitSeq := List (Waiter α)

abbrev Queue := List (Waiter (Fin 2))
abbrev ConfiguredTheory := Theory (Fin 2) Queue

def configuredTheory : ConfiguredTheory where
  NumActors := 2
  actorNumber a := (a.val : Int) + 1
  queued s item := decide (item ∈ s)

private theorem queueMembership (s : Queue) (item : Waiter (Fin 2)) :
    (item ∈ s) ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = item := by
  simp only [TLA.list_len, TLA.list_nth]
  constructor
  · intro hm
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hm
    refine ⟨(j : Int) + 1, by omega, by omega, ?_⟩
    rw [TLA.listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD]
    have index : ((j : Int) + 1 - 1).toNat = j := by omega
    simpa only [index, List.getElem?_eq_getElem hj, Option.getD_some] using hget
  · rintro ⟨i, hmin, hmax, hh⟩
    let j := (i - 1).toNat
    have hj : j < s.length := by dsimp [j]; omega
    rw [TLA.listNth_of_pos _ hmin, List.getD_eq_getElem?_getD] at hh
    change s[j]?.getD default = item at hh
    exact List.mem_iff_getElem.mpr ⟨j, hj, by simpa only [List.getElem?_eq_getElem hj, Option.getD_some] using hh⟩

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) Queue configuredTheory := by
  refine ⟨by decide, by decide, by decide, ?_, ?_,
    TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.ext,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last,
    TLA.LawfulTSeq.len_tail, ?_⟩
  · intro i hmin hmax
    change i ≤ 2 at hmax
    refine ⟨⟨(i - 1).toNat, by omega⟩, ?_⟩
    change ((i - 1).toNat : Int) + 1 = i
    omega
  · intro s item
    simpa [configuredTheory] using queueMembership s item
  · intro s i hlo hhi
    exact TLA.LawfulTSeq.nth_tail s i (by omega) hlo (by omega)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) Queue configuredTheory) :=
  ⟨configuredAssumptions⟩
