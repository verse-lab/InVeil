namespace GivenFiniteChecks

private theorem nth_mem {α : Type} [Inhabited α] (xs : List α) (i : Int)
    (lo : 1 ≤ i) (hi : i ≤ (xs.length : Int)) : TLA.listNth xs i ∈ xs := by
  rw [TLA.listNth_of_pos xs lo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

private theorem mem_nth {α : Type} [Inhabited α] (xs : List α) (x : α) (h : x ∈ xs) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ (xs.length : Int) ∧ TLA.listNth xs i = x := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨(j : Int) + 1, by omega, by omega, ?_⟩
  rw [TLA.listNth_of_pos xs (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp

-- IsFiniteSet over a finite carrier: the filtered enumeration lists exactly the set.
theorem cover {n : Nat} [NeZero n] (P : Fin n → Prop) [DecidablePred P] :
    ∃ xs : List (Fin n), ∀ t, P t ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len xs ∧ TSeq.nth xs i = t := by
  refine ⟨(List.finRange n).filter (fun t => decide (P t)), fun t => ⟨fun ht => ?_, ?_⟩⟩
  · exact mem_nth _ t (by simp [ht])
  · rintro ⟨i, lo, hi, rfl⟩
    have hm := nth_mem ((List.finRange n).filter (fun t => decide (P t))) i lo hi
    simpa using (List.mem_filter.mp hm).2

end GivenFiniteChecks

instance (priority := high) givenFiniteCover {n : Nat} [NeZero n] (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ xs : List (Fin n), ∀ t, P t ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len xs ∧ TSeq.nth xs i = t) :=
  isTrue (GivenFiniteChecks.cover P)

open MultiExtractor in
instance (priority := high + 10) givenGuardedValueCandidates (c : Prop) [Decidable c] (v : Int) :
    Candidates (fun ts => c ∧ v = ts) where
  find _ := if c then [v] else []
  find_iff ts := by by_cases h : c <;> simp [h, eq_comm]

open MultiExtractor in
instance (priority := high + 10) givenFilterCandidates (p q : Int → Prop) [cp : Candidates p]
    [DecidablePred q] : Candidates (fun ts => p ts ∧ q ts) where
  find _ := (cp.find ()).filter fun ts => decide (q ts)
  find_iff ts := by simp [Candidates.find_iff]
