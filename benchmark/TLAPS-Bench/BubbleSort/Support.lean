def indices (lo hi : Int) : List Int :=
  (List.range (hi + 1 - lo).toNat).map fun (j : Nat) => lo + (j : Int)

theorem mem_indices (lo hi i : Int) : i ∈ indices lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [indices, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj
    omega
  · intro h
    exact ⟨(i - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

instance boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → p i) :=
  decidable_of_iff (∀ i ∈ indices lo hi, p i) (by simp [mem_indices, and_imp])

instance boundedExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ i : Int, lo ≤ i ∧ i ≤ hi ∧ p i) :=
  decidable_of_iff (∃ i ∈ indices lo hi, p i) (by simp [mem_indices, and_assoc])

abbrev ExecArray := List Int


def swapList (s : List Int) (i j : Int) : List Int :=
  (s.set (i - 1).toNat (TLA.listNth s j)).set (j - 1).toNat (TLA.listNth s i)

def configuredTheory : Theory (List Int) pcT_IndT :=
  { bigN := 3, arrA0 := [3, 1, 2], swapIndices := swapList }

theorem swapList_length (s : List Int) (i j : Int) : (swapList s i j).length = s.length := by
  simp [swapList]

theorem swapList_entries (s : List Int) (i j k : Int)
    (hi : 1 ≤ i) (hi' : i ≤ (s.length : Int))
    (hj : 1 ≤ j) (hj' : j ≤ (s.length : Int))
    (hk : 1 ≤ k) (hk' : k ≤ (s.length : Int)) :
    TLA.listNth (swapList s i j) k =
      (if k = i then TLA.listNth s j else if k = j then TLA.listNth s i else TLA.listNth s k) := by
  have his : (i - 1).toNat < s.length := by omega
  have hjs : (j - 1).toNat < s.length := by omega
  have ik : ((i - 1).toNat = (k - 1).toNat) ↔ k = i := by omega
  have jk : ((j - 1).toNat = (k - 1).toNat) ↔ k = j := by omega
  rw [TLA.listNth_of_pos (swapList s i j) hk]
  simp only [swapList, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set, his, hjs, ik, jk, ite_true]
  by_cases e : k = i
  · subst k
    by_cases e : i = j <;> simp [e]
  · by_cases e' : k = j
    · subst k
      simp [e]
    · simp [e, e', TLA.listNth_of_pos s hk, List.getD_eq_getElem?_getD]

theorem executableAssumptions :
    Assumptions (ρ := Theory (List Int) pcT_IndT) (List Int) pcT_IndT configuredTheory := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro s i j
    change ((swapList s i j).length : Int) = s.length
    rw [swapList_length]
  · exact swapList_entries

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (List Int) pcT_IndT) (List Int) pcT_IndT configuredTheory) :=
  ⟨executableAssumptions⟩

instance (hi : Int) (values : Int → Int) :
    Decidable (∀ p q : Int, 1 ≤ p → p ≤ hi → 1 ≤ q → q ≤ hi → p ≤ q → values p ≤ values q) :=
  let inner (p : Int) :
      Decidable (∀ q : Int, 1 ≤ q → q ≤ hi → p ≤ q → values p ≤ values q) :=
    boundedForall 1 hi (fun q => p ≤ q → values p ≤ values q)
  letI := @boundedForall 1 hi (fun p =>
    ∀ q : Int, 1 ≤ q → q ≤ hi → p ≤ q → values p ≤ values q) inner
  decidable_of_iff
    (∀ p : Int, 1 ≤ p → p ≤ hi →
      ∀ q : Int, 1 ≤ q → q ≤ hi → p ≤ q → values p ≤ values q)
    ⟨fun h p q hp hp' => h p hp hp' q, fun h p hp hp' q => h p q hp hp'⟩

instance (hi : Int) (values input : Int → Int) :
    Decidable (∀ k : Int, 1 ≤ k → k ≤ hi →
      ∃ w : Int, 1 ≤ w ∧ w ≤ hi ∧ values k = input w) :=
  let inner (k : Int) :
      Decidable (∃ w : Int, 1 ≤ w ∧ w ≤ hi ∧ values k = input w) :=
    boundedExists 1 hi (fun w => values k = input w)
  @boundedForall 1 hi (fun k =>
    ∃ w : Int, 1 ≤ w ∧ w ≤ hi ∧ values k = input w) inner
