-- Spliced after #gen_spec in libomp.
abbrev configuredSorts (threads tasks : Type) [Ord tasks] : Instantiation :=
  { thread := threads, task := tasks, sval := Option Bool, taskSet := OrdList tasks }

instance libompExecutableTaskSet (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

-- Check precisely the source interval while leaving the symbolic law over Int.
local instance boundedIntForall (limit : Int) (p : Int → Prop) [∀ i, Decidable (p i)] :
    Decidable (∀ i : Int, 0 ≤ i → i < limit → p i) :=
  decidable_of_iff ((List.range limit.toNat).all fun i => decide (p i)) (by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h i hlo hhi
      have hlt : i.toNat < limit.toNat := by omega
      simpa [Int.toNat_of_nonneg hlo] using h i.toNat hlt
    · intro h i hi
      exact h i (by omega) (by omega))

abbrev configuredTheory {threads tasks : Nat} [NeZero threads] [NeZero tasks] :
    Theory (Fin threads) (Fin tasks) (Option Bool) (OrdList (Fin tasks))
      pcT_IndT threadStateT_IndT taskPhaseT_IndT :=
  { primary := 0
    maxBarriers := 0
    numThreads := threads
    threadIdx := fun t => t.val
    numTasks := tasks
    taskIdx := fun t => t.val
    slot0 := some false
    slot1 := some true
    nilSlot := none
    oneMinus := Option.map Bool.not
    -- TLC's bounded CHOOSE takes the first eligible task in set order.
    parentChoice := fun candidates => candidates.val.head?.getD 0
    -- These out-of-domain reads are unreachable in the recorded configurations.
    unfinishedZeroOutside := fun _ _ _ => false
    activeOutside := fun _ _ _ => false }

theorem configuredAssumptions (threads tasks : Nat) [NeZero threads] [NeZero tasks]
    (barriers : Int) (nonnegative : 0 ≤ barriers) :
    Assumptions (ρ := Theory (Fin threads) (Fin tasks) (Option Bool) (OrdList (Fin tasks))
      pcT_IndT threadStateT_IndT taskPhaseT_IndT)
      (Fin threads) (Fin tasks) (Option Bool) (OrdList (Fin tasks))
      pcT_IndT threadStateT_IndT taskPhaseT_IndT
      { configuredTheory with maxBarriers := barriers } := by
  have threadsPositive : 0 < threads := Nat.pos_of_ne_zero (NeZero.ne threads)
  have laws : TLA.LawfulFinSet (Fin tasks) (OrdList (Fin tasks)) :=
    TLA.FinSet.ofLawfulTSet_lawful
  refine ⟨nonnegative, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩,
    laws.mem_empty, laws.mem_insert,
    fun s t h => laws.ext s t fun x => Bool.eq_iff_iff.mpr (h x), ?_⟩
  · change 1 ≤ (threads : Int)
    omega
  · intro t
    change 0 ≤ (t.val : Int) ∧ (t.val : Int) < (threads : Int)
    have := t.isLt
    omega
  · intro t u h
    apply Fin.ext
    change (t.val : Int) = (u.val : Int) at h
    omega
  · intro i hlo hhi
    change i < (threads : Int) at hhi
    refine ⟨⟨i.toNat, by omega⟩, ?_⟩
    change (i.toNat : Int) = i
    omega
  · intro t
    change 0 ≤ (t.val : Int) ∧ (t.val : Int) < (tasks : Int)
    have := t.isLt
    omega
  · intro t u h
    apply Fin.ext
    change (t.val : Int) = (u.val : Int) at h
    omega
  · change some false ≠ some true
    decide
  · change (none : Option Bool) ≠ some false
    decide
  · intro s nonempty
    obtain ⟨t, ht⟩ := nonempty
    change OrdList.sortedContains t s.val = true at ht
    have tmem := (OrdList.sortedContains_iff _ _ s.property).mp ht
    change OrdList.sortedContains (s.val.head?.getD 0) s.val = true
    rw [OrdList.sortedContains_iff _ _ s.property]
    cases h : s.val with
    | nil => simp [h] at tmem
    | cons head rest => simp
