abbrev Bitset := OrdList Int

instance : TLA.FinSet Int Bitset := TLA.FinSet.ofLawfulTSet
instance : TLA.FinSetMembers Int Bitset := TLA.FinSetMembers.ofLawfulTSet

abbrev configuredTheory : Theory (Fin 3) Bitset pcT_IndT where
  bigN := 3
  procIndex p := (p.val : Int)
  previous p := ⟨(((p.val : Int) - 1) % 3).toNat, by omega⟩

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 3) Bitset pcT_IndT) (Fin 3) Bitset pcT_IndT configuredTheory := by
  have law : TLA.LawfulFinSet Int Bitset := TLA.FinSet.ofLawfulTSet_lawful
  refine ⟨by decide, ?_, ?_, ?_, ?_, law.mem_empty, law.mem_insert, law.ext⟩
  · intro p
    change 0 ≤ (p.val : Int) ∧ (p.val : Int) < 3
    exact ⟨by omega, by exact_mod_cast p.isLt⟩
  · intro p q heq
    change (p.val : Int) = (q.val : Int) at heq
    apply Fin.ext
    exact_mod_cast heq
  · intro i hlo hhi
    refine ⟨⟨i.toNat, by omega⟩, Int.toNat_of_nonneg hlo⟩
  · intro p
    change (((((p.val : Int) - 1) % 3).toNat : Nat) : Int) = _
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 3) Bitset pcT_IndT) (Fin 3) Bitset pcT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩

instance (s : Bitset) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ v : Int, FinSet.mem v s = true → p v) :=
  decidable_of_iff (∀ v ∈ TSet.toList s, p v) (by
    simp [← TSet.toList_contains_iff]; exact Iff.rfl)

instance (s : Bitset) :
    Decidable (∃ v : Int, FinSet.mem v s = true) :=
  decidable_of_iff (∃ v ∈ TSet.toList s, True) (by
    simp [← TSet.toList_contains_iff]; exact Iff.rfl)
