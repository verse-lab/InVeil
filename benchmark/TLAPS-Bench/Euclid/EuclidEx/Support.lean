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

theorem executableAssumptions :
    Assumptions (ρ := Theory pcT_IndT) pcT_IndT { bigM := 18, bigN := 12 } := by
  decide
