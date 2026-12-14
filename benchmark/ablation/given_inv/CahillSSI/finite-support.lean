namespace GivenIndexChecks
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

end GivenIndexChecks

instance (p : (Fin 3 → Bool) → Prop) [DecidablePred p] : Decidable (∀ f : Fin 3 → Bool, p f) :=
  Fintype.decidableForallFintype
