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

-- All nondecreasing sequences of length at most three over the two keys.
def finiteInputs : Vector (List Int) 10 :=
  #v[[], [0], [1], [0, 0], [0, 1], [1, 1],
   [0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 1, 1]]

abbrev InputId := Fin 10

def configuredTheory : Theory InputId (Fin 2) pcT_IndT where
  values n := decide (n = 0 ∨ n = 1)
  queryNumber q := q.val
  inputLength s := finiteInputs[s].length
  inputRead s i := if 1 ≤ i then finiteInputs[s].getD (i - 1).toNat (-1) else -1

theorem configuredAssumptions :
    Assumptions (ρ := Theory InputId (Fin 2) pcT_IndT)
      InputId (Fin 2) pcT_IndT configuredTheory := by
  refine ⟨?_, ?_⟩
  · intro n hn
    change decide (n = 0 ∨ n = 1) = true at hn
    rcases of_decide_eq_true hn with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro q r h
    exact Fin.ext (Int.ofNat.inj h)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory InputId (Fin 2) pcT_IndT)
      InputId (Fin 2) pcT_IndT configuredTheory) := ⟨configuredAssumptions⟩
