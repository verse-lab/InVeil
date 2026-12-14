def inputArray (i : Int) : Int := if i = 0 then 4 else if i = 1 then 1 else 7

def configuredTheory : Theory pcT_IndT := { bigN := 3, arr := inputArray }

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
    Assumptions (ρ := Theory pcT_IndT) pcT_IndT configuredTheory := by
  change 0 ≤ (3 : Int) ∧ ∀ k : Int, 0 ≤ k → k ≤ (3 : Int) - 1 → 0 ≤ inputArray k
  constructor
  · omega
  · intro k _ _
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [inputArray, h0, h1]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory pcT_IndT) pcT_IndT configuredTheory) :=
  ⟨executableAssumptions⟩
