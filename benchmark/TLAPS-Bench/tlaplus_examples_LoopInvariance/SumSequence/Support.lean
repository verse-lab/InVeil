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

-- Every sequence of length at most three over {-1, 1}.
def finiteInputs : Vector (List Int) 15 :=
  #v[[], [-1], [1], [-1, -1], [-1, 1], [1, -1], [1, 1],
     [-1, -1, -1], [-1, -1, 1], [-1, 1, -1], [-1, 1, 1],
     [1, -1, -1], [1, -1, 1], [1, 1, -1], [1, 1, 1]]

abbrev InputId := Fin 15

def configuredTheory : Theory InputId pcT_IndT where
  values x := decide (x = -1 ∨ x = 1)
  inputLength s := finiteInputs[s].length
  inputRead s i := if 1 ≤ i then finiteInputs[s].getD (i - 1).toNat 0 else 0
  prefixTotal s k := (finiteInputs[s].take k).sum

theorem configuredAssumptions :
    Assumptions (ρ := Theory InputId pcT_IndT) InputId pcT_IndT configuredTheory := by
  constructor
  · intro s
    rfl
  · intro s k hk
    let xs := finiteInputs[s]
    change k < xs.length at hk
    have h₁ : (1 : Int) ≤ (k : Int) + 1 := by omega
    have h₂ : ((k : Int) + 1 - 1).toNat = k := by omega
    change (xs.take (k + 1)).sum = (xs.take k).sum +
      (if 1 ≤ (k : Int) + 1 then xs.getD ((k : Int) + 1 - 1).toNat 0 else 0)
    rw [List.take_succ_eq_append_getElem hk, List.sum_append, ite_eq_left h₁, h₂]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory InputId pcT_IndT) InputId pcT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩
