-- All nonempty binary sequences through length three, in length order.
def finiteInputs : Vector (List Int) 14 := #v[
     [0], [1], [0, 0], [0, 1], [1, 0], [1, 1],
     [0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
     [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

abbrev InputId := Fin 14
abbrev Position := Fin 3

def configuredTheory : Theory InputId Position pcT_IndT where
  values x := decide (x = 0 ∨ x = 1)
  inputLength s := finiteInputs[s].length
  inputRead s k := finiteInputs[s].getD k 0
  prefixCount s v k := (finiteInputs[s].take k).count v
  position i := i.val

private theorem inputLengths : ∀ s : InputId, finiteInputs[s].length ≤ 3 := by
  decide

theorem configuredAssumptions :
    Assumptions (ρ := Theory InputId Position pcT_IndT)
      InputId Position pcT_IndT configuredTheory := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro s k within
    change k < finiteInputs[s].length at within
    exact ⟨⟨k, Nat.lt_of_lt_of_le within (inputLengths s)⟩, rfl⟩
  · intro s v
    rfl
  · intro s v k hk
    let xs := finiteInputs[s]
    change k < xs.length at hk
    change (xs.take (k + 1)).count v =
      (xs.take k).count v + (if xs.getD k 0 = v then 1 else 0)
    rw [List.take_succ_eq_append_getElem hk, List.count_append]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    by_cases equal : xs[k] = v
    · simp [equal]
    · simp [equal]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory InputId Position pcT_IndT)
      InputId Position pcT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩
