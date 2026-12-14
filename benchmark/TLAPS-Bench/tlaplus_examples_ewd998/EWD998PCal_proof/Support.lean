abbrev TokenBag := List (Fin 2 × Int × colorT_IndT)

def configuredTheory : Theory (Fin 2) TokenBag colorT_IndT where
  numNodes := 2
  indexOf := Fin.val
  nodeAt i := if h : i < 2 then ⟨i, h⟩ else 0
  bagSize := List.length
  bagNode b i := (b[i]?.getD (0, 0, .black)).1
  bagCharge b i := (b[i]?.getD (0, 0, .black)).2.1
  bagColor b i := (b[i]?.getD (0, 0, .black)).2.2
  emptyBag := []
  bagInsert b n q c := (n, q, c) :: b
  bagErase := List.eraseIdx

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 2) TokenBag colorT_IndT)
      (Fin 2) TokenBag colorT_IndT configuredTheory := by
  refine ⟨by decide, fun i => i.isLt, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    change (if hi : i < 2 then (⟨i, hi⟩ : Fin 2) else 0).val = i
    simp [h]
  · intro i
    apply Fin.ext
    change (if h : i.val < 2 then (⟨i.val, h⟩ : Fin 2) else 0).val = i.val
    simp [i.isLt]
  · intro b n q c
    rfl
  · intro b n q c
    exact ⟨rfl, rfl, rfl⟩
  · intro b n q c i _
    exact ⟨rfl, rfl, rfl⟩
  · intro b i h
    change i < b.length at h
    change (b.eraseIdx i).length + 1 = b.length
    rw [List.length_eraseIdx_of_lt h]
    omega
  · intro b i j _ _
    by_cases before : j < i <;> simp [List.getElem?_eraseIdx, before]

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 2) TokenBag colorT_IndT)
      (Fin 2) TokenBag colorT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩

instance (size : Nat) (enabled : Nat → Prop) [DecidablePred enabled] :
    MultiExtractor.Candidates (fun i : Nat => i < size ∧ enabled i) where
  find _ := (List.range size).filter fun i => decide (enabled i)
  find_iff := by intro i; simp

/-- Replacing a selected token changes each bag multiplicity by removing
    one copy of the old key and adding one copy of the new key. -/
theorem tokenMoveMultiplicity {α : Type} [DecidableEq α] (b : List α)
    (i : Nat) (valid : i < b.length) (new key : α) :
    ((new :: b.eraseIdx i).countP (fun token => decide (token = key)) : Int) =
      (b.countP (fun token => decide (token = key)) : Int) -
        (if b[i] = key then 1 else 0) + (if new = key then 1 else 0) := by
  have restore (bag : List α) (j : Nat) (inBounds : j < bag.length) :
      (bag[j] :: bag.eraseIdx j).Perm bag := by
    induction bag generalizing j with
    | nil => simp at inBounds
    | cons head rest ih =>
        cases j with
        | zero => exact .refl _
        | succ j =>
            have inRest : j < rest.length := by simpa using inBounds
            change (rest[j] :: head :: rest.eraseIdx j).Perm (head :: rest)
            exact (List.Perm.swap head rest[j] _).trans ((ih j inRest).cons head)
  have old := (restore b i valid).countP_eq (fun token => decide (token = key))
  by_cases selected : b[i] = key <;> by_cases inserted : new = key <;>
    simp [selected, inserted] at old ⊢ <;> omega
