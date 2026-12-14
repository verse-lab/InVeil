abbrev PendingCounts := Int × Int

private def countAt (counts : PendingCounts) (i : Fin 2) : Int :=
  if i = 0 then counts.1 else counts.2

private def replaceCount (counts : PendingCounts) (i : Fin 2) (v : Int) : PendingCounts :=
  if i = 0 then (v, counts.2) else (counts.1, v)

def configuredTheory : Theory (Fin 2) PendingCounts colorT_IndT where
  numNodes := 2
  indexOf := Fin.val
  nodeAt i := if h : i < 2 then ⟨i, h⟩ else 0
  noPending := (0, 0)
  pendingAt := countAt
  setPending := replaceCount
  pendingTotal counts := counts.1 + counts.2

theorem configuredAssumptions :
    Assumptions (ρ := Theory (Fin 2) PendingCounts colorT_IndT)
      (Fin 2) PendingCounts colorT_IndT configuredTheory := by
  refine ⟨by decide, fun i => i.isLt, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro i h
    change (if hi : i < 2 then (⟨i, hi⟩ : Fin 2) else 0).val = i
    simp [h]
  · intro i
    apply Fin.ext
    change (if h : i.val < 2 then (⟨i.val, h⟩ : Fin 2) else 0).val = i.val
    simp [i.isLt]
  · intro p q h
    exact Prod.ext (by simpa [configuredTheory, countAt] using h 0)
      (by simpa [configuredTheory, countAt] using h 1)
  · intro i
    change countAt (0, 0) i = 0
    simp [countAt]
  · intro p i j v
    change countAt (replaceCount p i v) j = if j = i then v else countAt p j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0 <;> simp [countAt, replaceCount, hj]
    · by_cases hj : j = 0
      · subst j
        simp [countAt, replaceCount, hi, Ne.symm hi]
      · have eq : j = i := by
          apply Fin.ext
          have hiVal : i.val ≠ 0 := fun h => hi (Fin.ext h)
          have hjVal : j.val ≠ 0 := fun h => hj (Fin.ext h)
          omega
        subst j
        simp [countAt, replaceCount, hi]
  · intro p i v
    change (replaceCount p i v).1 + (replaceCount p i v).2 = p.1 + p.2 + v - countAt p i
    by_cases hi : i = 0 <;> simp [replaceCount, countAt, hi] <;> omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := Theory (Fin 2) PendingCounts colorT_IndT)
      (Fin 2) PendingCounts colorT_IndT configuredTheory) :=
  ⟨configuredAssumptions⟩
