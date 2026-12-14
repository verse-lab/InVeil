abbrev ConfiguredTheory := Theory pcT_IndT (Fin 2) (Fin 4)

def configuredTheory : ConfiguredTheory where
  nProcs := 2
  procId p := (p.val : Int) + 1
  ticketValue t := t.val
  zeroTicket := 0
  firstProc := 0
  boundTickets := true
  maxTicket := 3

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) pcT_IndT (Fin 2) (Fin 4) configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · intro i hmin hmax
    change i ≤ 2 at hmax
    refine ⟨⟨(i - 1).toNat, by omega⟩, ?_⟩
    change ((i - 1).toNat : Int) + 1 = i
    omega
  · intro i hi hbound
    change (¬ true = true ∨ i ≤ 3) at hbound
    have hmax : i ≤ 3 := by simpa using hbound
    exact ⟨⟨i.toNat, by omega⟩, by change (i.toNat : Int) = i; omega⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) pcT_IndT (Fin 2) (Fin 4) configuredTheory) :=
  ⟨configuredAssumptions⟩
