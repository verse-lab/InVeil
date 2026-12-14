abbrev ConfiguredProc := Fin 2
abbrev ConfiguredProcSet := Fin 4

private def setMem (p : ConfiguredProc) (s : ConfiguredProcSet) : Bool :=
  s.val.testBit p.val

private def setOf (p : ConfiguredProc → Bool) : ConfiguredProcSet :=
  ⟨(if p 0 then 1 else 0) + (if p 1 then 2 else 0), by
    split <;> split <;> decide⟩

instance : FinSet ConfiguredProc ConfiguredProcSet where
  mem := setMem
  empty := 0
  insert p s := setOf fun q => q == p || setMem q s
  remove p s := setOf fun q => q != p && setMem q s
  inter s t := setOf fun q => setMem q s && setMem q t
  union s t := setOf fun q => setMem q s || setMem q t
  diff s t := setOf fun q => setMem q s && !setMem q t
  card s := ((List.finRange 2).filter (fun p => setMem p s)).length

abbrev ConfiguredTheory := Theory pcT_IndT ConfiguredProc ConfiguredProcSet

def configuredTheory : ConfiguredTheory where
  nProcs := 2
  procIndex := Fin.val

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) pcT_IndT ConfiguredProc ConfiguredProcSet configuredTheory := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  intro i hi
  change i < 2 at hi
  exact ⟨⟨i, hi⟩, rfl⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) pcT_IndT ConfiguredProc ConfiguredProcSet configuredTheory) :=
  ⟨configuredAssumptions⟩
