private def mask (bits : Nat) : Fin 8 := ⟨bits % 8, Nat.mod_lt _ (by decide)⟩

instance : TLA.FinSet (Fin 3) (Fin 8) where
  mem i s := s.val.testBit i.val
  empty := 0
  insert i s := mask (s.val ||| (1 <<< i.val))
  remove i s := mask (s.val - (s.val &&& (1 <<< i.val)))
  inter s t := mask (s.val &&& t.val)
  union s t := mask (s.val ||| t.val)
  diff s t := mask (s.val - (s.val &&& t.val))
  card s := ((List.finRange 3).filter (fun i => s.val.testBit i.val)).length

abbrev ConfiguredTheory := Theory (Fin 3) (Fin 8)

def configuredTheory : ConfiguredTheory where
  Ingredients := fun _ => true
  Offers s := s.val = 3 ∨ s.val = 5 ∨ s.val = 6
  numIngredients := 3
  ingredientIdx i := i.val
  chooseNone := 0

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 3) (Fin 8) configuredTheory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 3) (Fin 8) configuredTheory) :=
  ⟨configuredAssumptions⟩
