instance decidableBoundedNatForall (n : Nat) (pred : Nat → Prop) [DecidablePred pred] :
    Decidable (∀ i : Nat, i < n → pred i) :=
  decidable_of_iff (∀ i : Fin n, pred i.val)
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

def configuredTheory : Theory (Fin 3) colorT_IndT :=
  { numNodes := 3
    indexOf := Fin.val
    nodeAt := fun i => if h : i < 3 then ⟨i, h⟩ else 0 }

theorem executableAssumptions :
    Assumptions (ρ := Theory (Fin 3) colorT_IndT) (Fin 3) colorT_IndT configuredTheory := by
  simp [Assumptions, configuredTheory, readFrom, n_positive, index_range, index_section,
    index_retraction]
  intro i hi
  simp [hi]
