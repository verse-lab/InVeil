import VeilRefinement.Frontend

veil module IvySplitQueue

type index
immutable function indexValue : index → Int
immutable individual zeroIndex : index

relation begun : index → Bool
relation done : index → Bool
relation queue : index → Bool
individual firstq : index

#gen_state

assumption [indexNonnegative] ∀ i, 0 ≤ indexValue i
assumption [indexInjective] ∀ i j, indexValue i = indexValue j → i = j
assumption [indexZero] indexValue zeroIndex = 0
assumption [indexBound] ∀ i, indexValue i ≤ 2
assumption [indexRange] ∀ n : Fin 3, ∃ i, indexValue i = (n.val : Int)

ghost relation pending (i : index) := begun i ∧ ¬ done i

ghost relation firstUndone (i : index) :=
  pending i ∧ ∀ j, pending j → indexValue i ≤ indexValue j

after_init {
  begun I := false
  done I := false
  let q : (index → Bool) :| True
  queue I := q I
  firstq := zeroIndex
}

action Send (lt : index) (kind : Bool) {
  require ∀ i, begun i → indexValue i < indexValue lt
  begun lt := true
  queue lt := kind
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action Recv1 {
  let x : index :| firstUndone x ∧ queue x
  done x := true
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action Recv2 {
  let x : index :| firstUndone x ∧ ¬ queue x
  done x := true
  if ∃ i : index, pending i then
    let first : index :| firstUndone first
    firstq := first
}

action stutter {
  pure ()
}

temporal [WorkCompletion]
  (𝒲ℱ Recv1 ∧ 𝒲ℱ Recv2) →
    ∀ i : index, (⌜ begun i ⌝ ↝ ⌜ done i ⌝)

-- INVEIL_INVARIANTS
#gen_spec
-- TLC replaces Nat with 0..2 in this finite execution.
abbrev ConfiguredTheory := Theory (Fin 3)

def configuredTheory : ConfiguredTheory where
  indexValue i := i.val
  zeroIndex := 0

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 3) configuredTheory := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 3) configuredTheory) :=
  ⟨configuredAssumptions⟩

-- INVEIL_CHECK
#register_module
end IvySplitQueue
