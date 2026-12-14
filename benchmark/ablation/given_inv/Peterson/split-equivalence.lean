/-! The source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalence is propositional, so it
holds for every model. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive proc | Proc0 | Proc1
  deriving DecidableEq
open proc

inductive pcT | PcA0 | PcA1 | PcA2 | PcA3a | PcA3b | PcCs | PcA4
open pcT

variable (flag : proc → Prop) (turn : proc) (pc : proc → pcT)

theorem split_PtInv :
  (∀ i : proc,
    (flag i ↔ (pc i = PcA2 ∨ pc i = PcA3a ∨ pc i = PcA3b ∨ pc i = PcCs ∨ pc i = PcA4)) ∧
    ((pc i = PcCs ∨ pc i = PcA4) →
      ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4) ∧
      ((pc (if i = Proc0 then Proc1 else Proc0) = PcA3a ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA3b) →
        turn = i))) ↔
  ((∀ i : proc, flag i ↔ (pc i = PcA2 ∨ pc i = PcA3a ∨ pc i = PcA3b ∨ pc i = PcCs ∨ pc i = PcA4)) ∧
   (∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
      ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4)) ∧
   (∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
      (pc (if i = Proc0 then Proc1 else Proc0) = PcA3a ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA3b) →
      turn = i)) := by
  grind

/-! The model's `safety [MutualExclusion]` follows from the given clauses in one state, as the
given-invariant gate requires a `derive` of it. -/
theorem given_implies_MutualExclusion
    (h_PtInv_excl : ∀ i : proc, (pc i = PcCs ∨ pc i = PcA4) →
      ¬ (pc (if i = Proc0 then Proc1 else Proc0) = PcCs ∨ pc (if i = Proc0 then Proc1 else Proc0) = PcA4)) :
    ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs) := by
  grind
