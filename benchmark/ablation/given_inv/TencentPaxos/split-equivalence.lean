import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

variable {participant message messageSet stateRow voteValue : Type} [TLA.FinSet message messageSet]
variable (msgs : messageSet) (rows : participant → stateRow) (mState : message → stateRow)
variable (mFrom : message → participant)
variable (rowBal rowVBal : stateRow → participant → Int) (rowVVal : stateRow → participant → voteValue)


theorem split_HLocS :
  (    ∀ x y : participant,
      (rowVBal (rows x) y ≤ rowBal (rows x) y ∧ rowBal (rows x) y ≤ rowBal (rows y) y ∧
        rowVBal (rows x) y ≤ rowVBal (rows y) y) ∧
      (∀ n : message, FinSet.mem n msgs →
        (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
        rowVBal (mState n) (mFrom n) ≤ rowVBal (rows x) y ∨ rowBal (rows x) y ≤ rowVBal (mState n) (mFrom n)) ∧
      (0 ≤ rowVBal (rows x) y →
        ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
          rowVBal (mState n) (mFrom n) = rowVBal (rows x) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (rows x) y)) ↔
  ((    ∀ x y : participant,
      rowVBal (rows x) y ≤ rowBal (rows x) y) ∧
  (    ∀ x y : participant,
      rowBal (rows x) y ≤ rowBal (rows y) y) ∧
  (    ∀ x y : participant,
      rowVBal (rows x) y ≤ rowVBal (rows y) y) ∧
  (    ∀ x y : participant,
      ∀ n : message, FinSet.mem n msgs →
        (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
        rowVBal (mState n) (mFrom n) ≤ rowVBal (rows x) y ∨ rowBal (rows x) y ≤ rowVBal (mState n) (mFrom n)) ∧
  (    ∀ x y : participant,
      0 ≤ rowVBal (rows x) y →
        ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
          rowVBal (mState n) (mFrom n) = rowVBal (rows x) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (rows x) y)) := by
  grind

theorem split_HLocM :
  (    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      (rowVBal (mState m) y ≤ rowBal (mState m) y ∧ rowBal (mState m) y ≤ rowBal (rows y) y ∧
        rowVBal (mState m) y ≤ rowVBal (rows y) y) ∧
      (∀ n : message, FinSet.mem n msgs →
        (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
        rowVBal (mState n) (mFrom n) ≤ rowVBal (mState m) y ∨ rowBal (mState m) y ≤ rowVBal (mState n) (mFrom n)) ∧
      (0 ≤ rowVBal (mState m) y →
        ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
          rowVBal (mState n) (mFrom n) = rowVBal (mState m) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (mState m) y)) ↔
  ((    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      rowVBal (mState m) y ≤ rowBal (mState m) y) ∧
  (    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      rowBal (mState m) y ≤ rowBal (rows y) y) ∧
  (    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      rowVBal (mState m) y ≤ rowVBal (rows y) y) ∧
  (    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      ∀ n : message, FinSet.mem n msgs →
        (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
        rowVBal (mState n) (mFrom n) ≤ rowVBal (mState m) y ∨ rowBal (mState m) y ≤ rowVBal (mState n) (mFrom n)) ∧
  (    ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
      0 ≤ rowVBal (mState m) y →
        ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
          rowVBal (mState n) (mFrom n) = rowVBal (mState m) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (mState m) y)) := by
  grind
