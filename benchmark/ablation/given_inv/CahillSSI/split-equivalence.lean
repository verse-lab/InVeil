import VeilRefinement.TLA
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 2000000

variable {txn key event historySeq waitMap : Type} (history : historySeq) (waits : waitMap)
variable (holdingXLocks holdingSIREADlocks : txn → key → Prop) (inConflict outConflict : txn → Prop)
variable (active committed aborted : historySeq → txn → Prop) (writeKeys readKeys : historySeq → txn → key → Prop)
variable (chooseIndex : historySeq → event → Int) (beginEvent commitEvent : txn → event)


theorem split_CsLX :
  (    ∀ (t : txn) (k : key), holdingXLocks t k ↔ active history t ∧ writeKeys history t k) ↔
  ((    ∀ (t : txn) (k : key), holdingXLocks t k → active history t) ∧
  (    ∀ (t : txn) (k : key), holdingXLocks t k → writeKeys history t k) ∧
  (    ∀ (t : txn) (k : key), active history t → writeKeys history t k → holdingXLocks t k)) := by
  grind

theorem split_CsLS :
  (    ∀ (t : txn) (k : key), holdingSIREADlocks t k ↔ ¬ aborted history t ∧ readKeys history t k) ↔
  ((    ∀ (t : txn) (k : key), holdingSIREADlocks t k → ¬ aborted history t) ∧
  (    ∀ (t : txn) (k : key), holdingSIREADlocks t k → readKeys history t k) ∧
  (    ∀ (t : txn) (k : key), ¬ aborted history t → readKeys history t k → holdingSIREADlocks t k)) := by
  grind

theorem split_CsF1 :
  (    ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
      readKeys history r k → writeKeys history w k →
      (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
      (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
      outConflict r ∧ inConflict w) ↔
  ((    ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
      readKeys history r k → writeKeys history w k →
      (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
      (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
      outConflict r) ∧
  (    ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
      readKeys history r k → writeKeys history w k →
      (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
      (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
      inConflict w)) := by
  grind
