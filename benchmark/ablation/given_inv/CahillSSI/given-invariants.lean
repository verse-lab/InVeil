invariant [CsInj]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len history →
    TSeq.nth history i = TSeq.nth history j → i = j

invariant [CsBegFirst]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history →
    ∃ j : Int, 1 ≤ j ∧ j ≤ i ∧ TSeq.nth history j = beginEvent (eventTxn (TSeq.nth history i))

invariant [CsTermLast]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len history →
    (eventKind (TSeq.nth history i) = ecommit ∨ eventKind (TSeq.nth history i) = eabort) →
    eventTxn (TSeq.nth history j) = eventTxn (TSeq.nth history i) → j ≤ i

-- CsLX, split: each clause below is one conjunct of the source clause (↔ as two implications).
invariant [CsLX_active]
  ∀ (t : txn) (k : key), holdingXLocks t k → active history t

invariant [CsLX_write]
  ∀ (t : txn) (k : key), holdingXLocks t k → writeKeys history t k

invariant [CsLX_hold]
  ∀ (t : txn) (k : key), active history t → writeKeys history t k → holdingXLocks t k

invariant [CsLW]
  ∀ t : txn, hasWait waits t → active history t

-- CsLS, split: each clause below is one conjunct of the source clause (↔ as two implications).
invariant [CsLS_live]
  ∀ (t : txn) (k : key), holdingSIREADlocks t k → ¬ aborted history t

invariant [CsLS_read]
  ∀ (t : txn) (k : key), holdingSIREADlocks t k → readKeys history t k

invariant [CsLS_hold]
  ∀ (t : txn) (k : key), ¬ aborted history t → readKeys history t k → holdingSIREADlocks t k

invariant [CsLF]
  ∀ (t c : txn), committed history c → hasWait waits t → writeKeys history c (waitKey waits t) →
    chooseIndex history (commitEvent c) < chooseIndex history (beginEvent t)

invariant [CsF0]
  ∀ (a b : txn) (k : key), a ≠ b → ¬ aborted history a → ¬ aborted history b →
    writeKeys history a k → writeKeys history b k →
    (committed history a ∧ chooseIndex history (commitEvent a) < chooseIndex history (beginEvent b)) ∨
    (committed history b ∧ chooseIndex history (commitEvent b) < chooseIndex history (beginEvent a))

-- CsF1, split: each clause below is one conjunct of the source clause.
invariant [CsF1_out]
  ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
    readKeys history r k → writeKeys history w k →
    (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
    (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
    outConflict r

invariant [CsF1_in]
  ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
    readKeys history r k → writeKeys history w k →
    (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
    (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
    inConflict w

invariant [CsF2]
  ∀ t : txn, committed history t → ¬ (inConflict t ∧ outConflict t)

invariant [CsDL]
  ∀ S : txn → Bool, (∃ t : txn, S t = true) →
    ∃ t : txn, S t = true ∧ ∀ u : txn, S u = true → ¬ (hasWait waits t ∧ holdingXLocks u (waitKey waits t))
