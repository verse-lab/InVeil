invariant [HType]
  ∀ m : message, FinSet.mem m msgs → ¬ FinSet.mem (mFrom m) (mTo m)

-- HLocS, split: each clause below is one conjunct of the source clause.
invariant [HLocS_vbal_bal]
  ∀ x y : participant,
    rowVBal (rows x) y ≤ rowBal (rows x) y

invariant [HLocS_bal_own]
  ∀ x y : participant,
    rowBal (rows x) y ≤ rowBal (rows y) y

invariant [HLocS_vbal_own]
  ∀ x y : participant,
    rowVBal (rows x) y ≤ rowVBal (rows y) y

invariant [HLocS_gap]
  ∀ x y : participant,
    ∀ n : message, FinSet.mem n msgs →
      (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
      rowVBal (mState n) (mFrom n) ≤ rowVBal (rows x) y ∨ rowBal (rows x) y ≤ rowVBal (mState n) (mFrom n)

invariant [HLocS_wit]
  ∀ x y : participant,
    0 ≤ rowVBal (rows x) y →
      ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
        rowVBal (mState n) (mFrom n) = rowVBal (rows x) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (rows x) y

-- HLocM, split: each clause below is one conjunct of the source clause.
invariant [HLocM_vbal_bal]
  ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
    rowVBal (mState m) y ≤ rowBal (mState m) y

invariant [HLocM_bal_own]
  ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
    rowBal (mState m) y ≤ rowBal (rows y) y

invariant [HLocM_vbal_own]
  ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
    rowVBal (mState m) y ≤ rowVBal (rows y) y

invariant [HLocM_gap]
  ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
    ∀ n : message, FinSet.mem n msgs →
      (mFrom n = y ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
      rowVBal (mState n) (mFrom n) ≤ rowVBal (mState m) y ∨ rowBal (mState m) y ≤ rowVBal (mState n) (mFrom n)

invariant [HLocM_wit]
  ∀ m : message, FinSet.mem m msgs → ∀ y : participant,
    0 ≤ rowVBal (mState m) y →
      ∃ n : message, FinSet.mem n msgs ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
        rowVBal (mState n) (mFrom n) = rowVBal (mState m) y ∧ rowVVal (mState n) (mFrom n) = rowVVal (mState m) y

invariant [HOneVal]
  ∀ m1 m2 : message, FinSet.mem m1 msgs → FinSet.mem m2 msgs →
    (rowBal (mState m1) (mFrom m1) = rowVBal (mState m1) (mFrom m1) ∧
      rowBal (mState m2) (mFrom m2) = rowVBal (mState m2) (mFrom m2) ∧
      rowVBal (mState m1) (mFrom m1) = rowVBal (mState m2) (mFrom m2) ∧
      0 ≤ rowVBal (mState m1) (mFrom m1)) →
    rowVVal (mState m1) (mFrom m1) = rowVVal (mState m2) (mFrom m2)

invariant [HSafe]
  ∀ m : message, FinSet.mem m msgs → rowBal (mState m) (mFrom m) = rowVBal (mState m) (mFrom m) →
    ∀ c : Int, 0 ≤ c → c ≤ rowVBal (mState m) (mFrom m) - 1 →
      ∃ Q : participantSet, IsQuorum Q ∧ ∀ a : participant, FinSet.mem a Q →
        (∃ n : message, FinSet.mem n msgs ∧ mFrom n = a ∧
          rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n) ∧
          rowVBal (mState n) (mFrom n) = c ∧ rowVVal (mState n) (mFrom n) = rowVVal (mState m) (mFrom m)) ∨
        (c < rowBal (rows a) a ∧
          ∀ n : message, FinSet.mem n msgs →
            (mFrom n = a ∧ rowBal (mState n) (mFrom n) = rowVBal (mState n) (mFrom n)) →
            rowVBal (mState n) (mFrom n) ≠ c)
