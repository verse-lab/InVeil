/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

structure DataMessage (α : Type) where
  value : α
  bit : Bool
  deriving Inhabited

variable {value index : Type} [Inhabited value]
variable (senderBit receiverBit : Bool) (senderI receiverI : Nat)
variable (dataChan : List (DataMessage value)) (ackChan : List Bool)
variable (senderArray receiverArray : index → value) (Bot : value)

theorem split_ABPPhaseA :
  (senderBit = receiverBit →
    receiverI = senderI ∧
    (∀ i : Nat, i < dataChan.length → ∀ j : Nat, j < dataChan.length →
      i ≤ j → (dataChan[i]!).bit = senderBit → (dataChan[j]!).bit = senderBit) ∧
    (∀ i : Nat, i < ackChan.length → ackChan[i]! ≠ senderBit)) ↔
  ((senderBit = receiverBit → receiverI = senderI) ∧
   (senderBit = receiverBit →
    ∀ i : Nat, i < dataChan.length → ∀ j : Nat, j < dataChan.length →
      i ≤ j → (dataChan[i]!).bit = senderBit → (dataChan[j]!).bit = senderBit) ∧
   (senderBit = receiverBit → ∀ i : Nat, i < ackChan.length → ackChan[i]! ≠ senderBit)) := by
  grind

theorem split_ABPPhaseB :
  (senderBit ≠ receiverBit →
    receiverI = senderI + 1 ∧
    (∀ i : Nat, i < dataChan.length → (dataChan[i]!).bit = senderBit) ∧
    (∀ i : Nat, i < ackChan.length → ∀ j : Nat, j < ackChan.length →
      i ≤ j → ackChan[i]! = senderBit → ackChan[j]! = senderBit)) ↔
  ((senderBit ≠ receiverBit → receiverI = senderI + 1) ∧
   (senderBit ≠ receiverBit → ∀ i : Nat, i < dataChan.length → (dataChan[i]!).bit = senderBit) ∧
   (senderBit ≠ receiverBit →
    ∀ i : Nat, i < ackChan.length → ∀ j : Nat, j < ackChan.length →
      i ≤ j → ackChan[i]! = senderBit → ackChan[j]! = senderBit)) := by
  grind

/-! The model's `safety [ReceiverValuesFromSender]` (free variable `I`) follows from the given
clauses in one state, as the given-invariant gate requires a `derive` of it. -/
theorem given_implies_ReceiverValuesFromSender
    (h_ABPReceiverValues : ∀ j : index, receiverArray j ≠ Bot → receiverArray j = senderArray j)
    (I : index) :
    receiverArray I ≠ Bot → receiverArray I = senderArray I := by
  grind
