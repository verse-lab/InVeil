import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences

/-! Translation of `Disruptor_SPMCModel.tla`
    (with `Buffer == INSTANCE RingBuffer WITH Values <- Int`, from
    `Disruptor_SPMC/RingBuffer.tla`) and of `TypeOk` / `NoDataRaces` from
    `Disruptor_SPMCDefs.tla`, asserted by `Disruptor_SPMC.tla`.

    The encoding is the one of ../Disruptor_MPMC/Disruptor_MPMC.lean:
    * `Writers` and `Readers` are disjoint sorts; `pc` is split into `pcW`
      and `pcR`. `ExactlyOneWriter` becomes "the `writer` sort is a
      singleton".
    * The ring buffer is indexed by the slots in 0..Size-1. The wrapped
      slot lookup uses the source's modulo index.
    * `consumed` holds one append-only sequence of tagged values per reader.
    * `read` is renamed `readSeq`. -/
veil module DisruptorSPMCConcrete

@[veil_decl] structure DisruptorSPMCObservation where
  value : Int
  isNull : Bool

type writer
type reader
type slot
type history
instantiate observations : TLA.TSeq DisruptorSPMCObservation history
open TLA

enum pcT = {Access, Advance}

immutable individual size : Int
immutable function slotIndex : slot → Int
immutable function wrap : Int → slot

-- `ringbuffer`
function slotVal : slot → Int
relation slotNull : slot → Bool
relation rbReaders : slot → reader → Bool
relation rbWriters : slot → writer → Bool

individual published : Int
function readSeq : reader → Int
function pcW : writer → pcT
function pcR : reader → pcT

-- `consumed`
function consumed : reader → history

#gen_state
prove_on_instantiation { history := List DisruptorSPMCObservation }

-- `ASSUME ExactlyOneWriter == IsFiniteSet(Writers) /\ Cardinality(Writers) = 1`
assumption [exactly_one_writer] ∃ w : writer, ∀ w' : writer, w' = w
-- `ASSUME AtLeastOneReader`, `SizeIsPositive`
-- (`WritersReadersDisjoint` and `NullNotAValue` are carried by the sorts).
assumption [at_least_one_reader] ∃ r : reader, r = r
assumption [size_positive] size ≥ (1 : Int)
-- Exactly the indices in 0..Size-1, with a total wrapping lookup.
assumption [slot_in_domain] ∀ s, 0 ≤ slotIndex s ∧ slotIndex s < size
assumption [wrap_index] ∀ i, slotIndex (wrap i) = i % size
assumption [slot_identity] ∀ s t, slotIndex s = slotIndex t → s = t

assumption [seq_length_nonneg] ∀ (s : history), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : history) = 0
assumption [seq_extensional] ∀ (s t : history), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : history) v, TSeq.len (TSeq.append s v) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : history) v (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s v) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : history) v, TSeq.nth (TSeq.append s v) (TSeq.len s + 1) = v

after_init {
  -- `Buffer!Init`
  slotVal I := (0 : Int)
  slotNull I := true
  rbReaders I R := false
  rbWriters I WR := false
  published := (-1 : Int)
  readSeq R := (-1 : Int)
  consumed R := TSeq.empty
  pcW WR := Advance
  pcR R := Advance
}

-- `\E w \in Writers : BeginWrite(w)`
action BeginWrite (w : writer) {
  let nxt := published + (1 : Int)
  let index := wrap nxt
  -- When MinReadSequence exists, its comparison is equivalent to a
  -- comparison with every reader. The empty-choice case admits the guard
  -- under the port's unspecified-CHOOSE convention.
  require (∀ r : reader, nxt - size ≤ readSeq r) ∨
    ¬ (∃ r : reader, ∀ other : reader, readSeq r ≤ readSeq other)
  -- `Transition(w, Advance, Access)`
  require pcW w = Advance
  pcW w := Access
  -- `Buffer!Write(index, w, nxt)`
  rbWriters index w := true
  slotVal index := nxt
  slotNull index := false
}

-- `\E w \in Writers : EndWrite(w)`
action EndWrite (w : writer) {
  let nxt := published + (1 : Int)
  let index := wrap nxt
  require pcW w = Access
  pcW w := Advance
  -- `Buffer!EndWrite(index, w)`
  rbWriters index w := false
  published := nxt
}

-- `\E r \in Readers : BeginRead(r)`
action BeginRead (r : reader) {
  let nxt := readSeq r + (1 : Int)
  let index := wrap nxt
  require published ≥ nxt
  require pcR r = Advance
  pcR r := Access
  -- `Buffer!BeginRead(index, r)`
  rbReaders index r := true
  -- `consumed[r] := Append(@, Buffer!Read(index))`
  consumed r := TSeq.append (consumed r) { value := slotVal index, isNull := slotNull index }
}

-- `\E r \in Readers : EndRead(r)`
action EndRead (r : reader) {
  let nxt := readSeq r + (1 : Int)
  let index := wrap nxt
  require pcR r = Access
  pcR r := Advance
  -- `Buffer!EndRead(index, r)`
  rbReaders index r := false
  readSeq r := nxt
}

-- `TypeOk`, restricted to the one conjunct the sorts do not enforce:
-- `consumed \in [Readers -> Seq(Nat)]`.
safety [TypeOk]
  ∀ r : reader, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (consumed r) →
    ¬ (TSeq.nth (consumed r) k).isNull ∧ (TSeq.nth (consumed r) k).value ≥ (0 : Int)

-- `NoDataRaces == Buffer!NoDataRaces`
safety [NoDataRaces]
  ∀ i : slot,
    ((∀ r : reader, ¬ rbReaders i r) ∨ (∀ w : writer, ¬ rbWriters i w)) ∧
    (∀ w1 w2 : writer, rbWriters i w1 ∧ rbWriters i w2 → w1 = w2)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DisruptorSPMCConcrete
