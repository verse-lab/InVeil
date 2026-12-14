import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences
import VeilChain
import ShrinkVCPremises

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

veil module DisruptorSPMC

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for Disruptor_SPMC (version 0).
-- Argument: a reader in Access reads slot wrap(readSeq r + 1) with readSeq r + 1 ≤ published;
-- the writer in Access writes slot wrap(published + 1) with published + 1 - size ≤ readSeq r
-- for every reader. The two indices differ by 1..size-1, so their slots differ (wrap_distinct).
-- TypeOk: every index 0..published names a written (non-null) slot, and written slots hold
-- non-negative values.

invariant [published_lower] (-1 : Int) ≤ published

invariant [readSeq_lower] ∀ r : reader, (-1 : Int) ≤ readSeq r

invariant [reader_access_bound] ∀ r : reader, pcR r = Access → readSeq r + (1 : Int) ≤ published

invariant [writer_window] ∀ (w : writer) (r : reader), pcW w = Access →
  published + (1 : Int) - size ≤ readSeq r

invariant [rbReaders_access] ∀ (i : slot) (r : reader), rbReaders i r →
  pcR r = Access ∧ i = wrap (readSeq r + (1 : Int))

invariant [rbWriters_access] ∀ (i : slot) (w : writer), rbWriters i w →
  pcW w = Access ∧ i = wrap (published + (1 : Int))

invariant [slot_written] ∀ k : Int, (0 : Int) ≤ k → k ≤ published → ¬ slotNull (wrap k)

invariant [writer_slot_written] ∀ w : writer, pcW w = Access →
  ¬ slotNull (wrap (published + (1 : Int)))

invariant [slot_value_nonneg] ∀ s : slot, ¬ slotNull s → (0 : Int) ≤ slotVal s

-- Modular-arithmetic fact about the slot lookup (assumptions only).
invariant [wrap_distinct] ∀ (a b : Int), a < b → b < a + size → wrap a ≠ wrap b

-- Some reader has the least read sequence (the readSeq values are bounded below).
-- It refutes BeginWrite's empty-choice guard disjunct.
invariant [min_exists] ∃ r : reader, ∀ r2 : reader, readSeq r ≤ readSeq r2

derive [wrap_distinct] from []

derive [min_exists] from [readSeq_lower]

derive [NoDataRaces] from [rbReaders_access, rbWriters_access, reader_access_bound, writer_window, wrap_distinct]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem min_exists_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorSPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorSPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorSPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorSPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorSPMCObservation) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorSPMCObservation) (@_root_.DisruptorSPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorSPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorSPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@readSeq_lower ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
            slot_inhabited (List DisruptorSPMCObservation) (@_root_.DisruptorSPMC.proof_inst.history_dec_eq)
            (@_root_.DisruptorSPMC.proof_inst.history_inhabited)
            (@_root_.DisruptorSPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@min_exists ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
            slot_inhabited (List DisruptorSPMCObservation) (@_root_.DisruptorSPMC.proof_inst.history_dec_eq)
            (@_root_.DisruptorSPMC.proof_inst.history_inhabited)
            (@_root_.DisruptorSPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [readSeq_lower]
  obtain ⟨z, ⟨r, hr⟩, hz⟩ := Int.exists_least_of_bdd (P := fun z => ∃ r, st.readSeq r = z) ⟨-1, fun z ⟨r, hr⟩ => hr ▸ h_readSeq_lower r⟩ ⟨_, default, rfl⟩
  exact ⟨r, fun r2 => hr ▸ hz _ ⟨r2, rfl⟩⟩
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/disruptor-spmc-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DisruptorSPMC
