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

/-! Translation of `Disruptor_MPMCModel.tla`
    (with `Buffer == INSTANCE RingBuffer WITH Values <- Int`, from
    `Disruptor_MPMC/RingBuffer.tla`) and of `TypeOk` / `NoDataRaces` from
    `Disruptor_MPMCDefs.tla`, asserted by `Disruptor_MPMC.tla`.

    * `Writers` and `Readers` are disjoint (`WritersReadersDisjoint`), so they
      are two sorts and `pc \in [Writers \cup Readers -> ...]` is split into
      `pcW` and `pcR`.
    * The ring buffer is indexed by the slots in 0..Size-1. The wrapped
      slot lookup uses the source's modulo index.
    * `consumed` holds one append-only sequence of tagged values per reader.
    * `read` is renamed `readSeq`. -/

veil module DisruptorMPMC

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

@[veil_decl] structure DisruptorMPMCObservation where
  value : Int
  isNull : Bool

type writer
type reader
type slot
type history
instantiate observations : TLA.TSeq DisruptorMPMCObservation history
open TLA

enum pcT = {Access, Advance}

immutable individual size : Int
immutable function slotIndex : slot → Int
immutable function wrap : Int → slot
-- Comparisons of the fixed result of an unsatisfied TLA+ CHOOSE.
immutable relation failedMinimumAtLeast : Int → Bool

-- `ringbuffer`
function slotVal : slot → Int
relation slotNull : slot → Bool
relation rbReaders : slot → reader → Bool
relation rbWriters : slot → writer → Bool

individual nextSequence : Int
function claimedSequence : writer → Int
relation published : slot → Bool
function readSeq : reader → Int
function pcW : writer → pcT
function pcR : reader → pcT

-- `consumed`
function consumed : reader → history

#gen_state
prove_on_instantiation { history := List DisruptorMPMCObservation }

-- `ASSUME AtLeastOneWriter`, `AtLeastOneReader`, `SizeIsPositive`
-- (`WritersReadersDisjoint` and `NullNotAValue` are carried by the sorts).
assumption [at_least_one_writer] ∃ w : writer, w = w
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
  nextSequence := (0 : Int)
  claimedSequence WR := (-1 : Int)
  published I := false
  readSeq R := (-1 : Int)
  consumed R := TSeq.empty
  pcW WR := Advance
  pcR R := Advance
}

-- `\E w \in Writers : BeginWrite(w)`
action BeginWrite (w : writer) {
  let sq := nextSequence
  let index := wrap sq
  -- With a minimum the comparison is equivalent to comparing every reader.
  -- Without a minimum the same undefined CHOOSE is used in each state.
  require (∃ r : reader, sq - size ≤ readSeq r ∧
      ∀ other : reader, readSeq r ≤ readSeq other) ∨
    (¬ (∃ r : reader, ∀ other : reader, readSeq r ≤ readSeq other) ∧
      failedMinimumAtLeast (sq - size))
  -- `Transition(w, Advance, Access)`
  require pcW w = Advance
  pcW w := Access
  claimedSequence w := sq
  nextSequence := sq + (1 : Int)
  -- `Buffer!Write(index, w, sq)`
  rbWriters index w := true
  slotVal index := sq
  slotNull index := false
}

-- `\E w \in Writers : EndWrite(w)`
action EndWrite (w : writer) {
  let sq := claimedSequence w
  let index := wrap sq
  require pcW w = Access
  pcW w := Advance
  -- `Buffer!EndWrite(index, w)`
  rbWriters index w := false
  -- `Publish(sq)`: `published[index] := Xor(TRUE, @)`, i.e. `TRUE = ~@`
  published index := ¬ published index
}

-- `\E r \in Readers : BeginRead(r)`
action BeginRead (r : reader) {
  let nxt := readSeq r + (1 : Int)
  let index := wrap nxt
  -- `IsPublished(nxt)`
  require (published index = true) ↔ ((nxt / size) % (2 : Int) = (0 : Int))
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

-- `TypeOk`, restricted to the conjuncts the sorts do not enforce:
-- `next_sequence \in Nat` and `consumed \in [Readers -> Seq(Nat)]`.
safety [TypeOk]
  nextSequence ≥ (0 : Int) ∧
  (∀ r : reader, ∀ k : Int, 1 ≤ k → k ≤ TSeq.len (consumed r) →
    ¬ (TSeq.nth (consumed r) k).isNull ∧ (TSeq.nth (consumed r) k).value ≥ (0 : Int))

-- `NoDataRaces == Buffer!NoDataRaces`
safety [NoDataRaces]
  ∀ i : slot,
    ((∀ r : reader, ¬ rbReaders i r) ∨ (∀ w : writer, ¬ rbWriters i w)) ∧
    (∀ w1 w2 : writer, rbWriters i w1 ∧ rbWriters i w2 → w1 = w2)

-- The build's draft invariant
-- Draft invariant for DisruptorMPMCConcrete (version 0).
-- Sequence-level view: writers in Access hold one of the last `size` claims;
-- readers lag at most `size` behind and never pass an unpublished claim;
-- `published` is a per-slot parity bit of the last published round.

-- ===== global counter =====
invariant [next_nonneg] nextSequence ≥ (0 : Int)

-- ===== writers =====
invariant [w_claim_lt] ∀ WR : writer, pcW WR = Access → claimedSequence WR < nextSequence
invariant [w_claim_nonneg] ∀ WR : writer, pcW WR = Access → (0 : Int) ≤ claimedSequence WR
invariant [w_claim_recent] ∀ WR : writer, pcW WR = Access → nextSequence ≤ claimedSequence WR + size
invariant [w_claim_unique] ∀ W1 W2 : writer, pcW W1 = Access → pcW W2 = Access →
  claimedSequence W1 = claimedSequence W2 → W1 = W2

-- ===== ring-buffer bookkeeping =====
invariant [rb_writers_def] ∀ (I : slot) (WR : writer),
  rbWriters I WR ↔ (pcW WR = Access ∧ wrap (claimedSequence WR) = I)
invariant [rb_readers_def] ∀ (I : slot) (R : reader),
  rbReaders I R ↔ (pcR R = Access ∧ wrap (readSeq R + (1 : Int)) = I)

-- ===== readers =====
invariant [r_nonneg] ∀ R : reader, (-1 : Int) ≤ readSeq R
invariant [r_upper] ∀ R : reader, readSeq R < nextSequence
invariant [r_access_upper] ∀ R : reader, pcR R = Access → readSeq R + (1 : Int) < nextSequence
invariant [r_lower] ∀ R : reader, nextSequence ≤ readSeq R + size + (1 : Int)
invariant [min_reader] ∃ R : reader, ∀ O : reader, readSeq R ≤ readSeq O

-- ===== writers vs readers =====
invariant [w_r_order] ∀ (WR : writer) (R : reader), pcW WR = Access → readSeq R < claimedSequence WR
invariant [w_r_access] ∀ (WR : writer) (R : reader), pcW WR = Access → pcR R = Access →
  readSeq R + (1 : Int) ≠ claimedSequence WR
invariant [w_r_lower] ∀ (WR : writer) (R : reader), pcW WR = Access →
  claimedSequence WR ≤ readSeq R + size

-- ===== published parity =====
invariant [pub_writing] ∀ WR : writer, pcW WR = Access →
  (published (wrap (claimedSequence WR)) ↔ ¬ ((claimedSequence WR / size) % (2 : Int) = (0 : Int)))
invariant [pub_done] ∀ SQ : Int, nextSequence ≤ SQ + size → SQ < nextSequence →
  (∀ WR : writer, pcW WR = Access → claimedSequence WR ≠ SQ) →
  (published (wrap SQ) ↔ (SQ / size) % (2 : Int) = (0 : Int))

-- ===== slot contents =====
invariant [slot_written] ∀ SQ : Int, (0 : Int) ≤ SQ → SQ < nextSequence → ¬ slotNull (wrap SQ)
invariant [slot_val_nonneg] ∀ I : slot, ¬ slotNull I → slotVal I ≥ (0 : Int)

-- ===== consumed values =====
invariant [consumed_ok] ∀ (R : reader) (K : Int), (1 : Int) ≤ K → K ≤ TSeq.len (consumed R) →
  ¬ (TSeq.nth (consumed R) K).isNull ∧ (TSeq.nth (consumed R) K).value ≥ (0 : Int)

-- ===== arithmetic of the wrapped index (from the assumptions alone) =====
invariant [wrap_period] ∀ X Y : Int, X = Y + size → wrap X = wrap Y
invariant [round_period] ∀ X Y : Int, X = Y + size →
  ((X / size) % (2 : Int) = (0 : Int) ↔ ¬ ((Y / size) % (2 : Int) = (0 : Int)))
invariant [round_neg] ∀ X : Int, X < (0 : Int) → (0 : Int) ≤ X + size →
  ¬ ((X / size) % (2 : Int) = (0 : Int))
invariant [wrap_inj_window] ∀ X Y : Int, wrap X = wrap Y → X < Y + size → Y < X + size → X = Y

-- ===== single-state consequences =====
-- A reader whose next slot passes the BeginRead parity test reads a claimed sequence.
invariant [guard_ready] ∀ R : reader,
  (published (wrap (readSeq R + (1 : Int))) ↔ ((readSeq R + (1 : Int)) / size) % (2 : Int) = (0 : Int)) →
  readSeq R + (1 : Int) < nextSequence

derive [wrap_period] from []
derive [round_period] from []
derive [round_neg] from []
derive [wrap_inj_window] from []
derive [guard_ready] from [pub_done, r_upper, w_r_order, wrap_period, round_period]
derive [TypeOk] from [next_nonneg, consumed_ok]
derive [NoDataRaces] from [rb_writers_def, rb_readers_def, w_claim_lt, w_claim_recent, w_claim_unique,
  w_r_order, w_r_access, w_r_lower, wrap_inj_window]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem guard_ready_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorMPMCObservation) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@pub_done ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
            slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
            (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
            (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@r_upper ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
              slot_inhabited (List DisruptorMPMCObservation)
              (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
              (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
              (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@w_r_order ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
                slot_inhabited (List DisruptorMPMCObservation)
                (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
                (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
                (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@wrap_period ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot
                  slot_dec_eq slot_inhabited (List DisruptorMPMCObservation)
                  (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
                  (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
                  (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@round_period ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot
                    slot_dec_eq slot_inhabited (List DisruptorMPMCObservation)
                    (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
                    (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
                    (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@guard_ready ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot
                    slot_dec_eq slot_inhabited (List DisruptorMPMCObservation)
                    (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
                    (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
                    (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [pub_done, r_upper, w_r_order, wrap_period, round_period]
  intro hp
  have hs := has.1
  have hu := h_r_upper R
  by_contra hlt
  have hn : st.nextSequence = st.readSeq R + 1 := by omega
  by_cases hc : ∀ WR, st.pcW WR = Access → ¬ st.claimedSequence WR = st.nextSequence - th.size
  · have h1 := h_pub_done (st.nextSequence - th.size) (by omega) (by omega) hc
    have hw := h_wrap_period st.nextSequence (st.nextSequence - th.size) (by omega)
    have hr := h_round_period st.nextSequence (st.nextSequence - th.size) (by omega)
    rw [← hn] at hp
    rw [hw] at hp
    tauto
  · push_neg at hc
    obtain ⟨WR, h1, h2⟩ := hc
    have := h_w_r_order WR R h1
    omega

@[veil]
theorem wrap_period_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorMPMCObservation) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@wrap_period ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro h
  obtain ⟨hs, hd, hw, hi, -⟩ := has
  apply hi
  rw [hw, hw, h]
  simp

@[veil]
theorem round_period_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorMPMCObservation) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@round_period ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro h
  have hs := has.1
  have : X / th.size = Y / th.size + 1 := by
    rw [h]
    have := Int.add_mul_ediv_right Y 1 (show th.size ≠ 0 by omega)
    simpa using this
  omega

@[veil]
theorem wrap_inj_window_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorMPMCObservation) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@wrap_inj_window ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot
          slot_dec_eq slot_inhabited (List DisruptorMPMCObservation)
          (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro h h1 h2
  obtain ⟨hs, hd, hw, hi, -⟩ := has
  have hm : X % th.size = Y % th.size := by
    rw [← hw, ← hw, h]
  have e1 := Int.mul_ediv_add_emod X th.size
  have e2 := Int.mul_ediv_add_emod Y th.size
  have hq : X / th.size = Y / th.size := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : th.size * (X / th.size + 1) ≤ th.size * (Y / th.size) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at this
      omega
    · have : th.size * (Y / th.size + 1) ≤ th.size * (X / th.size) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at this
      omega
  rw [hq] at e1
  omega

@[veil]
theorem BeginWrite_pub_writing (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (reader : Type) [reader_dec_eq : DecidableEq.{1} reader]
    [reader_inhabited : Inhabited.{1} reader] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f)
          (State.Label.toCodomain writer reader slot (List DisruptorMPMCObservation) pcT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer reader slot (List DisruptorMPMCObservation) pcT) ρ]
    [BeginWrite_dec_0 :
      veil_delta%
        @DisruptorMPMC.BeginWrite._veil_dec_type_0 writer reader slot (List DisruptorMPMCObservation) pcT χ
          χ_rep] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@BeginWrite.ext ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot
          slot_dec_eq slot_inhabited (List DisruptorMPMCObservation)
          (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub BeginWrite_dec_0 w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@pub_writing ρ σ writer writer_dec_eq writer_inhabited reader reader_dec_eq reader_inhabited slot slot_dec_eq
          slot_inhabited (List DisruptorMPMCObservation) (@_root_.DisruptorMPMC.proof_inst.history_dec_eq)
          (@_root_.DisruptorMPMC.proof_inst.history_inhabited)
          (@_root_.DisruptorMPMC.proof_inst.observations) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pub_writing, pub_done, wrap_period, round_period, w_r_order, min_reader] (assumptions := [size_positive])
  intro hg hpc WR hWR
  by_cases hw : w = WR
  · subst hw
    simp only [ite_true]
    obtain ⟨r, hr⟩ : ∃ r, st.nextSequence ≤ st.readSeq r + th.size := by
      rcases hg with ⟨r, hr, _⟩ | ⟨h1, _⟩
      · exact ⟨r, hr⟩
      · exfalso
        obtain ⟨R, hR⟩ := h_min_reader
        obtain ⟨x, hx⟩ := h1 R
        exact absurd (hR x) (by omega)
    have hsz : 0 < th.size := by assumption
    have hpd := h_pub_done (st.nextSequence - th.size) (by omega) (by omega) (by
      intro W hW heq
      have := h_w_r_order W r hW
      omega)
    have h1 := h_wrap_period st.nextSequence (st.nextSequence - th.size) (by omega)
    have h2 := h_round_period st.nextSequence (st.nextSequence - th.size) (by omega)
    rw [h1, hpd]
    tauto
  · have := h_pub_writing WR (hWR hw)
    simpa [hw] using this
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/disruptor-mpmc-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DisruptorMPMC
