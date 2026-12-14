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
import VeilRefinement.TLA.FinSet
import VeilChain
import ShrinkVCPremises

/-! Single-height Tendermint, with the empty-log `Init` and the eleven
branches of `Step` from `tendermint_single_indinv.tla`. -/

veil module TendermintSingle

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type replica
type rnd
type value
type senders
instantiate senderSet : TLA.FinSet replica senders

open TLA

enum Phase = {Propose, Prevote, Precommit, Decided}
enum LastAction = {
  InitTag, InsertProposalTag, UponProposalInProposeTag, UponProposalInProposeAndPrevoteTag,
  UponQuorumOfPrevotesAnyTag, UponProposalInPrevoteOrCommitAndPrevoteTag,
  UponQuorumOfPrecommitsAnyTag, UponProposalInPrecommitNoDecisionTag,
  OnTimeoutProposeTag, OnQuorumOfNilPrevotesTag, OnRoundCatchupTag
}

immutable individual corr : senders
immutable individual faulty : senders
immutable individual allReplicas : senders
immutable individual replicaCount : Int
immutable individual faultBound : Int
immutable relation validValues : value → Bool
immutable relation invalidValues : value → Bool
immutable individual maxRound : Int
immutable function proposer : rnd → replica
immutable function roundNumber : rnd → Int
immutable individual zeroRound : rnd
immutable individual nilRound : rnd
immutable individual nilValue : value

function round : replica → rnd
function step : replica → Phase
function decision : replica → value
function lockedValue : replica → value
function lockedRound : replica → rnd
function validValue : replica → value
function validRound : replica → rnd
function msgsPropose : rnd → value → rnd → senders
function msgsPrevote : rnd → value → senders
function msgsPrecommit : rnd → value → senders
individual lastAction : LastAction

#gen_state

assumption [round_domain] ∀ r : rnd, -1 ≤ roundNumber r ∧ roundNumber r ≤ maxRound
assumption [round_coverage] ∀ i : Int, -1 ≤ i → i ≤ maxRound → ∃ r : rnd, roundNumber r = i
assumption [round_injective] ∀ a b : rnd, roundNumber a = roundNumber b → a = b
assumption [round_zero] roundNumber zeroRound = 0
assumption [round_nil] roundNumber nilRound = -1

assumption [set_mem_empty] ∀ p : replica, ¬ FinSet.mem p (FinSet.empty : senders)
assumption [set_mem_insert] ∀ (p q : replica) (s : senders),
  FinSet.mem p (FinSet.insert q s) ↔ p = q ∨ FinSet.mem p s
assumption [set_mem_union] ∀ (p : replica) (a b : senders),
  FinSet.mem p (FinSet.union a b) ↔ FinSet.mem p a ∨ FinSet.mem p b
assumption [set_card_empty] FinSet.card (FinSet.empty : senders) = 0
assumption [set_card_insert] ∀ (p : replica) (s : senders),
  FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s then 0 else 1
assumption [set_card_le_of_subset] ∀ a b : senders,
  (∀ p, FinSet.mem p a → FinSet.mem p b) → FinSet.card a ≤ FinSet.card b

assumption [set_mem_inter] ∀ (p : replica) (a b : senders),
  FinSet.mem p (FinSet.inter a b) ↔ FinSet.mem p a ∧ FinSet.mem p b
assumption [set_card_union] ∀ a b : senders,
  FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
assumption [set_card_nonneg] ∀ s : senders, 0 ≤ FinSet.card s

assumption [replicas_disjoint] ∀ p : replica, ¬ (FinSet.mem p corr ∧ FinSet.mem p faulty)
assumption [replicas_partition] ∀ p : replica,
  FinSet.mem p allReplicas ↔ FinSet.mem p corr ∨ FinSet.mem p faulty
assumption [replica_count] FinSet.card allReplicas = replicaCount
assumption [fault_limit] FinSet.card faulty ≤ faultBound
assumption [replica_limit] replicaCount ≤ 3 * faultBound + 1
assumption [nil_not_valid] ¬ validValues nilValue
assumption [nil_not_invalid] ¬ invalidValues nilValue

ghost relation isCorrect (p : replica) := FinSet.mem p corr
ghost relation isFaulty (p : replica) := FinSet.mem p faulty
ghost relation realRound (r : rnd) := 0 ≤ roundNumber r
ghost relation participants (p : replica) := FinSet.mem p allReplicas
ghost relation proposalValue (v : value) := validValues v ∨ invalidValues v
ghost relation hasProposal (r : rnd) (v : value) (vr : rnd) :=
  FinSet.mem (proposer r) (msgsPropose r v vr)
ghost function quorumSize : Int := 2 * faultBound + 1

after_init {
  round P := zeroRound
  step P := Propose
  decision P := nilValue
  lockedValue P := nilValue
  lockedRound P := nilRound
  validValue P := nilValue
  validRound P := nilRound
  msgsPropose R V VR := FinSet.empty
  msgsPrevote R V := FinSet.empty
  msgsPrecommit R V := FinSet.empty
  lastAction := InitTag
}

action InsertProposal (p : replica) (v : value) {
  require isCorrect p ∧ validValues v
  let r := round p
  require p = proposer r ∧ step p = Propose
  require ∀ (w : value) (vr : rnd), ¬ FinSet.mem p (msgsPropose r w vr)
  let proposed := if validValue p ≠ nilValue then validValue p else v
  let vr := validRound p
  msgsPropose r proposed vr := FinSet.insert p (msgsPropose r proposed vr)
  lastAction := InsertProposalTag
}

action UponProposalInPropose (p : replica) (v : value) {
  require isCorrect p ∧ proposalValue v
  let r := round p
  require step p = Propose ∧ hasProposal r v nilRound
  let vote := if validValues v ∧ (lockedRound p = nilRound ∨ lockedValue p = v) then v else nilValue
  msgsPrevote r vote := FinSet.insert p (msgsPrevote r vote)
  step p := Prevote
  lastAction := UponProposalInProposeTag
}

action UponProposalInProposeAndPrevote (p : replica) (v : value) (vr : rnd) {
  require isCorrect p ∧ proposalValue v ∧ realRound vr
  let r := round p
  require step p = Propose ∧ roundNumber vr < roundNumber r
  require hasProposal r v vr ∧ FinSet.card (msgsPrevote vr v) ≥ quorumSize
  let vote := if validValues v ∧ (roundNumber (lockedRound p) ≤ roundNumber vr ∨ lockedValue p = v)
    then v else nilValue
  msgsPrevote r vote := FinSet.insert p (msgsPrevote r vote)
  step p := Prevote
  lastAction := UponProposalInProposeAndPrevoteTag
}

action UponQuorumOfPrevotesAny (p : replica) (evidence : senders) {
  require isCorrect p ∧ step p = Prevote
  let r := round p
  require FinSet.card evidence ≥ quorumSize
  require ∀ q : replica, FinSet.mem q evidence →
    participants q ∧ ∃ v : value, FinSet.mem q (msgsPrevote r v)
  msgsPrecommit r nilValue := FinSet.insert p (msgsPrecommit r nilValue)
  step p := Precommit
  lastAction := UponQuorumOfPrevotesAnyTag
}

action UponProposalInPrevoteOrCommitAndPrevote (p : replica) (v : value) (vr : rnd) {
  require isCorrect p ∧ validValues v
  require step p = Prevote ∨ step p = Precommit
  let r := round p
  require hasProposal r v vr ∧ FinSet.card (msgsPrevote r v) ≥ quorumSize
  if step p = Prevote then
    lockedValue p := v
    lockedRound p := r
    msgsPrecommit r v := FinSet.insert p (msgsPrecommit r v)
    step p := Precommit
  validValue p := v
  validRound p := r
  lastAction := UponProposalInPrevoteOrCommitAndPrevoteTag
}

action UponQuorumOfPrecommitsAny (p : replica) (nextRound : rnd) (evidence : senders) {
  require isCorrect p ∧ step p ≠ Decided
  let r := round p
  require realRound nextRound ∧ roundNumber nextRound = roundNumber r + 1
  require FinSet.card evidence ≥ quorumSize
  require ∀ q : replica, FinSet.mem q evidence →
    participants q ∧ ∃ v : value, FinSet.mem q (msgsPrecommit r v)
  round p := nextRound
  step p := Propose
  lastAction := UponQuorumOfPrecommitsAnyTag
}

action UponProposalInPrecommitNoDecision (p : replica) (v : value) (r vr : rnd) {
  require isCorrect p ∧ validValues v ∧ realRound r
  require decision p = nilValue
  require hasProposal r v vr ∧ FinSet.card (msgsPrecommit r v) ≥ quorumSize
  decision p := v
  step p := Decided
  lastAction := UponProposalInPrecommitNoDecisionTag
}

action OnTimeoutPropose (p : replica) {
  require isCorrect p ∧ step p = Propose
  let r := round p
  require p ≠ proposer r
  msgsPrevote r nilValue := FinSet.insert p (msgsPrevote r nilValue)
  step p := Prevote
  lastAction := OnTimeoutProposeTag
}

action OnQuorumOfNilPrevotes (p : replica) {
  require isCorrect p ∧ step p = Prevote
  let r := round p
  require FinSet.card (msgsPrevote r nilValue) ≥ quorumSize
  msgsPrecommit r nilValue := FinSet.insert p (msgsPrecommit r nilValue)
  step p := Precommit
  lastAction := OnQuorumOfNilPrevotesTag
}

action OnRoundCatchup (p : replica) (r : rnd) (evidence : senders) {
  require isCorrect p ∧ realRound r ∧ roundNumber r > roundNumber (round p) ∧ step p ≠ Decided
  require FinSet.card evidence ≥ faultBound + 1
  require ∀ q : replica, FinSet.mem q evidence →
    participants q ∧ ∃ v : value,
      (∃ vr : rnd, FinSet.mem q (msgsPropose r v vr)) ∨
        FinSet.mem q (msgsPrevote r v) ∨ FinSet.mem q (msgsPrecommit r v)
  round p := r
  step p := Propose
  lastAction := OnRoundCatchupTag
}

action FaultyStep (r : rnd) {
  require realRound r
  let fps1 : senders :| ∀ p : replica, FinSet.mem p fps1 → isFaulty p
  let v1 : value :| proposalValue v1
  let vr1 ← pick rnd
  let fps2 : senders :| ∀ p : replica, FinSet.mem p fps2 → isFaulty p
  let v2 : value :| proposalValue v2
  let fps3 : senders :| ∀ p : replica, FinSet.mem p fps3 → isFaulty p
  let v3 : value :| proposalValue v3
  msgsPropose r v1 vr1 := FinSet.union (msgsPropose r v1 vr1) fps1
  msgsPrevote r v2 := FinSet.union (msgsPrevote r v2) fps2
  msgsPrecommit r v3 := FinSet.union (msgsPrecommit r v3) fps3
}

safety [Agreement]
  ∀ p q : replica, isCorrect p → isCorrect q →
    decision p = nilValue ∨ decision q = nilValue ∨ decision p = decision q

safety [Validity]
  ∀ p : replica, isCorrect p → decision p = nilValue ∨ validValues (decision p)

safety [IndTypeOk]
  (∀ p : replica, isCorrect p →
    realRound (round p) ∧
    (decision p = nilValue ∨ validValues (decision p)) ∧
    (lockedValue p = nilValue ∨ validValues (lockedValue p)) ∧
    (validValue p = nilValue ∨ validValues (validValue p))) ∧
  (∀ (r vr : rnd) (v : value) (p : replica), FinSet.mem p (msgsPropose r v vr) →
    realRound r ∧ participants p ∧ (v = nilValue ∨ proposalValue v)) ∧
  (∀ (r : rnd) (v : value) (p : replica),
    FinSet.mem p (msgsPrevote r v) ∨ FinSet.mem p (msgsPrecommit r v) →
    realRound r ∧ participants p ∧ (v = nilValue ∨ proposalValue v))

-- The build's draft invariant
-- Draft invariant for TendermintSingle (v0).
-- Argument: a decision of v needs a precommit quorum for v in some round r; correct
-- precommitters of v in r are locked on v (lockedRound ≥ r); a locked correct process
-- prevotes another non-nil value w in a later round r2 only with a prevote quorum for w
-- in some round in [r, r2); by induction on rounds no later prevote quorum is for another
-- non-nil value; two precommit quorums share a correct process (quorum intersection).

-- ===== typing (IndTypeOk split) =====
invariant [round_real] ∀ P, isCorrect P → realRound (round P)
invariant [locked_value_type] ∀ P, isCorrect P → lockedValue P = nilValue ∨ validValues (lockedValue P)
invariant [valid_value_type] ∀ P, isCorrect P → validValue P = nilValue ∨ validValues (validValue P)
invariant [propose_type] ∀ R VR V P, FinSet.mem P (msgsPropose R V VR) →
  realRound R ∧ participants P ∧ (V = nilValue ∨ proposalValue V)
invariant [prevote_type] ∀ R V P, FinSet.mem P (msgsPrevote R V) →
  realRound R ∧ participants P ∧ (V = nilValue ∨ proposalValue V)
invariant [precommit_type] ∀ R V P, FinSet.mem P (msgsPrecommit R V) →
  realRound R ∧ participants P ∧ (V = nilValue ∨ proposalValue V)

-- ===== correct processes send no future messages =====
invariant [prevote_not_future] ∀ P R V, isCorrect P → FinSet.mem P (msgsPrevote R V) →
  roundNumber R ≤ roundNumber (round P)
invariant [precommit_not_future] ∀ P R V, isCorrect P → FinSet.mem P (msgsPrecommit R V) →
  roundNumber R ≤ roundNumber (round P)
invariant [propose_step_no_prevote] ∀ P V, isCorrect P → step P = Propose →
  ¬ FinSet.mem P (msgsPrevote (round P) V)
invariant [early_step_no_precommit] ∀ P V, isCorrect P → (step P = Propose ∨ step P = Prevote) →
  ¬ FinSet.mem P (msgsPrecommit (round P) V)

-- ===== no equivocation by correct processes =====
invariant [prevote_unique] ∀ P R V1 V2, isCorrect P → FinSet.mem P (msgsPrevote R V1) →
  FinSet.mem P (msgsPrevote R V2) → V1 = V2
invariant [precommit_unique] ∀ P R V1 V2, isCorrect P → FinSet.mem P (msgsPrecommit R V1) →
  FinSet.mem P (msgsPrecommit R V2) → V1 = V2

-- ===== justification of correct precommits =====
invariant [precommit_justified] ∀ P R V, isCorrect P → V ≠ nilValue →
  FinSet.mem P (msgsPrecommit R V) → FinSet.card (msgsPrevote R V) ≥ quorumSize

-- ===== locks =====
invariant [locked_nil_iff] ∀ P, isCorrect P → (lockedRound P = nilRound ↔ lockedValue P = nilValue)
invariant [locked_precommitted] ∀ P, isCorrect P → lockedRound P ≠ nilRound →
  FinSet.mem P (msgsPrecommit (lockedRound P) (lockedValue P))
invariant [precommit_below_lock] ∀ P R V, isCorrect P → V ≠ nilValue →
  FinSet.mem P (msgsPrecommit R V) → roundNumber R ≤ roundNumber (lockedRound P)

-- A correct process that precommitted V1 in R1 prevotes another non-nil V2 in a later
-- round R2 only after a prevote quorum for V2 in a round in [R1, R2).
invariant [prevote_after_precommit] ∀ P R1 V1 R2 V2, isCorrect P → V1 ≠ nilValue →
  V2 ≠ nilValue → V1 ≠ V2 → FinSet.mem P (msgsPrecommit R1 V1) →
  FinSet.mem P (msgsPrevote R2 V2) → roundNumber R1 < roundNumber R2 →
  ∃ VR : rnd, roundNumber R1 ≤ roundNumber VR ∧ roundNumber VR < roundNumber R2 ∧
    FinSet.card (msgsPrevote VR V2) ≥ quorumSize

-- ===== decisions =====
invariant [decision_quorum] ∀ P, isCorrect P → decision P ≠ nilValue →
  ∃ R : rnd, FinSet.card (msgsPrecommit R (decision P)) ≥ quorumSize

-- ===== quorum facts (single-state, derived) =====
invariant [quorum_intersect] ∀ (A B : senders), FinSet.card A ≥ quorumSize →
  FinSet.card B ≥ quorumSize → (∀ Q, FinSet.mem Q A → participants Q) →
  (∀ Q, FinSet.mem Q B → participants Q) →
  ∃ Q, isCorrect Q ∧ FinSet.mem Q A ∧ FinSet.mem Q B
derive [quorum_intersect] from []

-- One descent step: a prevote quorum for another non-nil value after a precommit quorum
-- forces a prevote quorum for it in a strictly earlier round, still after R1.
invariant [lock_step] ∀ R1 V1 R2 V2, V1 ≠ nilValue → V2 ≠ nilValue → V1 ≠ V2 →
  roundNumber R1 < roundNumber R2 → FinSet.card (msgsPrecommit R1 V1) ≥ quorumSize →
  FinSet.card (msgsPrevote R2 V2) ≥ quorumSize →
  ∃ VR : rnd, roundNumber R1 < roundNumber VR ∧ roundNumber VR < roundNumber R2 ∧
    FinSet.card (msgsPrevote VR V2) ≥ quorumSize
derive [lock_step] from [quorum_intersect, prevote_type, precommit_type,
  prevote_unique, precommit_justified, prevote_after_precommit]

-- After a precommit quorum for V1 in R1, no later round has a prevote quorum for
-- another non-nil value (induction on the round distance, from lock_step alone).
invariant [precommit_quorum_lock] ∀ R1 V1 R2 V2, V1 ≠ nilValue → V2 ≠ nilValue → V1 ≠ V2 →
  roundNumber R1 < roundNumber R2 → FinSet.card (msgsPrecommit R1 V1) ≥ quorumSize →
  FinSet.card (msgsPrevote R2 V2) < quorumSize
derive [precommit_quorum_lock] from [lock_step]

invariant [precommit_quorums_agree] ∀ R1 V1 R2 V2, V1 ≠ nilValue → V2 ≠ nilValue →
  FinSet.card (msgsPrecommit R1 V1) ≥ quorumSize →
  FinSet.card (msgsPrecommit R2 V2) ≥ quorumSize → V1 = V2
derive [precommit_quorums_agree] from [quorum_intersect, prevote_type, precommit_type,
  precommit_unique, precommit_justified, precommit_quorum_lock]

-- ===== target's checked clauses =====
derive [IndTypeOk] from [round_real, Validity, locked_value_type, valid_value_type,
  propose_type, prevote_type, precommit_type]
derive [Agreement] from [Validity, decision_quorum, precommit_quorums_agree]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem precommit_quorum_lock_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (senders : Type) [senders_dec_eq : DecidableEq.{1} senders]
    [senders_inhabited : Inhabited.{1} senders] [senderSet : TLA.FinSet replica senders] (Phase : Type)
    [Phase_dec_eq : DecidableEq.{1} Phase] [Phase_inhabited : Inhabited.{1} Phase] [Phase_Enum : @Phase_EnumClass Phase]
    (LastAction : Type) [LastAction_dec_eq : DecidableEq.{1} LastAction]
    [LastAction_inhabited : Inhabited.{1} LastAction] [LastAction_Enum : @LastAction_EnumClass LastAction]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica rnd value senders Phase LastAction) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
          value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
          Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum ρ_sub th) →
        (@lock_step ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
            value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
            Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep χ_rep_lawful σ_sub
            ρ_sub th st) →
          (@precommit_quorum_lock ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value
            value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq
            Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [lock_step]
  intro h1 h2 h3 h4 h5
  have key : ∀ n : Nat, ∀ R : rnd, (th.roundNumber R - th.roundNumber R1).toNat ≤ n → th.roundNumber R1 < th.roundNumber R → FinSet.card (st.msgsPrevote R V2) < 2 * th.faultBound + 1 := by
    intro n
    induction n with
    | zero =>
      intro R hd hlt
      omega
    | succ n ih =>
      intro R hd hlt
      by_contra hc
      have hc' : 2 * th.faultBound + 1 ≤ FinSet.card (st.msgsPrevote R V2) := by omega
      obtain ⟨VR, hv1, hv2, hv3⟩ := h_lock_step R1 V1 R V2 h1 h2 h3 hlt h5 hc'
      have := ih VR (by omega) hv1
      omega
  exact key _ R2 le_rfl h4

@[veil]
theorem quorum_intersect_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (senders : Type) [senders_dec_eq : DecidableEq.{1} senders]
    [senders_inhabited : Inhabited.{1} senders] [senderSet : TLA.FinSet replica senders] (Phase : Type)
    [Phase_dec_eq : DecidableEq.{1} Phase] [Phase_inhabited : Inhabited.{1} Phase] [Phase_Enum : @Phase_EnumClass Phase]
    (LastAction : Type) [LastAction_dec_eq : DecidableEq.{1} LastAction]
    [LastAction_inhabited : Inhabited.{1} LastAction] [LastAction_Enum : @LastAction_EnumClass LastAction]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica rnd value senders Phase LastAction) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
          value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
          Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum ρ_sub th) →
        (@quorum_intersect ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
          value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
          Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          th st) := by
  unveil_named
  obtain ⟨_, _, _, _, _, _, _, hunion, _, _, hsub, hinter, hcard, _, _, hpart, hrc, hfl, hrl, _⟩ := has
  intro hA hB pA pB
  by_contra hno
  have h1 := hcard A B
  have h2 := hsub (FinSet.union A B) th.allReplicas (by
    intro p hp
    rcases (hunion p A B).1 hp with h | h
    · exact pA p h
    · exact pB p h)
  have h3 := hsub (FinSet.inter A B) th.faulty (by
    intro p hp
    have hh := (hinter p A B).1 hp
    have hpp := (hpart p).1 (pA p hh.1)
    rcases hpp with hc | hf
    · exact absurd ⟨p, hc, hh.1, hh.2⟩ hno
    · exact hf)
  omega

@[veil]
theorem lock_step_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (senders : Type) [senders_dec_eq : DecidableEq.{1} senders]
    [senders_inhabited : Inhabited.{1} senders] [senderSet : TLA.FinSet replica senders] (Phase : Type)
    [Phase_dec_eq : DecidableEq.{1} Phase] [Phase_inhabited : Inhabited.{1} Phase] [Phase_Enum : @Phase_EnumClass Phase]
    (LastAction : Type) [LastAction_dec_eq : DecidableEq.{1} LastAction]
    [LastAction_inhabited : Inhabited.{1} LastAction] [LastAction_Enum : @LastAction_EnumClass LastAction]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain replica rnd value senders Phase LastAction __veil_f)
          (State.Label.toCodomain replica rnd value senders Phase LastAction __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory replica rnd value senders Phase LastAction) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
          value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
          Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum ρ_sub th) →
        (@quorum_intersect ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
            value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
            Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep χ_rep_lawful σ_sub
            ρ_sub th st) →
          (@prevote_type ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value value_dec_eq
              value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq Phase_inhabited
              Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@precommit_type ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value
                value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq
                Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@prevote_unique ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value
                  value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq
                  Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@precommit_justified ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value
                    value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq
                    Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@prevote_after_precommit ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited
                      value value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase
                      Phase_dec_eq Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited
                      LastAction_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@lock_step ρ σ replica replica_dec_eq replica_inhabited rnd rnd_dec_eq rnd_inhabited value
                      value_dec_eq value_inhabited senders senders_dec_eq senders_inhabited senderSet Phase Phase_dec_eq
                      Phase_inhabited Phase_Enum LastAction LastAction_dec_eq LastAction_inhabited LastAction_Enum χ
                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro n1 n2 ne hlt hc1 hc2
  have hinj := has.2.2.1
  obtain ⟨Q, hQc, hQ1, hQ2⟩ := h_quorum_intersect (st.msgsPrecommit R1 V1) (st.msgsPrevote R2 V2) hc1 hc2
    (fun Q hq => (h_precommit_type _ _ _ hq).2.1) (fun Q hq => (h_prevote_type _ _ _ hq).2.1)
  obtain ⟨VR, h1, h2, h3⟩ := h_prevote_after_precommit Q R1 V1 R2 V2 hQc n1 n2 ne hQ1 hQ2 hlt
  rcases Int.lt_or_eq_of_le h1 with h1' | h1'
  · exact ⟨VR, h1', h2, h3⟩
  · exfalso
    have hr : R1 = VR := hinj _ _ h1'
    subst hr
    have hj := h_precommit_justified Q R1 V1 hQc n1 hQ1
    obtain ⟨Q', hQ'c, hQ'1, hQ'2⟩ := h_quorum_intersect (st.msgsPrevote R1 V1) (st.msgsPrevote R1 V2) hj h3
      (fun Q hq => (h_prevote_type _ _ _ hq).2.1) (fun Q hq => (h_prevote_type _ _ _ hq).2.1)
    exact ne (h_prevote_unique Q' R1 V1 V2 hQ'c hQ'1 hQ'2)
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/tendermint/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TendermintSingle
