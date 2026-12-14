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
import VeilRefinement.TLA.FinSetMembers
import VeilChain
import ShrinkVCPremises

/-! Faithful finite-function translation of TPaxosWithProofModel.tla and
TPaxosWithProofDefs.tla.
Ballots use integer arithmetic with nonnegative guards. Subsets, state rows and
messages have extensional data laws; no order or serialization is introduced. -/

veil module TencentPaxos

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

type participant
type value
type ballot
type participantSet
instantiate ps : TLA.FinSet participant participantSet
open TLA

type stateRow
type message
type messageSet
instantiate messages : TLA.FinSet message messageSet
instantiate messageMembers : TLA.FinSetMembers message messageSet
type voteValue

immutable function ballotNumber : ballot → Int
immutable individual NP : Int
immutable function PIndex : participant → Int
immutable function setIndex : participantSet → participant → Int
immutable function others : participant → participantSet
immutable function singleton : participant → participantSet
immutable individual noVote : voteValue
immutable function someVote : value → voteValue
immutable function rowBal : stateRow → participant → Int
immutable function rowVBal : stateRow → participant → Int
immutable function rowVVal : stateRow → participant → voteValue
immutable individual rowSeed : stateRow
immutable function rowUpdate : stateRow → participant → Int → Int → voteValue → stateRow
immutable function mFrom : message → participant
immutable function mTo : message → participantSet
immutable function mState : message → stateRow
immutable function makeMessage : participant → participantSet → stateRow → message
immutable function acceptedBallot : messageSet → Int → Bool
immutable function hasVote : messageSet → participant → Int → voteValue → Bool

function rows : participant → stateRow
individual msgs : messageSet

#gen_state
prove_on_instantiation { participantSet := Finset participant, messageSet := Finset message }

-- A finite search interprets the same ballot sort with a finite initial interval.
assumption [ballot_nonnegative] ∀ k, 0 ≤ ballotNumber k
assumption [ballot_injective] ∀ j k, ballotNumber j = ballotNumber k → j = k

-- Encoding restriction: this bijection makes Participant finite, which the
-- source's QuorumAssumption alone does not require.
assumption [np_positive] 1 ≤ NP
assumption [PIndex_range] ∀ p, 1 ≤ PIndex p ∧ PIndex p ≤ NP
assumption [PIndex_injective] ∀ p q, PIndex p = PIndex q → p = q
assumption [PIndex_onto] ∀ i : Int, 1 ≤ i → i ≤ NP → ∃ p, PIndex p = i
-- The empty set and single-element insertion generate every subset of finite
-- Participant. Cardinality indexes its members bijectively onto 0..FinSet.card-1.
assumption [set_extensional] ∀ S T : participantSet, (∀ p : participant, FinSet.mem p S = FinSet.mem p T) → S = T
assumption [set_empty] ∀ p : participant, FinSet.mem p (FinSet.empty : participantSet) = false
assumption [set_insert] ∀ (S : participantSet) (p q : participant),
  FinSet.mem q (FinSet.insert p S) = (if q = p then true else FinSet.mem q S)
assumption [set_card_nonnegative] ∀ S : participantSet, 0 ≤ FinSet.card S
assumption [set_index_range] ∀ S p, FinSet.mem p S → 0 ≤ setIndex S p ∧ setIndex S p < FinSet.card S
assumption [set_index_injective] ∀ S p q, FinSet.mem p S → FinSet.mem q S →
  setIndex S p = setIndex S q → p = q
assumption [set_index_onto] ∀ S (i : Int), 0 ≤ i → i < FinSet.card S →
  ∃ p, FinSet.mem p S ∧ setIndex S p = i
assumption [others_membership] ∀ p q, FinSet.mem q (others p) = (if q ≠ p then true else false)
assumption [singleton_membership] ∀ p q, FinSet.mem q (singleton p) = (if q = p then true else false)
-- The option-valued ballot field has one absent value and one value per payload.
assumption [vote_value_cases] ∀ v, v = noVote ∨ ∃ x, v = someVote x
assumption [vote_value_injective] ∀ x y, someVote x = someVote y → x = y
assumption [vote_value_distinct] ∀ x, someVote x ≠ noVote
-- Updating every participant generates any row. Three pointwise reads
-- characterize equality of the complete row.
assumption [row_extensional] ∀ r s,
  (∀ p, rowBal r p = rowBal s p ∧ rowVBal r p = rowVBal s p ∧ rowVVal r p = rowVVal s p) →
  r = s
assumption [row_seed] ∀ p,
  rowBal rowSeed p = -1 ∧ rowVBal rowSeed p = -1 ∧ rowVVal rowSeed p = noVote
assumption [row_update] ∀ r p b vb vv q,
  rowBal (rowUpdate r p b vb vv) q = (if q = p then b else rowBal r q) ∧
  rowVBal (rowUpdate r p b vb vv) q = (if q = p then vb else rowVBal r q) ∧
  rowVVal (rowUpdate r p b vb vv) q = (if q = p then vv else rowVVal r q)
-- Records are values: sending an equal record again is a set no-op.
assumption [message_from] ∀ p S r, mFrom (makeMessage p S r) = p
assumption [message_to] ∀ p S r, mTo (makeMessage p S r) = S
assumption [message_state] ∀ p S r, mState (makeMessage p S r) = r
assumption [message_extensional] ∀ m n,
  mFrom m = mFrom n → mTo m = mTo n → mState m = mState n → m = n

assumption [messages_extensional] ∀ (S T : messageSet),
  (∀ m : message, FinSet.mem m S = FinSet.mem m T) → S = T
assumption [messages_empty] ∀ m : message, ¬ FinSet.mem m (FinSet.empty : messageSet)
assumption [messages_insert] ∀ (S : messageSet) (m n : message),
  FinSet.mem m (FinSet.insert n S) ↔ m = n ∨ FinSet.mem m S

-- These searches range over the stored records. The laws state their
-- first-order predicates for the symbolic checker.
assumption [accepted_ballot] ∀ (S : messageSet) (b : Int),
  acceptedBallot S b ↔ ∃ m : message, FinSet.mem m S ∧
    rowBal (mState m) (mFrom m) = b ∧ rowVBal (mState m) (mFrom m) = b
assumption [has_vote] ∀ (S : messageSet) (a : participant) (b : Int) (v : voteValue),
  hasVote S a b v ↔ ∃ m : message, FinSet.mem m S ∧ mFrom m = a ∧
    rowBal (mState m) a = b ∧ rowVBal (mState m) a = b ∧ rowVVal (mState m) a = v

ghost function sBal (p q : participant) : Int := rowBal (rows p) q
ghost function sVBal (p q : participant) : Int := rowVBal (rows p) q
ghost function sVVal (p q : participant) : voteValue := rowVVal (rows p) q

theory ghost relation IsQuorum (Q : participantSet) := 2 * FinSet.card Q ≥ NP + 1
assumption [QuorumAssumption] ∀ Q1 Q2, IsQuorum Q1 → IsQuorum Q2 →
  ∃ a, FinSet.mem a Q1 ∧ FinSet.mem a Q2

ghost relation InBals (p : participant) (b : Int) := 0 ≤ b ∧ b % NP = PIndex p - 1

after_init {
  rows P := rowSeed
  msgs := FinSet.empty
}

-- Prepare(p, b) ==
--     /\ b \in Bals(p)
--     /\ state[p][p].maxBal < b
--     /\ state' = [state EXCEPT ![p][p].maxBal = b]
--     /\ Send([from |-> p, to |-> Participant \ {p}, state |-> state'[p]])
action Prepare (p : participant) (k : ballot) {
  let b := ballotNumber k
  require InBals p b
  require sBal p p < b
  rows p := rowUpdate (rows p) p b (sVBal p p) (sVVal p p)
  msgs := FinSet.insert (makeMessage p (others p) (rows p)) msgs
}

-- UpdateState(q, p, pp) ==
--     LET maxB == Max(state[q][q].maxBal, pp.maxBal)
--         maxBV == IF (maxB <= pp.maxVBal) THEN pp.maxVBal ELSE state[q][q].maxVBal
--         maxVV == IF (maxB <= pp.maxVBal) THEN pp.maxVVal ELSE state[q][q].maxVVal
--        new_state_qq == [maxBal |-> maxB, maxVBal |-> maxBV, maxVVal |-> maxVV]
--        new_state_qp == [maxBal |->  Max(state[q][p].maxBal, pp.maxBal),
--                         maxVBal |-> Max(state[q][p].maxVBal, pp.maxVBal),
--                         maxVVal |-> (IF (state[q][p].maxVBal =< pp.maxVBal)
--                                         THEN pp.maxVVal
--                                         ELSE state[q][p].maxVVal)]
--     IN  state' = [state EXCEPT ![q] = [ state[q] EXCEPT ![q] = new_state_qq,
--                                                         ![p] = new_state_qp ]]
--
-- OnMessage(q) ==
--     \E m \in msgs :
--         /\ q \in m.to
--         /\ LET p == m.from
--            IN  UpdateState(q, p, m.state[p])
--         /\ LET qm == [from |-> m.from, to |-> m.to \ {q}, state |-> m.state]
--                nm == [from |-> q, to |-> {m.from}, state |-> state'[q]]
--            IN  IF \/ m.state[q].maxBal < state'[q][q].maxBal
--                   \/ m.state[q].maxVBal < state'[q][q].maxVBal
--                  THEN msgs' = msgs \cup {nm}
--                  ELSE UNCHANGED msgs
-- (`qm` is unused upstream.) In the nested `EXCEPT`, `![p]` is applied after
-- `![q]`, so when `p = q` the entry `state'[q][q]` is `new_state_qp`.
action OnMessage (q : participant) {
  let selected : { m : message // FinSet.mem m msgs } :| True
  let m := selected.val
  require FinSet.mem q (mTo m)
  let p := (mFrom m)
  let incoming := mState m
  let ppBal := rowBal incoming p
  let ppVBal := rowVBal incoming p
  let ppVVal := rowVVal incoming p
  let maxB := if sBal q q > ppBal then sBal q q else ppBal
  let maxBV := if maxB ≤ ppVBal then ppVBal else sVBal q q
  let maxVV := if maxB ≤ ppVBal then ppVVal else sVVal q q
  let qpBal := if sBal q p > ppBal then sBal q p else ppBal
  let qpVBal := if sVBal q p > ppVBal then sVBal q p else ppVBal
  let qpVVal := if sVBal q p ≤ ppVBal then ppVVal else sVVal q p
  let self := rowUpdate (rows q) q maxB maxBV maxVV
  let updated := rowUpdate self p qpBal qpVBal qpVVal
  rows q := updated
  if rowBal incoming q < rowBal updated q ∨ rowVBal incoming q < rowVBal updated q then
    msgs := FinSet.insert (makeMessage q (singleton p) updated) msgs
}

-- Accept(p, b, v) ==
--     /\ b \in Bals(p)
--     /\ ~ \E m \in msgs: m.state[m.from].maxBal = b /\ m.state[m.from].maxVBal = b
--     /\ state[p][p].maxBal = b
--     /\ state[p][p].maxVBal # b
--     /\ \E Q \in Quorum :
--        /\ \A q \in Q : state[p][q].maxBal = b
--        /\ \/ \A q \in Q : state[p][q].maxVBal = -1
--           \/ \E c \in 0..(b-1):
--               /\ \A r \in Q: state[p][r].maxVBal =< c
--               /\ \E r \in Q: /\ state[p][r].maxVBal = c
--                              /\ state[p][r].maxVVal = v
--     /\ state' = [state EXCEPT ![p] = [state[p] EXCEPT
--                                         ![p] = [state[p][p] EXCEPT !.maxVBal = b,
--                                                                    !.maxVVal = v]]]
--     /\ Send([from |-> p, to |-> Participant \ {p}, state |-> state'[p]])
action Accept (p : participant) (v : value) {
  let b := sBal p p
  require ∃ k : ballot, ballotNumber k = b
  require InBals p b
  require ¬ acceptedBallot msgs b
  require sVBal p p ≠ b
  require ∃ Q : participantSet, IsQuorum Q ∧
    (∀ q, FinSet.mem q Q → sBal p q = b) ∧
    ((∀ q, FinSet.mem q Q → sVBal p q = -1) ∨
     (∃ r, FinSet.mem r Q ∧ 0 ≤ sVBal p r ∧ sVBal p r < b ∧
       (∀ q, FinSet.mem q Q → sVBal p q ≤ sVBal p r) ∧ sVVal p r = someVote v))
  rows p := rowUpdate (rows p) p b b (someVote v)
  msgs := FinSet.insert (makeMessage p (others p) (rows p)) msgs
}

-- Next == \E p \in Participant : \/ OnMessage(p)
--                                \/ \E b \in Ballot : \/ Prepare(p, b)
--                                                     \/ \E v \in Value : Accept(p, b, v)

-- VotedForIn(a, b, v) == \E m \in msgs:
--                             /\ m.from = a
--                             /\ m.state[a].maxBal = b
--                             /\ m.state[a].maxVBal = b
--                             /\ m.state[a].maxVVal = v
-- `v` ranges over `Value \cup {None}` to represent a message maxVVal;
-- ChosenIn below restricts the chosen value to Value.
ghost relation VotedForIn (a : participant) (b : Int) (v : voteValue) :=
  hasVote msgs a b v

-- ChosenIn(b, v) == \E Q \in Quorum: \A a \in Q: VotedForIn(a, b, v)
ghost relation ChosenIn (b : Int) (v : value) :=
  ∃ Q : participantSet, IsQuorum Q ∧ ∀ a, FinSet.mem a Q → VotedForIn a b (someVote v)

-- Chosen(v) == \E b \in Ballot: ChosenIn(b, v)
ghost relation Chosen (v : value) := ∃ b : ballot, ChosenIn (ballotNumber b) v

-- Only the protocol safety target is supplied. The upstream strengthening
-- invariant and its proof-only helpers are intentionally omitted for inference.
-- Consistency ==
--    \A v1, v2 \in Value: Chosen(v1) /\ Chosen(v2) => (v1 = v2)
safety [Consistency] Chosen V1 ∧ Chosen V2 → V1 = V2

-- The build's draft invariant
-- Draft invariant for TencentPaxos (version 0).
-- Notation: bal(p,q) = rowBal (rows p) q (p's view of q's maxBal; p's own state when p = q),
-- vbal, vval likewise; a message m carries a snapshot `mState m` of its sender's rows.
-- VotedForIn a b w = hasVote msgs a b w: some message from a has state[a] = (b, b, w).
-- (Clauses use `hasVote msgs` and `rowBal (rows P) Q` directly: a ghost term passed to the
-- ghost relation VotedForIn breaks #gen_spec's locality proof.)

-- ### Representation facts
-- Messages are never addressed to their sender (Prepare/Accept send to `others p`,
-- OnMessage replies to `singleton (mFrom m)`); so in OnMessage p ≠ q.
invariant [msg_from_not_to] ∀ M : message, FinSet.mem M msgs → ¬ FinSet.mem (mFrom M) (mTo M)
-- maxVBal ≤ maxBal in every row entry (own state and views).
invariant [vbal_le_bal] rowVBal (rows P) X ≤ rowBal (rows P) X
-- ... and in every message snapshot.
invariant [msg_vbal_le_bal] ∀ M : message, FinSet.mem M msgs → rowVBal (mState M) X ≤ rowBal (mState M) X
-- every message's sender entry has a real ballot (all senders have prepared).
invariant [msg_from_bal_nonneg] ∀ M : message, FinSet.mem M msgs → 0 ≤ rowBal (mState M) (mFrom M)

-- ### Views and snapshots never exceed the participant's own (monotone) state
invariant [view_bal_le] rowBal (rows P) X ≤ rowBal (rows X) X
invariant [view_vbal_le] rowVBal (rows P) X ≤ rowVBal (rows X) X
invariant [msg_bal_le] ∀ M : message, FinSet.mem M msgs → rowBal (mState M) X ≤ rowBal (rows X) X
invariant [msg_vbal_le] ∀ M : message, FinSet.mem M msgs → rowVBal (mState M) X ≤ rowVBal (rows X) X

-- ### Recorded votes
-- One value per ballot (Accept requires no vote at b yet; OnMessage only copies votes).
invariant [vote_unique] hasVote msgs A1 B W1 ∧ hasVote msgs A2 B W2 → W1 = W2
-- a participant's own (maxVBal, maxVVal) is a recorded vote.
invariant [own_vote_recorded] 0 ≤ rowVBal (rows P) P → hasVote msgs P (rowVBal (rows P) P) (rowVVal (rows P) P)
-- a view's (maxVBal, maxVVal) of q is a recorded vote of q.
invariant [view_vote_recorded] 0 ≤ rowVBal (rows P) Q → hasVote msgs Q (rowVBal (rows P) Q) (rowVVal (rows P) Q)
-- a message's sender entry (maxVBal, maxVVal) is a recorded vote of the sender.
invariant [msg_vote_recorded] ∀ M : message, FinSet.mem M msgs → 0 ≤ rowVBal (mState M) (mFrom M) →
  hasVote msgs (mFrom M) (rowVBal (mState M) (mFrom M)) (rowVVal (mState M) (mFrom M))
-- votes are at nonnegative ballots and below the voter's maxVBal.
invariant [vote_nonneg] hasVote msgs A B W0 → 0 ≤ B
invariant [vote_le_vbal] hasVote msgs A B W0 → B ≤ rowVBal (rows A) A
-- a message sent by a after a's vote at b (its maxBal is above b) has maxVBal ≥ b.
invariant [msg_reflects_vote] ∀ M : message, FinSet.mem M msgs → hasVote msgs (mFrom M) B W0 →
  B < rowBal (mState M) (mFrom M) → B ≤ rowVBal (mState M) (mFrom M)
-- the same for p's view of q.
invariant [view_reflects_vote] hasVote msgs Q B W0 → B < rowBal (rows P) Q → B ≤ rowVBal (rows P) Q

-- ### The Paxos argument (Ivy-style "choosable")
-- If some vote for v2 exists at b2, then for b1 < b2 and v1 ≠ v2 every quorum has a
-- member that left b1 (maxBal > b1) without voting v1 at b1: v1 cannot be chosen at b1.
invariant [choosable] B1 < B2 → hasVote msgs A B2 (someVote V2) → V1 ≠ V2 → IsQuorum Q →
  ∃ n, FinSet.mem n Q ∧ B1 < rowBal (rows n) n ∧ ¬ hasVote msgs n B1 (someVote V1)

derive [Consistency] from [vote_unique, choosable]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Accept_choosable (ρ : Type) (σ : Type) (participant : Type) [participant_dec_eq : DecidableEq.{1} participant]
    [participant_inhabited : Inhabited.{1} participant] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (stateRow : Type) [stateRow_dec_eq : DecidableEq.{1} stateRow]
    [stateRow_inhabited : Inhabited.{1} stateRow] (message : Type) [message_dec_eq : DecidableEq.{1} message]
    [message_inhabited : Inhabited.{1} message] (voteValue : Type) [voteValue_dec_eq : DecidableEq.{1} voteValue]
    [voteValue_inhabited : Inhabited.{1} voteValue] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (State.Label.toCodomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (State.Label.toCodomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory participant value ballot (Finset participant) stateRow message (Finset message) voteValue)
        ρ]
    [Accept_dec_0 :
      veil_delta%
        @TencentPaxos.Accept._veil_dec_type_0 participant value ballot (Finset participant) stateRow message
          (Finset message) voteValue χ participant_dec_eq participant_inhabited value_dec_eq value_inhabited
          ballot_dec_eq ballot_inhabited
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow_dec_eq stateRow_inhabited
          message_dec_eq message_inhabited (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue_dec_eq
          voteValue_inhabited χ_rep χ_rep_lawful]
    [Accept_dec_1 :
      veil_delta%
        @TencentPaxos.Accept._veil_dec_type_1 participant value ballot (Finset participant) stateRow message
          (Finset message) voteValue χ (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq)
          participant_dec_eq participant_inhabited value_dec_eq value_inhabited ballot_dec_eq ballot_inhabited
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant) stateRow_dec_eq stateRow_inhabited
          message_dec_eq message_inhabited (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue_dec_eq
          voteValue_inhabited χ_rep χ_rep_lawful] :
    ∀ (p : participant) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Accept.ext ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub Accept_dec_0 Accept_dec_1 p v)
        (@Assumptions ρ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited ρ_sub)
        (@Invariants ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@choosable ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [choosable, view_bal_le, view_reflects_vote, vote_unique, vote_nonneg, view_vote_recorded]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hinj,_,_,_,hRU,hMF,hMT,hMS,_,_,_,hHV,hQA⟩ := has
  intro Qp b' hb0 hb1 hb2 hb3 hb4 hQp hBal hcase B1 B2 A V2 V1 hlt hv hne hQ
  have hHV' : ∀ a c w, th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v))) st.msgs) a c w = true ↔ th.hasVote st.msgs a c w = true ∨ (a = p ∧ c = th.rowBal (st.rows p) p ∧ w = th.someVote v) := by
    intro a c w
    rw [hHV, hHV]
    simp only [Finset.mem_insert, or_and_right, exists_or, hMF, hMS, exists_eq_left]
    obtain ⟨e1, e2, e3⟩ := hRU (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v) a
    rw [e1, e2, e3]
    by_cases h : a = p
    · subst h
      simp only [if_true, true_and]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · right; exact ⟨h1.symm, h3.symm⟩
        · left; exact h
      · rintro (h | ⟨h1, h2⟩)
        · right; exact h
        · left; exact ⟨h1.symm, h1.symm, h2.symm⟩
    · have : ¬ p = a := fun h' => h h'.symm
      simp [h, this]
  have hbal : ∀ n, th.rowBal (if p = n then th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v) else st.rows n) n = th.rowBal (st.rows n) n := by
    intro n
    split_ifs with h
    · subst h; rw [(hRU _ _ _ _ _ _).1]; simp
    · rfl
  simp only [hbal, Bool.eq_false_iff, ne_eq, hHV']
  rw [hHV'] at hv
  rcases hv with hv | ⟨hA, hB2, hV2⟩
  · obtain ⟨n, hn, h1, h2⟩ := h_choosable Q B1 B2 A V2 V1 hlt hv hne hQ
    refine ⟨n, hn, h1, ?_⟩
    rintro (h | ⟨rfl, h3, _⟩)
    · simp [h2] at h
    · omega
  · have hV : V2 = v := hinj _ _ hV2
    subst hV
    obtain ⟨n0, hn0Q, hn0Qp⟩ := hQA Q Qp hQ hQp
    have hb_n0 := hBal n0 hn0Qp
    have hle := h_view_bal_le p n0
    by_cases hn : th.hasVote st.msgs n0 B1 (th.someVote V1) = true
    · have hr := h_view_reflects_vote n0 B1 _ p hn (by omega)
      have hB1nn := h_vote_nonneg _ _ _ hn
      rcases hcase with hall | ⟨r, hr', hr0, hrb, hrmax, hrv⟩
      · have := hall n0 hn0Qp; omega
      · have hrec := h_view_vote_recorded p r hr0
        rw [hrv] at hrec
        have hmax := hrmax n0 hn0Qp
        by_cases hc : B1 = th.rowVBal (st.rows p) r
        · rw [hc] at hn
          have := h_vote_unique n0 _ _ r _ hn hrec
          exact absurd (hinj _ _ this) hne
        · obtain ⟨n, hnQ, h1, h2⟩ := h_choosable Q B1 (th.rowVBal (st.rows p) r) r V2 V1 (by omega) hrec hne hQ
          refine ⟨n, hnQ, h1, ?_⟩
          rintro (h | ⟨rfl, h3, _⟩)
          · simp [h2] at h
          · omega
    · refine ⟨n0, hn0Q, by omega, ?_⟩
      rintro (h | ⟨_, h3, _⟩)
      · exact hn h
      · omega

@[veil]
theorem OnMessage_choosable (ρ : Type) (σ : Type) (participant : Type)
    [participant_dec_eq : DecidableEq.{1} participant] [participant_inhabited : Inhabited.{1} participant]
    (value : Type) [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (ballot : Type)
    [ballot_dec_eq : DecidableEq.{1} ballot] [ballot_inhabited : Inhabited.{1} ballot] (stateRow : Type)
    [stateRow_dec_eq : DecidableEq.{1} stateRow] [stateRow_inhabited : Inhabited.{1} stateRow] (message : Type)
    [message_dec_eq : DecidableEq.{1} message] [message_inhabited : Inhabited.{1} message] (voteValue : Type)
    [voteValue_dec_eq : DecidableEq.{1} voteValue] [voteValue_inhabited : Inhabited.{1} voteValue]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (State.Label.toCodomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (State.Label.toCodomain participant value ballot (Finset participant) stateRow message (Finset message)
            voteValue __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory participant value ballot (Finset participant) stateRow message (Finset message) voteValue)
        ρ] :
    ∀ (q : participant),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@OnMessage.ext ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited
          ballot ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub q)
        (@Assumptions ρ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited ρ_sub)
        (@Invariants ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@choosable ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [choosable, msg_from_not_to, msg_vbal_le_bal, msg_from_bal_nonneg, own_vote_recorded, vbal_le_bal]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hru,hmf,hmt,hms,_,_,_,hhv,_⟩ := has
  intro hm hq
  have hne : q ≠ th.mFrom a := fun h => h_msg_from_not_to a hm (h ▸ hq)
  have hvb := h_msg_vbal_le_bal (th.mFrom a) a hm
  have hnn := h_msg_from_bal_nonneg a hm
  set p := th.mFrom a with hp
  set ppBal := th.rowBal (th.mState a) p with hppB
  set ppVBal := th.rowVBal (th.mState a) p with hppVB
  set ppVVal := th.rowVVal (th.mState a) p with hppVV
  set maxB := (if ppBal < th.rowBal (st.rows q) q then th.rowBal (st.rows q) q else ppBal) with hmaxB
  set maxBV := (if maxB ≤ ppVBal then ppVBal else th.rowVBal (st.rows q) q) with hmaxBV
  set maxVV := (if maxB ≤ ppVBal then ppVVal else th.rowVVal (st.rows q) q) with hmaxVV
  set qpBal := (if ppBal < th.rowBal (st.rows q) p then th.rowBal (st.rows q) p else ppBal) with hqpB
  set qpVBal := (if ppVBal < th.rowVBal (st.rows q) p then th.rowVBal (st.rows q) p else ppVBal) with hqpVB
  set qpVVal := (if th.rowVBal (st.rows q) p ≤ ppVBal then ppVVal else th.rowVVal (st.rows q) p) with hqpVV
  set U := th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qpBal qpVBal qpVVal with hU
  have hB1 : th.rowBal (st.rows q) q ≤ maxB := by
    rw [hmaxB]; split_ifs <;> omega
  have hB2 : ppBal ≤ maxB := by
    rw [hmaxB]; split_ifs <;> omega
  have hUb : th.rowBal U q = maxB := by
    rw [hU, (hru _ _ _ _ _ q).1, if_neg hne, (hru _ _ _ _ _ q).1, if_pos rfl]
  have hUv : th.rowVBal U q = maxBV := by
    rw [hU, (hru _ _ _ _ _ q).2.1, if_neg hne, (hru _ _ _ _ _ q).2.1, if_pos rfl]
  have hUw : th.rowVVal U q = maxVV := by
    rw [hU, (hru _ _ _ _ _ q).2.2, if_neg hne, (hru _ _ _ _ _ q).2.2, if_pos rfl]
  have hbal' : ∀ n, th.rowBal (st.rows n) n ≤ th.rowBal (if q = n then U else st.rows n) n := by
    intro n
    by_cases h : q = n
    · subst h
      rw [if_pos rfl, hUb]; exact hB1
    · rw [if_neg h]
  have main : ∀ M : Finset message,
      (∀ A C W, th.hasVote M A C W = true → th.hasVote st.msgs A C W = true ∨
        (A = q ∧ C = maxB ∧ C = maxBV ∧ W = maxVV)) →
      ∀ (Q : Finset participant) (B1 B2 : ℤ) (A : participant) (V2 V1 : value),
        B1 < B2 → th.hasVote M A B2 (th.someVote V2) = true → ¬V1 = V2 →
        th.NP + 1 ≤ 2 * ↑Q.card →
        ∃ n ∈ Q, B1 < th.rowBal (if q = n then U else st.rows n) n ∧
          th.hasVote M n B1 (th.someVote V1) = false := by
    intro M hM Q B1 B2 A V2 V1 hlt hv hV hQ
    have pre : ∃ A', th.hasVote st.msgs A' B2 (th.someVote V2) = true := by
      rcases hM A B2 _ hv with h | ⟨hA, hC, hC2, hW⟩
      · exact ⟨A, h⟩
      · by_cases hc : maxB ≤ ppVBal
        · refine ⟨p, ?_⟩
          rw [hhv]
          have e1 : maxBV = ppVBal := by rw [hmaxBV, if_pos hc]
          have e2 : maxVV = ppVVal := by rw [hmaxVV, if_pos hc]
          refine ⟨a, hm, rfl, ?_, ?_, ?_⟩
          · omega
          · omega
          · exact e2.symm.trans hW.symm
        · refine ⟨q, ?_⟩
          have e1 : maxBV = th.rowVBal (st.rows q) q := by rw [hmaxBV, if_neg hc]
          have e2 : maxVV = th.rowVVal (st.rows q) q := by rw [hmaxVV, if_neg hc]
          have := h_own_vote_recorded q (by omega)
          rw [← e1, ← e2, ← hC2, ← hW] at this
          exact this
    obtain ⟨A', hA'⟩ := pre
    obtain ⟨n, hn, h1, h2⟩ := h_choosable Q B1 B2 A' V2 V1 hlt hA' hV hQ
    refine ⟨n, hn, ?_, ?_⟩
    · have := hbal' n; omega
    · by_contra hcon
      have hcon' : th.hasVote M n B1 (th.someVote V1) = true := by simpa using hcon
      rcases hM n B1 _ hcon' with h | ⟨hn1, hB, _, _⟩
      · rw [h] at h2; exact absurd h2 (by simp)
      · subst hn1
        omega
  split
  · apply main
    intro A C W h
    rw [hhv] at h
    obtain ⟨m, hmem, hf, h1, h2, h3⟩ := h
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | hmem'
    · rw [hmf] at hf
      rw [hms] at h1 h2 h3
      subst hf
      right
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [hUb] at h1; exact h1.symm
      · rw [hUv] at h2; exact h2.symm
      · rw [hUw] at h3; exact h3.symm
    · left
      rw [hhv]
      exact ⟨m, hmem', hf, h1, h2, h3⟩
  · apply main
    intro A C W h
    left; exact h
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/tencent-paxos-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TencentPaxos
