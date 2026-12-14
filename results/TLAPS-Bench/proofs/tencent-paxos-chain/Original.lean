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
-- Draft invariant for TencentPaxos (v0).
-- Notation: own(p) = row entry rows p at p; view(p,q) = rows p at q;
-- a message's own entry = mState m at mFrom m.

-- Representation: a message is never addressed to its sender, so OnMessage
-- never runs with p = q (the nested-EXCEPT corner case).
invariant [msg_from_not_to]
  ∀ M : message, FinSet.mem M msgs → ¬ FinSet.mem (mFrom M) (mTo M)

-- Representation: vbal ≤ bal in every row entry and every message entry.
invariant [row_vbal_le_bal]
  ∀ P Q : participant, rowVBal (rows P) Q ≤ rowBal (rows P) Q
invariant [msg_vbal_le_bal]
  ∀ (M : message) (Q : participant), FinSet.mem M msgs →
    rowVBal (mState M) Q ≤ rowBal (mState M) Q

-- Monotone bal: a message's own entry and every view lag the owner's bal.
invariant [msg_bal_le_own]
  ∀ M : message, FinSet.mem M msgs →
    rowBal (mState M) (mFrom M) ≤ rowBal (rows (mFrom M)) (mFrom M)
invariant [view_bal_le_own]
  ∀ P Q : participant, rowBal (rows P) Q ≤ rowBal (rows Q) Q

-- Argument: every vbal/vval pair held in a row or a message is a recorded vote.
invariant [view_vote_recorded]
  ∀ P Q : participant, 0 ≤ rowVBal (rows P) Q → hasVote msgs Q (rowVBal (rows P) Q) (rowVVal (rows P) Q)
invariant [msg_view_vote_recorded]
  ∀ (M : message) (Q : participant), FinSet.mem M msgs → 0 ≤ rowVBal (mState M) Q →
    hasVote msgs Q (rowVBal (mState M) Q) (rowVVal (mState M) Q)

-- Representation: every message's own entry has a nonnegative bal (sent after
-- a Prepare/Accept at a ballot, or a reply that took the max with one).
invariant [msg_bal_nonneg]
  ∀ M : message, FinSet.mem M msgs → 0 ≤ rowBal (mState M) (mFrom M)

-- Argument: recorded votes are at nonnegative ballots, at most the voter's vbal.
invariant [vote_nonneg]
  ∀ (A : participant) (C : Int) (X : voteValue), hasVote msgs A C X → 0 ≤ C
invariant [vote_le_own_vbal]
  ∀ (A : participant) (C : Int) (X : voteValue), hasVote msgs A C X → C ≤ rowVBal (rows A) A

-- Argument: no vote strictly between vbal and bal of a recorded entry.
invariant [msg_gap]
  ∀ (M : message) (C : Int) (X : voteValue), FinSet.mem M msgs →
    rowVBal (mState M) (mFrom M) < C → C < rowBal (mState M) (mFrom M) →
    ¬ hasVote msgs (mFrom M) C X
invariant [view_gap]
  ∀ (P Q : participant) (C : Int) (X : voteValue),
    rowVBal (rows P) Q < C → C < rowBal (rows P) Q → ¬ hasVote msgs Q C X

-- Argument: one value per ballot (Accept is the first vote at its ballot,
-- OnMessage copies an existing vote).
invariant [one_value_per_ballot]
  ∀ (A1 A2 : participant) (C : Int) (X1 X2 : voteValue),
    hasVote msgs A1 C X1 → hasVote msgs A2 C X2 → X1 = X2

-- Argument: a vote at B for V makes every other value unchoosable below B
-- (Ivy-style "choosable" invariant with the quorum universally quantified).
invariant [vote_safe]
  ∀ (A : participant) (B C : Int) (V V2 : value) (Q : participantSet),
    hasVote msgs A B (someVote V) → 0 ≤ C → C < B → V2 ≠ V → IsQuorum Q →
    ∃ N : participant, FinSet.mem N Q ∧ C < rowBal (rows N) N ∧ ¬ hasVote msgs N C (someVote V2)

derive [Consistency] from [vote_safe, one_value_per_ballot, vote_nonneg]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Consistency_derived (ρ : Type) (σ : Type) (participant : Type)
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
    ∀ (th : ρ) (st : σ),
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
          voteValue_inhabited ρ_sub th) →
        (@vote_safe ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
            ballot_dec_eq ballot_inhabited (Finset participant)
            (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
            (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
            (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
            stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
            (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
            (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
            (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
            (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
            voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@one_value_per_ballot ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq
              value_inhabited ballot ballot_dec_eq ballot_inhabited (Finset participant)
              (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
              (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
              (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
              stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
              (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
              (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
              (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
              (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
              voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@vote_nonneg ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited
                ballot ballot_dec_eq ballot_inhabited (Finset participant)
                (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
                (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
                (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
                stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
                (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
                (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
                (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
                (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
                voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@Consistency ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited
                ballot ballot_dec_eq ballot_inhabited (Finset participant)
                (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
                (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
                (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
                stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
                (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
                (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
                (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
                (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
                voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [vote_safe, one_value_per_ballot, vote_nonneg]
  obtain ⟨hnn, hbinj, -, -, -, -, -, -, -, -, -, -, -, -, hvinj, -, -, -, -, -, -, -, -, -, -, -, hQA⟩ := has
  have key : ∀ (Q1 Q2 : Finset participant) (k1 k2 : ballot) (W1 W2 : value),
      th.NP + 1 ≤ 2 * (Q1.card : ℤ) → th.NP + 1 ≤ 2 * (Q2.card : ℤ) →
      (∀ a ∈ Q1, th.hasVote st.msgs a (th.ballotNumber k1) (th.someVote W1) = true) →
      (∀ a ∈ Q2, th.hasVote st.msgs a (th.ballotNumber k2) (th.someVote W2) = true) →
      th.ballotNumber k1 < th.ballotNumber k2 → W1 = W2 := by
    intro Q1 Q2 k1 k2 W1 W2 hq1 hq2 hv1 hv2 hlt
    by_contra hne
    obtain ⟨a, ha1, ha2⟩ := hQA Q2 Q2 hq2 hq2
    obtain ⟨N, hN, -, hN2⟩ := h_vote_safe Q1 a (th.ballotNumber k2) (th.ballotNumber k1) W2 W1
      (hv2 a ha1) (hnn k1) hlt hne hq1
    have := hv1 N hN
    rw [hN2] at this
    exact absurd this (by simp)
  intro Q1 Q2 hq1 k1 hv1 hq2 k2 hv2
  rcases lt_trichotomy (th.ballotNumber k1) (th.ballotNumber k2) with h | h | h
  · exact key Q1 Q2 k1 k2 V1 V2 hq1 hq2 hv1 hv2 h
  · obtain ⟨a, ha1, ha2⟩ := hQA Q1 Q2 hq1 hq2
    have h2 := hv2 a ha2
    rw [← h] at h2
    exact hvinj _ _ (h_one_value_per_ballot a a _ _ _ (hv1 a ha1) h2)
  · exact (key Q2 Q1 k2 k1 V2 V1 hq2 hq1 hv2 hv1 h).symm

@[veil]
theorem Prepare_vote_safe (ρ : Type) (σ : Type) (participant : Type) [participant_dec_eq : DecidableEq.{1} participant]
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
        ρ] :
    ∀ (p : participant) (k : ballot),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Prepare.ext ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset participant)
          (@_root_.TencentPaxos.proof_inst.participantSet_dec_eq participant participant_dec_eq)
          (@_root_.TencentPaxos.proof_inst.participantSet_inhabited participant)
          (@_root_.TencentPaxos.proof_inst.ps participant participant_dec_eq) stateRow stateRow_dec_eq
          stateRow_inhabited message message_dec_eq message_inhabited (Finset message)
          (@_root_.TencentPaxos.proof_inst.messageSet_dec_eq message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageSet_inhabited message)
          (@_root_.TencentPaxos.proof_inst.messages message message_dec_eq)
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue voteValue_dec_eq
          voteValue_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub p k)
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
        (@vote_safe ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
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
  unveil_named [vote_safe, row_vbal_le_bal]
  intro hb0 hb1 hlt A B C V V2 hv hC hCB hne hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hru, hfrom, hto, hstate, -, -, -, hhv, -⟩ := has
  have hnew : ∀ (A : participant) (B : ℤ) (X : voteValue),
      th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.ballotNumber k) (th.rowVBal (st.rows p) p) (th.rowVVal (st.rows p) p))) st.msgs) A B X = true →
      th.hasVote st.msgs A B X = true := by
    intro A B X h
    rw [hhv] at h ⊢
    obtain ⟨m, hm, h1, h2, h3, h4⟩ := h
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · exfalso
      rw [hfrom] at h1
      subst h1
      obtain ⟨e1, e2, e3⟩ := hru (st.rows p) p (th.ballotNumber k) (th.rowVBal (st.rows p) p) (th.rowVVal (st.rows p) p) p
      rw [hstate, e1] at h2
      rw [hstate, e2] at h3
      simp at h2 h3
      have := h_row_vbal_le_bal p p
      omega
    · exact ⟨m, hm, h1, h2, h3, h4⟩
  obtain ⟨N, hN, h1, h2⟩ := h_vote_safe Q A B C V V2 (hnew _ _ _ hv) hC hCB hne hQ
  refine ⟨N, hN, ?_, ?_⟩
  · by_cases h : p = N
    · subst h
      rw [if_pos rfl, (hru _ _ _ _ _ _).1, if_pos rfl]
      omega
    · rw [if_neg h]; exact h1
  · exact Bool.eq_false_iff.mpr (fun hc => by have := hnew _ _ _ hc; rw [h2] at this; exact Bool.noConfusion this)

@[veil]
theorem Accept_vote_safe (ρ : Type) (σ : Type) (participant : Type) [participant_dec_eq : DecidableEq.{1} participant]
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
        (@vote_safe ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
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
  unveil_named [vote_safe, view_gap, view_bal_le_own, view_vote_recorded, one_value_per_ballot]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hvinj, -, -, -, hrow, hfrom, -, hstate, -, -, -, hhv, hquor⟩ := has
  intro S k hk hb hpi hacc hvb hS hbal hguard A B C V V2 hv hC hCB hne hQ
  have hvIns : ∀ A' B' V', th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v))) st.msgs) A' B' V' = true ↔ th.hasVote st.msgs A' B' V' = true ∨ (A' = p ∧ B' = th.rowBal (st.rows p) p ∧ V' = th.someVote v) := by
    intro A' B' V'
    rw [hhv, hhv]
    constructor
    · rintro ⟨m, hm, h1, h2, h3, h4⟩
      rw [Finset.mem_insert] at hm
      rcases hm with hm | hm
      · subst hm
        rw [hfrom] at h1
        subst h1
        right
        rw [hstate] at h2 h3 h4
        simp [hrow] at h2 h3 h4
        exact ⟨rfl, h2.symm, h4.symm⟩
      · exact Or.inl ⟨m, hm, h1, h2, h3, h4⟩
    · rintro (⟨m, hm, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨m, Finset.mem_insert_of_mem hm, h1, h2, h3, h4⟩
      · subst h1 h2 h3
        refine ⟨_, Finset.mem_insert_self _ _, hfrom _ _ _, ?_⟩
        rw [hstate]
        simp [hrow]
  have hfalse : ∀ A' B' V', ¬ th.hasVote st.msgs A' B' V' = true → th.hasVote st.msgs A' B' V' = false := fun _ _ _ h => by simpa using h
  have finish : ∀ N ∈ Q, C < th.rowBal (st.rows N) N → th.hasVote st.msgs N C (th.someVote V2) = false →
      ∃ N ∈ Q, C < th.rowBal (if p = N then th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v) else st.rows N) N ∧
        th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v))) st.msgs) N C (th.someVote V2) = false := by
    intro N hN h1 h2
    refine ⟨N, hN, ?_, ?_⟩
    · by_cases hpN : p = N
      · subst hpN
        simpa [hrow] using h1
      · simpa [hpN] using h1
    · apply (Bool.not_eq_true _).mp
      intro h
      rcases (hvIns _ _ _).mp h with h | ⟨h3, h4, h5⟩
      · rw [h] at h2; exact absurd h2 (by simp)
      · subst h3
        omega
  rcases (hvIns _ _ _).mp hv with hvold | ⟨hAp, hBb, hVv⟩
  · obtain ⟨N, hN, h1, h2⟩ := h_vote_safe Q A B C V V2 hvold hC hCB hne hQ
    exact finish N hN h1 h2
  · subst B
    have hVv' : V = v := hvinj _ _ hVv
    subst hVv'
    obtain ⟨n, hnQ, hnS⟩ := hquor Q S hQ hS
    have hbn := hbal n hnS
    have hCn : C < th.rowBal (st.rows n) n := by
      have := h_view_bal_le_own p n
      omega
    rcases hguard with hall | ⟨r, hr, h0, hrb, hmax, hrv⟩
    · apply finish n hnQ hCn
      apply h_view_gap p n C
      · rw [hall n hnS]; omega
      · omega
    · have hmn := hmax n hnS
      rcases lt_trichotomy C (th.rowVBal (st.rows p) r) with hlt | heq | hgt
      · have hrec := h_view_vote_recorded p r h0
        rw [hrv] at hrec
        obtain ⟨N, hN, h1, h2⟩ := h_vote_safe Q r _ C V V2 hrec hC hlt hne hQ
        exact finish N hN h1 h2
      · apply finish n hnQ hCn
        apply hfalse
        intro hn
        have hrec := h_view_vote_recorded p r h0
        rw [hrv] at hrec
        rw [← heq] at hrec
        have := hvinj _ _ (h_one_value_per_ballot _ _ _ _ _ hrec hn)
        exact hne this.symm
      · apply finish n hnQ hCn
        apply h_view_gap p n C
        · omega
        · omega

@[veil]
theorem OnMessage_vote_safe (ρ : Type) (σ : Type) (participant : Type)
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
        (@vote_safe ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited ballot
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
  unveil_named [vote_safe, msg_from_not_to, msg_vbal_le_bal, row_vbal_le_bal, view_vote_recorded]
  intro ha hq
  have hpq : th.mFrom a ≠ q := fun h => h_msg_from_not_to a ha (h ▸ hq)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hru, hfrom, hto, hstate, -, -, -, hhv, -⟩ := has
  have hinc := h_msg_vbal_le_bal a (th.mFrom a) ha
  have hown := h_row_vbal_le_bal q q
  have hvr := h_view_vote_recorded q q
  generalize hp : th.mFrom a = p at *
  generalize hi : th.mState a = inc at *
  simp only [hru, hpq, hpq.symm, if_true, if_false]
  generalize hob : th.rowBal (st.rows q) q = ob at *
  generalize hovb : th.rowVBal (st.rows q) q = ovb at *
  generalize hovv : th.rowVVal (st.rows q) q = ovv at *
  generalize hpb : th.rowBal inc p = ppB at *
  generalize hpvb : th.rowVBal inc p = ppVB at *
  generalize hpvv : th.rowVVal inc p = ppVV at *
  generalize hqb0 : th.rowBal (st.rows q) p = qb0 at *
  generalize hqvb0 : th.rowVBal (st.rows q) p = qvb0 at *
  generalize hqvv0 : th.rowVVal (st.rows q) p = qvv0 at *
  generalize (if ppB < qb0 then qb0 else ppB) = qb at *
  generalize (if ppVB < qvb0 then qvb0 else ppVB) = qvb at *
  generalize (if qvb0 ≤ ppVB then ppVV else qvv0) = qvv at *
  generalize hmB : (if ppB < ob then ob else ppB) = maxB at *
  generalize hmBV : (if maxB ≤ ppVB then ppVB else ovb) = maxBV at *
  generalize hmVV : (if maxB ≤ ppVB then ppVV else ovv) = maxVV at *
  have hB : th.rowBal (th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qb qvb qvv) q = maxB := by
    rw [(hru _ _ _ _ _ _).1, if_neg hpq.symm, (hru _ _ _ _ _ _).1, if_pos rfl]
  have hBV : th.rowVBal (th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qb qvb qvv) q = maxBV := by
    rw [(hru _ _ _ _ _ _).2.1, if_neg hpq.symm, (hru _ _ _ _ _ _).2.1, if_pos rfl]
  have hVV : th.rowVVal (th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qb qvb qvv) q = maxVV := by
    rw [(hru _ _ _ _ _ _).2.2, if_neg hpq.symm, (hru _ _ _ _ _ _).2.2, if_pos rfl]
  have hmax1 : ob ≤ maxB := by rw [← hmB]; split_ifs <;> omega
  have hmax2 : ppB ≤ maxB := by rw [← hmB]; split_ifs <;> omega
  have hrowN : ∀ N, th.rowBal (st.rows N) N ≤ th.rowBal (if q = N then th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qb qvb qvv else st.rows N) N := by
    intro N
    by_cases h : q = N
    · rw [if_pos h, ← h, hB, hob]; exact hmax1
    · rw [if_neg h]
  split
  · intro Q A B C V V2 hv hC hCB hne hQ
    have hvo : ∃ A', th.hasVote st.msgs A' B (th.someVote V) = true := by
      rw [hhv] at hv
      obtain ⟨m, hm, h1, h2, h3, h4⟩ := hv
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · rw [hfrom] at h1
        subst h1
        rw [hstate, hB] at h2
        rw [hstate, hBV] at h3
        rw [hstate, hVV] at h4
        by_cases hc2 : maxB ≤ ppVB
        · rw [if_pos hc2] at hmBV hmVV
          refine ⟨p, (hhv _ _ _ _).2 ⟨a, ha, hp, ?_, ?_, ?_⟩⟩
          · rw [hi, hpb]; omega
          · rw [hi, hpvb]; omega
          · rw [hi, hpvv, hmVV, h4]
        · rw [if_neg hc2] at hmBV hmVV
          have e0 : 0 ≤ ovb := by omega
          have e1 : ovb = B := by omega
          have e2 : ovv = th.someVote V := hmVV.trans h4
          have := hvr e0
          rw [e1, e2] at this
          exact ⟨_, this⟩
      · exact ⟨A, (hhv _ _ _ _).2 ⟨m, hm, h1, h2, h3, h4⟩⟩
    have hnew : ∀ (N : participant) (X : voteValue),
        th.hasVote (insert (th.makeMessage q (th.singleton p) (th.rowUpdate (th.rowUpdate (st.rows q) q maxB maxBV maxVV) p qb qvb qvv)) st.msgs) N C X = true →
        th.hasVote st.msgs N C X = true ∨ (N = q ∧ maxB = C) := by
      intro N X hc
      rw [hhv] at hc
      obtain ⟨m, hm, h1, h2, h3, h4⟩ := hc
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · rw [hfrom] at h1
        subst h1
        rw [hstate, hB] at h2
        right
        exact ⟨rfl, h2⟩
      · left
        exact (hhv _ _ _ _).2 ⟨m, hm, h1, h2, h3, h4⟩
    obtain ⟨A', hA'⟩ := hvo
    obtain ⟨N, hN, h1, h2⟩ := h_vote_safe Q A' B C V V2 hA' hC hCB hne hQ
    refine ⟨N, hN, lt_of_lt_of_le h1 (hrowN N), ?_⟩
    refine Bool.eq_false_iff.mpr (fun hc => ?_)
    rcases hnew N _ hc with h | ⟨hNq, hmC⟩
    · rw [h2] at h; exact Bool.noConfusion h
    · rw [hNq, hob] at h1; omega
  · intro Q A B C V V2 hv hC hCB hne hQ
    obtain ⟨N, hN, h1, h2⟩ := h_vote_safe Q A B C V V2 hv hC hCB hne hQ
    exact ⟨N, hN, lt_of_lt_of_le h1 (hrowN N), h2⟩
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/tencent-paxos-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TencentPaxos
