import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetMembers

/-! Faithful finite-function translation of TPaxosWithProofModel.tla and
TPaxosWithProofDefs.tla.
Ballots use integer arithmetic with nonnegative guards. Subsets, state rows and
messages have extensional data laws; no order or serialization is introduced. -/
veil module TencentPaxos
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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TencentPaxos
