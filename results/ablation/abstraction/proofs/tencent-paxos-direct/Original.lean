import VeilChain
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetMembers
import VeilRefinement

/-!
# Tencent Paxos — consistency

Two quorums cannot choose different values. Start at `Consistency` and
`vote_safe` for the argument, then see the three explicit proofs and the final
theorem `TencentConsistency` in `Safety.lean`. InVeil checks the other invariant obligations
with SMT. The audit lists the solver results used as axioms.
-/

/-! ## Model

Faithful finite-function translation of TPaxosWithProofModel.tla and
TPaxosWithProofDefs.tla.
Ballots use integer arithmetic with nonnegative guards. Subsets, state rows and
messages have extensional data laws; no order or serialization is introduced. -/
veil module TencentPaxos
set_option veil.smt.finiteModelFind false
set_option veil.smt.monoFallback true
set_option veil.smt.timeout 50
set_option veil.smt.rlimit 1000000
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

/-! ## Strengthening the invariant -/
-- Notation: st[p][q] = (rowBal, rowVBal, rowVVal) of `rows p` at `q`;
-- a vote (a, c, w) is `hasVote msgs a c w` (a message from a whose own entry is (c, c, w)).

-- ===== Representation (basic) =====

-- OnMessage replies to the sender; the receiver is in `mTo`, so p ≠ q needs this.
invariant [msg_not_to_self] FinSet.mem M msgs → ¬ FinSet.mem (mFrom M) (mTo M)

-- Every entry's maxVBal is at most its maxBal (OnMessage self-update case analysis).
invariant [row_vbal_le_bal] rowVBal (rows P) Q ≤ rowBal (rows P) Q

-- Same for the rows carried by messages.
invariant [msg_vbal_le_bal] FinSet.mem M msgs → rowVBal (mState M) Q ≤ rowBal (mState M) Q

-- Every message's sender entry has a real ballot (so votes are at ballots ≥ 0).
invariant [msg_sender_bal_nonneg] FinSet.mem M msgs → (0 : Int) ≤ rowBal (mState M) (mFrom M)

-- ===== Knowledge is bounded by the truth =====

-- components: bal
invariant [row_bal_le_self] rowBal (rows P) Q ≤ rowBal (rows Q) Q

-- components: bal
invariant [msg_bal_le_self] FinSet.mem M msgs → rowBal (mState M) Q ≤ rowBal (rows Q) Q

-- ===== Votes =====

-- components: vote
invariant [vote_nonneg] hasVote msgs A C X → (0 : Int) ≤ C

-- A participant's own maxVBal is at least each ballot it voted in.
-- components: vote
invariant [vote_le_self_vbal] hasVote msgs A C X → C ≤ rowVBal (rows A) A

-- One value per ballot.
-- components: vote
invariant [vote_unique] hasVote msgs A1 C X1 → hasVote msgs A2 C X2 → X1 = X2

-- Every voted pair recorded in a row was voted by someone.
-- components: vote
invariant [row_vote_backed] rowVBal (rows P) Q = C → rowVVal (rows P) Q = X → (0 : Int) ≤ C →
  ∃ A, hasVote msgs A C X

-- Every voted pair recorded in a message was voted by someone.
-- components: vote
invariant [msg_vote_backed] FinSet.mem M msgs → rowVBal (mState M) Q = C → rowVVal (mState M) Q = X →
  (0 : Int) ≤ C → ∃ A, hasVote msgs A C X

-- ===== Promises =====

-- A known promise (maxBal) of q above a ballot q voted in reports a maxVBal at least that ballot.
-- components: promise, vote, bal
invariant [row_promise] hasVote msgs Q C X → C < rowBal (rows P) Q → C ≤ rowVBal (rows P) Q

-- components: promise, vote, bal
invariant [msg_promise] FinSet.mem M msgs → hasVote msgs Q C X → C < rowBal (mState M) Q →
  C ≤ rowVBal (mState M) Q

-- ===== Safety core =====

-- A vote (b, v) makes every lower ballot c safe: no other value w can be chosen at c.
-- components: safe, promise, vote, bal
invariant [vote_safe] hasVote msgs A B V → C < B → X ≠ V → IsQuorum QS →
  ∃ A2, FinSet.mem A2 QS ∧ C < rowBal (rows A2) A2 ∧ ¬ hasVote msgs A2 C X

derive [Consistency] from [vote_safe, vote_unique]

set_option veil.smt.finiteModelFind true
#gen_spec
set_option veil.smt.finiteModelFind false

/-! ## Explicit proofs -/

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-! ### Agreement follows from vote safety and uniqueness -/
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
          (@vote_unique ρ σ participant participant_dec_eq participant_inhabited value value_dec_eq value_inhabited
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
  unveil_named [vote_safe, vote_unique]
  obtain ⟨-, hbinj, -, -, -, -, -, -, -, -, -, -, -, -, hsi, -, -, -, -, -, -, -, -, -, -, -, hq⟩ := has
  intro Q1 Q2 hQ1 b1 hv1 hQ2 b2 hv2
  have key : ∀ (W1 W2 : value) (P1 P2 : Finset participant) (c1 c2 : ballot),
      th.NP + 1 ≤ 2 * (P1.card : ℤ) → (∀ a ∈ P1, th.hasVote st.msgs a (th.ballotNumber c1) (th.someVote W1) = true) →
      th.NP + 1 ≤ 2 * (P2.card : ℤ) → (∀ a ∈ P2, th.hasVote st.msgs a (th.ballotNumber c2) (th.someVote W2) = true) →
      th.ballotNumber c1 < th.ballotNumber c2 → W1 = W2 := by
    intro W1 W2 P1 P2 c1 c2 hP1 hw1 hP2 hw2 hlt
    obtain ⟨a2, ha2, -⟩ := hq P2 P2 hP2 hP2
    by_contra hne
    have hne' : ¬ th.someVote W1 = th.someVote W2 := fun h => hne (hsi _ _ h)
    obtain ⟨A2, hA2, -, hf⟩ := h_vote_safe P1 a2 _ _ _ _ (hw2 a2 ha2) hlt hne' hP1
    have := hw1 A2 hA2
    rw [hf] at this
    exact absurd this (by decide)
  rcases lt_trichotomy (th.ballotNumber b1) (th.ballotNumber b2) with h | h | h
  · exact key V1 V2 Q1 Q2 b1 b2 hQ1 hv1 hQ2 hv2 h
  · obtain ⟨a, ha1, ha2⟩ := hq Q1 Q2 hQ1 hQ2
    have := h_vote_unique a _ _ a _ (hv1 a ha1) (h ▸ hv2 a ha2)
    exact hsi _ _ this
  · exact (key V2 V1 Q2 Q1 b2 b1 hQ2 hv2 hQ1 hv1 h).symm

/-! ### Accept preserves vote safety -/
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
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue_dec_eq voteValue_inhabited
          χ_rep χ_rep_lawful]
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
          (@_root_.TencentPaxos.proof_inst.messageMembers message message_dec_eq) voteValue_dec_eq voteValue_inhabited
          χ_rep χ_rep_lawful] :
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
  unveil_named [vote_safe, row_promise, row_bal_le_self, row_vote_backed, vote_unique, vote_nonneg] (assumptions := [row_update, message_from, message_state, has_vote, QuorumAssumption])
  intro Q k hk hnn hmod hacc hne hQc hQbal hdisj A B V C X hnew hCB hXV hQS
  have hbal : ∀ A2, th.rowBal (if p = A2 then th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v) else st.rows A2) A2 = th.rowBal (st.rows A2) A2 := by
    intro A2
    by_cases h : p = A2
    · subst h
      simp [h_row_update]
    · simp [h]
  have hold : ∀ A2 C X, th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v))) st.msgs) A2 C X = true → (A2 = p ∧ C = th.rowBal (st.rows p) p ∧ X = th.someVote v) ∨ th.hasVote st.msgs A2 C X = true := by
    intro A2 C X h
    rw [h_has_vote] at h
    obtain ⟨m, hm, hf, hb, hvb, hvv⟩ := h
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · left
      simp [h_message_from, h_message_state, h_row_update] at hf hb hvb hvv
      subst hf
      simp [h_row_update] at hb hvb hvv
      exact ⟨rfl, hb.symm, hvv.symm⟩
    · right
      rw [h_has_vote]
      exact ⟨m, hm, hf, hb, hvb, hvv⟩
  have lift : (∃ A2 ∈ QS, C < th.rowBal (st.rows A2) A2 ∧ th.hasVote st.msgs A2 C X = false) → ∃ A2 ∈ QS,
        C < th.rowBal (if p = A2 then th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v) else st.rows A2) A2 ∧
          th.hasVote (insert (th.makeMessage p (th.others p) (th.rowUpdate (st.rows p) p (th.rowBal (st.rows p) p) (th.rowBal (st.rows p) p) (th.someVote v))) st.msgs) A2 C X = false := by
    rintro ⟨A2, hA2, hC, hno⟩
    refine ⟨A2, hA2, by rw [hbal]; exact hC, ?_⟩
    by_contra hcon
    have hcon' := hold A2 C X (by simpa using hcon)
    rcases hcon' with ⟨h1, h2, h3⟩ | h
    · subst h1
      omega
    · simp [hno] at h
  apply lift
  rcases (or_comm.1 (hold A B V hnew)) with hold' | ⟨h1, h2, h3⟩
  · exact h_vote_safe QS A B V C X hold' hCB hXV hQS
  · subst h2 h3
    obtain ⟨a, haQ, haQS⟩ := h_QuorumAssumption Q QS hQc hQS
    have hCa : C < th.rowBal (st.rows p) a := by rw [hQbal a haQ]; exact hCB
    have hba : C < th.rowBal (st.rows a) a := lt_of_lt_of_le hCa (h_row_bal_le_self p a)
    by_cases hh : th.hasVote st.msgs a C X = true
    · have hle := h_row_promise a C X p hh hCa
      have hnn' := h_vote_nonneg a C X hh
      rcases hdisj with hall | ⟨r, hrQ, hr0, hrb, hrmax, hrv⟩
      · have := hall a haQ
        omega
      · have hCr : C ≤ th.rowVBal (st.rows p) r := le_trans hle (hrmax a haQ)
        obtain ⟨A0, hA0⟩ := h_row_vote_backed p r hr0
        rw [hrv] at hA0
        rcases hCr.lt_or_eq with hlt | heq
        · exact h_vote_safe QS A0 _ _ C X hA0 hlt hXV hQS
        · rw [← heq] at hA0
          exact absurd (h_vote_unique A0 C _ a X hA0 hh).symm hXV
    · exact ⟨a, haQS, hba, by simpa using hh⟩

/-! ### OnMessage preserves vote safety -/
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
  unveil_named [vote_safe, row_vote_backed, msg_vbal_le_bal, msg_sender_bal_nonneg, msg_not_to_self, row_vbal_le_bal] (assumptions := [has_vote, row_update, message_from, message_state])
  intro hm hq
  have hpq : q ≠ th.mFrom a := fun h => h_msg_not_to_self a hm (by rw [← h]; exact hq)
  have h1 := h_msg_vbal_le_bal a (th.mFrom a) hm
  have h2 := h_msg_sender_bal_nonneg a hm
  have h3 := h_row_vbal_le_bal q q
  have hins : ∀ (n : message) (S' : Finset message) (A : participant) (B : ℤ) (V : voteValue),
      th.hasVote (insert n S') A B V = true →
      th.hasVote S' A B V = true ∨ (th.mFrom n = A ∧ th.rowBal (th.mState n) A = B ∧ th.rowVBal (th.mState n) A = B ∧ th.rowVVal (th.mState n) A = V) := by
    intro n S' A B V h
    rw [h_has_vote] at h
    obtain ⟨m, hmm, hf⟩ := h
    rw [Finset.mem_insert] at hmm
    rcases hmm with rfl | hmm
    · exact Or.inr hf
    · exact Or.inl ((h_has_vote _ _ _ _).2 ⟨m, hmm, hf⟩)
  generalize hfp : th.mFrom a = p at *
  generalize hS : th.mState a = S at *
  generalize hrq : st.rows q = Rq at *
  set sq := th.rowBal Rq q with hsq
  set ppBal := th.rowBal S p with hppBal
  set ppVBal := th.rowVBal S p with hppVBal
  set ppVVal := th.rowVVal S p with hppVVal
  set maxB := (if ppBal < sq then sq else ppBal) with hmaxB
  set maxBV := (if maxB ≤ ppVBal then ppVBal else th.rowVBal Rq q) with hmaxBV
  set maxVV := (if maxB ≤ ppVBal then ppVVal else th.rowVVal Rq q) with hmaxVV
  set qpBal := (if ppBal < th.rowBal Rq p then th.rowBal Rq p else ppBal) with hqpBal
  set qpVBal := (if ppVBal < th.rowVBal Rq p then th.rowVBal Rq p else ppVBal) with hqpVBal
  set qpVVal := (if th.rowVBal Rq p ≤ ppVBal then ppVVal else th.rowVVal Rq p) with hqpVVal
  have hR1 : th.rowBal (th.rowUpdate (th.rowUpdate Rq q maxB maxBV maxVV) p qpBal qpVBal qpVVal) q = maxB := by
    rw [(h_row_update _ _ _ _ _ _).1, if_neg hpq, (h_row_update _ _ _ _ _ _).1, if_pos rfl]
  have hR2 : th.rowVBal (th.rowUpdate (th.rowUpdate Rq q maxB maxBV maxVV) p qpBal qpVBal qpVVal) q = maxBV := by
    rw [(h_row_update _ _ _ _ _ _).2.1, if_neg hpq, (h_row_update _ _ _ _ _ _).2.1, if_pos rfl]
  have hR3 : th.rowVVal (th.rowUpdate (th.rowUpdate Rq q maxB maxBV maxVV) p qpBal qpVBal qpVVal) q = maxVV := by
    rw [(h_row_update _ _ _ _ _ _).2.2, if_neg hpq, (h_row_update _ _ _ _ _ _).2.2, if_pos rfl]
  generalize th.rowUpdate (th.rowUpdate Rq q maxB maxBV maxVV) p qpBal qpVBal qpVVal = R at *
  have hge : sq ≤ maxB := by rw [hmaxB]; split_ifs <;> omega
  have hge2 : ppBal ≤ maxB := by rw [hmaxB]; split_ifs <;> omega
  have hold : ∀ (B : ℤ) (V : voteValue), th.rowBal R q = B → th.rowVBal R q = B → th.rowVVal R q = V →
      ∃ A', th.hasVote st.msgs A' B V = true := by
    intro B V e1 e2 e3
    rw [hR1] at e1
    rw [hR2] at e2
    rw [hR3] at e3
    by_cases hc : maxB ≤ ppVBal
    · have e4 : maxBV = ppVBal := by rw [hmaxBV, if_pos hc]
      have e5 : maxVV = ppVVal := by rw [hmaxVV, if_pos hc]
      refine ⟨p, (h_has_vote _ _ _ _).2 ⟨a, hm, hfp, ?_, ?_, ?_⟩⟩
      · rw [hS]; omega
      · rw [hS]; omega
      · rw [hS, ← hppVVal]; rw [← e3, e5]
    · have e4 : maxBV = th.rowVBal Rq q := by rw [hmaxBV, if_neg hc]
      have e5 : maxVV = th.rowVVal Rq q := by rw [hmaxVV, if_neg hc]
      have := h_row_vote_backed q q (by rw [hrq]; omega)
      rw [hrq] at this
      obtain ⟨A0, hA0⟩ := this
      refine ⟨A0, ?_⟩
      have f1 : th.rowVBal Rq q = B := by omega
      have f2 : th.rowVVal Rq q = V := by rw [← e3, e5]
      rw [f1, f2] at hA0
      exact hA0
  by_cases hc : th.rowBal S q < th.rowBal R q ∨ th.rowVBal S q < th.rowVBal R q
  · rw [if_pos hc]
    intro QS A B V C X hv hCB hXV hQ
    have hv' : ∃ A', th.hasVote st.msgs A' B V = true := by
      rcases hins _ _ _ _ _ hv with h | ⟨e0, e1, e2, e3⟩
      · exact ⟨A, h⟩
      · rw [h_message_state, h_message_from] at *
        exact hold B V (by rw [← e0] at e1; exact e1) (by rw [← e0] at e2; exact e2) (by rw [← e0] at e3; exact e3)
    obtain ⟨A', hA'⟩ := hv'
    obtain ⟨A2, hA2, hb, hv2⟩ := h_vote_safe QS A' B V C X hA' hCB hXV hQ
    refine ⟨A2, hA2, ?_, ?_⟩
    · by_cases hqa : q = A2
      · subst hqa
        rw [if_pos rfl, hR1]
        rw [hrq] at hb
        omega
      · rw [if_neg hqa]; exact hb
    · rw [Bool.eq_false_iff]
      intro hv3
      rcases hins _ _ _ _ _ hv3 with h | ⟨e0, e1, e2, e3⟩
      · rw [h] at hv2; exact absurd hv2 (by simp)
      · rw [h_message_state, h_message_from] at *
        subst e0
        rw [hR1] at e1
        rw [hrq] at hb
        omega
  · rw [if_neg hc]
    intro QS A B V C X hv hCB hXV hQ
    obtain ⟨A2, hA2, hb, hv2⟩ := h_vote_safe QS A B V C X hv hCB hXV hQ
    refine ⟨A2, hA2, ?_, hv2⟩
    by_cases hqa : q = A2
    · subst hqa
      rw [if_pos rfl, hR1]
      rw [hrq] at hb
      omega
    · rw [if_neg hqa]; exact hb
end InVeilProofs

/-! ## Premises for the SMT checks

The three actions share premise sets for most preservation goals.
For vote provenance, each action reads a different subset of the message and
row operations. The lists below select hypotheses, leaving every conclusion intact.
-/

open Lean Veil in
run_cmd do
  let mod ← getCurrentModule
  let basic := #[`Consistency, `msg_not_to_self, `msg_sender_bal_nonneg, `msg_vbal_le_bal, `row_vbal_le_bal]
  let limits := #[`msg_bal_le_self, `row_bal_le_self]
  let promises := #[`msg_promise, `row_promise, `vote_safe]
  let votes := #[`msg_vote_backed, `row_vote_backed, `vote_le_self_vbal, `vote_nonneg, `vote_unique]
  let row := #[`has_vote, `messages_insert, `row_update]
  let msg := #[`has_vote, `message_from, `message_state, `messages_insert, `row_update]
  let rung (cs : Array Name) : HarnessRung :=
    { tag := "step", premises := some cs, frame := "off", fmf := some false }
  let provenance (cs assumptions : Array Name) : HarnessRung :=
    { rung cs with assumptions := some assumptions, rlimit := some 18000000, timeout := some 60 }
  let mut rs : Std.HashMap (String × String) (Array HarnessRung) := {}
  for actName in ["Prepare", "OnMessage", "Accept"] do
    for c in ["msg_not_to_self", "msg_sender_bal_nonneg", "msg_vbal_le_bal", "row_vbal_le_bal"] do
      rs := rs.insert (actName, c) #[rung basic]
    for c in ["row_bal_le_self", "msg_bal_le_self"] do
      rs := rs.insert (actName, c) #[rung (basic ++ limits ++ promises)]
    for c in ["vote_nonneg", "vote_le_self_vbal", "vote_unique"] do
      rs := rs.insert (actName, c) #[rung (basic ++ votes ++ promises)]
    for c in ["row_promise", "msg_promise", "vote_safe"] do
      if c != "vote_safe" || actName == "Prepare" then
        rs := rs.insert (actName, c) #[rung (basic ++ limits ++ votes ++ promises)]
    let both := #[`msg_vote_backed, `row_vote_backed]
    let rowSources := if actName == "OnMessage" then both else #[`row_vote_backed]
    rs := rs.insert (actName, "row_vote_backed") #[provenance rowSources (if actName == "Accept" then msg else row)]
    rs := rs.insert (actName, "msg_vote_backed") #[if actName == "Accept" then rung (basic ++ votes ++ promises)
                                                else provenance both msg]
  let models ← IO.mkRef (#[] : Array (String × Json))
  Verifier.withVCManager fun ref => do ref.set (← primaryOnly (← ref.get))
  rungLimits.set (← harnessRungs mod rs models)


-- Generate a Lean theorem for each VC with a proof term. Register VCs discharged
-- by trusted lean-smt answers as axioms. Assemble TencentInductive to prove
-- that every reachable state of this model satisfies the full invariant.
#inveil_gen_theorems (certificate := TencentInductive)

end TencentPaxos
