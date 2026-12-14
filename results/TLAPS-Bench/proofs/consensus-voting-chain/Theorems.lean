import VeilRefinement.Frontend

/-! Translation of `Consensus/VotingModel.tla` and the `Inv` and
    `Consistency` of `Consensus/VotingDefs.tla` (theorems `Invariant` and
    `Consistent` of `Consensus/Voting.tla`).

    The ranked ballot carrier represents `Ballot == Nat` and the `-1` sentinel.
    `Quorum` is a sort with an immutable membership relation; `QuorumAssumption`
    is the intersection `assumption` (`Q \subseteq Acceptor` is a sort fact). -/
veil module ConsensusVoting

-- CONSTANT Value, Acceptor, Quorum
type value
type acceptor
type quorum
type ballot

-- The carrier represents -1 and every natural number through ballotNumber.
immutable individual noBallot : ballot
immutable function ballotNumber : ballot → Int

-- Membership predicates allow all three source sets to be empty.
immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation isQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- VARIABLES votes, maxBal
-- votes[a] \ni <<b, v>>  is  vote a b v
relation vote : acceptor → ballot → value → Bool
function maxBal : acceptor → ballot

#gen_state

-- ASSUME QuorumAssumption ==
--     /\ \A Q \in Quorum : Q \subseteq Acceptor        (sort fact)
--     /\ \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}
assumption [QuorumSubset]
  ∀ a Q, isQuorum Q → member a Q → isAcceptor a
assumption [QuorumAssumption]
  ∀ (Q1 Q2 : quorum), isQuorum Q1 → isQuorum Q2 → ∃ (a : acceptor), member a Q1 ∧ member a Q2

assumption [NoBallotNumber] ballotNumber noBallot = -1
assumption [BallotNumberRange]
  ∀ b : ballot, -1 ≤ ballotNumber b
assumption [BallotNumberInjective]
  ∀ (b c : ballot), ballotNumber b = ballotNumber c → b = c
assumption [BallotNumbersComplete]
  ∀ i : Int, 0 ≤ i → ∃ b : ballot, ballotNumber b = i

-- VotedFor(a, b, v) == <<b, v>> \in votes[a]
ghost relation VotedFor (a : acceptor) (b : ballot) (v : value) := vote a b v

-- DidNotVoteAt(a, b) == \A v \in Value : ~ VotedFor(a, b, v)
ghost relation DidNotVoteAt (a : acceptor) (b : ballot) := ∀ v, isValue v → ¬ vote a b v

-- ShowsSafeAt(Q, b, v) ==
--   /\ \A a \in Q : maxBal[a] \geq b
--   /\ \E c \in -1..(b-1) :
--       /\ (c # -1) => \E a \in Q : VotedFor(a, c, v)
--       /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
ghost relation ShowsSafeAt (Q : quorum) (b : ballot) (v : value) :=
  (∀ a, member a Q → ballotNumber (maxBal a) ≥ ballotNumber b) ∧
  (∃ c : ballot, ballotNumber c < ballotNumber b ∧
    (c ≠ noBallot → ∃ a, member a Q ∧ vote a c v) ∧
    (∀ (d : ballot) (a : acceptor),
      ballotNumber c < ballotNumber d ∧ ballotNumber d < ballotNumber b ∧ member a Q →
      ∀ w, isValue w → ¬ vote a d w))

-- Init == /\ votes = [a \in Acceptor |-> {}]
--         /\ maxBal = [a \in Acceptor |-> -1]
after_init {
  vote A B V := false
  maxBal A := noBallot
}

-- IncreaseMaxBal(a, b) ==
--   /\ b > maxBal[a]
--   /\ maxBal' = [maxBal EXCEPT ![a] = b]
--   /\ UNCHANGED votes
action IncreaseMaxBal (a : acceptor) {
  require isAcceptor a
  let b : ballot ← pick
  require b ≠ noBallot
  require ballotNumber b > ballotNumber (maxBal a)
  maxBal a := b
}

-- VoteFor(a, b, v) ==
--     /\ maxBal[a] <= b
--     /\ \A vt \in votes[a] : vt[1] # b
--     /\ \A c \in Acceptor \ {a} :
--          \A vt \in votes[c] : (vt[1] = b) => (vt[2] = v)
--     /\ \E Q \in Quorum : ShowsSafeAt(Q, b, v)
--     /\ votes' = [votes EXCEPT ![a] = votes[a] \cup {<<b, v>>}]
--     /\ maxBal' = [maxBal EXCEPT ![a] = b]
action VoteFor (a : acceptor) (v : value) {
  require isAcceptor a ∧ isValue v
  let b : ballot ← pick
  require b ≠ noBallot
  require ballotNumber (maxBal a) ≤ ballotNumber b
  require ∀ w, isValue w → ¬ vote a b w
  require ∀ (c : acceptor) (w : value), c ≠ a → isAcceptor c → isValue w → vote c b w → w = v
  require ∃ Q, isQuorum Q ∧ ShowsSafeAt Q b v
  vote a b v := true
  maxBal a := b
}

-- Select the ballot inside each action so the existing action labels stay fixed.
-- Next == \E a \in Acceptor, b \in Ballot :
--            \/ IncreaseMaxBal(a, b)
--            \/ \E v \in Value : VoteFor(a, b, v)

-- ChosenAt(b, v) == \E Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
ghost relation ChosenAt (b : ballot) (v : value) :=
  ∃ Q, isQuorum Q ∧ ∀ a, member a Q → vote a b v

-- chosen == {v \in Value : \E b \in Ballot : ChosenAt(b, v)}
ghost relation chosen (v : value) := isValue v ∧ ∃ b : ballot, b ≠ noBallot ∧ ChosenAt b v

-- CannotVoteAt(a, b) == /\ maxBal[a] > b
--                       /\ DidNotVoteAt(a, b)
ghost relation CannotVoteAt (a : acceptor) (b : ballot) :=
  ballotNumber (maxBal a) > ballotNumber b ∧ ∀ w, isValue w → ¬ vote a b w

-- NoneOtherChoosableAt(b, v) ==
--     \E Q \in Quorum : \A a \in Q : VotedFor(a, b, v) \/ CannotVoteAt(a, b)
ghost relation NoneOtherChoosableAt (b : ballot) (v : value) :=
  ∃ Q, isQuorum Q ∧ ∀ a, member a Q → (vote a b v ∨ CannotVoteAt a b)

-- SafeAt(b, v) == \A c \in 0..(b-1) : NoneOtherChoosableAt(c, v)
ghost relation SafeAt (b : ballot) (v : value) :=
  ∀ c : ballot, c ≠ noBallot ∧ ballotNumber c < ballotNumber b → NoneOtherChoosableAt c v

-- Inv == TypeOK /\ VotesSafe /\ OneValuePerBallot, where
-- TypeOK == /\ votes \in [Acceptor -> SUBSET (Ballot \X Value)]
--           /\ maxBal \in [Acceptor -> Ballot \cup {-1}]
-- VotesSafe == \A a \in Acceptor, b \in Ballot, v \in Value :
--                  VotedFor(a, b, v) => SafeAt(b, v)
-- OneValuePerBallot == \A a1, a2 \in Acceptor, b \in Ballot, v1, v2 \in Value :
--                  VotedFor(a1, b, v1) /\ VotedFor(a2, b, v2) => (v1 = v2)
safety [Inv]
  -- TypeOK
  (∀ (a : acceptor) (v : value), isAcceptor a → isValue v → ¬ vote a noBallot v) ∧
  -- VotesSafe
  (∀ (a : acceptor) (b : ballot) (v : value), isAcceptor a → isValue v → b ≠ noBallot → vote a b v → SafeAt b v) ∧
  -- OneValuePerBallot
  (∀ (a1 a2 : acceptor) (b : ballot) (v1 v2 : value),
    isAcceptor a1 → isAcceptor a2 → isValue v1 → isValue v2 →
    b ≠ noBallot → vote a1 b v1 ∧ vote a2 b v2 → v1 = v2)

-- Consistency == chosen = {} \/ \E v \in Value : chosen = {v}
-- (equivalently: chosen has at most one element)
safety [Consistency] chosen V1 ∧ chosen V2 → V1 = V2

-- The stuttering branch of the source specification [Next]_vars.
action stutter { pure () }

#gen_spec
-- The theorem units impose no TypeOK premise on the promise map.
def higherAt {a : Type} (rank : Int) (maxBal : a → Int) (x : a) : Bool :=
  if maxBal x > rank then true else false

abbrev noneOtherAt {a q b v : Type} (quorums : q → Bool) (members : a → q → Bool)
    (values : v → Bool) (votes : a → b → v → Bool) (higher : a → Bool)
    (round : b) (val : v) : Prop :=
  ∃ Q, quorums Q ∧ ∀ x, members x Q →
    votes x round val ∨ (higher x ∧ ∀ w, values w → ¬ votes x round w)

theorem_goal [AllSafeAtZero]
  ∀ (v : value) (c : ballot), isValue v → c ≠ noBallot → ballotNumber c < 0 →
    ∀ (votes : acceptor → ballot → value → Bool) (maxBal : acceptor → Int),
      noneOtherAt isQuorum member isValue votes (higherAt (ballotNumber c) maxBal) c v

theorem_goal [ChoosableThm]
  ∀ (b : ballot) (v : value), b ≠ noBallot → isValue v →
    ∀ votes : acceptor → ballot → value → Bool,
      (∃ Q, isQuorum Q ∧ ∀ a, member a Q → votes a b v) → ∀ maxBal : acceptor → Int,
      noneOtherAt isQuorum member isValue votes (higherAt (ballotNumber b) maxBal) b v

theorem_goal [QuorumNonEmpty]
  ∀ Q : quorum, isQuorum Q → ∃ a : acceptor, member a Q

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [AllSafeAtZero]
  unfold AllSafeAtZero.ProofObligation
  intro value _ _ acceptor _ _ quorum _ _ ballot _ _ th has
  unfold AllSafeAtZero.Predicate
  simp only [Assumptions] at has
  obtain ⟨hSub, hQA, hNB, hRange, hInj, hComp⟩ := has
  simp only [QuorumSubset, QuorumAssumption, NoBallotNumber, BallotNumberRange, BallotNumberInjective, BallotNumbersComplete] at hSub hQA hNB hRange hInj hComp
  rcases th with ⟨noBallot, ballotNumber, isValue, isAcceptor, isQuorum, member⟩
  simp only [readFrom, id] at *
  intro v c hv hc hlt
  exfalso
  have h1 := hRange c
  have h2 : ballotNumber c ≠ -1 := fun h => hc (hInj c noBallot (h.trans hNB.symm))
  omega

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [ChoosableThm]
  unfold ChoosableThm.ProofObligation
  intro value _ _ acceptor _ _ quorum _ _ ballot _ _ th has
  unfold ChoosableThm.Predicate
  simp only [Assumptions] at has
  obtain ⟨hSub, hQA, hNB, hRange, hInj, hComp⟩ := has
  simp only [QuorumSubset, QuorumAssumption, NoBallotNumber, BallotNumberRange, BallotNumberInjective, BallotNumbersComplete] at hSub hQA hNB hRange hInj hComp
  rcases th with ⟨noBallot, ballotNumber, isValue, isAcceptor, isQuorum, member⟩
  simp only [readFrom, id] at *
  intro b v hb hv votes hex maxBal
  obtain ⟨Q, hQ, hQv⟩ := hex
  exact ⟨Q, hQ, fun x hx => Or.inl (hQv x hx)⟩

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [QuorumNonEmpty]
  unfold QuorumNonEmpty.ProofObligation
  intro value _ _ acceptor _ _ quorum _ _ ballot _ _ th has
  unfold QuorumNonEmpty.Predicate
  simp only [Assumptions] at has
  obtain ⟨hSub, hQA, hNB, hRange, hInj, hComp⟩ := has
  simp only [QuorumSubset, QuorumAssumption, NoBallotNumber, BallotNumberRange, BallotNumberInjective, BallotNumbersComplete] at hSub hQA hNB hRange hInj hComp
  rcases th with ⟨noBallot, ballotNumber, isValue, isAcceptor, isQuorum, member⟩
  simp only [readFrom, id] at *
  intro Q hQ
  obtain ⟨a, ha, _⟩ := hQA Q Q hQ hQ
  exact ⟨a, ha⟩

end ConsensusVoting
