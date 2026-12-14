import VeilRefinement.Frontend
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
import VeilChain
import ShrinkVCPremises

/-! Translation of `Voting.tla`
    and its model and definitions. `ballotNumber`
    interprets the ballot sort as the natural numbers and the -1 sentinel.
    The finite instance interprets a prefix of the same carrier. -/
veil module PaxosTuringVoting

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANT Value, Acceptor, Quorum
type value
type acceptor
type quorum
type ballot

-- The carrier represents -1 and every natural number through ballotNumber.
immutable individual noBallot : ballot
immutable function ballotNumber : ballot → Int

-- Active indices represent Quorum, which can be empty in the source.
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

-- The stuttering branch of the source specification [Next]_vars.
action stutter { pure () }

-- Baseline clauses for PaxosTuringVoting (Lamport's Voting).
-- The safety clause Inv is the conjunction of three facts; each is stated
-- as its own clause and Inv is derived from them (one fact per clause).

-- Argument (Inv conjunct 1, TypeOK): no acceptor votes at the -1 sentinel.
invariant [TypeOK_votes]
  ∀ (a : acceptor) (v : value), isAcceptor a → isValue v → ¬ vote a noBallot v

-- Argument (Inv conjunct 3): at most one value per ballot.
invariant [OneValuePerBallot]
  ∀ (a1 a2 : acceptor) (b : ballot) (v1 v2 : value),
    isAcceptor a1 → isAcceptor a2 → isValue v1 → isValue v2 →
    b ≠ noBallot → vote a1 b v1 ∧ vote a2 b v2 → v1 = v2

-- Argument (Inv conjunct 2): every vote is safe.
invariant [VotesSafe]
  ∀ (a : acceptor) (b : ballot) (v : value),
    isAcceptor a → isValue v → b ≠ noBallot → vote a b v → SafeAt b v

derive [Inv] from [TypeOK_votes, OneValuePerBallot, VotesSafe]

-- For the refinement map (abstract `chosen` is the set of values chosen at
-- some ballot): at most one value is ever chosen (Lamport's
-- VotesSafeImpliesConsistency). A single-state consequence of the two
-- argument clauses, the quorum assumptions and the ballot numbering.
invariant [ChosenUnique]
  ∀ (v1 v2 : value), chosen v1 → chosen v2 → v1 = v2

derive [ChosenUnique] from [OneValuePerBallot, VotesSafe]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-lecture-voting-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PaxosTuringVoting
