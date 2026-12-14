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
import VeilChain
import ShrinkVCPremises

/-! Standalone theorems over arbitrary valuations of the voting state.
The initial state ranges over every valuation and the only transition is identity. -/

veil module PaxosTuringVotingTheorems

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
immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation isQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- VARIABLES votes, maxBal
-- votes[a] \ni <<b, v>>  is  vote a b v
relation vote : acceptor → ballot → value → Bool
function maxBal : acceptor → ballot

#gen_state

after_init {
  let arbitraryVotes : (acceptor → ballot → value → Bool) :| True
  let arbitraryMaxBal : (acceptor → ballot) :| True
  vote A B V := arbitraryVotes A B V
  maxBal A := arbitraryMaxBal A
}

action stutter {
  pure ()
}

-- ASSUME QuorumAssumption ==
--     /\ \A Q \in Quorum : Q \subseteq Acceptor        (sort fact)
--     /\ \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}
assumption [QuorumSubset]
  ∀ a q, isQuorum q → member a q → isAcceptor a

assumption [QuorumAssumption]
  ∀ (Q1 Q2 : quorum), isQuorum Q1 → isQuorum Q2 → ∃ (a : acceptor), member a Q1 ∧ member a Q2

assumption [NoBallotNumber] ballotNumber noBallot = -1
assumption [BallotNumberRange]
  ∀ b : ballot, -1 ≤ ballotNumber b
assumption [BallotNumberInjective]
  ∀ (b c : ballot), ballotNumber b = ballotNumber c → b = c
assumption [BallotNumbersComplete]
  ∀ i : Int, 0 ≤ i → ∃ b : ballot, ballotNumber b = i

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

-- ChosenAt(b, v) == \E Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
ghost relation ChosenAt (b : ballot) (v : value) :=
  ∃ Q, isQuorum Q ∧ ∀ a, member a Q → vote a b v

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
ghost relation SourceInv :=
  -- TypeOK
  (∀ (a : acceptor) (v : value), isAcceptor a → isValue v → ¬ vote a noBallot v) ∧
  -- VotesSafe
  (∀ (a : acceptor) (b : ballot) (v : value), isAcceptor a → isValue v → b ≠ noBallot → vote a b v → SafeAt b v) ∧
  -- OneValuePerBallot
  (∀ (a1 a2 : acceptor) (b : ballot) (v1 v2 : value),
    isAcceptor a1 → isAcceptor a2 → isValue v1 → isValue v2 →
    b ≠ noBallot → vote a1 b v1 ∧ vote a2 b v2 → v1 = v2)

safety [AllSafeAtZero_T]
  ∀ (v : value) (c : ballot),
    isValue v → c ≠ noBallot ∧ ballotNumber c < 0 → NoneOtherChoosableAt c v

safety [ChoosableThm_T]
  ∀ (b : ballot) (v : value),
    isValue v → b ≠ noBallot → ChosenAt b v → NoneOtherChoosableAt b v

safety [ShowsSafety_T]
  SourceInv → ∀ (Q : quorum) (b : ballot) (v : value),
    isQuorum Q → isValue v → b ≠ noBallot → ShowsSafeAt Q b v → SafeAt b v

-- The build's draft invariant
-- Draft invariant for v0 (PaxosTuringVotingConcreteTheorems).
-- The model's initial state is an arbitrary valuation of vote/maxBal and the only
-- action is `stutter` (identity). So every clause must be valid in every state:
-- the clauses below are the three cases of the ShowsSafety argument (c' vs. the
-- ShowsSafeAt witness c), each a single-state fact over the target's fields.

-- Case bn c < bn c' < bn b: Q itself shows nothing else is choosable at c'
-- (every a ∈ Q has maxBal a ≥ b > c' and did not vote at c').
invariant [SafeBetween]
  ∀ (Q : quorum) (b c c' : ballot) (v : value),
    isQuorum Q →
    (∀ a, member a Q → ballotNumber (maxBal a) ≥ ballotNumber b) →
    (∀ (d : ballot) (a : acceptor),
      ballotNumber c < ballotNumber d ∧ ballotNumber d < ballotNumber b ∧ member a Q →
      ∀ w, isValue w → ¬ vote a d w) →
    ballotNumber c < ballotNumber c' → ballotNumber c' < ballotNumber b →
    NoneOtherChoosableAt c' v

-- Case c' = c ≠ noBallot: some a0 ∈ Q voted v at c; by OneValuePerBallot every
-- a ∈ Q voted v at c or did not vote at c, and maxBal a ≥ b > c, so Q works.
invariant [SafeAtWitness]
  (∀ (a1 a2 : acceptor) (b : ballot) (v1 v2 : value),
    isAcceptor a1 → isAcceptor a2 → isValue v1 → isValue v2 →
    b ≠ noBallot → vote a1 b v1 ∧ vote a2 b v2 → v1 = v2) →
  ∀ (Q : quorum) (b c : ballot) (v : value) (a0 : acceptor),
    isQuorum Q → isValue v → c ≠ noBallot →
    (∀ a, member a Q → ballotNumber (maxBal a) ≥ ballotNumber b) →
    ballotNumber c < ballotNumber b →
    member a0 Q → vote a0 c v →
    NoneOtherChoosableAt c v

-- Case bn c' < bn c (so c ≠ noBallot): VotesSafe at (a0, c, v) gives SafeAt c v.
invariant [SafeBelow]
  (∀ (a : acceptor) (b : ballot) (v : value),
    isAcceptor a → isValue v → b ≠ noBallot → vote a b v → SafeAt b v) →
  ∀ (Q : quorum) (c c' : ballot) (v : value) (a0 : acceptor),
    isQuorum Q → isValue v → c ≠ noBallot → member a0 Q → vote a0 c v →
    c' ≠ noBallot → ballotNumber c' < ballotNumber c →
    NoneOtherChoosableAt c' v
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-lecture-voting-proof-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PaxosTuringVotingTheorems
