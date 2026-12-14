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
veil module TlaplusPaxosVoting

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

-- The source theorem is independent of the dynamic state.
safety [QuorumNonEmpty]
  ∀ Q : quorum, isQuorum Q → ∃ a, member a Q

-- The stuttering branch of the source specification [Next]_vars.
action stutter { pure () }

-- Representation: VoteFor only records votes of acceptors for values.
-- (Needed so the VoteFor guard, which ranges over isAcceptor/isValue, covers every recorded vote.)
-- components: votes
invariant [vote_isAcceptor] vote A B V → isAcceptor A
-- components: votes
invariant [vote_isValue] vote A B V → isValue V

-- Argument (Voting VInv3): at most one value is voted at each ballot, across all acceptors.
-- components: votes
invariant [one_value_per_ballot] vote A1 B V1 → vote A2 B V2 → V1 = V2

-- Argument (Voting VInv2, SafeAt unfolded): a vote for V at B is safe: for every
-- real ballot C1 below B some quorum's members each voted V at C1 or can no longer
-- vote at C1 (maxBal past C1 and no vote at C1).
-- components: votes, maxBal
invariant [vote_safe] vote A B V → ∀ C1, (0 : Int) ≤ ballotNumber C1 → ballotNumber C1 < ballotNumber B →
  ∃ Q, isQuorum Q ∧ ∀ A2, member A2 Q →
    (vote A2 C1 V ∨ (ballotNumber C1 < ballotNumber (maxBal A2) ∧ ∀ X, ¬ vote A2 C1 X))

-- Consistency of the refinement map's chosen set (Voting VT1): two values chosen at
-- real ballots are equal. Single-state consequence of the two argument clauses.
-- components: votes
invariant [chosen_unique] ∀ (V1 V2 : value) (B1 B2 : ballot) (Q1 Q2 : quorum),
  B1 ≠ noBallot → B2 ≠ noBallot → isQuorum Q1 → isQuorum Q2 →
  (∀ A, member A Q1 → vote A B1 V1) → (∀ A, member A Q2 → vote A B2 V2) → V1 = V2
derive [chosen_unique] from [one_value_per_ballot, vote_safe]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-voting-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end TlaplusPaxosVoting
