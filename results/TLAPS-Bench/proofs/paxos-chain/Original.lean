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

/-! Paxos/Paxos.tla with the source's Ballots operator as a sort equipped with
an injective natural-number interpretation. -/
veil module Paxos

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- CONSTANTS Acceptors, Values, Quorums
type acceptor
type value
type quorum
type ballot

immutable function ballotNumber : ballot → Int
immutable individual noBallot : ballot

immutable relation inAcceptor : acceptor → Bool
immutable relation inValue : value → Bool
immutable relation inQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- the value stored beside a set `…None` bit
immutable individual noVal : value

-- VARIABLES msgs, maxBal, maxVBal, maxVal
function maxBal : acceptor → Int
function lastBallot : acceptor → ballot
relation lastBallotNone : acceptor → Bool
function maxVal : acceptor → value
relation maxValNone : acceptor → Bool

-- [type |-> "1a", bal |-> b]
relation msg1a : ballot → Bool
-- [type |-> "1b", acc |-> a, bal |-> b, maxVBal |-> mvb, maxVal |-> mv];
-- Independent bits encode maxVBal = -1 and maxVal = None.
relation msg1b : acceptor → ballot → ballot → Bool → Bool → value → Bool
-- [type |-> "2a", bal |-> b, val |-> v]
relation msg2a : ballot → value → Bool
-- [type |-> "2b", acc |-> a, bal |-> b, val |-> v]
relation msg2b : acceptor → ballot → value → Bool

#gen_state

assumption [BallotNonnegative] ∀ b : ballot, 0 ≤ ballotNumber b
assumption [BallotInjective] ∀ b c : ballot, ballotNumber b = ballotNumber c → b = c

-- Ballots == Nat. Zero and successor closure give the full unbounded image.
assumption [BallotZero] ballotNumber noBallot = 0
assumption [BallotSuccessor] ∀ b : ballot, ∃ c : ballot, ballotNumber c = ballotNumber b + 1

-- ASSUME QuorumAssumption ==
assumption [QuorumMembers]
  ∀ Q a, inQuorum Q → member a Q → inAcceptor a
assumption [QuorumAssumption]
  ∀ (Q1 Q2 : quorum), inQuorum Q1 → inQuorum Q2 →
    ∃ (a : acceptor), member a Q1 ∧ member a Q2

-- Init == /\ msgs = {}
--         /\ maxVBal = [a \in Acceptors |-> -1]
--         /\ maxBal  = [a \in Acceptors |-> -1]
--         /\ maxVal  = [a \in Acceptors |-> None]
after_init {
  msg1a B := false
  msg1b A B C N M X := false
  msg2a B V := false
  msg2b A B V := false
  lastBallot A := noBallot
  lastBallotNone A := true
  maxBal A := (-1 : Int)
  maxVal A := noVal
  maxValNone A := true
}

-- Phase1a(b) == /\ ~ \E m \in msgs : (m.type = "1a") /\ (m.bal = b)
--               /\ Send([type |-> "1a", bal |-> b])
--               /\ UNCHANGED <<maxVBal, maxBal, maxVal>>
action Phase1a (b : ballot) {
  require ¬ msg1a b
  msg1a b := true
}

-- Phase1b(a) ==
--   \E m \in msgs :
--      /\ m.type = "1a"
--      /\ m.bal > maxBal[a]
--      /\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
--      /\ Send([type |-> "1b", bal |-> m.bal,
--            maxVBal |-> maxVBal[a], maxVal |-> maxVal[a], acc |-> a])
--      /\ UNCHANGED <<maxVBal, maxVal>>
action Phase1b (a : acceptor) (b : ballot) {
  require inAcceptor a
  require msg1a b
  require ballotNumber b > (maxBal a)
  maxBal a := ballotNumber b
  msg1b a b (lastBallot a) (lastBallotNone a) (maxValNone a) (maxVal a) := true
}

-- Phase2a(b) ==
--   /\ ~ \E m \in msgs : (m.type = "2a") /\ (m.bal = b)
--   /\ \E v \in Values :
--        /\ \E Q \in Quorums :
--             \E S \in SUBSET {m \in msgs : (m.type = "1b") /\ (m.bal = b)} :
--                /\ \A a \in Q : \E m \in S : m.acc = a
--                /\ \/ \A m \in S : m.maxVBal = -1
--                   \/ \E c \in 0..(b-1) :
--                         /\ \A m \in S : m.maxVBal =< c
--                         /\ \E m \in S : /\ m.maxVBal = c
--                                         /\ m.maxVal = v
--        /\ Send([type |-> "2a", bal |-> b, val |-> v])
--   /\ UNCHANGED <<maxBal, maxVBal, maxVal>>
-- `\E S` is replaced by its first-order equivalent: the first disjunct holds
-- for some S iff every a \in Q sent a 1b for b with maxVBal = -1; the second
-- holds for some S iff, for some c, every a \in Q sent a 1b for b with
-- maxVBal =< c and some 1b for b has maxVBal = c and maxVal = v.
action Phase2a (b : ballot) (v : value) {
  require inValue v
  require ∀ w, ¬ msg2a b w
  require ∃ Q : quorum, inQuorum Q ∧
    ((∀ a, member a Q →
      ∃ (mvb : ballot) (m : Bool) (x : value), msg1b a b mvb true m x) ∨
    (∃ c : ballot, ballotNumber c < ballotNumber b ∧
      (∀ a, member a Q →
        ∃ (mvb : ballot) (n m : Bool) (x : value), msg1b a b mvb n m x ∧
          (n ∨ ballotNumber mvb ≤ ballotNumber c)) ∧
      (∃ a', msg1b a' b c false false v)))
  msg2a b v := true
}

-- Phase2b(a) ==
--   \E m \in msgs :
--     /\ m.type = "2a"
--     /\ m.bal >= maxBal[a]
--     /\ maxVBal' = [maxVBal EXCEPT ![a] = m.bal]
--     /\ maxBal' = [maxBal EXCEPT ![a] = m.bal]
--     /\ maxVal' = [maxVal EXCEPT ![a] = m.val]
--     /\ Send([type |-> "2b", bal |-> m.bal, val |-> m.val, acc |-> a])
action Phase2b (a : acceptor) (b : ballot) (v : value) {
  require inAcceptor a
  require msg2a b v
  require ballotNumber b ≥ (maxBal a)
  lastBallot a := b
  lastBallotNone a := false
  maxBal a := ballotNumber b
  maxVal a := v
  maxValNone a := false
  msg2b a b v := true
}

-- Next == \/ \E b \in Ballots : Phase1a(b) \/ Phase2a(b)
--         \/ \E a \in Acceptors : Phase1b(a) \/ Phase2b(a)

-- ChosenIn(v, b) == \E Q \in Quorums : \A a \in Q : VotedForIn(a, v, b)
ghost relation ChosenIn (v : value) (b : ballot) :=
  ∃ Q : quorum, inQuorum Q ∧ ∀ a, member a Q → msg2b a b v

-- Chosen(v) == \E b \in Ballots : ChosenIn(v, b)
ghost relation Chosen (v : value) := ∃ b : ballot, ChosenIn v b

-- Consistency == \A v1, v2 \in Values : Chosen(v1) /\ Chosen(v2) => (v1 = v2)
safety [Consistency] inValue V1 ∧ inValue V2 ∧ Chosen V1 ∧ Chosen V2 → V1 = V2

-- Paxos baseline invariant (direct inference on the concrete model).
-- Argument: votes (2b) are for proposals (2a); one proposal per ballot;
-- 1b messages faithfully report the sender's last vote and promise;
-- `choosable`: a proposal at R2 rules out any other value being chosen at
-- any lower ballot R1 (some member of every quorum has left R1 without
-- voting for it). Consistency is derived from these in a single state.

-- ===== Protocol argument: votes and proposals (basic) =====

-- Phase2b votes only for a proposed value (needed by choosable/Phase2a and
-- by Consistency).
invariant [vote_proposed] msg2b A B V → msg2a B V

-- Phase2a proposes at most one value per ballot.
invariant [proposal_unique] msg2a B V1 ∧ msg2a B V2 → V1 = V2

-- ===== Representation: acceptor state vs. its votes =====

-- An acceptor that voted has its "maxVBal = -1" bit cleared
-- (needed for the 1b message Phase1b sends with lastBallotNone = true).
-- components: acceptor
invariant [vote_has_last] msg2b A R V → ¬ lastBallotNone A

-- lastBallot is the highest ballot the acceptor voted in.
-- components: acceptor
invariant [vote_le_last] msg2b A R V → ballotNumber R ≤ ballotNumber (lastBallot A)

-- (lastBallot, maxVal) is a vote the acceptor cast.
-- components: acceptor
invariant [last_voted] ¬ lastBallotNone A → msg2b A (lastBallot A) (maxVal A)

-- An acceptor never votes above its promise.
-- components: acceptor
invariant [vote_le_maxBal] msg2b A R V → ballotNumber R ≤ maxBal A

-- ===== 1b messages =====

-- A 1b for B was sent once the acceptor's promise reached B.
-- components: oneb, acceptor
invariant [oneb_le_maxBal] msg1b A B MVB N M X → ballotNumber B ≤ maxBal A

-- A 1b reporting no vote: the sender never votes below B.
-- components: oneb, acceptor
invariant [oneb_none_no_vote] msg1b A B MVB true M X ∧ ballotNumber R < ballotNumber B → ¬ msg2b A R V

-- A 1b reporting last vote MVB: no vote strictly between MVB and B.
-- components: oneb, acceptor
invariant [oneb_gap_no_vote] msg1b A B MVB false M X ∧ ballotNumber MVB < ballotNumber R ∧ ballotNumber R < ballotNumber B → ¬ msg2b A R V

-- A 1b reporting a vote (MVB, X) reports a real vote.
-- components: oneb, acceptor
invariant [oneb_reports_vote] msg1b A B MVB false false X → msg2b A MVB X

-- ===== Choosable =====

-- A proposal of V2 at R2 means no other value V1 can be chosen at a lower
-- ballot R1: every quorum has a member that left R1 without voting V1.
-- components: oneb, acceptor
invariant [choosable] ballotNumber R1 < ballotNumber R2 ∧ msg2a R2 V2 ∧ V1 ≠ V2 ∧ inQuorum Q → ∃ N, member N Q ∧ ballotNumber R1 < maxBal N ∧ ¬ msg2b N R1 V1

-- Consistency in one state: same ballot by proposal_unique, different
-- ballots by choosable applied to the lower one.
derive [Consistency] from [vote_proposed, proposal_unique, choosable]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Paxos
