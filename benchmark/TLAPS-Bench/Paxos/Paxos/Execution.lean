import VeilRefinement.Frontend

/-! Paxos/Paxos.tla with the source's Ballots operator as a sort equipped with
an injective natural-number interpretation. -/
veil module Paxos

-- CONSTANTS Acceptors, Values, Quorums
type acceptor
type value
type quorum
type ballot

immutable function ballotNumber : ballot → Int
immutable individual maxBallot : Int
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

-- The source uses Nat. A nonnegative maxBallot is the TLC interval override.
-- Zero and closure under successor account for every integer in that domain.
assumption [BallotZero] ballotNumber noBallot = 0
assumption [BallotUpperBound] ∀ b : ballot, maxBallot = -1 ∨ ballotNumber b ≤ maxBallot
assumption [BallotSuccessor] ∀ b : ballot,
  maxBallot = -1 ∨ ballotNumber b < maxBallot →
    ∃ c : ballot, ballotNumber c = ballotNumber b + 1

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

-- INVEIL_INVARIANTS
#gen_spec
def configuredTheory {v b : Nat} : Theory (Fin 1) (Fin (v + 1)) (Fin 1) (Fin (b + 1)) where
  ballotNumber b := b.val
  maxBallot := b
  noBallot := 0
  inAcceptor _ := true
  inValue _ := true
  inQuorum _ := true
  member _ _ := true
  noVal := 0

theorem configuredAssumptions (v b : Nat) :
    Assumptions (ρ := Theory (Fin 1) (Fin (v + 1)) (Fin 1) (Fin (b + 1)))
      (Fin 1) (Fin (v + 1)) (Fin 1) (Fin (b + 1)) (configuredTheory (v := v) (b := b)) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Int.natCast_nonneg k.val
  · intro k l h
    exact Fin.ext (Int.ofNat.inj h)
  · intro k
    right
    change (k.val : Int) ≤ (b : Int)
    omega
  · intro k hk
    change (b : Int) = -1 ∨ (k.val : Int) < (b : Int) at hk
    have h : k.val + 1 < b + 1 := by omega
    refine ⟨⟨k.val + 1, h⟩, ?_⟩
    rfl
  · intro _ _ _ _
    rfl
  · intro _ _ _ _
    exact ⟨0, rfl, rfl⟩

abbrev ConfiguredTheory := Theory (Fin 1) (Fin 2) (Fin 1) (Fin 2)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 1) (Fin 2) (Fin 1) (Fin 2)
      (configuredTheory (v := 1) (b := 1))) :=
  ⟨configuredAssumptions 1 1⟩

-- INVEIL_CHECK
#register_module

end Paxos
