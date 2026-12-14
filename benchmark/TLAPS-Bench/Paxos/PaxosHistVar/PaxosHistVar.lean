import VeilRefinement.Frontend

/-! Translation of `Paxos/PaxosHistVarModel.tla` and the `Inv`
    and `Consistency` of `Paxos/PaxosHistVarDefs.tla` (theorems `Invariant`
    and `Consistent` of `Paxos/PaxosHistVar.tla`).

    The only variable is the message set `sent`; each message kind is one
    relation over its record fields. `Ballots == Nat` and the `-1` sentinel
    make ballots `Int`; the `TypeOK` ranges are stated in `Inv`.
    `None == CHOOSE v : v \notin Values` is represented by a separate relation with no value payload.
    `Phase1b` is split on the `IF` of `last_voted`, and `Phase2a`'s
    `\E S \in SUBSET {...}` is replaced by its first-order equivalent. -/
veil module PaxosPaxosHistVarConcrete

-- CONSTANTS Acceptors, Values, Quorums
type acceptor
type value
type quorum

immutable relation inAcceptor : acceptor → Bool
immutable relation inValue : value → Bool
immutable relation inQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- VARIABLES sent
-- [type |-> "1a", bal |-> b]
relation msg1a : Int → Bool
-- [type |-> "1b", acc |-> a, bal |-> b, maxVBal |-> mvb, maxVal |-> mv];
-- The absent-value record has no payload. Keep maxVBal independent of maxVal.
relation msg1bValue : acceptor → Int → Int → value → Bool
relation msg1bNone : acceptor → Int → Int → Bool
-- [type |-> "2a", bal |-> b, val |-> v]
relation msg2a : Int → value → Bool
-- [type |-> "2b", acc |-> a, bal |-> b, val |-> v]
relation msg2b : acceptor → Int → value → Bool

#gen_state

-- ASSUME QuorumAssumption ==
assumption [QuorumMembers]
  ∀ Q a, inQuorum Q → member a Q → inAcceptor a
assumption [QuorumAssumption]
  ∀ (Q1 Q2 : quorum), inQuorum Q1 → inQuorum Q2 →
    ∃ (a : acceptor), member a Q1 ∧ member a Q2

-- Init == sent = {}
after_init {
  msg1a B := false
  msg1bValue A B C X := false
  msg1bNone A B C := false
  msg2a B V := false
  msg2b A B V := false
}

-- `\A m2 \in sent: m2.type \in {"1b", "2b"} /\ m2.acc = a => b > m2.bal`
ghost relation AboveAllOf (a : acceptor) (b : Int) :=
  (∀ (b2 mvb : Int) (x : value), msg1bValue a b2 mvb x → b > b2) ∧
  (∀ b2 mvb : Int, msg1bNone a b2 mvb → b > b2) ∧
  (∀ (b2 : Int) (v : value), msg2b a b2 v → b > b2)

-- Same with `>=`.
ghost relation AtLeastAllOf (a : acceptor) (b : Int) :=
  (∀ (b2 mvb : Int) (x : value), msg1bValue a b2 mvb x → b ≥ b2) ∧
  (∀ b2 mvb : Int, msg1bNone a b2 mvb → b ≥ b2) ∧
  (∀ (b2 : Int) (v : value), msg2b a b2 v → b ≥ b2)

-- Ballot parameters are picked inside the actions (`b ≥ 0` is `b \in Ballots`):
-- Veil cannot derive the action-label instances for an `Int` parameter.

-- Phase1a(b) == Send([type |-> "1a", bal |-> b])
action Phase1a {
  let b : Int ← pick
  require b ≥ 0
  msg1a b := true
}

-- last_voted(a) == LET 2bs == {m \in sent: m.type = "2b" /\ m.acc = a}
--                  IN IF 2bs # {} THEN {m \in 2bs: \A m2 \in 2bs: m.bal >= m2.bal}
--                     ELSE {[bal |-> -1, val |-> None]}
--
-- Phase1b(a) ==
--   \E m \in sent, r \in last_voted(a):
--      /\ m.type = "1a"
--      /\ \A m2 \in sent: m2.type \in {"1b", "2b"} /\ m2.acc = a => m.bal > m2.bal
--      /\ Send([type |-> "1b", bal |-> m.bal,
--               maxVBal |-> r.bal, maxVal |-> r.val, acc |-> a])

-- `2bs # {}`: `r` is a 2b message of `a` with maximal ballot.
action Phase1bVoted (a : acceptor) {
  require inAcceptor a
  let b : Int ← pick
  let rb : Int ← pick
  let rv : value ← pick
  require msg1a b
  require AboveAllOf a b
  require msg2b a rb rv
  require ∀ (b2 : Int) (v2 : value), msg2b a b2 v2 → rb ≥ b2
  msg1bValue a b rb rv := true
}

-- `2bs = {}`: `r = [bal |-> -1, val |-> None]`.
action Phase1bNoVote (a : acceptor) {
  require inAcceptor a
  let b : Int ← pick
  require msg1a b
  require AboveAllOf a b
  require ∀ (b2 : Int) (v2 : value), ¬ msg2b a b2 v2
  msg1bNone a b (-1) := true
}

-- Phase2a(b) ==
--   /\ ~ \E m \in sent : (m.type = "2a") /\ (m.bal = b)
--   /\ \E v \in Values, Q \in Quorums, S \in SUBSET {m \in sent : m.type = "1b" /\ m.bal = b}:
--        /\ \A a \in Q : \E m \in S : m.acc = a
--        /\ \/ \A m \in S : m.maxVBal = -1
--           \/ \E c \in 0..(b-1) :
--                /\ \A m \in S : m.maxVBal =< c
--                /\ \E m \in S : /\ m.maxVBal = c
--                                /\ m.maxVal = v
--        /\ Send([type |-> "2a", bal |-> b, val |-> v])
-- `\E S` is replaced by its first-order equivalent: the first disjunct holds
-- for some S iff every a \in Q sent a 1b for b with maxVBal = -1; the second
-- holds for some S iff, for some c, every a \in Q sent a 1b for b with
-- maxVBal =< c and some 1b for b has maxVBal = c and maxVal = v.
action Phase2a (v : value) {
  require inValue v
  let b : Int ← pick
  require b ≥ 0
  require ∀ w, ¬ msg2a b w
  require ∃ Q : quorum, inQuorum Q ∧
    ((∀ a, member a Q →
      msg1bNone a b (-1) ∨ ∃ x : value, msg1bValue a b (-1) x) ∨
    (∃ c : Int, 0 ≤ c ∧ c ≤ b - 1 ∧
      (∀ a, member a Q →
        ∃ mvb : Int, mvb ≤ c ∧ (msg1bNone a b mvb ∨ ∃ x : value, msg1bValue a b mvb x)) ∧
      (∃ a', msg1bValue a' b c v)))
  msg2a b v := true
}

-- Phase2b(a) ==
--   \E m \in sent :
--     /\ m.type = "2a"
--     /\ \A m2 \in sent: m2.type \in {"1b", "2b"} /\ m2.acc = a => m.bal >= m2.bal
--     /\ Send([type |-> "2b", bal |-> m.bal, val |-> m.val, acc |-> a])
action Phase2b (a : acceptor) {
  require inAcceptor a
  let b : Int ← pick
  let v : value ← pick
  require msg2a b v
  require AtLeastAllOf a b
  msg2b a b v := true
}

-- Next == \/ \E b \in Ballots : Phase1a(b) \/ Phase2a(b)
--         \/ \E a \in Acceptors : Phase1b(a) \/ Phase2b(a)

-- VotedForIn(a, v, b) == \E m \in sent : /\ m.type = "2b"
--                                        /\ m.val  = v
--                                        /\ m.bal  = b
--                                        /\ m.acc  = a
ghost relation VotedForIn (a : acceptor) (v : value) (b : Int) := msg2b a b v

-- ChosenIn(v, b) == \E Q \in Quorums : \A a \in Q : VotedForIn(a, v, b)
ghost relation ChosenIn (v : value) (b : Int) :=
  ∃ Q : quorum, inQuorum Q ∧ ∀ a, member a Q → msg2b a b v

-- Chosen(v) == \E b \in Ballots : ChosenIn(v, b)
ghost relation Chosen (v : value) := ∃ b : Int, b ≥ 0 ∧ ChosenIn v b

-- WontVoteIn(a, b) == /\ \A v \in Values : ~ VotedForIn(a, v, b)
--                     /\ \E m \in sent: m.type \in {"1b", "2b"} /\ m.acc = a /\ m.bal > b
ghost relation WontVoteIn (a : acceptor) (b : Int) :=
  (∀ v, inValue v → ¬ msg2b a b v) ∧
  ((∃ (b2 mvb : Int) (x : value), msg1bValue a b2 mvb x ∧ b2 > b) ∨
   (∃ b2 mvb : Int, msg1bNone a b2 mvb ∧ b2 > b) ∨
   (∃ (b2 : Int) (v : value), msg2b a b2 v ∧ b2 > b))

-- SafeAt(v, b) ==
--   \A b2 \in 0..(b-1) :
--     \E Q \in Quorums :
--       \A a \in Q : VotedForIn(a, v, b2) \/ WontVoteIn(a, b2)
ghost relation SafeAt (v : value) (b : Int) :=
  ∀ b2 : Int, 0 ≤ b2 ∧ b2 ≤ b - 1 →
    ∃ Q : quorum, inQuorum Q ∧ ∀ a, member a Q → (msg2b a b2 v ∨ WontVoteIn a b2)

-- Inv == TypeOK /\ MsgInv
safety [Inv]
  -- TypeOK == sent \in SUBSET Messages.
  (∀ b : Int, msg1a b → b ≥ 0) ∧
  (∀ (a : acceptor) (b mvb : Int) (x : value),
    msg1bValue a b mvb x → inAcceptor a ∧ inValue x ∧ b ≥ 0 ∧ mvb ≥ -1) ∧
  (∀ (a : acceptor) (b mvb : Int),
    msg1bNone a b mvb → inAcceptor a ∧ b ≥ 0 ∧ mvb ≥ -1) ∧
  (∀ (b : Int) (v : value), msg2a b v → b ≥ 0 ∧ inValue v) ∧
  (∀ (a : acceptor) (b : Int) (v : value), msg2b a b v → b ≥ 0 ∧ inAcceptor a ∧ inValue v) ∧
  -- MsgInv, "1b" messages
  (∀ (a : acceptor) (b mvb : Int) (x : value), msg1bValue a b mvb x →
    (VotedForIn a x mvb ∨ mvb = -1) ∧
    (∀ c : Int, mvb + 1 ≤ c ∧ c ≤ b - 1 → ¬ ∃ v, inValue v ∧ VotedForIn a v c)) ∧
  (∀ (a : acceptor) (b mvb : Int), msg1bNone a b mvb →
    mvb = -1 ∧
    (∀ c : Int, mvb + 1 ≤ c ∧ c ≤ b - 1 → ¬ ∃ v, inValue v ∧ VotedForIn a v c)) ∧
  -- MsgInv, "2a" messages
  (∀ (b : Int) (v : value), msg2a b v →
    SafeAt v b ∧ (∀ w, msg2a b w → w = v)) ∧
  -- MsgInv, "2b" messages
  (∀ (a : acceptor) (b : Int) (v : value), msg2b a b v → msg2a b v)

-- Consistency == \A v1, v2 \in Values : Chosen(v1) /\ Chosen(v2) => (v1 = v2)
safety [Consistency]
  inValue V1 ∧ inValue V2 ∧ Chosen V1 ∧ Chosen V2 → V1 = V2

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end PaxosPaxosHistVarConcrete
