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

/-! Translation of `Paxos/PaxosHistVarModel.tla` and the `Inv`
    and `Consistency` of `Paxos/PaxosHistVarDefs.tla` (theorems `Invariant`
    and `Consistent` of `Paxos/PaxosHistVar.tla`).

    The only variable is the message set `sent`; each message kind is one
    relation over its record fields. `Ballots == Nat` and the `-1` sentinel
    make ballots `Int`; the `TypeOK` ranges are stated in `Inv`.
    `None == CHOOSE v : v \notin Values` is represented by a separate relation with no value payload.
    `Phase1b` is split on the `IF` of `last_voted`, and `Phase2a`'s
    `\E S \in SUBSET {...}` is replaced by its first-order equivalent. -/

veil module PaxosPaxosHistVar

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for v0: the conjuncts of `Inv`, one per clause, with
-- `Inv` and `Consistency` derived from them.

-- TypeOK parts of Inv (representation)
invariant [type_1a] ∀ b : Int, msg1a b → b ≥ 0
invariant [type_1bValue] ∀ (a : acceptor) (b mvb : Int) (x : value),
    msg1bValue a b mvb x → inAcceptor a ∧ inValue x ∧ b ≥ 0 ∧ mvb ≥ -1
invariant [type_1bNone] ∀ (a : acceptor) (b mvb : Int),
    msg1bNone a b mvb → inAcceptor a ∧ b ≥ 0 ∧ mvb ≥ -1
invariant [type_2a] ∀ (b : Int) (v : value), msg2a b v → b ≥ 0 ∧ inValue v
invariant [type_2b] ∀ (a : acceptor) (b : Int) (v : value),
    msg2b a b v → b ≥ 0 ∧ inAcceptor a ∧ inValue v

-- MsgInv, 1b messages (argument): the reported last vote is a real vote,
-- and the acceptor cast no vote strictly between it and the 1b ballot.
invariant [inv_1bValue] ∀ (a : acceptor) (b mvb : Int) (x : value), msg1bValue a b mvb x →
    (VotedForIn a x mvb ∨ mvb = -1) ∧
    (∀ c : Int, mvb + 1 ≤ c ∧ c ≤ b - 1 → ¬ ∃ v, inValue v ∧ VotedForIn a v c)
invariant [inv_1bNone] ∀ (a : acceptor) (b mvb : Int), msg1bNone a b mvb →
    mvb = -1 ∧
    (∀ c : Int, mvb + 1 ≤ c ∧ c ≤ b - 1 → ¬ ∃ v, inValue v ∧ VotedForIn a v c)

-- MsgInv, 2a messages (argument): a proposed value is safe at its ballot,
-- and at most one value is proposed per ballot.
invariant [inv_2aSafe] ∀ (b : Int) (v : value), msg2a b v → SafeAt v b
invariant [inv_2aUnique] ∀ (b : Int) (v w : value), msg2a b v → msg2a b w → w = v

-- MsgInv, 2b messages (argument): every vote is for a proposed value.
invariant [inv_2b] ∀ (a : acceptor) (b : Int) (v : value), msg2b a b v → msg2a b v

derive [Inv] from [type_1a, type_1bValue, type_1bNone, type_2a, type_2b,
  inv_1bValue, inv_1bNone, inv_2aSafe, inv_2aUnique, inv_2b]
derive [Consistency] from [type_2b, inv_2aSafe, inv_2aUnique, inv_2b]

-- Helpers for Phase2a / inv_2aSafe: single-state consequences of the 1b invariants.
-- A 1b at ballot b with last vote mvb: its sender will not vote in any c, mvb < c < b.
invariant [wont_1bValue] ∀ (a : acceptor) (b mvb : Int) (x : value) (c : Int),
    msg1bValue a b mvb x → mvb + 1 ≤ c → c ≤ b - 1 → WontVoteIn a c
invariant [wont_1bNone] ∀ (a : acceptor) (b mvb : Int) (c : Int),
    msg1bNone a b mvb → 0 ≤ c → c ≤ b - 1 → WontVoteIn a c
-- A 1b reporting a real last vote: that vote, and its 2a, exist.
invariant [voted_1bValue] ∀ (a : acceptor) (b mvb : Int) (x : value),
    msg1bValue a b mvb x → 0 ≤ mvb → msg2b a mvb x ∧ msg2a mvb x
derive [wont_1bValue] from [inv_1bValue]
derive [wont_1bNone] from [inv_1bNone]
derive [voted_1bValue] from [inv_1bValue, inv_2b]

-- Phase2a's argument, split along its guard (all single-state, derived):
-- case 1 of the guard: every member of Q reported no vote.
invariant [safe_case1] ∀ (b : Int) (v : value) (Q : quorum), inQuorum Q →
    (∀ a, member a Q → msg1bNone a b (-1) ∨ ∃ x : value, msg1bValue a b (-1) x) →
    SafeAt v b
-- case 2, ballots below the highest reported vote c: SafeAt v c (from the 2a of that vote).
invariant [safe_case2_low] ∀ (b c b2 : Int) (v : value) (a' : acceptor),
    msg1bValue a' b c v → 0 ≤ c → 0 ≤ b2 → b2 ≤ c - 1 →
    ∃ Q : quorum, inQuorum Q ∧ ∀ a, member a Q → (msg2b a b2 v ∨ WontVoteIn a b2)
-- case 2, ballots from c to b-1: a member reporting mvb ≤ c voted v at c or won't vote.
invariant [safe_case2_high] ∀ (b c b2 mvb : Int) (v : value) (a : acceptor),
    0 ≤ c → c ≤ b2 → b2 ≤ b - 1 → mvb ≤ c →
    (msg1bNone a b mvb ∨ ∃ x : value, msg1bValue a b mvb x) →
    (∃ a', msg1bValue a' b c v) →
    msg2b a b2 v ∨ WontVoteIn a b2
-- case 2 of the guard.
invariant [safe_case2] ∀ (b c : Int) (v : value) (Q : quorum), inQuorum Q →
    0 ≤ c → c ≤ b - 1 →
    (∀ a, member a Q → ∃ mvb : Int, mvb ≤ c ∧ (msg1bNone a b mvb ∨ ∃ x : value, msg1bValue a b mvb x)) →
    (∃ a', msg1bValue a' b c v) →
    SafeAt v b
derive [safe_case1] from [wont_1bValue, wont_1bNone]
derive [safe_case2_low] from [voted_1bValue, inv_2aSafe]
derive [safe_case2_high] from [wont_1bValue, wont_1bNone, voted_1bValue, inv_2aUnique]
derive [safe_case2] from [safe_case2_low, safe_case2_high]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Inv_derived (ρ : Type) (σ : Type) (acceptor : Type) [acceptor_dec_eq : DecidableEq.{1} acceptor]
    [acceptor_inhabited : Inhabited.{1} acceptor] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory acceptor value quorum) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited ρ_sub th) →
        (@type_1a ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
            quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@type_1bValue ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
              quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@type_1bNone ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
                quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@type_2a ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
                  quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@type_2b ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
                    quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@inv_1bValue ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited
                      quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@inv_1bNone ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited
                        quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@inv_2aSafe ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited
                          quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@inv_2aUnique ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq
                            value_inhabited quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                            st) →
                          (@inv_2b ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited
                              quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@Inv ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited
                              quorum quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [type_1a, type_1bValue, type_1bNone, type_2a, type_2b, inv_1bValue, inv_1bNone, inv_2aSafe, inv_2aUnique, inv_2b]
  refine ⟨h_type_1a, h_type_1bValue, h_type_1bNone, h_type_2a, h_type_2b, h_inv_1bValue, h_inv_1bNone, ?_, h_inv_2b⟩
  intro b v hv
  exact ⟨h_inv_2aSafe b v hv, fun w hw => h_inv_2aUnique b v w hv hw⟩

@[veil]
theorem Phase2a_inv_2aSafe (ρ : Type) (σ : Type) (acceptor : Type) [acceptor_dec_eq : DecidableEq.{1} acceptor]
    [acceptor_inhabited : Inhabited.{1} acceptor] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory acceptor value quorum) ρ]
    [Phase2a_dec_0 : veil_delta% @PaxosPaxosHistVar.Phase2a._veil_dec_type_0 χ value acceptor quorum χ_rep]
    [Phase2a_dec_1 : veil_delta% @PaxosPaxosHistVar.Phase2a._veil_dec_type_1 value acceptor quorum χ χ_rep] :
    ∀ (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Phase2a.ext ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub Phase2a_dec_0 Phase2a_dec_1 v)
        (@Assumptions ρ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited ρ_sub)
        (@Invariants ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@inv_2aSafe ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [inv_2aSafe, safe_case1, safe_case2]
  intro hv b hb hno Q hQ hg b1 v1 hnew b2 hb2 hb2'
  by_cases hbv : b = b1 ∧ v = v1
  · obtain ⟨rfl, rfl⟩ := hbv
    rcases hg with h1 | ⟨c, hc0, hcb, hall, a', ha'⟩
    · exact h_safe_case1 b v Q hQ h1 b2 hb2 hb2'
    · exact h_safe_case2 b c v Q hQ hc0 hcb hall a' ha' b2 hb2 hb2'
  · have : st.msg2a b1 v1 = true := by
      apply hnew
      intro h hh
      exact hbv ⟨h, hh⟩
    exact h_inv_2aSafe b1 v1 this b2 hb2 hb2'

@[veil]
theorem safe_case2_derived (ρ : Type) (σ : Type) (acceptor : Type) [acceptor_dec_eq : DecidableEq.{1} acceptor]
    [acceptor_inhabited : Inhabited.{1} acceptor] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (quorum : Type) [quorum_dec_eq : DecidableEq.{1} quorum]
    [quorum_inhabited : Inhabited.{1} quorum] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain acceptor value quorum __veil_f)
          (State.Label.toCodomain acceptor value quorum __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory acceptor value quorum) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
          quorum_dec_eq quorum_inhabited ρ_sub th) →
        (@safe_case2_low ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
            quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@safe_case2_high ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
              quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@safe_case2 ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited quorum
              quorum_dec_eq quorum_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [safe_case2_low, safe_case2_high]
  intro hQ hc0 hcb hall a' ha' b2 hb20 hb2b
  by_cases h : b2 ≤ c - 1
  · exact h_safe_case2_low b c b2 v a' ha' hc0 hb20 h
  · refine ⟨Q, hQ, ?_⟩
    intro a ha
    obtain ⟨mvb, hmvb, hm⟩ := hall a ha
    exact h_safe_case2_high b c b2 mvb v a hc0 (by omega) hb2b hmvb hm a' ha'
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/paxos-history-variable-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end PaxosPaxosHistVar
