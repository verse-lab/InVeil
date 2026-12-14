import VeilRefinement.Frontend

/-! Translation of `Consensus/PaxosProof/PaxosTuple.tla` (the
    `Spec` of module `Consensus/PaxosProof.tla`) and `StructOK1` of
    `Consensus/PaxosProofDefs.tla`.

    Messages are tuples; each message kind is one relation over its fields.
    The ranked ballot carrier represents `Ballot == Nat` and the `-1`
    sentinel of `maxBal` and `maxVBal`. `None == CHOOSE v : v \notin Ballot` is *not* assumed to lie outside
    `Value`, and `Phase2a`'s guard compares a 2a message's value `m[3]` with the
    ballot `b`; both are encoded exactly:

    * a `Value \cup {None}` slot is a value plus an `…None` bit; the slot equals
      `v \in Value` iff `repEq` holds, which also covers `None \in Value`
      (`noneInValue`, with `noneV` the value equal to `None`);
    * `v = b` for `v \in Value`, `b \in Nat` is `valIsNat v ∧ valNat v = b`. -/
veil module ConsensusPaxosProofConcrete

-- CONSTANT Value, Acceptor, Quorum
type value
type acceptor
type quorum
type ballot

-- The carrier represents -1 and every natural number through ballotNumber.
immutable individual noBallot : ballot
immutable function ballotNumber : ballot → Int

immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation isQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- Encoding of TLA+ equalities across sorts (see the header).
immutable relation valIsNat : value → Bool
immutable function valNat : value → Int
immutable individual noneInValue : Bool
immutable individual noneV : value

-- VARIABLE maxBal, maxVBal, maxVal, msgs
function maxBal : acceptor → ballot
function maxVBal : acceptor → ballot
function maxVal : acceptor → value
relation maxValNone : acceptor → Bool

-- <<"1a", b>>
relation msg1a : ballot → Bool
-- <<"1b", a, b, mvb, mv>>; `mv` is the value `x`, or `None` when the bit is set
relation msg1b : acceptor → ballot → ballot → Bool → value → Bool
-- <<"2a", b, v>>
relation msg2a : ballot → value → Bool
-- <<"2b", a, b, v>>
relation msg2b : acceptor → ballot → value → Bool

#gen_state

-- ASSUME QuorumAssumption == /\ \A Q \in Quorum : Q \subseteq Acceptor  (sort fact)
--                            /\ \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}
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

-- Facts of TLA+ equality that make the cross-sort encoding exact: a value
-- equals at most one natural, and `None \notin Ballot` (definition of `None`).
assumption [enc_valNat_injective]
  ∀ (v1 v2 : value), valIsNat v1 ∧ valIsNat v2 ∧ valNat v1 = valNat v2 → v1 = v2
assumption [NoneRepresentative] noneInValue → isValue noneV
assumption [enc_none_not_ballot]
  ∀ b : ballot, b ≠ noBallot → noneInValue → ¬ (valIsNat noneV ∧ valNat noneV = ballotNumber b)

-- The `Value \cup {None}` slot `(n, x)` equals `v \in Value`.
ghost relation repEq (n : Bool) (x : value) (v : value) :=
  (n = false ∧ x = v) ∨ (n = true ∧ noneInValue ∧ v = noneV)

-- The `Value \cup {None}` slot `(n, x)` equals `None`.
ghost relation repIsNone (n : Bool) (x : value) :=
  n = true ∨ (noneInValue ∧ x = noneV)

-- Init == /\ maxBal = [a \in Acceptor |-> -1]
--         /\ maxVBal = [a \in Acceptor |-> -1]
--         /\ maxVal = [a \in Acceptor |-> None]
--         /\ msgs = {}
after_init {
  maxBal A := noBallot
  maxVBal A := noBallot
  maxVal A := noneV
  maxValNone A := true
  msg1a B := false
  msg1b A B C N X := false
  msg2a B V := false
  msg2b A B V := false
}

-- Select the ballot inside each action so the existing action labels stay fixed.

-- Phase1a(b) == /\ Send(<<"1a", b>>)
--               /\ UNCHANGED <<maxBal, maxVBal, maxVal>>
action Phase1a {
  let b : ballot ← pick
  require b ≠ noBallot
  msg1a b := true
}

-- Phase1b(a) == /\ \E m \in msgs :
--                   /\ m[1] = "1a"
--                   /\ m[2] > maxBal[a]
--                   /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
--                   /\ Send(<<"1b", a, m[2], maxVBal[a], maxVal[a]>>)
--               /\ UNCHANGED <<maxVBal, maxVal>>
action Phase1b (a : acceptor) {
  require isAcceptor a
  let b : ballot ← pick
  require msg1a b
  require ballotNumber b > ballotNumber (maxBal a)
  maxBal a := b
  msg1b a b (maxVBal a) (maxValNone a) (maxVal a) := true
}

-- Phase2a(b, v) ==
--   /\ ~ \E m \in msgs : m[1] = "2a" /\ m[3] = b
--   /\ \E Q \in Quorum :
--         LET Q1b == {m \in msgs : /\ m[1] = "1b"
--                                  /\ m[2] \in Q
--                                  /\ m[3] = b}
--             Q1bv == {m \in Q1b : m[4] \geq 0}
--         IN  /\ \A a \in Q : \E m \in Q1b : m[2] = a
--             /\ \/ Q1bv = {}
--                \/ \E m \in Q1bv :
--                     /\ m[5] = v
--                     /\ \A mm \in Q1bv : m[4] \geq mm[4]
--   /\ Send(<<"2a", b, v>>)
--   /\ UNCHANGED <<maxBal, maxVBal, maxVal>>
-- Note: the first guard compares the *value* field `m[3]` of a 2a message
-- with the ballot `b`, exactly as upstream.
action Phase2a (v : value) {
  require isValue v
  let b : ballot ← pick
  require b ≠ noBallot
  require ∀ (b' : ballot) (w : value), msg2a b' w → ¬ (valIsNat w ∧ valNat w = ballotNumber b)
  require ∃ Q : quorum, isQuorum Q ∧
    (∀ a, member a Q → ∃ (mvb : ballot) (n : Bool) (x : value), msg1b a b mvb n x) ∧
    ((∀ (a : acceptor) (mvb : ballot) (n : Bool) (x : value),
        member a Q ∧ msg1b a b mvb n x → mvb = noBallot) ∨
     (∃ (a1 : acceptor) (mvb1 : ballot) (n1 : Bool) (x1 : value),
        member a1 Q ∧ msg1b a1 b mvb1 n1 x1 ∧ mvb1 ≠ noBallot ∧ repEq n1 x1 v ∧
        ∀ (a2 : acceptor) (mvb2 : ballot) (n2 : Bool) (x2 : value),
          member a2 Q ∧ msg1b a2 b mvb2 n2 x2 ∧ mvb2 ≠ noBallot → ballotNumber mvb1 ≥ ballotNumber mvb2))
  msg2a b v := true
}

-- Phase2b(a) == \E m \in msgs : /\ m[1] = "2a"
--                               /\ m[2] \geq maxBal[a]
--                               /\ maxBal' = [maxBal EXCEPT ![a] = m[2]]
--                               /\ maxVBal' = [maxVBal EXCEPT ![a] = m[2]]
--                               /\ maxVal' = [maxVal EXCEPT ![a] = m[3]]
--                               /\ Send(<<"2b", a, m[2], m[3]>>)
action Phase2b (a : acceptor) {
  require isAcceptor a
  let b : ballot ← pick
  let v : value ← pick
  require isValue v ∧ msg2a b v
  require ballotNumber b ≥ ballotNumber (maxBal a)
  maxBal a := b
  maxVBal a := b
  maxVal a := v
  maxValNone a := false
  msg2b a b v := true
}

-- Next == \/ \E b \in Ballot : \/ Phase1a(b)
--                              \/ \E v \in Value : Phase2a(b, v)
--         \/ \E a \in Acceptor : Phase1b(a) \/ Phase2b(a)

-- votes == [a \in Acceptor |->
--            {<<m[3], m[4]>> : m \in {mm \in msgs: /\ mm[1] = "2b"
--                                                  /\ mm[2] = a }}]
-- StructOK1 == \A a \in Acceptor : IF maxVBal[a] = -1
--                                  THEN maxVal[a] = None
--                                  ELSE <<maxVBal[a], maxVal[a]>> \in votes[a]
safety [StructOK1]
  isAcceptor A →
    (maxVBal A = noBallot → repIsNone (maxValNone A) (maxVal A)) ∧
    (maxVBal A ≠ noBallot →
      ∃ x : value, isValue x ∧ msg2b A (maxVBal A) x ∧ repEq (maxValNone A) (maxVal A) x)

ghost relation ShowsSafeAt (q : quorum) (b : ballot) (v : value) :=
  (∀ a, member a q → ballotNumber b ≤ ballotNumber (maxBal a)) ∧
  ∃ c, ballotNumber c < ballotNumber b ∧
    (c ≠ noBallot → ∃ a, member a q ∧ msg2b a c v) ∧
    (∀ d a, ballotNumber c < ballotNumber d → ballotNumber d < ballotNumber b →
      member a q → ∀ w, isValue w → ¬ msg2b a d w)

ghost relation TypeOK :=
  (∀ a, isAcceptor a → maxValNone a ∨ isValue (maxVal a)) ∧
  ¬ msg1a noBallot ∧
  (∀ a b c n v, msg1b a b c n v → isAcceptor a ∧ b ≠ noBallot ∧ (n ∨ isValue v)) ∧
  (∀ b v, msg2a b v → b ≠ noBallot ∧ isValue v) ∧
  (∀ a b v, msg2b a b v → isAcceptor a ∧ b ≠ noBallot ∧ isValue v)

ghost relation StructOK2 :=
  ∀ a b c n v, msg1b a b c n v →
    ballotNumber b ≤ ballotNumber (maxBal a) ∧
    (c ≠ noBallot → ∃ w, msg2b a c w ∧ repEq n v w)

ghost relation StructOK3 :=
  ∀ b v, msg2a b v →
    (∃ q, isQuorum q ∧ ShowsSafeAt q b v) ∧
    (∀ w, msg2a b w → w = v)

ghost relation StructOK4 :=
  ∀ a b v, msg2b a b v →
    msg2a b v ∧ ballotNumber b ≤ ballotNumber (maxBal a) ∧ ballotNumber b ≤ ballotNumber (maxVBal a)

ghost relation StructOK5 :=
  ∀ a b c n v, msg1b a b c n v →
    ∀ d, d ≠ noBallot → ballotNumber c < ballotNumber d → ballotNumber d < ballotNumber b →
      ∀ w, isValue w → ¬ msg2b a d w

ghost relation SourceInv := TypeOK ∧ StructOK1 ∧ StructOK2 ∧ StructOK3 ∧ StructOK4 ∧ StructOK5

-- INVEIL_INVARIANTS
#gen_spec
namespace ActionGoals

variable {value acceptor quorum ballot : Type}
abbrev Snapshot (value acceptor quorum ballot : Type) :=
  State (FieldAbstractType value acceptor quorum ballot)

variable [Inhabited value] [Inhabited acceptor] [Inhabited quorum] [Inhabited ballot]
variable (th : Theory value acceptor quorum ballot)
variable (s t : Snapshot value acceptor quorum ballot)

-- Specialize the existential in the generated action relation. The equality
-- witness makes Lean check the position and type of the ballot choice.
private def atWitness {β : Type} (b : β) (step : Prop) {guard : Prop}
    {body : β → Prop} (_ : step = (guard ∧ ∃ x, body x)) : Prop :=
  guard ∧ body b

noncomputable def phase2aAt (b : ballot) (v : value) : Prop := by
  classical
  exact atWitness b (Phase2a.ext.tr _ _ value acceptor quorum ballot _ v th s t) rfl

-- V == INSTANCE Voting: votes[a] is the set of pairs in a's 2b
-- messages. Each disjunct states the updates and frames on that projection.
def sameVotes : Prop := ∀ a, th.isAcceptor a → ∀ b v, t.msg2b a b v = s.msg2b a b v

def samePromises : Prop := ∀ a, th.isAcceptor a → t.maxBal a = s.maxBal a

def promiseUpdate (a : acceptor) (b : ballot) : Prop :=
  t.maxBal a = b ∧ ∀ x, th.isAcceptor x → x ≠ a → t.maxBal x = s.maxBal x

noncomputable def votingStep : Prop := by
  classical
  exact ∃ a b, th.isAcceptor a ∧ b ≠ th.noBallot ∧ promiseUpdate th s t a b ∧
    ((th.ballotNumber (s.maxBal a) < th.ballotNumber b ∧ sameVotes th s t) ∨
     ∃ v, th.isValue v ∧ th.ballotNumber (s.maxBal a) ≤ th.ballotNumber b ∧
       (∀ w, th.isValue w → ¬ s.msg2b a b w) ∧
       (∀ x w, th.isAcceptor x → x ≠ a → th.isValue w → s.msg2b x b w → w = v) ∧
       (∃ q, th.isQuorum q ∧ ShowsSafeAt q b v th s) ∧
       ∀ x, th.isAcceptor x → ∀ c w, t.msg2b x c w ↔
         s.msg2b x c w ∨ (x = a ∧ c = b ∧ w = v))

end ActionGoals

theorem_goal [Phase2aShowsSafe]
  let th : Theory value acceptor quorum ballot := IsSubReaderOf.readFrom __veil_th
  ∀ (s t : ActionGoals.Snapshot value acceptor quorum ballot) (b : ballot) (v : value),
    b ≠ noBallot → isValue v → ActionGoals.phase2aAt th s t b v →
    _root_.ConsensusPaxosProofConcrete.SourceInv th s →
    ∃ q, isQuorum q ∧ _root_.ConsensusPaxosProofConcrete.ShowsSafeAt q b v th s

theorem_goal [PaxosNextRefinesVoting]
  let th : Theory value acceptor quorum ballot := IsSubReaderOf.readFrom __veil_th
  ∀ (s t : ActionGoals.Snapshot value acceptor quorum ballot),
    (∃ label, (relationalTransitionSystem value acceptor quorum ballot).tr th s label t) →
    _root_.ConsensusPaxosProofConcrete.SourceInv th s →
    ActionGoals.votingStep th s t ∨ (ActionGoals.sameVotes th s t ∧ ActionGoals.samePromises th s t)

-- INVEIL_CHECK
#register_module

end ConsensusPaxosProofConcrete
