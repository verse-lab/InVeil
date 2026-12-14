import VeilRefinement.Frontend
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int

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
veil module ConsensusPaxosProof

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

theorem paxos_phase2a_shows_safe {value acceptor quorum ballot : Type}
    (noBallot : ballot) (bn : ballot → Int) (isValue : value → Bool)
    (isQuorum : quorum → Bool) (member : acceptor → quorum → Bool)
    (noneInValue : Bool) (noneV : value)
    (maxBal : acceptor → ballot)
    (msg1b : acceptor → ballot → ballot → Bool → value → Bool)
    (msg2a : ballot → value → Bool) (msg2b : acceptor → ballot → value → Bool)
    (hNo : bn noBallot = -1) (hRange : ∀ b : ballot, -1 ≤ bn b)
    (hInj : ∀ b c : ballot, bn b = bn c → b = c)
    (hOK2 : ∀ (a : acceptor) (b c : ballot) (n : Bool) (v : value), msg1b a b c n v = true →
      bn b ≤ bn (maxBal a) ∧
      (c ≠ noBallot → ∃ w, msg2b a c w = true ∧
        (n = false ∧ v = w ∨ n = true ∧ noneInValue = true ∧ w = noneV)))
    (hOK3 : ∀ (b : ballot) (v : value), msg2a b v = true →
      ∃ q, isQuorum q = true ∧
        (∀ a, member a q = true → bn b ≤ bn (maxBal a)) ∧
        ∃ c, bn c < bn b ∧
          (c ≠ noBallot → ∃ a, member a q = true ∧ msg2b a c v = true) ∧
          ∀ (d : ballot) (a : acceptor), bn c < bn d → bn d < bn b →
            member a q = true → ∀ w, isValue w = true → ¬ msg2b a d w = true)
    (hOK4 : ∀ (a : acceptor) (b : ballot) (v : value), msg2b a b v = true → msg2a b v = true)
    (hOK5 : ∀ (a : acceptor) (b c : ballot) (n : Bool) (v : value), msg1b a b c n v = true →
      ∀ d, d ≠ noBallot → bn c < bn d → bn d < bn b →
        ∀ w, isValue w = true → ¬ msg2b a d w = true)
    (b : ballot) (v : value) (hb : b ≠ noBallot)
    (Q : quorum) (hQ : isQuorum Q = true)
    (hQ1 : ∀ a, member a Q = true → ∃ mvb n x, msg1b a b mvb n x = true)
    (hQ2 : (∀ (a : acceptor) (mvb : ballot) (n : Bool) (x : value),
              member a Q = true → msg1b a b mvb n x = true → mvb = noBallot) ∨
           ∃ a1 mvb1 n1 x1, member a1 Q = true ∧ msg1b a1 b mvb1 n1 x1 = true ∧ ¬ mvb1 = noBallot ∧
             (n1 = false ∧ x1 = v ∨ n1 = true ∧ noneInValue = true ∧ v = noneV) ∧
             ∀ (a2 : acceptor) (mvb2 : ballot) (n2 : Bool) (x2 : value),
               member a2 Q = true → msg1b a2 b mvb2 n2 x2 = true → ¬ mvb2 = noBallot →
                 bn mvb1 ≥ bn mvb2) :
    ∃ q, isQuorum q = true ∧
      (∀ a, member a q = true → bn b ≤ bn (maxBal a)) ∧
      ∃ c, bn c < bn b ∧
        (c ≠ noBallot → ∃ a, member a q = true ∧ msg2b a c v = true) ∧
        ∀ (d : ballot) (a : acceptor), bn c < bn d → bn d < bn b →
          member a q = true → ∀ w, isValue w = true → ¬ msg2b a d w = true := by
  have hbn0 : 0 ≤ bn b := by
    have h1 := hRange b
    by_contra h
    have h2 : bn b = bn noBallot := by omega
    exact hb (hInj _ _ h2)
  have hne : ∀ c d : ballot, bn c < bn d → d ≠ noBallot := by
    intro c d h hd
    have := hRange c
    subst hd
    omega
  have helper : ∀ k : Nat, ∀ e : ballot, bn e - bn b = (k : Int) → msg2a e v = true →
      ∃ q, isQuorum q = true ∧
        (∀ a, member a q = true → bn b ≤ bn (maxBal a)) ∧
        ∃ c, bn c < bn b ∧
          (c ≠ noBallot → ∃ a, member a q = true ∧ msg2b a c v = true) ∧
          ∀ (d : ballot) (a : acceptor), bn c < bn d → bn d < bn b →
            member a q = true → ∀ w, isValue w = true → ¬ msg2b a d w = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e hk h2a
      obtain ⟨q, hq, hq1, c, hc, hc2, hc3⟩ := hOK3 e v h2a
      by_cases hcb : bn c < bn b
      · refine ⟨q, hq, fun a ha => ?_, c, hcb, hc2, fun d a h1 h2 ha w hw => hc3 d a h1 (by omega) ha w hw⟩
        have := hq1 a ha
        omega
      · have hcne : c ≠ noBallot := by
          intro h
          subst h
          omega
        obtain ⟨a, ha, hmb⟩ := hc2 hcne
        have h2ac := hOK4 a c v hmb
        exact ih (bn c - bn b).toNat (by omega) c (by omega) h2ac
  have cond1 : ∀ a, member a Q = true → bn b ≤ bn (maxBal a) := by
    intro a ha
    obtain ⟨mvb, n, x, h⟩ := hQ1 a ha
    exact (hOK2 a b mvb n x h).1
  rcases hQ2 with hA | ⟨a1, mvb1, n1, x1, ha1, hm1, hne1, hrep, hmax⟩
  · refine ⟨Q, hQ, cond1, noBallot, by omega, fun h => absurd rfl h, ?_⟩
    intro d a h1 h2 ha w hw
    obtain ⟨mvb, n, x, h⟩ := hQ1 a ha
    have h0 := hA a mvb n x ha h
    rw [h0] at h
    exact hOK5 a b noBallot n x h d (hne _ d h1) h1 h2 w hw
  · obtain ⟨_, hv⟩ := hOK2 a1 b mvb1 n1 x1 hm1
    obtain ⟨w, hw2b, hw⟩ := hv hne1
    have hwv : w = v := by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases hrep with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
      · rw [← h2, h5]
      · rw [h1] at h4; simp at h4
      · rw [h4] at h1; simp at h1
      · rw [h3, h6]
    subst hwv
    by_cases hlt : bn mvb1 < bn b
    · refine ⟨Q, hQ, cond1, mvb1, hlt, fun _ => ⟨a1, ha1, hw2b⟩, ?_⟩
      intro d a h1 h2 ha w hw
      obtain ⟨mvb, n, x, h⟩ := hQ1 a ha
      by_cases hm : mvb = noBallot
      · rw [hm] at h
        have := hRange mvb1
        exact hOK5 a b noBallot n x h d (hne _ d h1) (by omega) h2 w hw
      · have := hmax a mvb n x ha h hm
        exact hOK5 a b mvb n x h d (hne _ d h1) (by omega) h2 w hw
    · exact helper (bn mvb1 - bn b).toNat mvb1 (by omega) (hOK4 a1 mvb1 _ hw2b)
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
    _root_.ConsensusPaxosProof.SourceInv th s →
    ∃ q, isQuorum q ∧ _root_.ConsensusPaxosProof.ShowsSafeAt q b v th s

theorem_goal [PaxosNextRefinesVoting]
  let th : Theory value acceptor quorum ballot := IsSubReaderOf.readFrom __veil_th
  ∀ (s t : ActionGoals.Snapshot value acceptor quorum ballot),
    (∃ label, (relationalTransitionSystem value acceptor quorum ballot).tr th s label t) →
    _root_.ConsensusPaxosProof.SourceInv th s →
    ActionGoals.votingStep th s t ∨ (ActionGoals.sameVotes th s t ∧ ActionGoals.samePromises th s t)

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [Phase2aShowsSafe]
  unfold Phase2aShowsSafe.ProofObligation Phase2aShowsSafe.Predicate
  intro value _ _ acceptor _ _ quorum _ _ ballot _ _ th0 hA
  intro s t b v hb hv hstep hinv
  unfold ActionGoals.phase2aAt at hstep
  obtain ⟨hg, hbody⟩ := hstep
  unfold SourceInv TypeOK StructOK1 StructOK2 StructOK3 StructOK4 StructOK5 ShowsSafeAt repEq repIsNone at *
  unfold Assumptions at hA
  unfold QuorumSubset QuorumAssumption NoBallotNumber BallotNumberRange BallotNumberInjective BallotNumbersComplete enc_valNat_injective NoneRepresentative enc_none_not_ballot at hA
  simp only [id, IsSubReaderOf.readFrom, IsSubStateOf.getFrom, FieldRepresentation.get] at *
  obtain ⟨_, _, hNo, hRange, hInj, _, _, _, _⟩ := hA
  obtain ⟨_, _, hOK2, hOK3, hOK4, hOK5⟩ := hinv
  obtain ⟨_, _, ⟨Q, hQ, hQ1, hQ2⟩, _⟩ := hbody
  exact paxos_phase2a_shows_safe th0.noBallot th0.ballotNumber th0.isValue th0.isQuorum th0.member
    th0.noneInValue th0.noneV s.maxBal s.msg1b s.msg2a s.msg2b hNo hRange hInj hOK2
    (fun b v h => (hOK3 b v h).1) (fun a b v h => (hOK4 a b v h).1) hOK5 b v hb Q hQ hQ1 hQ2

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [PaxosNextRefinesVoting]
  unfold PaxosNextRefinesVoting.ProofObligation PaxosNextRefinesVoting.Predicate
  intro value _ _ acceptor _ _ quorum _ _ ballot _ _ th0 hA
  intro s t hstep hinv
  obtain ⟨label, hstep⟩ := hstep
  unfold SourceInv TypeOK StructOK1 StructOK2 StructOK3 StructOK4 StructOK5 ShowsSafeAt repEq repIsNone at hinv
  unfold ActionGoals.votingStep ActionGoals.sameVotes ActionGoals.samePromises ActionGoals.promiseUpdate
  unfold ShowsSafeAt
  unfold Assumptions at hA
  unfold QuorumSubset QuorumAssumption NoBallotNumber BallotNumberRange BallotNumberInjective BallotNumbersComplete enc_valNat_injective NoneRepresentative enc_none_not_ballot at hA
  cases label
  all_goals simp only [relationalTransitionSystem, Next, NextAct, Phase1a.ext.derived_eq, Phase1b.ext.derived_eq, Phase2a.ext.derived_eq, Phase2b.ext.derived_eq] at hstep
  all_goals simp only [nextSimp, actSimp] at hstep
  all_goals simp only [id, IsSubReaderOf.readFrom, IsSubStateOf.getFrom, IsSubStateOf.setIn, FieldRepresentation.get] at *
  all_goals obtain ⟨-, -, hNo, hRange, hInj, -, -, -, -⟩ := hA
  all_goals obtain ⟨⟨-, hT1a, hT1b, hT2a, hT2b⟩, -, hOK2, hOK3, hOK4, hOK5⟩ := hinv
  case Phase1a =>
    obtain ⟨x, _, rfl⟩ := hstep
    right
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  case Phase2a v =>
    obtain ⟨_, x, _, _, _, rfl⟩ := hstep
    right
    exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  case Phase1b a =>
    obtain ⟨ha, x, hx1a, hgt, rfl⟩ := hstep
    left
    refine ⟨a, x, ha, ?_, ⟨by simp, ?_⟩, Or.inl ⟨hgt, fun _ _ _ _ => rfl⟩⟩
    · intro hx
      subst hx
      exact hT1a hx1a
    · intro y _ hy
      simp [Ne.symm hy]
  case Phase2b a =>
    obtain ⟨ha, x, w, hw, h2a, hge, rfl⟩ := hstep
    by_cases hvoted : s.msg2b a x w = true
    · have hsame : ∀ y c u, (if a = y ∧ x = c ∧ w = u then true else s.msg2b y c u) = s.msg2b y c u := by
        intro y c u
        split_ifs with h
        · obtain ⟨rfl, rfl, rfl⟩ := h
          exact hvoted.symm
        · rfl
      rcases lt_or_eq_of_le hge with hlt | heq
      · left
        refine ⟨a, x, ha, (hT2a x w h2a).1, ⟨by simp, ?_⟩, Or.inl ⟨hlt, ?_⟩⟩
        · intro y _ hy
          simp [Ne.symm hy]
        · intro y _ c u
          exact hsame y c u
      · right
        have hxeq : s.maxBal a = x := hInj _ _ heq
        refine ⟨fun y _ c u => hsame y c u, fun y _ => ?_⟩
        show (if a = y then x else s.maxBal y) = s.maxBal y
        split_ifs with h
        · subst h
          exact hxeq.symm
        · rfl
    · left
      refine ⟨a, x, ha, (hT2a x w h2a).1, ⟨by simp, ?_⟩, Or.inr ⟨w, hw, hge, ?_, ?_, (hOK3 x w h2a).1, ?_⟩⟩
      · intro y _ hy
        simp [Ne.symm hy]
      · intro u _ hu
        have hwu : w = u := (hOK3 x u (hOK4 a x u hu).1).2 w h2a
        subst hwu
        exact hvoted hu
      · intro y u _ _ _ hu
        exact ((hOK3 x u (hOK4 y x u hu).1).2 w h2a).symm
      · intro y _ c u
        show (if a = y ∧ x = c ∧ w = u then true else s.msg2b y c u) = true ↔ s.msg2b y c u = true ∨ y = a ∧ c = x ∧ u = w
        by_cases h : a = y ∧ x = c ∧ w = u
        · obtain ⟨rfl, rfl, rfl⟩ := h
          simp
        · rw [if_neg h]
          constructor
          · intro h'
            exact Or.inl h'
          · rintro (h' | ⟨rfl, rfl, rfl⟩)
            · exact h'
            · exact absurd ⟨rfl, rfl, rfl⟩ h

end ConsensusPaxosProof
