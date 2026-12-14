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

-- The carrier represents -1 and the naturals through ballotNumber. The
-- optional cap belongs to the finite instance; with boundBallots disabled
-- the assumptions require every natural ballot to be represented.
immutable individual noBallot : ballot
immutable function ballotNumber : ballot → Int
immutable individual boundBallots : Bool
immutable individual ballotCap : Int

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
  ∀ b : ballot, -1 ≤ ballotNumber b ∧ (boundBallots → ballotNumber b ≤ ballotCap)
assumption [BallotNumberInjective]
  ∀ (b c : ballot), ballotNumber b = ballotNumber c → b = c
assumption [BallotNumbersComplete]
  ∀ i : Int, 0 ≤ i → (¬ boundBallots ∨ i ≤ ballotCap) → ∃ b : ballot, ballotNumber b = i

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

-- INVEIL_INVARIANTS
#gen_spec

-- Finite instance used by the validation profiles.
abbrev ConfiguredTheory := Theory (Fin 2) (Fin 1) (Fin 1) (Fin 3)

def configuredTheory : ConfiguredTheory where
  noBallot := 0
  ballotNumber b := (b.val : Int) - 1
  boundBallots := true
  ballotCap := 1
  isValue _ := true
  isAcceptor _ := true
  isQuorum _ := true
  member _ _ := true
  valIsNat _ := false
  valNat _ := 0
  noneInValue := false
  noneV := 0

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 1) (Fin 1) (Fin 3) configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro i hmin hbound
  change (¬ true = true ∨ i ≤ 1) at hbound
  have hmax : i ≤ 1 := by simpa using hbound
  refine ⟨⟨(i + 1).toNat, by omega⟩, ?_⟩
  change ((i + 1).toNat : Int) - 1 = i
  omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 1) (Fin 1) (Fin 3) configuredTheory) :=
  ⟨configuredAssumptions⟩

-- INVEIL_CHECK
#register_module

end ConsensusPaxosProofConcrete
