import VeilRefinement.Frontend

/-! Translation of `BPConProofModel.tla`
    (constants, assumptions, `KnowsSafeAt`, `Init`, `Next`) and
    `BPConProofDefs.tla` (`msgs`, `TypeOK`, `bmsgsFinite`, the eight
    component invariants and `Inv`).

    * `ByzAcceptor == Acceptor \cup FakeAcceptor` is the sort `bacc`;
      `isAcc` picks out `Acceptor`, and `FakeAcceptor` is its complement
      (`Acceptor \cap FakeAcceptor = {}` holds by construction).
      `BallotAssump` (ballots are not acceptors) is a typing fact.
    * `ByzQuorum` and `WeakQuorum` are index sorts with membership relations.
      `BQLA` asserts that both are nonempty, so `type`'s `Inhabited` adds
      nothing.
    * `bmsgs` is split by message type into relations over the record
      fields (records are equal iff their fields are). The `m2av` field of a
      `1b` record, and `2avSent[a]`, are sets of `[val, bal]` records; they
      are elements of the sort `vbset` with membership `vbMem`.
      The history carrier represents the full powerset, including the
      infinite history sets a Byzantine acceptor can report.
    * `None == CHOOSE v : v \notin Value` is `Option.none`.
    * The source interpretation uses `ballotLimit = -1`; the finite
      profile sets the upper ballot rank to zero. -/

def ReceiptSubset {α β γ δ : Type} (S sent : α → β → γ → δ → Bool) : Prop :=
  ∀ a b c d, S a b c d = true → sent a b c d = true

@[smtSimp] theorem receiptSubset_def {α β γ δ : Type}
    (S sent : α → β → γ → δ → Bool) :
    ReceiptSubset S sent ↔ ∀ a b c d, S a b c d = true → sent a b c d = true := Iff.rfl

-- KnowsSafeAt(ac, b, v), with S the receipts of ac for b.
def pconKnowsSafeAt {bacc ballot value bquorum wquorum vbset : Type}
    (bqMember : bacc → bquorum → Bool) (wqMember : bacc → wquorum → Bool)
    (vbMem : vbset → value → ballot → Bool) (ballotNumber : ballot → Nat)
    (previousNumber : Option ballot → Int)
    (knowsSent : bacc → bacc → ballot → Option ballot → Option value → vbset → Bool)
    (ac : bacc) (b : ballot) (v : value) : Prop :=
  (∃ q : bquorum, ∀ a, bqMember a q →
     ∃ mb mv s, knowsSent ac a b mb mv s ∧ previousNumber mb = -1) ∨
  (∃ c : ballot, ballotNumber c < ballotNumber b ∧
     (∃ q : bquorum, ∀ a, bqMember a q →
        ∃ mb mv s, knowsSent ac a b mb mv s ∧
          previousNumber mb ≤ (ballotNumber c : Int) ∧ (previousNumber mb = (ballotNumber c : Int) → mv = some v)) ∧
     (∃ q : wquorum, ∀ a, wqMember a q →
        ∃ mb mv s, knowsSent ac a b mb mv s ∧
          ∃ w n, vbMem s w n ∧ ballotNumber n ≥ ballotNumber c ∧ w = v))

attribute [smtSimp] pconKnowsSafeAt

def FiniteReceipts {α : Type} (present : α → Prop) : Prop :=
  ∃ records : List α, ∀ r, present r → r ∈ records

@[smtSimp] theorem finiteReceipts_def {α : Type} (present : α → Prop) :
    FiniteReceipts present ↔ ∃ records : List α, ∀ r, present r → r ∈ records := Iff.rfl

veil module ByzpaxosBPConProof

type value
type bacc
type ballot
type bquorum
type wquorum
-- SUBSET [val : Value, bal : Ballot]
type vbset

-- CONSTANTS Acceptor, FakeAcceptor (as a partition of ByzAcceptor)
immutable relation isAcc : bacc → Bool
immutable relation isValue : value → Bool
-- CONSTANTS ByzQuorum, WeakQuorum
immutable relation bqMember : bacc → bquorum → Bool
immutable relation wqMember : bacc → wquorum → Bool
-- [val |-> v, bal |-> n] \in s
immutable relation vbMem : vbset → value → ballot → Bool
immutable function ballotNumber : ballot → Nat
immutable individual ballotLimit : Int
immutable function previousNumber : Option ballot → Int

-- maxBal, maxVBal \in [Acceptor -> Ballot \cup {-1}]
function maxBal : bacc → Int
function maxVBal : bacc → Option ballot
-- maxVVal \in [Acceptor -> Value \cup {None}]
function maxVVal : bacc → Option value
-- 2avSent \in [Acceptor -> SUBSET [val : Value, bal : Ballot]]
function twoAvSent : bacc → vbset
-- knowsSent[a] \subseteq 1bMessage; a 1b record is
-- `[type |-> "1b", acc |-> x, bal |-> b, mbal |-> mb, mval |-> mv, m2av |-> s]`
-- and `knowsSent a x b mb mv s` says it is in `knowsSent[a]`.
relation knowsSent : bacc → bacc → ballot → Option ballot → Option value → vbset → Bool
-- bmsgs, by message type
relation sent1a : ballot → Bool
relation sent1b : bacc → ballot → Option ballot → Option value → vbset → Bool
relation sent1c : ballot → value → Bool
relation sent2av : bacc → ballot → value → Bool
relation sent2b : bacc → ballot → value → Bool

#gen_state

-- -1 denotes Ballot == Nat. The TLC profile overrides Ballot with 0..ballotLimit.
assumption [validBallotLimit] -1 ≤ ballotLimit
assumption [ballotInjective] ∀ b c, ballotNumber b = ballotNumber c → b = c
assumption [ballotRange] ∀ b, ballotLimit = -1 ∨ (ballotNumber b : Int) ≤ ballotLimit
assumption [ballotComplete] ∀ n : Nat, ballotLimit = -1 ∨ (n : Int) ≤ ballotLimit →
  ∃ b, ballotNumber b = n
assumption [previousNone] previousNumber none = -1
assumption [previousSome] ∀ b : ballot, previousNumber (some b) = (ballotNumber b : Int)

-- ASSUME BallotAssump: ballots and acceptors are different sorts.
-- ASSUME BQA (`Acceptor \cap FakeAcceptor = {}` and `Q \subseteq ByzAcceptor`
-- hold by construction)
assumption [BQA_intersect] ∀ q1 q2 : bquorum,
  ∃ a, isAcc a ∧ bqMember a q1 ∧ bqMember a q2
assumption [BQA_weak] ∀ q : wquorum, ∃ a, isAcc a ∧ wqMember a q
-- ASSUME BQLA
assumption [BQLA_byz] ∃ q : bquorum, ∀ a, bqMember a q → isAcc a
assumption [BQLA_weak] ∃ q : wquorum, ∀ a, wqMember a q → isAcc a

-- The full powerset of Value × Ballot. A Byzantine 1b can report any
-- subset, including multiple ballots for one value and infinite histories.
assumption [vbset_ext] ∀ s1 s2 : vbset,
  (∀ v n, vbMem s1 v n ↔ vbMem s2 v n) → s1 = s2
assumption [vbset_empty] ∃ s : vbset, ∀ v n, ¬ vbMem s v n
assumption [vbset_values] ∀ s v b, vbMem s v b → isValue v
assumption [vbset_update] ∀ (s : vbset) (v : value) (b : ballot), isValue v → ∃ s' : vbset,
  ∀ w n, vbMem s' w n ↔ ((vbMem s w n ∧ w ≠ v) ∨ (w = v ∧ n = b))

-- Every predicate on value/ballot pairs is a history in the source.
assumption [vbset_full] ∀ contents : value → ballot → Bool,
  (∀ v b, contents v b → isValue v) → ∃ s : vbset, ∀ v b, vbMem s v b ↔ contents v b

ghost relation knowsSafeAt (ac : bacc) (b : ballot) (v : value) :=
  pconKnowsSafeAt bqMember wqMember vbMem ballotNumber previousNumber knowsSent ac b v

-- `[type |-> "1c", bal |-> b, val |-> v] \in msgs`. Of the five parts of
-- `msgs` only `1cmsgs` holds records of type "1c", so this is membership in
-- `1cmsgs == {m \in msgsOfType("1c") : \E a \in Acceptor : KnowsSafeAt(a, m.bal, m.val)}`.
ghost relation in1cMsgs (b : ballot) (v : value) :=
  sent1c b v ∧ ∃ a, isAcc a ∧ knowsSafeAt a b v

-- Init
after_init {
  maxBal A := (-1 : Int)
  maxVBal A := none
  maxVVal A := none
  let e :| ∀ v n, ¬ vbMem e v n
  twoAvSent A := e
  knowsSent A X N MB MV S := false
  sent1a N := false
  sent1b X N MB MV S := false
  sent1c N V := false
  sent2av X N V := false
  sent2b X N V := false
}

-- Each branch chooses a ballot from the configured carrier.

/-! ### acceptor(self), `self \in Acceptor` -/

-- first disjunct (phase 1b)
action Phase1b (self : bacc) {
  require isAcc self
  let b : ballot :| (ballotNumber b : Int) > maxBal self ∧ sent1a b
  maxBal self := (ballotNumber b : Int)
  sent1b self b (maxVBal self) (maxVVal self) (twoAvSent self) := true
}

-- second disjunct (phase 2av); `m.val` is `v`
action Phase2av (self : bacc) (v : value) {
  require isValue v
  require isAcc self
  let b : ballot :| maxBal self ≤ (ballotNumber b : Int)
  require ∀ w n, vbMem (twoAvSent self) w n → ballotNumber n < ballotNumber b
  require sent1c b v ∧ knowsSafeAt self b v
  sent2av self b v := true
  -- {r \in 2avSent[self] : r.val # m.val} \cup {[val |-> m.val, bal |-> b]}
  let s' :| ∀ w n, vbMem s' w n ↔ ((vbMem (twoAvSent self) w n ∧ w ≠ v) ∨ (w = v ∧ n = b))
  twoAvSent self := s'
  maxBal self := (ballotNumber b : Int)
}

-- third disjunct (phase 2b)
action Phase2b (self : bacc) (v : value) {
  require isValue v
  require isAcc self
  let b : ballot :| maxBal self ≤ (ballotNumber b : Int)
  require ∃ q : bquorum, ∀ aa, bqMember aa q → sent2av aa b v
  sent2b self b v := true
  maxVVal self := some v
  maxBal self := (ballotNumber b : Int)
  maxVBal self := some b
}

-- fourth disjunct: `\E S \in SUBSET sentMsgs("1b", b)`, added to `knowsSent[self]`
action LearnKnowsSent (self : bacc) {
  require isAcc self
  let b : ballot :| True
  let S : bacc → Option ballot → Option value → vbset → Bool :|
    ReceiptSubset S (fun x mb mv s => sent1b x b mb mv s)
  knowsSent self X b MB MV T := knowsSent self X b MB MV T || S X MB MV T
}

/-! ### leader(self), `self \in Ballot` -/

-- first disjunct: send `[type |-> "1a", bal |-> self]`
action Leader1a {
  let self : ballot :| True
  sent1a self := true
}

-- second disjunct: `\E S \in SUBSET [type : {"1c"}, bal : {self}, val : Value]`
action Leader1c {
  let self : ballot :| True
  let S : value → Bool :| ∀ v, S v → isValue v
  sent1c self V := sent1c self V || S V
}

/-! ### facceptor(self), `self \in FakeAcceptor`: any record of
    `1bMessage \cup 2avMessage \cup 2bMessage` with `acc = self` -/

action Fake1b (self : bacc) (s : vbset) {
  require ¬ isAcc self
  let b : ballot :| True
  let mv : Option value :| mv.elim true isValue
  -- `mbal \in Ballot \cup {-1}`
  let mb ← pick (Option ballot)
  sent1b self b mb mv s := true
}

action Fake2av (self : bacc) (v : value) {
  require isValue v
  require ¬ isAcc self
  let b : ballot :| True
  sent2av self b v := true
}

action Fake2b (self : bacc) (v : value) {
  require isValue v
  require ¬ isAcc self
  let b : ballot :| True
  sent2b self b v := true
}

-- `Inv == TypeOK /\ bmsgsFinite /\ 1bInv1 /\ 1bInv2 /\ maxBalInv /\ 2avInv1
--         /\ 2avInv2 /\ 2avInv3 /\ accInv /\ knowsSentInv`.
-- TypeOK restricts the original value fields to Value or the None tag.
safety [Inv]
  -- TypeOK
  (∀ a, isAcc a → maxBal a ≥ -1) ∧
  (∀ a v, isAcc a → maxVVal a = some v → isValue v) ∧
  (∀ a x b mb v s, isAcc a → knowsSent a x b mb (some v) s → isValue v) ∧
  (∀ a b mb v s, sent1b a b mb (some v) s → isValue v) ∧
  (∀ b v, sent1c b v → isValue v) ∧
  (∀ a b v, sent2av a b v → isValue v) ∧
  (∀ a b v, sent2b a b v → isValue v) ∧
  -- bmsgsFinite == IsFiniteSet(1bOr2bMsgs)
  FiniteReceipts (fun r : bacc × ballot × Option ballot × Option value × vbset =>
    sent1b r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) ∧
  FiniteReceipts (fun r : bacc × ballot × value => sent2b r.1 r.2.1 r.2.2) ∧
  -- 1bInv1
  (∀ x b mb mv s, sent1b x b mb mv s → isAcc x →
     ∀ w n, vbMem s w n → in1cMsgs n w) ∧
  -- 1bInv2
  (∀ x b mb1 mv1 s1 mb2 mv2 s2, sent1b x b mb1 mv1 s1 → sent1b x b mb2 mv2 s2 → isAcc x →
     mb1 = mb2 ∧ mv1 = mv2 ∧ s1 = s2) ∧
  -- maxBalInv
  (∀ x (b : ballot) mb mv s, sent1b x b mb mv s → isAcc x → (ballotNumber b : Int) ≤ maxBal x) ∧
  (∀ x (b : ballot) v, sent2av x b v → isAcc x → (ballotNumber b : Int) ≤ maxBal x) ∧
  (∀ x (b : ballot) v, sent2b x b v → isAcc x → (ballotNumber b : Int) ≤ maxBal x) ∧
  -- 2avInv1
  (∀ x b v1 v2, sent2av x b v1 → sent2av x b v2 → isAcc x → v1 = v2) ∧
  -- 2avInv2
  (∀ x b v, sent2av x b v → isAcc x → ∃ n, vbMem (twoAvSent x) v n ∧ ballotNumber n ≥ ballotNumber b) ∧
  -- 2avInv3
  (∀ x b v, sent2av x b v → isAcc x → in1cMsgs b v) ∧
  -- accInv
  (∀ a, isAcc a → ∀ v (n : ballot), vbMem (twoAvSent a) v n →
     (ballotNumber n : Int) ≤ maxBal a ∧ in1cMsgs n v) ∧
  -- knowsSentInv
  (∀ a, isAcc a → ∀ x b mb mv s, knowsSent a x b mb mv s → sent1b x b mb mv s)

#gen_spec

theorem_goal [ChosenSubset]
  ∀ (sent : bacc → ballot → value → Bool) (v : value),
    (isValue v ∧ ∃ (q : bquorum) (b : ballot), ∀ a, bqMember a q → sent a b v) →
    (isValue v ∧ ∃ (q : bquorum) (b : ballot), ∀ a, bqMember a q ∧ isAcc a → isAcc a ∧ sent a b v)

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [ChosenSubset]
  unfold ChosenSubset.ProofObligation
  intros
  unfold ChosenSubset.Predicate
  intro sent v h
  obtain ⟨hv, q, b, h⟩ := h
  exact ⟨hv, q, b, fun a ha => ⟨ha.2, h a ha.1⟩⟩

end ByzpaxosBPConProof
