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

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- lemma module scan_lemmas
section
theorem scan_succ {P : Nat → Prop} [DecidablePred P] (k : Nat) :
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range (k + 1)) =
    (if P k then (k : Int) else
      List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range k)) := by
  rw [List.range_succ, List.foldl_append]
  simp

theorem scan_le {P : Nat → Prop} [DecidablePred P] (k : Nat) :
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range k) ≤ (k : Int) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [scan_succ]
    split <;> omega

theorem scan_top {P : Nat → Prop} [DecidablePred P] (k : Nat) (h : P k) :
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range (k + 1)) = (k : Int) := by
  rw [scan_succ]
  simp [h]

theorem scan_extend {P : Nat → Prop} [DecidablePred P] (k k' : Nat) (hle : k ≤ k')
    (h : ∀ n, k ≤ n → n < k' → ¬ P n) :
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range k') =
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range k) := by
  induction k', hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [scan_succ, if_neg (h m hm (Nat.lt_succ_self m))]
    exact ih (fun n h1 h2 => h n h1 (Nat.lt_succ_of_lt h2))

theorem scan_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (k : Nat)
    (h : ∀ n, n < k → (P n ↔ Q n)) :
    List.foldl (fun (best : Int) (n : Nat) => if P n then (n : Int) else best) (-1) (List.range k) =
    List.foldl (fun (best : Int) (n : Nat) => if Q n then (n : Int) else best) (-1) (List.range k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan_succ, scan_succ, ih (fun n hn => h n (Nat.lt_succ_of_lt hn))]
    have := h k (Nat.lt_succ_self k)
    by_cases hp : P k
    · rw [if_pos hp, if_pos (this.mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp (this.mpr hq))]
end

-- lemma module shows_safe
section
theorem knowsSafeAt_shows {bacc ballot value bquorum wquorum vbset : Type}
    (isAcc : bacc → Bool) (bqMember : bacc → bquorum → Bool) (wqMember : bacc → wquorum → Bool)
    (vbMem : vbset → value → ballot → Bool) (ballotNumber : ballot → Nat)
    (previousNumber : Option ballot → Int)
    (ks : bacc → bacc → ballot → Option ballot → Option value → vbset → Bool)
    (sent1b : bacc → ballot → Option ballot → Option value → vbset → Bool)
    (oneC : ballot → value → Prop)
    (ac : bacc) (b : ballot) (v : value)
    (hweak : ∀ q : wquorum, ∃ a, isAcc a = true ∧ wqMember a q = true)
    (hks : ∀ x mb mv s, ks ac x b mb mv s = true → sent1b x b mb mv s = true)
    (h1b1 : ∀ x mb mv s, sent1b x b mb mv s = true → isAcc x = true → ∀ w n, vbMem s w n = true → oneC n w)
    (h1b2 : ∀ x mb1 mv1 s1 mb2 mv2 s2, sent1b x b mb1 mv1 s1 = true → sent1b x b mb2 mv2 s2 = true →
       isAcc x = true → mb1 = mb2 ∧ mv1 = mv2)
    (h : pconKnowsSafeAt bqMember wqMember vbMem ballotNumber previousNumber ks ac b v) :
    ∃ q : bquorum,
      (∀ a, isAcc a = true → bqMember a q = true → ∃ mb mv s, sent1b a b mb mv s = true) ∧
      ((∀ a mb mv s, isAcc a = true → bqMember a q = true → sent1b a b mb mv s = true → previousNumber mb = -1) ∨
       (∃ k : ballot, oneC k v ∧
          ∀ a mb mv s, isAcc a = true → bqMember a q = true → sent1b a b mb mv s = true →
            previousNumber mb ≤ (ballotNumber k : Int) ∧
            (previousNumber mb = (ballotNumber k : Int) → mv = some v))) := by
  unfold pconKnowsSafeAt at h
  rcases h with ⟨q, hq⟩ | ⟨c, hcb, ⟨q, hq⟩, ⟨wq, hwq⟩⟩
  · refine ⟨q, ?_, Or.inl ?_⟩
    · intro a ha hm
      obtain ⟨mb, mv, s, hk, _⟩ := hq a hm
      exact ⟨mb, mv, s, hks _ _ _ _ hk⟩
    · intro a mb mv s ha hm hs
      obtain ⟨mb', mv', s', hk, hp⟩ := hq a hm
      have := h1b2 a mb mv s mb' mv' s' hs (hks _ _ _ _ hk) ha
      rw [this.1]; exact hp
  · obtain ⟨a0, ha0, hma0⟩ := hweak wq
    obtain ⟨mb0, mv0, s0, hk0, w, n, hvb, hn, hwv⟩ := hwq a0 hma0
    subst hwv
    refine ⟨q, ?_, Or.inr ⟨n, h1b1 _ _ _ _ (hks _ _ _ _ hk0) ha0 _ _ hvb, ?_⟩⟩
    · intro a ha hm
      obtain ⟨mb, mv, s, hk, _⟩ := hq a hm
      exact ⟨mb, mv, s, hks _ _ _ _ hk⟩
    · intro a mb mv s ha hm hs
      obtain ⟨mb', mv', s', hk, hp1, hp2⟩ := hq a hm
      obtain ⟨e1, e2⟩ := h1b2 a mb mv s mb' mv' s' hs (hks _ _ _ _ hk) ha
      subst e1 e2
      refine ⟨by omega, ?_⟩
      intro heq
      apply hp2
      omega
end

-- lemma module knows_mono
section
theorem pconKnowsSafeAt_mono {bacc ballot value bquorum wquorum vbset : Type}
    (bqMember : bacc → bquorum → Bool) (wqMember : bacc → wquorum → Bool)
    (vbMem : vbset → value → ballot → Bool) (ballotNumber : ballot → Nat)
    (previousNumber : Option ballot → Int)
    (ks ks' : bacc → bacc → ballot → Option ballot → Option value → vbset → Bool)
    (ac : bacc) (b : ballot) (v : value)
    (hmono : ∀ x mb mv s, ks ac x b mb mv s = true → ks' ac x b mb mv s = true)
    (h : pconKnowsSafeAt bqMember wqMember vbMem ballotNumber previousNumber ks ac b v) :
    pconKnowsSafeAt bqMember wqMember vbMem ballotNumber previousNumber ks' ac b v := by
  unfold pconKnowsSafeAt at h ⊢
  rcases h with ⟨q, hq⟩ | ⟨c, hcb, ⟨q, hq⟩, ⟨wq, hwq⟩⟩
  · refine Or.inl ⟨q, fun a hm => ?_⟩
    obtain ⟨mb, mv, s, hk, hp⟩ := hq a hm
    exact ⟨mb, mv, s, hmono _ _ _ _ hk, hp⟩
  · refine Or.inr ⟨c, hcb, ⟨q, fun a hm => ?_⟩, ⟨wq, fun a hm => ?_⟩⟩
    · obtain ⟨mb, mv, s, hk, hp⟩ := hq a hm
      exact ⟨mb, mv, s, hmono _ _ _ _ hk, hp⟩
    · obtain ⟨mb, mv, s, hk, hp⟩ := hwq a hm
      exact ⟨mb, mv, s, hmono _ _ _ _ hk, hp⟩
end

-- The safety clause `Inv` is the TLA+ inductive invariant of BPConProof.
-- Each conjunct is stated as its own clause below and `Inv` is derived from
-- them, so every action goal is about one conjunct only.

-- TypeOK (representation facts)
invariant [type_maxBal] ∀ a, isAcc a → maxBal a ≥ -1
invariant [type_maxVVal] ∀ a v, isAcc a → maxVVal a = some v → isValue v
invariant [type_knowsSent] ∀ a x b mb v s, isAcc a → knowsSent a x b mb (some v) s → isValue v
invariant [type_1b] ∀ a b mb v s, sent1b a b mb (some v) s → isValue v
invariant [type_1c] ∀ b v, sent1c b v → isValue v
invariant [type_2av] ∀ a b v, sent2av a b v → isValue v
invariant [type_2b] ∀ a b v, sent2b a b v → isValue v

-- bmsgsFinite (higher-order: list witnesses of finiteness)
-- components: fin
invariant [fin_1b] FiniteReceipts (fun r : bacc × ballot × Option ballot × Option value × vbset =>
    sent1b r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)
-- components: fin
invariant [fin_2b] FiniteReceipts (fun r : bacc × ballot × value => sent2b r.1 r.2.1 r.2.2)

-- 1bInv1: the m2av of a real acceptor's 1b names only 1c messages of msgs
-- components: onec
invariant [inv_1b1] ∀ x b mb mv s, sent1b x b mb mv s → isAcc x →
    ∀ w n, vbMem s w n → in1cMsgs n w
-- 1bInv2: a real acceptor sends one 1b per ballot
invariant [inv_1b2] ∀ x b mb1 mv1 s1 mb2 mv2 s2, sent1b x b mb1 mv1 s1 → sent1b x b mb2 mv2 s2 → isAcc x →
    mb1 = mb2 ∧ mv1 = mv2 ∧ s1 = s2
-- maxBalInv
invariant [maxBal_1b] ∀ x (b : ballot) mb mv s, sent1b x b mb mv s → isAcc x → (ballotNumber b : Int) ≤ maxBal x
invariant [maxBal_2av] ∀ x (b : ballot) v, sent2av x b v → isAcc x → (ballotNumber b : Int) ≤ maxBal x
invariant [maxBal_2b] ∀ x (b : ballot) v, sent2b x b v → isAcc x → (ballotNumber b : Int) ≤ maxBal x
-- 2avInv1
invariant [inv_2av1] ∀ x b v1 v2, sent2av x b v1 → sent2av x b v2 → isAcc x → v1 = v2
-- 2avInv2
invariant [inv_2av2] ∀ x b v, sent2av x b v → isAcc x → ∃ n, vbMem (twoAvSent x) v n ∧ ballotNumber n ≥ ballotNumber b
-- 2avInv3
-- components: onec
invariant [inv_2av3] ∀ x b v, sent2av x b v → isAcc x → in1cMsgs b v
-- accInv
-- components: onec
invariant [accInv] ∀ a, isAcc a → ∀ v (n : ballot), vbMem (twoAvSent a) v n →
    (ballotNumber n : Int) ≤ maxBal a ∧ in1cMsgs n v
-- knowsSentInv
invariant [knowsSentInv] ∀ a, isAcc a → ∀ x b mb mv s, knowsSent a x b mb mv s → sent1b x b mb mv s

derive [Inv] from [type_maxBal, type_maxVVal, type_knowsSent, type_1b, type_1c, type_2av, type_2b,
  fin_1b, fin_2b, inv_1b1, inv_1b2, maxBal_1b, maxBal_2av, maxBal_2b, inv_2av1, inv_2av2, inv_2av3,
  accInv, knowsSentInv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

theorem_goal [ChosenSubset]
  ∀ (sent : bacc → ballot → value → Bool) (v : value),
    (isValue v ∧ ∃ (q : bquorum) (b : ballot), ∀ a, bqMember a q → sent a b v) →
    (isValue v ∧ ∃ (q : bquorum) (b : ballot), ∀ a, bqMember a q ∧ isAcc a → isAcc a ∧ sent a b v)

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Phase1b_inv_1b1 (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (self : bacc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Phase1b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub self)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@inv_1b1 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [inv_1b1, accInv]
  intro hself b hb h1a x b1 mb mv s hsent hx w n hmem
  by_cases heq : self = x ∧ b = b1 ∧ st.maxVBal self = mb ∧ st.maxVVal self = mv ∧ st.twoAvSent self = s
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact (h_accInv self hself w n hmem).2
  · have h2 := hsent (by
      intro e1 e2 e3 e4 e5
      exact absurd ⟨e1, e2, e3, e4, e5⟩ heq)
    exact h_inv_1b1 x b1 mb mv s h2 hx w n hmem

@[veil]
theorem initializer_type_maxVVal (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ]
    [initializer_dec_0 :
      veil_delta% @ByzpaxosBPConProof.initializer._veil_dec_type_0 value bacc ballot bquorum wquorum vbset] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub initializer_dec_0)
      (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited ρ_sub)
      (fun _ _ => True)
      (@type_maxVVal ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem initializer_inv_1b2 (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ]
    [initializer_dec_0 :
      veil_delta% @ByzpaxosBPConProof.initializer._veil_dec_type_0 value bacc ballot bquorum wquorum vbset] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub initializer_dec_0)
      (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited ρ_sub)
      (fun _ _ => True)
      (@inv_1b2 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem Fake1b_inv_1b1 (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (self : bacc) (s : vbset),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Fake1b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub self s)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@inv_1b1 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [inv_1b1]
  intro hself b mv hmv mb x b1 mb1 mv1 s1 hsent hx w n hmem
  by_cases heq : self = x ∧ b = b1 ∧ mb = mb1 ∧ mv = mv1 ∧ s = s1
  · obtain ⟨rfl, _, _, _, _⟩ := heq
    simp_all
  · have h2 := hsent (by
      intro e1 e2 e3 e4 e5
      exact absurd ⟨e1, e2, e3, e4, e5⟩ heq)
    exact h_inv_1b1 x b1 mb1 mv1 s1 h2 hx w n hmem

@[veil]
theorem Inv_derived (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub th) →
        (@type_maxBal ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
            ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
            vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@type_maxVVal ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
              ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
              vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@type_knowsSent ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
                ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
                vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@type_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
                  ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited
                  vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@type_1c ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
                    ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited
                    vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@type_2av ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
                      ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited
                      vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@type_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                        ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq
                        wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@fin_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                          ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq
                          wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@fin_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                            ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum
                            wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful
                            σ_sub ρ_sub th st) →
                          (@inv_1b1 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                              ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum
                              wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful
                              σ_sub ρ_sub th st) →
                            (@inv_1b2 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                                ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum
                                wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful
                                σ_sub ρ_sub th st) →
                              (@maxBal_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot
                                  ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum
                                  wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep
                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                (@maxBal_2av ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited
                                    ballot ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited
                                    wquorum wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep
                                    χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@maxBal_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited
                                      ballot ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited
                                      wquorum wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ
                                      χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@inv_2av1 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited
                                        ballot ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited
                                        wquorum wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ
                                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@inv_2av2 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited
                                          ballot ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited
                                          wquorum wquorum_dec_eq wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ
                                          χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                        (@inv_2av3 ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq
                                            bacc_inhabited ballot ballot_dec_eq ballot_inhabited bquorum bquorum_dec_eq
                                            bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
                                            vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                          (@accInv ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq
                                              bacc_inhabited ballot ballot_dec_eq ballot_inhabited bquorum
                                              bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited
                                              vbset vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                              st) →
                                            (@knowsSentInv ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq
                                                bacc_inhabited ballot ballot_dec_eq ballot_inhabited bquorum
                                                bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq
                                                wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep
                                                χ_rep_lawful σ_sub ρ_sub th st) →
                                              (@Inv ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq
                                                bacc_inhabited ballot ballot_dec_eq ballot_inhabited bquorum
                                                bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq
                                                wquorum_inhabited vbset vbset_dec_eq vbset_inhabited χ χ_rep
                                                χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  exact ⟨h_type_maxBal, h_type_maxVVal, h_type_knowsSent, h_type_1b, h_type_1c, h_type_2av, h_type_2b, h_fin_1b, h_fin_2b, h_inv_1b1, h_inv_1b2, h_maxBal_1b, h_maxBal_2av, h_maxBal_2b, h_inv_2av1, h_inv_2av2, h_inv_2av3, h_accInv, h_knowsSentInv⟩

@[veil]
theorem Phase2b_fin_2b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ]
    [Phase2b_dec_0 :
      veil_delta%
        @ByzpaxosBPConProof.Phase2b._veil_dec_type_0 value bacc ballot bquorum wquorum vbset χ χ_rep] :
    ∀ (self : bacc) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Phase2b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub Phase2b_dec_0 self v)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fin_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fin_2b]
  intro _ _ b _ _ _
  obtain ⟨recs, h⟩ := h_fin_2b
  refine ⟨(self, b, v) :: recs, ?_⟩
  intro a a1 b1 hp
  by_cases hc : (self = a ∧ b = a1 ∧ v = b1)
  · obtain ⟨h1,h2,h3⟩ := hc
    subst h1 h2 h3
    simp
  · have := hp (fun h1 h2 h3 => hc ⟨h1,h2,h3⟩)
    exact List.mem_cons_of_mem _ (h _ _ _ this)

@[veil]
theorem Fake1b_fin_1b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (self : bacc) (s : vbset),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Fake1b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub self s)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fin_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fin_1b]
  intro _ b mv _ mb
  obtain ⟨recs, h⟩ := h_fin_1b
  refine ⟨(self, b, mb, mv, s) :: recs, ?_⟩
  intro a a1 a2 a3 b1 hp
  by_cases hc : (self = a ∧ b = a1 ∧ mb = a2 ∧ mv = a3 ∧ s = b1)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := hc
    subst h1 h2 h3 h4 h5
    simp
  · have := hp (fun h1 h2 h3 h4 h5 => hc ⟨h1,h2,h3,h4,h5⟩)
    exact List.mem_cons_of_mem _ (h _ _ _ _ _ this)

@[veil]
theorem Phase1b_fin_1b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (self : bacc),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Phase1b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub self)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fin_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fin_1b]
  intro _ b _ _
  obtain ⟨recs, h⟩ := h_fin_1b
  refine ⟨(self, b, st.maxVBal self, st.maxVVal self, st.twoAvSent self) :: recs, ?_⟩
  intro a a1 a2 a3 b1 hp
  by_cases hc : (self = a ∧ b = a1 ∧ st.maxVBal self = a2 ∧ st.maxVVal self = a3 ∧ st.twoAvSent self = b1)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := hc
    subst h1 h2 h3 h4 h5
    simp
  · have := hp (fun h1 h2 h3 h4 h5 => hc ⟨h1,h2,h3,h4,h5⟩)
    exact List.mem_cons_of_mem _ (h _ _ _ _ _ this)

@[veil]
theorem Fake2b_fin_2b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ] :
    ∀ (self : bacc) (v : value),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Fake2b.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub self v)
        (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited ρ_sub)
        (@Invariants ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fin_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
          ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
          vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fin_2b]
  intro _ _ b
  obtain ⟨recs, h⟩ := h_fin_2b
  refine ⟨(self, b, v) :: recs, ?_⟩
  intro a a1 b1 hp
  by_cases hc : (self = a ∧ b = a1 ∧ v = b1)
  · obtain ⟨h1,h2,h3⟩ := hc
    subst h1 h2 h3
    simp
  · have := hp (fun h1 h2 h3 => hc ⟨h1,h2,h3⟩)
    exact List.mem_cons_of_mem _ (h _ _ _ this)

@[veil]
theorem initializer_fin_2b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ]
    [initializer_dec_0 :
      veil_delta% @ByzpaxosBPConProof.initializer._veil_dec_type_0 value bacc ballot bquorum wquorum vbset] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub initializer_dec_0)
      (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited ρ_sub)
      (fun _ _ => True)
      (@fin_2b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

@[veil]
theorem initializer_fin_1b (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (bacc : Type) [bacc_dec_eq : DecidableEq.{1} bacc]
    [bacc_inhabited : Inhabited.{1} bacc] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (bquorum : Type) [bquorum_dec_eq : DecidableEq.{1} bquorum]
    [bquorum_inhabited : Inhabited.{1} bquorum] (wquorum : Type) [wquorum_dec_eq : DecidableEq.{1} wquorum]
    [wquorum_inhabited : Inhabited.{1} wquorum] (vbset : Type) [vbset_dec_eq : DecidableEq.{1} vbset]
    [vbset_inhabited : Inhabited.{1} vbset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value bacc ballot bquorum wquorum vbset __veil_f)
          (State.Label.toCodomain value bacc ballot bquorum wquorum vbset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value bacc ballot bquorum wquorum vbset) ρ]
    [initializer_dec_0 :
      veil_delta% @ByzpaxosBPConProof.initializer._veil_dec_type_0 value bacc ballot bquorum wquorum vbset] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub initializer_dec_0)
      (@Assumptions ρ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited ρ_sub)
      (fun _ _ => True)
      (@fin_1b ρ σ value value_dec_eq value_inhabited bacc bacc_dec_eq bacc_inhabited ballot ballot_dec_eq
        ballot_inhabited bquorum bquorum_dec_eq bquorum_inhabited wquorum wquorum_dec_eq wquorum_inhabited vbset
        vbset_dec_eq vbset_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named

prove_veil_invariant_goals Phase2av [inv_2av3, accInv] using wp by
  unveil_named [inv_2av3, accInv]
  case inv_2av3 =>
    intro hv hself b hb hold hs1c hks s' hs' x b1 v1 hsent hx
    by_cases heq : self = x ∧ b = b1 ∧ v = v1
    · obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨hs1c, self, hself, hks⟩
    · exact h_inv_2av3 x b1 v1 (hsent (fun e1 e2 e3 => absurd ⟨e1,e2,e3⟩ heq)) hx
  case accInv =>
    intro hv hself b hb hold hs1c hks s' hs' _ a ha w n hmem
    by_cases hsa : self = a
    · subst hsa
      rw [if_pos rfl] at hmem ⊢
      rcases (hs' w n).1 hmem with ⟨hold', _⟩ | ⟨hw, hn⟩
      · have h := h_accInv self hself w n hold'
        exact ⟨le_trans h.1 hb, h.2⟩
      · subst hw
        subst hn
        exact ⟨le_refl _, hs1c, self, hself, hks⟩
    · rw [if_neg hsa] at hmem ⊢
      exact h_accInv a ha w n hmem

prove_veil_invariant_goals Leader1c [inv_2av3, accInv] using wp by
  unveil_named [inv_2av3, accInv]
  case inv_2av3 =>
    intro hS x b v hs hx
    obtain ⟨h1, a, ha, hk⟩ := h_inv_2av3 x b v hs hx
    refine ⟨?_, a, ha, hk⟩
    split_ifs with hb
    · subst hb; exact Or.inl h1
    · exact h1
  case accInv =>
    intro hS h2 a ha v n hmem
    obtain ⟨hle, h1, a', ha', hk⟩ := h_accInv a ha v n hmem
    refine ⟨hle, ?_, a', ha', hk⟩
    split_ifs with hb
    · subst hb; exact Or.inl h1
    · exact h1
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/byzantine-paxos-bpconproof-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ByzpaxosBPConProof
