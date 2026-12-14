import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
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

/-! Translation of `VoteProofModel.tla`
    (constants, `SafeAt`, `Init`, `Next`) and `VoteProofDefs.tla` (`TypeOK`,
    `VInv2`–`VInv4`, `VInv`).

    * The unbounded ballot carrier is bijective with `Nat`. Finite
      interpretations use an explicit initial interval of ballot ranks.
    * `Quorum` is a set of subsets of `Acceptor`: `isQuorum` over finite
      acceptor sets (`TLA.FinSet`, membership only). `Q \subseteq Acceptor` is a sort fact; the
      intersection half of `ASSUME QA` is an `assumption`. No assumption that
      a quorum exists is made (`Quorum = {}` is allowed, as upstream).
    * An extensional snapshot contains `votes` and `maxBal`. Its `SafeAt`
      interpretation is constrained by the source's well-founded recurrence,
      using first-order snapshot and ballot arguments. -/

/-- `SA[bb]` of `SafeAt(b, v)` in `VoteProofModel.tla`.
    `SA[bb] == bb = 0 \/ \E Q \in Quorum : (\A a \in Q : maxBal[a] >= bb) /\
       \E c \in -1..(bb-1) : ((c # -1) => SA[c] /\ \A a \in Q, w : VotedFor(a,c,w) => w = v)
                              /\ \A d \in (c+1)..(bb-1), a \in Q : DidNotVoteIn(a, d)`.
    The `c = -1` case is the first disjunct of the successor branch. -/
def safeAtRec {acceptor value aset : Type} [TLA.FinSet acceptor aset]
    (isQuorum : aset → Bool) (maxBal : acceptor → Int)
    (votes : acceptor → Nat → value → Bool) (v : value) : Nat → Prop
  | 0 => True
  | bb + 1 =>
    ∃ Q : aset, isQuorum Q = true ∧
      (∀ a, TLA.FinSet.mem a Q = true → maxBal a ≥ ((bb + 1 : Nat) : Int)) ∧
      ((∀ d, d < bb + 1 → ∀ a, TLA.FinSet.mem a Q = true → ∀ w, votes a d w = false) ∨
       (∃ c, ∃ _ : c < bb + 1,
          safeAtRec isQuorum maxBal votes v c ∧
          (∀ a, TLA.FinSet.mem a Q = true → ∀ w, votes a c w = true → w = v) ∧
          (∀ d, c < d → d < bb + 1 →
             ∀ a, TLA.FinSet.mem a Q = true → ∀ w, votes a d w = false)))
termination_by n => n

-- VInv3 => VInv1 in the source quantifies over arbitrary voting relations.
def byzpaxosLocalVoteObligation (Acceptor Ballot Value : Type) : Prop :=
  ∀ votes : Acceptor → Ballot → Value → Prop,
    (∀ a₁ a₂ b v w, votes a₁ b v → votes a₂ b w → v = w) →
    ∀ a b v w, votes a b v ∧ votes a b w → v = w

veil module ByzpaxosVoteProof

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type acceptor
type value
type ballot
type aset
type snapshot
instantiate aSet : TLA.FinSet acceptor aset

-- CONSTANT Quorum
immutable relation isQuorum : aset → Bool
-- `Acceptor` as a finite set (`ASSUME AcceptorFinite`)
immutable individual allAcceptors : aset

immutable function ballotNumber : ballot → Nat

immutable individual initialSnapshot : snapshot
immutable relation hasVote : snapshot → acceptor → ballot → value → Bool
immutable function highest : snapshot → acceptor → Int
immutable function raiseBallot : snapshot → acceptor → ballot → snapshot
immutable function recordVote : snapshot → acceptor → ballot → value → snapshot
immutable relation isSafe : snapshot → ballot → value → Bool

individual current : snapshot

#gen_state

-- Hand proofs see `aset` as Mathlib's `Finset acceptor`.
prove_on_instantiation { aset := Finset acceptor }

-- `ASSUME QA`, second conjunct (the first, `Q \subseteq Acceptor`, is the sort).
assumption [QA] ∀ q1 q2 : aset, isQuorum q1 → isQuorum q2 →
  ∃ a, aSet.mem a q1 ∧ aSet.mem a q2
-- `ASSUME AcceptorNonempty`, `ASSUME ValueNonempty` (also implied by `type`).
assumption [AcceptorNonempty] ∃ a : acceptor, a = a
assumption [ValueNonempty] ∃ v : value, v = v
-- `ASSUME AcceptorFinite == IsFiniteSet(Acceptor)`: the whole sort is one
-- (finite) `FinSet` value.
assumption [AcceptorFinite] ∀ a : acceptor, aSet.mem a allAcceptors
-- Laws of finite sets (`TLA.LawfulFinSet`'s fields). With `AcceptorFinite` they make the sort
-- finite: a set holding every acceptor bounds the number of distinct ones by its `card`.
assumption [set_mem_empty] ∀ x : acceptor, ¬ TLA.FinSet.mem x (TLA.FinSet.empty : aset)
assumption [set_mem_insert] ∀ (x y : acceptor) (s : aset),
  TLA.FinSet.mem x (TLA.FinSet.insert y s) ↔ x = y ∨ TLA.FinSet.mem x s
assumption [set_card_empty] TLA.FinSet.card (TLA.FinSet.empty : aset) = 0
assumption [set_card_insert] ∀ (x : acceptor) (s : aset),
  TLA.FinSet.card (TLA.FinSet.insert x s) = TLA.FinSet.card s + if TLA.FinSet.mem x s then 0 else 1
assumption [set_card_le_of_subset] ∀ a b : aset,
  (∀ x : acceptor, TLA.FinSet.mem x a → TLA.FinSet.mem x b) → TLA.FinSet.card a ≤ TLA.FinSet.card b

assumption [ballotInjective] ∀ b c, ballotNumber b = ballotNumber c → b = c
assumption [ballotComplete] ∀ n : Nat, ∃ b, ballotNumber b = n

assumption [snapshotExt] ∀ s t : snapshot,
  (∀ a, highest s a = highest t a) →
  (∀ a b v, hasVote s a b v ↔ hasVote t a b v) → s = t
assumption [initialHighest] ∀ a, highest initialSnapshot a = -1
assumption [initialVotes] ∀ a b v, ¬ hasVote initialSnapshot a b v
assumption [raiseHighest] ∀ s a b p,
  highest (raiseBallot s a b) p = if p = a then (ballotNumber b : Int) else highest s p
assumption [raiseVotes] ∀ s a b p k v,
  hasVote (raiseBallot s a b) p k v ↔ hasVote s p k v
assumption [recordHighest] ∀ s a b v p,
  highest (recordVote s a b v) p = if p = a then (ballotNumber b : Int) else highest s p
assumption [recordVotes] ∀ s a b v p k w,
  hasVote (recordVote s a b v) p k w ↔ (p = a ∧ k = b ∧ w = v) ∨ hasVote s p k w

assumption [safeAtZero] ∀ s b v, ballotNumber b = 0 → isSafe s b v
assumption [safeAtPositive] ∀ s (b : ballot) v, ballotNumber b > 0 →
  (isSafe s b v ↔ ∃ q : aset, isQuorum q ∧
    (∀ a, aSet.mem a q → highest s a ≥ (ballotNumber b : Int)) ∧
    ((∀ d, ballotNumber d < ballotNumber b → ∀ a, aSet.mem a q → ∀ w, ¬ hasVote s a d w) ∨
     (∃ c, ballotNumber c < ballotNumber b ∧ isSafe s c v ∧
       (∀ a, aSet.mem a q → ∀ w, hasVote s a c w → w = v) ∧
       (∀ d, ballotNumber c < ballotNumber d → ballotNumber d < ballotNumber b → ∀ a, aSet.mem a q → ∀ w, ¬ hasVote s a d w))))

ghost relation votes (a : acceptor) (b : ballot) (v : value) := hasVote current a b v
ghost function maxBal (a : acceptor) : Int := highest current a
ghost relation safeAt (b : ballot) (v : value) := isSafe current b v

-- Init
after_init {
  current := initialSnapshot
}

-- acceptor(self), first disjunct (`IncreaseMaxBal`)
action IncreaseMaxBal (self : acceptor) (b : ballot) {
  require (ballotNumber b : Int) > maxBal self
  current := raiseBallot current self b
}

-- acceptor(self), second disjunct (`VoteFor`)
action VoteFor (self : acceptor) (b : ballot) (v : value) {
  require maxBal self ≤ (ballotNumber b : Int)
  require ∀ w, ¬ votes self b w
  require ∀ p, p ≠ self → ∀ w, votes p b w → w = v
  require safeAt b v
  current := recordVote current self b v
}

-- `VInv == TypeOK /\ VInv2 /\ VInv3 /\ VInv4`. The integer promise
-- must be either -1 or a ballot rank of the current interpretation.
safety [VInv]
  (∀ a, maxBal a = -1 ∨ ∃ b, maxBal a = (ballotNumber b : Int)) ∧
  (∀ a b v, votes a b v → safeAt b v) ∧
  (∀ a1 a2 b v1 v2, votes a1 b v1 ∧ votes a2 b v2 → v1 = v2) ∧
  (∀ a (b : ballot), maxBal a < (ballotNumber b : Int) → ∀ v, ¬ votes a b v)

action stutter { pure () }

ghost relation chosen (v : value) :=
  ∃ q : aset, isQuorum q ∧ ∃ b, ∀ a, aSet.mem a q → votes a b v

-- The concrete actions are distinguished by their state effects, including
-- the voter and ballot. Hence their labels implement the action atoms.
temporal [Liveness]
  (∃ q : aset, ∃ b : ballot, ⌜ isQuorum q ⌝ ∧
    (∀ a : acceptor, ⌜ aSet.mem a q ⌝ →
      𝒲ℱ (IncreaseMaxBal a b ∨ VoteFor a b ·) ∧
      (∀ c : ballot, ⌜ ballotNumber b < ballotNumber c ⌝ →
        □ ¬ (⟨IncreaseMaxBal a c⟩ ∨ ⟨VoteFor a c⟩)))) →
  (⌜ ∀ v, ¬ chosen v ⌝ ∧
    (∀ v : value, □ (⌜ chosen v ⌝ → □ ⌜ chosen v ⌝)) ∧
    □ ⌜ ∀ v w, chosen v → chosen w → v = w ⌝ ∧
    ◇ ⌜ ∃ v, chosen v ⌝)

-- lemma module SafeExists
section
theorem safe_exists_of_quorum {acceptor value ballot aset snapshot : Type}
    [DecidableEq acceptor] [TLA.FinSet acceptor aset] [Inhabited value]
    (isQuorum : aset → Bool) (ballotNumber : ballot → Nat)
    (hasVote : snapshot → acceptor → ballot → value → Bool)
    (highest : snapshot → acceptor → Int)
    (isSafe : snapshot → ballot → value → Bool)
    (hZero : ∀ s b v, ballotNumber b = 0 → isSafe s b v = true)
    (hPos : ∀ s (b : ballot) v, ballotNumber b > 0 →
      (isSafe s b v = true ↔ ∃ q : aset, isQuorum q = true ∧
        (∀ a, TLA.FinSet.mem a q = true → highest s a ≥ (ballotNumber b : Int)) ∧
        ((∀ d, ballotNumber d < ballotNumber b → ∀ a, TLA.FinSet.mem a q = true → ∀ w, ¬ hasVote s a d w = true) ∨
         (∃ c, ballotNumber c < ballotNumber b ∧ isSafe s c v = true ∧
           (∀ a, TLA.FinSet.mem a q = true → ∀ w, hasVote s a c w = true → w = v) ∧
           (∀ d, ballotNumber c < ballotNumber d → ballotNumber d < ballotNumber b →
              ∀ a, TLA.FinSet.mem a q = true → ∀ w, ¬ hasVote s a d w = true)))))
    (s : snapshot) (q : aset) (b : ballot)
    (hq : isQuorum q = true)
    (hmax : ∀ a, TLA.FinSet.mem a q = true → highest s a ≥ (ballotNumber b : Int))
    (hsafe : ∀ a c w, hasVote s a c w = true → isSafe s c w = true)
    (huniq : ∀ a1 a2 c w1 w2, hasVote s a1 c w1 = true → hasVote s a2 c w2 = true → w1 = w2) :
    ∃ v, isSafe s b v = true := by
  classical
  by_cases h0 : ballotNumber b = 0
  · exact ⟨default, hZero s b default h0⟩
  have hN : ballotNumber b > 0 := Nat.pos_of_ne_zero h0
  let P : Nat → Prop := fun n => ∃ a d w, TLA.FinSet.mem a q = true ∧ ballotNumber d = n ∧ hasVote s a d w = true
  by_cases hex : ∃ n, n < ballotNumber b ∧ P n
  · obtain ⟨n0, hn0, hP0⟩ := hex
    have hle : n0 ≤ ballotNumber b - 1 := by omega
    have hspec := Nat.findGreatest_spec (P := P) hle hP0
    have hle2 := Nat.findGreatest_le (P := P) (ballotNumber b - 1)
    obtain ⟨a, d, w, ha, hd, hv⟩ := hspec
    refine ⟨w, (hPos s b w hN).2 ⟨q, hq, hmax, Or.inr ⟨d, ?_, hsafe a d w hv, ?_, ?_⟩⟩⟩
    · omega
    · intro a' ha' w' hv'
      exact huniq a' a d w' w hv' hv
    · intro d' h1 h2 a' ha' w' hv'
      have hnot := Nat.findGreatest_is_greatest (P := P) (n := ballotNumber b - 1)
        (k := ballotNumber d') (by omega) (by omega)
      exact hnot ⟨a', d', w', ha', rfl, hv'⟩
  · refine ⟨default, (hPos s b default hN).2 ⟨q, hq, hmax, Or.inl ?_⟩⟩
    intro d hd a ha w hv
    exact hex ⟨ballotNumber d, hd, a, d, w, ha, rfl, hv⟩
end

-- lemma module FiniteAcceptors
section
theorem finset_sort_list_foldr_spec {acceptor aset : Type} [DecidableEq acceptor] [TLA.FinSet acceptor aset]
    (hempty : ∀ x : acceptor, ¬ TLA.FinSet.mem x (TLA.FinSet.empty : aset) = true)
    (hins : ∀ (x y : acceptor) (s : aset),
      TLA.FinSet.mem x (TLA.FinSet.insert y s) = true ↔ x = y ∨ TLA.FinSet.mem x s = true)
    (hcard0 : TLA.FinSet.card (TLA.FinSet.empty : aset) = 0)
    (hcardins : ∀ (x : acceptor) (s : aset),
      TLA.FinSet.card (TLA.FinSet.insert x s) = TLA.FinSet.card s + if TLA.FinSet.mem x s = true then 0 else 1)
    (l : List acceptor) :
    (∀ x : acceptor, TLA.FinSet.mem x (l.foldr TLA.FinSet.insert (TLA.FinSet.empty : aset)) = true ↔ x ∈ l) ∧
    (l.Nodup → TLA.FinSet.card (l.foldr TLA.FinSet.insert (TLA.FinSet.empty : aset)) = (l.length : Int)) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro x
      simp only [List.foldr_nil, List.not_mem_nil, iff_false]
      exact hempty x
    · intro _
      simpa using hcard0
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x
      simp only [List.foldr_cons, hins, List.mem_cons, ih1]
    · intro hnd
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.foldr_cons]
      rw [hcardins, ih2 hnd'.2]
      have : ¬ TLA.FinSet.mem a (l.foldr TLA.FinSet.insert (TLA.FinSet.empty : aset)) = true := by
        rw [ih1]; exact hnd'.1
      rw [if_neg this]
      simp

theorem finset_sort_list_complete {acceptor aset : Type} [DecidableEq acceptor] [TLA.FinSet acceptor aset]
    (all : aset)
    (hall : ∀ a : acceptor, TLA.FinSet.mem a all = true)
    (hempty : ∀ x : acceptor, ¬ TLA.FinSet.mem x (TLA.FinSet.empty : aset) = true)
    (hins : ∀ (x y : acceptor) (s : aset),
      TLA.FinSet.mem x (TLA.FinSet.insert y s) = true ↔ x = y ∨ TLA.FinSet.mem x s = true)
    (hcard0 : TLA.FinSet.card (TLA.FinSet.empty : aset) = 0)
    (hcardins : ∀ (x : acceptor) (s : aset),
      TLA.FinSet.card (TLA.FinSet.insert x s) = TLA.FinSet.card s + if TLA.FinSet.mem x s = true then 0 else 1)
    (hle : ∀ a b : aset, (∀ x : acceptor, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b) :
    ∃ l : List acceptor, ∀ a : acceptor, a ∈ l := by
  by_contra hcon
  have hcon' : ∀ l : List acceptor, ∃ a, a ∉ l := by
    intro l
    by_contra h
    exact hcon ⟨l, fun a => by_contra fun ha => h ⟨a, ha⟩⟩
  have hex : ∀ n : Nat, ∃ l : List acceptor, l.Nodup ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], List.nodup_nil, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl1, hl2⟩ := ih
      obtain ⟨a, ha⟩ := hcon' l
      exact ⟨a :: l, List.nodup_cons.mpr ⟨ha, hl1⟩, by simp [hl2]⟩
  obtain ⟨l, hl1, hl2⟩ := hex ((TLA.FinSet.card all).toNat + 1)
  obtain ⟨s1, s2⟩ := finset_sort_list_foldr_spec hempty hins hcard0 hcardins l
  have h1 := hle (l.foldr TLA.FinSet.insert (TLA.FinSet.empty : aset)) all (fun x _ => hall x)
  rw [s2 hl1, hl2] at h1
  omega
end

-- lemma module TemporalHelpers
section
theorem tl_ev_always_of_stable {σ : Type} (p : Lentil.pred σ) :
    ((◇ p) ∧ □ (p → ◯ p)) |-tl- (◇ □ p) := by
  tstart h1 h2
  thave h3 : ◇ (p ∧ □ (p → ◯ p)) by
    tapply Lentil.always_and_eventually' ⟨h1, h2⟩
  trewrite [← Lentil.always_induction] at h3
  tassumption

theorem tl_leads_to_ev {σ : Type} (p q : Lentil.pred σ) :
    ((p ↝ q) ∧ ◇ p) |-tl- (◇ q) := by
  tstart h1 h2
  tunfold Lentil.leads_to at h1
  thave h3 : ◇ (p ∧ □ (p → ◇ q)) by
    tapply Lentil.always_and_eventually' ⟨h2, h1⟩
  thave h4 : ◇ ◇ q by
    tclear * - h3
    tmonotone
    trcases h3 with ⟨hp, hall⟩
    trewrite [Lentil.always_induction] at hall
    trcases hall with ⟨hpq, -⟩
    tspecialize hpq hp
    tassumption
  trewrite [Lentil.eventually_idem] at h4
  tassumption

theorem tl_ev_always_forall_of_list {σ α : Type} (l : List α) (hl : ∀ a, a ∈ l) (f : α → Lentil.pred σ) :
    (∀ a, ◇ □ (f a)) |-tl- (◇ □ (∀ a, f a)) := by
  tstart h
  thave h2 : ⋀ x ∈ l, ◇ □ (f x) by
    trewrite [Lentil.bigwedge_forall_list]
    tintro x hx
    tspecialize h x
    tassumption
  trewrite [← Lentil.eventually_always_bigwedge_distrib] at h2
  have hmono : ((⋀ x ∈ l, (f x))) |-tl- (∀ a, f a) := by
    tstart h3
    trewrite [Lentil.bigwedge_forall_list] at h3
    tintro a
    tspecialize h3 a (hl a)
    tassumption
  tapply Lentil.eventually_always_monotone hmono h2
end

-- lemma module NextSplit
section
theorem tl_next_split3 {σ α β γ δ : Type} (next : σ → σ → Prop)
    (A : α → β → σ → σ → Prop) (B : γ → δ → σ → σ → Prop) (C : σ → σ → Prop)
    (h : ∀ s s', next s s' → (∃ x y, A x y s s') ∨ (∃ x y, B x y s s') ∨ C s s') :
    (□ ⟨ next ⟩) |-tl- (□ ((∃ x y, ⟨ A x y ⟩) ∨ (∃ x y, ⟨ B x y ⟩) ∨ ⟨ C ⟩)) := by
  have key := (Lentil.action_pred_implies_iff next (fun s s' => (∃ x y, A x y s s') ∨ (∃ x y, B x y s s') ∨ C s s')).mpr h
  simp only [Lentil.action_pred_or, Lentil.action_pred_exists] at key
  exact Lentil.always_monotone key

theorem tl_next_split3' {σ α β γ δ : Type} {next : σ → σ → Prop}
    {A : α → β → σ → σ → Prop} {B : γ → δ → σ → σ → Prop} {C : σ → σ → Prop} :
    (□ ⟨ next ⟩ ∧ ⌞ ∀ s s', next s s' → (∃ x y, A x y s s') ∨ (∃ x y, B x y s s') ∨ C s s' ⌟) |-tl-
      (□ ((∃ x y, ⟨ A x y ⟩) ∨ (∃ x y, ⟨ B x y ⟩) ∨ ⟨ C ⟩)) := by
  intro e i hni
  exact tl_next_split3 next A B C hni.2 e i hni.1
end

-- Representation (TypeOK): a promise is -1 or a ballot rank. [VInv, conjunct 1]
invariant [maxBalRange] ∀ a, maxBal a = -1 ∨ ∃ b, maxBal a = (ballotNumber b : Int)

-- Argument: every vote is safe at its ballot. [VInv2]
-- components: votes
invariant [voteSafe] ∀ a b v, votes a b v → safeAt b v

-- Argument: at most one value per ballot. [VInv3]
-- components: votes
invariant [voteUnique] ∀ a1 a2 b v1 v2, votes a1 b v1 ∧ votes a2 b v2 → v1 = v2

-- Argument: no vote above an acceptor's promise. [VInv4]
-- components: votes
invariant [voteBelowMax] ∀ a (b : ballot), maxBal a < (ballotNumber b : Int) → ∀ v, ¬ votes a b v

-- Theory fact (reads no state): SafeAt is stable when promises only grow, votes
-- are only added, and a new vote is at or above its voter's old promise.
-- Needed by voteSafe's preservation; follows from safeAtZero/safeAtPositive by
-- induction on the ballot rank.
-- components: votes
invariant [safeStable] ∀ (s t : snapshot) (b : ballot) (v : value),
  (∀ a, highest s a ≤ highest t a) →
  (∀ a c w, hasVote s a c w → hasVote t a c w) →
  (∀ a c w, hasVote t a c w → ¬ hasVote s a c w → highest s a ≤ (ballotNumber c : Int)) →
  isSafe s b v → isSafe t b v
derive [safeStable] from []

-- Theory fact (reads no state): a value safe at b agrees with any value a quorum
-- voted for at a lower ballot. Induction on the ballot rank, with QA.
-- components: chosen
invariant [safeChosen] ∀ (s : snapshot) (b c : ballot) (v w : value) (q : aset),
  ballotNumber c < ballotNumber b → isSafe s b v → isQuorum q →
  (∀ a, aSet.mem a q → hasVote s a c w) → v = w
derive [safeChosen] from []

-- Consistency: at most one value is chosen (used by the refinement VT3 and Liveness).
-- components: chosen
invariant [chosenUnique] ∀ v w, chosen v → chosen w → v = w
derive [chosenUnique] from [voteSafe, voteUnique, safeChosen]

derive [VInv] from [maxBalRange, voteSafe, voteUnique, voteBelowMax]
set_option synthInstance.maxHeartbeats 0
#gen_spec
theorem_goal [VInv1]
  byzpaxosLocalVoteObligation acceptor ballot value

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem safeChosen_derived (ρ : Type) (σ : Type) (acceptor : Type) [acceptor_dec_eq : DecidableEq.{1} acceptor]
    [acceptor_inhabited : Inhabited.{1} acceptor] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (snapshot : Type) [snapshot_dec_eq : DecidableEq.{1} snapshot]
    [snapshot_inhabited : Inhabited.{1} snapshot] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain acceptor value ballot (Finset acceptor) snapshot __veil_f)
          (State.Label.toCodomain acceptor value ballot (Finset acceptor) snapshot __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain acceptor value ballot (Finset acceptor) snapshot __veil_f)
          (State.Label.toCodomain acceptor value ballot (Finset acceptor) snapshot __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory acceptor value ballot (Finset acceptor) snapshot) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset acceptor)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_dec_eq acceptor acceptor_dec_eq)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_inhabited acceptor) snapshot snapshot_dec_eq
          snapshot_inhabited (@_root_.ByzpaxosVoteProof.proof_inst.aSet acceptor acceptor_dec_eq) ρ_sub th) →
        (@safeChosen ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset acceptor)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_dec_eq acceptor acceptor_dec_eq)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_inhabited acceptor) snapshot snapshot_dec_eq
          snapshot_inhabited (@_root_.ByzpaxosVoteProof.proof_inst.aSet acceptor acceptor_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [QA, ballotInjective, safeAtPositive])
  have key : ∀ n : Nat, ∀ (b : ballot) (v : value), th.ballotNumber b = n →
      th.ballotNumber c < th.ballotNumber b → th.isSafe s b v = true → th.isQuorum q = true →
      (∀ a ∈ q, th.hasVote s a c w = true) → v = w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b v hn hlt hs hq hvote
      have hpos : th.ballotNumber b > 0 := by omega
      obtain ⟨Q, hQ, hhigh, hcases⟩ := (h_safeAtPositive s b v hpos).1 hs
      obtain ⟨a, haQ, haq⟩ := h_QA Q q hQ hq
      have hva := hvote a haq
      rcases hcases with hno | ⟨c', hc'lt, hsafe', hv', hbetween⟩
      · have h0 := hno c hlt a haQ w
        rw [hva] at h0
        exact absurd h0 (by decide)
      · rcases Nat.lt_trichotomy (th.ballotNumber c) (th.ballotNumber c') with h | h | h
        · exact ih (th.ballotNumber c') (by omega) c' v rfl h hsafe' hq hvote
        · have := h_ballotInjective c c' h
          subst this
          exact (hv' a haQ w hva).symm
        · have h0 := hbetween c h hlt a haQ w
          rw [hva] at h0
          exact absurd h0 (by decide)
  intro hlt hs hq hvote
  exact key _ b v rfl hlt hs hq hvote

@[veil]
theorem safeStable_derived (ρ : Type) (σ : Type) (acceptor : Type) [acceptor_dec_eq : DecidableEq.{1} acceptor]
    [acceptor_inhabited : Inhabited.{1} acceptor] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (ballot : Type) [ballot_dec_eq : DecidableEq.{1} ballot]
    [ballot_inhabited : Inhabited.{1} ballot] (snapshot : Type) [snapshot_dec_eq : DecidableEq.{1} snapshot]
    [snapshot_inhabited : Inhabited.{1} snapshot] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain acceptor value ballot (Finset acceptor) snapshot __veil_f)
          (State.Label.toCodomain acceptor value ballot (Finset acceptor) snapshot __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain acceptor value ballot (Finset acceptor) snapshot __veil_f)
          (State.Label.toCodomain acceptor value ballot (Finset acceptor) snapshot __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory acceptor value ballot (Finset acceptor) snapshot) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset acceptor)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_dec_eq acceptor acceptor_dec_eq)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_inhabited acceptor) snapshot snapshot_dec_eq
          snapshot_inhabited (@_root_.ByzpaxosVoteProof.proof_inst.aSet acceptor acceptor_dec_eq) ρ_sub th) →
        (@safeStable ρ σ acceptor acceptor_dec_eq acceptor_inhabited value value_dec_eq value_inhabited ballot
          ballot_dec_eq ballot_inhabited (Finset acceptor)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_dec_eq acceptor acceptor_dec_eq)
          (@_root_.ByzpaxosVoteProof.proof_inst.aset_inhabited acceptor) snapshot snapshot_dec_eq
          snapshot_inhabited (@_root_.ByzpaxosVoteProof.proof_inst.aSet acceptor acceptor_dec_eq) χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [safeAtZero, safeAtPositive, ballotComplete])
  have key : ∀ (s t : snapshot),
      (∀ a, th.highest s a ≤ th.highest t a) →
      (∀ a c w, th.hasVote s a c w = true → th.hasVote t a c w = true) →
      (∀ a c w, th.hasVote t a c w = true → th.hasVote s a c w = false → th.highest s a ≤ (th.ballotNumber c : Int)) →
      ∀ n, ∀ b : ballot, th.ballotNumber b = n → ∀ v, th.isSafe s b v = true → th.isSafe t b v = true := by
    intro s t g1 g2 g3 n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb v hs
      rcases Nat.eq_zero_or_pos (th.ballotNumber b) with h0 | hpos
      · have := h_safeAtZero t b v h0
        exact this
      · rw [h_safeAtPositive s b v hpos] at hs
        rw [h_safeAtPositive t b v hpos]
        obtain ⟨q, hq, hh, hcase⟩ := hs
        refine ⟨q, hq, fun a ha => le_trans (hh a ha) (g1 a), ?_⟩
        have hnew : ∀ a, a ∈ q → ∀ d w, th.ballotNumber d < th.ballotNumber b →
            th.hasVote t a d w = true → th.hasVote s a d w = true := by
          intro a ha d w hd ht
          by_contra hns
          have hns' : th.hasVote s a d w = false := by simpa using hns
          have := g3 a d w ht hns'
          have := hh a ha
          omega
        rcases hcase with hc | ⟨c, hcb, hsafe, hv, hgap⟩
        · left
          intro d hd a ha w
          by_contra hne
          have htv : th.hasVote t a d w = true := by simpa using hne
          have := hnew a ha d w hd htv
          have := hc d hd a ha w
          simp_all
        · right
          refine ⟨c, hcb, ih _ (by omega) c rfl v hsafe, ?_, ?_⟩
          · intro a ha w htv
            exact hv a ha w (hnew a ha c w hcb htv)
          · intro d hcd hdb a ha w
            by_contra hne
            have htv : th.hasVote t a d w = true := by simpa using hne
            have := hnew a ha d w hdb htv
            have := hgap d hcd hdb a ha w
            simp_all
  intro h1 h2 h3 hs
  exact key _ _ h1 h2 h3 _ _ rfl _ hs
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/byzantine-paxos-voteproof/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end ByzpaxosVoteProof
