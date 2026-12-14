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

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [Liveness]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [voteSafe, voteUnique, voteBelowMax, chosenUnique]
    tintro hAnt
    tsplit_ands
    · -- init: nothing chosen
      tclear * - hInit
      unveil_temporal
      obtain ⟨hQA, -, -, -, -, -, -, -, -, -, -, -, -, hIV, -⟩ := hass
      rintro ⟨q, hq, b, hb⟩
      obtain ⟨a, ha, -⟩ := hQA q q hq hq
      have h := hb a ha
      rw [← hInit] at h
      exact hIV a b v h
    · -- chosen is stable
      tintro v
      thave hstep : □ (⌜ chosen v ⌝ → ◯ ⌜ chosen v ⌝) by
        tclear * - hNext
        tmonotone
        unveil_temporal
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRV, -, hCV, -⟩ := hass
        obtain ⟨q, hq, b, hb⟩ := h
        refine ⟨q, hq, b, fun a ha => ?_⟩
        rcases hNext with ⟨x, x1, -, hpost⟩ | ⟨x, x1, x2, -, -, -, -, hpost⟩ | hpost
        · rw [← hpost]; exact (hRV _ _ _ _ _ _).2 (hb a ha)
        · rw [← hpost]; exact (hCV _ _ _ _ _ _ _).2 (Or.inr (hb a ha))
        · rw [← hpost]; exact hb a ha
      trewrite [← Lentil.always_idem] at hstep
      tclear * - hstep
      tmonotone
      tintro hp
      trewrite [Lentil.always_induction]
      tsplit_ands
      · tassumption
      · tassumption
    · tclear * - h_chosenUnique
      tmonotone
      unveil_temporal
      exact h_chosenUnique v w h h_1
    · tobtain ⟨q, b, hq, hA⟩ := hAnt
      thave hq2 : ⌞ (readFrom th).isQuorum q = true ⌟ by
        tclear * - hq
        unveil_temporal
        exact hq
      tpull_pure hq2
      thave hsplit : □ ((∃ a' c, ⟨ IncreaseMaxBal a' c ⟩) ∨ (∃ a' c, ⟨ VoteFor a' c · ⟩) ∨ ⟨ stutter ⟩) by
        tclear * - hNext
        tapply tl_next_split3'
        try tsplit_ands
        · tassumption
        · tprove_pure
          intro s s' hn
          obtain ⟨label, hl⟩ := hn
          cases label with
          | IncreaseMaxBal x y => exact Or.inl ⟨x, y, hl⟩
          | VoteFor x y v => exact Or.inr (Or.inl ⟨x, y, v, hl⟩)
          | stutter => exact Or.inr (Or.inr hl)
      thave hBound : ∀ a, □ ⌜ aSet.mem a q → maxBal a ≤ (ballotNumber b : Int) ⌝ by
        tintro a
        by_cases hm : (TLA.FinSet.mem a q = true)
        · thave hm' : ⌜ aSet.mem a q ⌝ by
            tclear * -
            unveil_temporal
            exact hm
          thave hAa := hA a hm'
          tobtain ⟨-, hNo⟩ := hAa
          thave hNo2 : ∀ c, □ (⌜ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c ⌝ → ¬ (⟨ IncreaseMaxBal a c ⟩ ∨ ⟨ VoteFor a c · ⟩)) by
            tintro c
            by_cases hc : (readFrom th).ballotNumber b < (readFrom th).ballotNumber c
            · thave hc' : ⌜ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c ⌝ by
                tclear * -
                unveil_temporal
                exact hc
              thave hNoc := hNo c hc'
              tclear * - hNoc
              tmonotone
              tintro _hc
              tassumption
            · tclear * -
              tmonotone
              unveil_temporal
              exact absurd h hc
          trewrite [← Lentil.always_forall] at hNo2
          trewrite [Lentil.always_induction]
          tsplit_ands
          · tclear * - hInit
            unveil_temporal
            obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
            rw [← hInit, hIH a]
            omega
          · tclear * - hsplit hNo2
            tmonotone
            tintro hP
            trcases hsplit with (⟨a', c, h1⟩ | ⟨a', c, h1⟩ | h1)
            · by_cases hac : a' = a ∧ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c
              · obtain ⟨rfl, hc⟩ := hac
                thave hc' : ⌜ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c ⌝ by
                  tclear * -
                  unveil_temporal
                  exact hc
                tspecialize hNo2 c hc'
                thave hX : ⟨ IncreaseMaxBal a' c ⟩ ∨ ⟨ VoteFor a' c · ⟩ by
                  tleft
                  tassumption
                tcontradiction
              · tclear hNo2
                unveil_temporal
                obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
                obtain ⟨-, hpost⟩ := h1
                rw [← hpost, hRH]
                split_ifs with hx
                · subst hx
                  have : ¬ th.ballotNumber b < th.ballotNumber c := fun hc => hac ⟨rfl, hc⟩
                  omega
                · exact hP h
            · by_cases hac : a' = a ∧ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c
              · obtain ⟨rfl, hc⟩ := hac
                thave hc' : ⌜ (readFrom th).ballotNumber b < (readFrom th).ballotNumber c ⌝ by
                  tclear * -
                  unveil_temporal
                  exact hc
                tspecialize hNo2 c hc'
                thave hX : ⟨ IncreaseMaxBal a' c ⟩ ∨ ⟨ VoteFor a' c · ⟩ by
                  tright
                  tassumption
                tcontradiction
              · tclear hNo2
                unveil_temporal
                obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
                obtain ⟨-, -, -, -, hpost⟩ := h_1
                rw [← hpost, hCH]
                split_ifs with hx
                · subst hx
                  have : ¬ th.ballotNumber b < th.ballotNumber c := fun hc => hac ⟨rfl, hc⟩
                  omega
                · exact hP h
            · tclear hNo2
              unveil_temporal
              rw [← h1]
              exact hP h
        · tclear * -
          tmonotone
          unveil_temporal
          exact absurd h hm
      trewrite [← Lentil.always_forall] at hBound
      -- Phase 1: every acceptor of q eventually promises b, for good
      thave hPh1 : ∀ a, ◇ □ ⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝ by
        tintro a
        by_cases hm : (TLA.FinSet.mem a q = true)
        · thave hm' : ⌜ aSet.mem a q ⌝ by
            tclear * -
            unveil_temporal
            exact hm
          thave hAa := hA a hm'
          tobtain ⟨hWF, -⟩ := hAa
          thave hL : ⌜ ¬ (aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a) ⌝ ↝ ⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝ by
            tclear * - hNext hWF
            trevert hNext hWF
            tapply Lentil.wf1_original'
            tsplit_ands
            · tmonotone
              unveil_temporal
              exact (Classical.em _).symm
            · tmonotone
              unveil_temporal
              all_goals obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
              · obtain ⟨-, hpost⟩ := h_2
                rw [← hpost, hRH]
                simp
              · obtain ⟨-, -, -, -, hpost⟩ := h_2
                rw [← hpost, hCH]
                simp
            · tmonotone
              unveil_temporal
              left
              have hlt : th.highest s.current a < ↑(th.ballotNumber b) := by
                simp only [Classical.not_imp, not_le] at h
                exact h.2
              exact hlt
          thave hS : □ (⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝ → ◯ ⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝) by
            tclear * - hNext
            tmonotone
            unveil_temporal
            obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
            rcases hNext with ⟨x, y, hg, hpost⟩ | ⟨x, y, v, hg, -, -, -, hpost⟩ | hpost
            · have hg' : th.highest s.current x < ↑(th.ballotNumber y) := hg
              rw [← hpost, hRH]
              split_ifs with hx
              · subst hx
                have := h h_1
                omega
              · exact h h_1
            · have hg' : th.highest s.current x ≤ ↑(th.ballotNumber y) := hg
              rw [← hpost, hCH]
              split_ifs with hx
              · subst hx
                have := h h_1
                omega
              · exact h h_1
            · rw [← hpost]
              exact h h_1
          thave hE : ◇ ⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝ by
            tby_cases hc : ⌜ aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a ⌝
            · tapply Lentil.now_weaken_to_eventually
              tassumption
            · thave hc2 : ⌜ ¬ (aSet.mem a q → (ballotNumber b : Int) ≤ maxBal a) ⌝ by
                tclear * - hc
                unveil_temporal
                exact hc
              treplace hL := Lentil.always_weaken hL
              tapply hL hc2
          tapply tl_ev_always_of_stable _ ⟨hE, hS⟩
        · tapply Lentil.now_weaken_to_eventually
          tclear * -
          tmonotone
          unveil_temporal
          exact absurd h hm
      thave hlist : ⌞ ∃ l : List acceptor, ∀ a, a ∈ l ⌟ by
        tclear * -
        unveil_temporal
        obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
        exact finset_sort_list_complete th.allAcceptors hAF hME hMI hCE (fun x s => by rw [hCI x s]; by_cases hx : TLA.FinSet.mem x s = true <;> simp [hx]) hCL
      tpull_pure hlist
      obtain ⟨l, hl⟩ := hlist
      thave hAllB := tl_ev_always_forall_of_list l hl _ hPh1
      -- Phase 2: once all of q promised b, every acceptor of q eventually votes in b
      thave hPh2 : ∀ a, ◇ □ ⌜ aSet.mem a q → ∃ w, votes a b w ⌝ by
        tintro a
        by_cases hm : (TLA.FinSet.mem a q = true)
        · thave hm' : ⌜ aSet.mem a q ⌝ by
            tclear * -
            unveil_temporal
            exact hm
          thave hAa := hA a hm'
          tobtain ⟨hWF, -⟩ := hAa
          thave hL2 : ⌜ (∀ a', aSet.mem a' q → (ballotNumber b : Int) ≤ maxBal a') ∧ ¬ (∃ w, votes a b w) ⌝ ↝ ⌜ aSet.mem a q → ∃ w, votes a b w ⌝ by
            tclear * - hNext hWF hBound h_voteSafe h_voteUnique
            trevert hNext hWF
            tapply Lentil.wf1_original'
            tsplit_ands
            · tmonotone
              unveil_temporal
              obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
              have hmono : ∀ p, th.highest s.current p ≤ th.highest s'.current p := by
                intro p
                rcases h_1 with ⟨x, y, hg, hpost⟩ | ⟨x, y, v, hg, -, -, -, hpost⟩ | hpost
                · have hg' : th.highest s.current x < ↑(th.ballotNumber y) := hg
                  rw [← hpost, hRH]
                  split_ifs with hx
                  · subst hx; omega
                  · exact le_refl _
                · have hg' : th.highest s.current x ≤ ↑(th.ballotNumber y) := hg
                  rw [← hpost, hCH]
                  split_ifs with hx
                  · subst hx; omega
                  · exact le_refl _
                · rw [← hpost]
              by_cases hv : ∃ w, th.hasVote s'.current a b w = true
              · right
                intro _
                exact hv
              · left
                refine ⟨fun a' ha' => le_trans (h.1 a' ha') (hmono a'), hv⟩
            · tmonotone
              unveil_temporal
              all_goals obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
              · exfalso
                obtain ⟨hg, -⟩ := h_2
                have hg' : th.highest s.current a < ↑(th.ballotNumber b) := hg
                have := h.1 a hm
                omega
              · obtain ⟨-, -, -, -, hpost⟩ := h_2
                exact ⟨w, by rw [← hpost]; exact (hCV _ _ _ _ _ _ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)⟩
            · tmonotone
              unveil_temporal
              obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
              right
              by_cases hex : ∃ p w, th.hasVote s.current p b w = true
              · obtain ⟨p, w, hpw⟩ := hex
                exact ⟨w, (hBound a hm : _), fun w' hw' => h.2 ⟨w', hw'⟩,
                  fun p' _ w' hw' => h_voteUnique p' p b w' w ⟨hw', hpw⟩, h_voteSafe p b w hpw⟩
              · obtain ⟨v, hv⟩ := safe_exists_of_quorum th.isQuorum th.ballotNumber th.hasVote th.highest th.isSafe
                  hSZ hSP s.current q b hq2 h.1 h_voteSafe
                  (fun a1 a2 c w1 w2 h1 h2 => h_voteUnique a1 a2 c w1 w2 ⟨h1, h2⟩)
                exact ⟨v, (hBound a hm : _), fun w' hw' => h.2 ⟨w', hw'⟩,
                  fun p' _ w' hw' => absurd ⟨p', w', hw'⟩ hex, hv⟩
          thave hS2 : □ (⌜ aSet.mem a q → ∃ w, votes a b w ⌝ → ◯ ⌜ aSet.mem a q → ∃ w, votes a b w ⌝) by
            tclear * - hNext
            tmonotone
            unveil_temporal
            obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
            obtain ⟨w, hw⟩ := h h_1
            refine ⟨w, ?_⟩
            rcases hNext with ⟨x, y, -, hpost⟩ | ⟨x, y, v, -, -, -, -, hpost⟩ | hpost
            · rw [← hpost]; exact (hRV _ _ _ _ _ _).2 hw
            · rw [← hpost]; exact (hCV _ _ _ _ _ _ _).2 (Or.inr hw)
            · rw [← hpost]; exact hw
          thave hEB : ◇ ⌜ ∀ a', aSet.mem a' q → (ballotNumber b : Int) ≤ maxBal a' ⌝ by
            tclear * - hAllB
            tmonotone
            treplace hAllB := Lentil.always_weaken hAllB
            unveil_temporal
            exact hAllB a' h
          thave hL3 : ⌜ ∀ a', aSet.mem a' q → (ballotNumber b : Int) ≤ maxBal a' ⌝ ↝ ⌜ aSet.mem a q → ∃ w, votes a b w ⌝ by
            thave hsp : ⌜ ∀ a', aSet.mem a' q → (ballotNumber b : Int) ≤ maxBal a' ⌝ ⇒ (⌜ (∀ a', aSet.mem a' q → (ballotNumber b : Int) ≤ maxBal a') ∧ ¬ (∃ w, votes a b w) ⌝ ∨ ⌜ aSet.mem a q → ∃ w, votes a b w ⌝) by
              tclear * -
              tmonotone
              unveil_temporal
              by_cases hv : ∃ w, th.hasVote s.current a b w = true
              · right
                intro _
                exact hv
              · left
                exact ⟨h, hv⟩
            tapply Lentil.leads_to_conseq_lhs hsp
            tapply Lentil.leads_to_or_lhs' hL2
            tapply Lentil.leads_to_refl
          thave hE2 := tl_leads_to_ev _ _ ⟨hL3, hEB⟩
          tapply tl_ev_always_of_stable _ ⟨hE2, hS2⟩
        · tapply Lentil.now_weaken_to_eventually
          tclear * -
          tmonotone
          unveil_temporal
          exact absurd h hm
      thave hAllV := tl_ev_always_forall_of_list l hl _ hPh2
      tclear * - hAllV h_voteUnique
      tadvance hAllV
      tapply Lentil.now_weaken_to_eventually
      treplace hAllV := Lentil.always_weaken hAllV
      treplace h_voteUnique := Lentil.always_weaken h_voteUnique
      unveil_temporal
      obtain ⟨hQA, hAN, hVN, hAF, hME, hMI, hCE, hCI, hCL, hBI, hBC, hSE, hIH, hIV, hRH, hRV, hCH, hCV, hSZ, hSP⟩ := hass
      obtain ⟨a0, ha0, -⟩ := hQA q q hq2 hq2
      obtain ⟨v, hv⟩ := hAllV a0 ha0
      refine ⟨v, q, hq2, b, fun a ha => ?_⟩
      obtain ⟨w, hw⟩ := hAllV a ha
      have hwv : w = v := h_voteUnique a a0 b w v ⟨hw, hv⟩
      rw [← hwv]
      exact hw

end ByzpaxosVoteProof
