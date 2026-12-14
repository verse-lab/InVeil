import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet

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

#gen_spec
theorem_goal [VInv1]
  byzpaxosLocalVoteObligation acceptor ballot value

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [VInv1]
  unfold VInv1.ProofObligation
  intros
  unfold VInv1.Predicate byzpaxosLocalVoteObligation
  intro votes h a b v w hvw
  exact h a a b v w hvw.1 hvw.2

end ByzpaxosVoteProof
