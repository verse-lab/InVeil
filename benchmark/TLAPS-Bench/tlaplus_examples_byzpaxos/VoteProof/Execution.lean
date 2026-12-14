import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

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

veil module ByzpaxosVoteProofConcrete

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
immutable individual ballotLimit : Int

immutable individual initialSnapshot : snapshot
immutable relation hasVote : snapshot → acceptor → ballot → value → Bool
immutable function highest : snapshot → acceptor → Int
immutable function raiseBallot : snapshot → acceptor → ballot → snapshot
immutable function recordVote : snapshot → acceptor → ballot → value → snapshot
immutable relation isSafe : snapshot → ballot → value → Bool

individual current : snapshot

#gen_state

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

assumption [validBallotLimit] -1 ≤ ballotLimit
assumption [ballotInjective] ∀ b c, ballotNumber b = ballotNumber c → b = c
assumption [ballotRange] ∀ b, ballotLimit = -1 ∨ (ballotNumber b : Int) ≤ ballotLimit
assumption [ballotComplete] ∀ n : Nat, ballotLimit = -1 ∨ (n : Int) ≤ ballotLimit →
  ∃ b, ballotNumber b = n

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

-- INVEIL_INVARIANTS
#gen_spec

-- Finite instance used by the validation profiles.
abbrev VoteAcceptor := Fin 2
abbrev VoteValue := Fin 2
abbrev VoteBallot := Fin 2
abbrev VoteQuorum := OrdList VoteAcceptor
-- The model's `aset` sort, read on Veil's executable `OrdList`.
instance : TLA.FinSet VoteAcceptor VoteQuorum := TLA.FinSet.ofLawfulTSet
abbrev VoteSnapshot := (Fin 3 × Fin 3) × BitVec 8

abbrev configuredSorts : Instantiation where
  acceptor := VoteAcceptor
  value := VoteValue
  ballot := VoteBallot
  aset := VoteQuorum
  snapshot := VoteSnapshot

abbrev ConfiguredTheory := Theory VoteAcceptor VoteValue VoteBallot VoteQuorum VoteSnapshot

def allVoters : VoteQuorum := ⟨[0, 1], by decide⟩

private theorem voterCases (a : VoteAcceptor) : a = 0 ∨ a = 1 := by
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by change a.val = 1; omega))

private theorem containsAllVoters (a : VoteAcceptor) : TLA.FinSet.mem a allVoters = true := by
  change OrdList.sortedContains a [0, 1] = true
  rcases voterCases a with rfl | rfl <;> decide

def voteBit (a : VoteAcceptor) (b : VoteBallot) (v : VoteValue) : Nat :=
  4 * a.val + 2 * b.val + v.val

def votePresent (s : VoteSnapshot) (a : VoteAcceptor) (b : VoteBallot) (v : VoteValue) : Bool :=
  s.2.getLsbD (voteBit a b v)

def highestRank (s : VoteSnapshot) (a : VoteAcceptor) : Int :=
  (if a = 0 then s.1.1.val else s.1.2.val) - (1 : Int)

def raisePromise (s : VoteSnapshot) (a : VoteAcceptor) (b : VoteBallot) : VoteSnapshot :=
  let promised : Fin 3 := ⟨b.val + 1, by omega⟩
  (if a = 0 then (promised, s.1.2) else (s.1.1, promised), s.2)

def insertVote (s : VoteSnapshot) (a : VoteAcceptor) (b : VoteBallot) (v : VoteValue) : VoteSnapshot :=
  ((raisePromise s a b).1, s.2 ||| ((1 : BitVec 8) <<< voteBit a b v))

private theorem raisedRank (s : VoteSnapshot) (a p : VoteAcceptor) (b : VoteBallot) :
    highestRank (raisePromise s a b) p = if p = a then (b.val : Int) else highestRank s p := by
  rcases voterCases a with rfl | rfl <;> rcases voterCases p with rfl | rfl <;>
    simp [raisePromise, highestRank]

private theorem insertedVote (s : VoteSnapshot) (a p : VoteAcceptor) (b k : VoteBallot)
    (v w : VoteValue) :
    votePresent (insertVote s a b v) p k w = true ↔
      (p = a ∧ k = b ∧ w = v) ∨ votePresent s p k w = true := by
  have indexBound : voteBit p k w < 8 := by unfold voteBit; omega
  have mask : (((1 : BitVec 8) <<< voteBit a b v).getLsbD (voteBit p k w)) = true ↔
      voteBit p k w = voteBit a b v := by
    have bit : (1 : BitVec 8).getLsbD (voteBit p k w - voteBit a b v) =
        decide (voteBit p k w - voteBit a b v = 0) := by
      change (1#8).getLsbD (voteBit p k w - voteBit a b v) = _
      rw [BitVec.getLsbD_one]
      rfl
    rw [BitVec.getLsbD_shiftLeft, bit]
    by_cases h : voteBit p k w < voteBit a b v
    · simp [h, Nat.ne_of_lt h]
    · simp [h, indexBound]
      omega
  simp only [votePresent, insertVote, BitVec.getLsbD_or, Bool.or_eq_true, mask]
  rw [or_comm]
  apply or_congr_left
  unfold voteBit
  simp only [Fin.ext_iff]
  omega

def configuredTheory : ConfiguredTheory where
  isQuorum q := q == allVoters
  allAcceptors := allVoters
  ballotNumber b := b.val
  ballotLimit := 1
  initialSnapshot := ((0, 0), 0)
  hasVote := votePresent
  highest := highestRank
  raiseBallot := raisePromise
  recordVote := insertVote
  isSafe s b v := decide (b = 0 ∨
    (∀ a : VoteAcceptor, highestRank s a ≥ 1) ∧
      ∀ (a : VoteAcceptor) (w : VoteValue), votePresent s a 0 w = true → w = v)

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) VoteAcceptor VoteValue VoteBallot VoteQuorum
      VoteSnapshot configuredTheory := by
  have law : TLA.LawfulFinSet VoteAcceptor VoteQuorum := TLA.FinSet.ofLawfulTSet_lawful
  refine ⟨?_, by decide, by decide, containsAllVoters,
    law.mem_empty, law.mem_insert, law.card_empty, law.card_insert, law.card_le_of_subset,
    by decide, by decide, by decide, ?_,
    ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q r hq hr
    change (q == allVoters) = true at hq
    change (r == allVoters) = true at hr
    rw [eq_of_beq hq, eq_of_beq hr]
    exact ⟨0, containsAllVoters 0, containsAllVoters 0⟩
  · intro n h
    change (1 : Int) = -1 ∨ (n : Int) ≤ 1 at h
    have hn : n < 2 := by omega
    exact ⟨⟨n, hn⟩, rfl⟩
  · intro s t promised voted
    have first := promised 0
    have second := promised 1
    change (s.1.1.val : Int) - 1 = (t.1.1.val : Int) - 1 at first
    change (s.1.2.val : Int) - 1 = (t.1.2.val : Int) - 1 at second
    apply Prod.ext
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hindex : ∃ (a : VoteAcceptor) (b : VoteBallot) (v : VoteValue),
          voteBit a b v = i := by
        refine ⟨⟨i / 4, by omega⟩, ⟨i / 2 % 2, by omega⟩, ⟨i % 2, by omega⟩, ?_⟩
        simp only [voteBit]
        omega
      obtain ⟨a, b, v, rfl⟩ := hindex
      exact Bool.eq_iff_iff.mpr (voted a b v)
  · intro s a b p
    exact raisedRank s a p b
  · intro s a b p k v
    exact Iff.rfl
  · intro s a b v p
    exact raisedRank s a p b
  · intro s a b v p k w
    exact insertedVote s a p b k v w
  · intro s b v hb
    have he : b = 0 := Fin.ext hb
    subst b
    change decide ((0 : VoteBallot) = 0 ∨ _) = true
    simp
  · intro s b v hb
    have he : b = 1 := Fin.ext (by change 0 < b.val at hb; omega)
    subst b
    change decide ((1 : VoteBallot) = 0 ∨
      (∀ a : VoteAcceptor, highestRank s a ≥ 1) ∧
      ∀ (a : VoteAcceptor) (w : VoteValue), votePresent s a 0 w = true → w = v) = true ↔ _
    simp only [decide_eq_true_eq, Fin.reduceEq, false_or]
    constructor
    · rintro ⟨promised, voted⟩
      refine ⟨allVoters, ?_, fun a _ => promised a,
        Or.inr ⟨0, by decide, ?_, fun a _ w => voted a w, ?_⟩⟩
      · change (allVoters == allVoters) = true
        simp
      · exact Or.inl rfl
      · intro d h0 h1
        change 0 < d.val at h0
        change d.val < 1 at h1
        omega
    · rintro ⟨q, hq, promised, coverage⟩
      change (q == allVoters) = true at hq
      have eqQ := eq_of_beq hq
      subst q
      rcases coverage with noVotes | ⟨c, hc, _, voted, _⟩
      · refine ⟨fun a => promised a (containsAllVoters a), ?_⟩
        intro a w hw
        exact False.elim ((noVotes 0 (by decide) a (containsAllVoters a) w) hw)
      · change c.val < 1 at hc
        have hc0 : c = 0 := Fin.ext (by omega)
        subst c
        exact ⟨fun a => promised a (containsAllVoters a), fun a w => voted a (containsAllVoters a) w⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) VoteAcceptor VoteValue VoteBallot VoteQuorum
      VoteSnapshot configuredTheory) :=
  ⟨configuredAssumptions⟩

-- The temporal checker also evaluates the assumptions against its reader.
-- A two-element sort cannot represent an unbounded range. Otherwise the
-- completeness test only inspects ranks through the reader's bound.
instance (th : ConfiguredTheory) : Decidable (ballotComplete th) := by
  change Decidable (∀ n : Nat, th.ballotLimit = -1 ∨ (n : Int) ≤ th.ballotLimit →
    ∃ b, th.ballotNumber b = n)
  by_cases h : th.ballotLimit = -1
  · exact isFalse (by
      intro complete
      let n := th.ballotNumber 0 + th.ballotNumber 1 + 1
      obtain ⟨b, hb⟩ := complete n (Or.inl h)
      rcases voterCases b with rfl | rfl <;> dsimp [n] at hb <;> omega)
  · apply decidable_of_iff (∀ k : Fin (th.ballotLimit.toNat + 1),
      (k.val : Int) ≤ th.ballotLimit → ∃ b : VoteBallot, th.ballotNumber b = k.val)
    constructor
    · intro complete n hn
      have bounded : (n : Int) ≤ th.ballotLimit := hn.resolve_left h
      have fits : n < th.ballotLimit.toNat + 1 := by omega
      exact complete ⟨n, fits⟩ bounded
    · intro complete k hk
      exact complete k.val (Or.inr hk)

-- INVEIL_CHECK
#register_module

end ByzpaxosVoteProofConcrete
