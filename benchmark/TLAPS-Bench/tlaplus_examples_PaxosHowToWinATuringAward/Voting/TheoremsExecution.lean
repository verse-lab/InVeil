import VeilRefinement.Frontend

/-! Standalone theorems over arbitrary valuations of the voting state.
The initial state ranges over every valuation and the only transition is identity. -/
veil module PaxosTuringVotingConcreteTheorems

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

-- Active indices represent Quorum, which can be empty in the source.
immutable relation isValue : value → Bool
immutable relation isAcceptor : acceptor → Bool
immutable relation isQuorum : quorum → Bool
immutable relation member : acceptor → quorum → Bool

-- VARIABLES votes, maxBal
-- votes[a] \ni <<b, v>>  is  vote a b v
relation vote : acceptor → ballot → value → Bool
function maxBal : acceptor → ballot

#gen_state

after_init {
  let arbitraryVotes : (acceptor → ballot → value → Bool) :| True
  let arbitraryMaxBal : (acceptor → ballot) :| True
  vote A B V := arbitraryVotes A B V
  maxBal A := arbitraryMaxBal A
}

action stutter {
  pure ()
}

-- ASSUME QuorumAssumption ==
--     /\ \A Q \in Quorum : Q \subseteq Acceptor        (sort fact)
--     /\ \A Q1, Q2 \in Quorum : Q1 \cap Q2 # {}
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

-- ShowsSafeAt(Q, b, v) ==
--   /\ \A a \in Q : maxBal[a] \geq b
--   /\ \E c \in -1..(b-1) :
--       /\ (c # -1) => \E a \in Q : VotedFor(a, c, v)
--       /\ \A d \in (c+1)..(b-1), a \in Q : DidNotVoteAt(a, d)
ghost relation ShowsSafeAt (Q : quorum) (b : ballot) (v : value) :=
  (∀ a, member a Q → ballotNumber (maxBal a) ≥ ballotNumber b) ∧
  (∃ c : ballot, ballotNumber c < ballotNumber b ∧
    (c ≠ noBallot → ∃ a, member a Q ∧ vote a c v) ∧
    (∀ (d : ballot) (a : acceptor),
      ballotNumber c < ballotNumber d ∧ ballotNumber d < ballotNumber b ∧ member a Q →
      ∀ w, isValue w → ¬ vote a d w))

-- ChosenAt(b, v) == \E Q \in Quorum : \A a \in Q : VotedFor(a, b, v)
ghost relation ChosenAt (b : ballot) (v : value) :=
  ∃ Q, isQuorum Q ∧ ∀ a, member a Q → vote a b v

-- CannotVoteAt(a, b) == /\ maxBal[a] > b
--                       /\ DidNotVoteAt(a, b)
ghost relation CannotVoteAt (a : acceptor) (b : ballot) :=
  ballotNumber (maxBal a) > ballotNumber b ∧ ∀ w, isValue w → ¬ vote a b w

-- NoneOtherChoosableAt(b, v) ==
--     \E Q \in Quorum : \A a \in Q : VotedFor(a, b, v) \/ CannotVoteAt(a, b)
ghost relation NoneOtherChoosableAt (b : ballot) (v : value) :=
  ∃ Q, isQuorum Q ∧ ∀ a, member a Q → (vote a b v ∨ CannotVoteAt a b)

-- SafeAt(b, v) == \A c \in 0..(b-1) : NoneOtherChoosableAt(c, v)
ghost relation SafeAt (b : ballot) (v : value) :=
  ∀ c : ballot, c ≠ noBallot ∧ ballotNumber c < ballotNumber b → NoneOtherChoosableAt c v

-- Inv == TypeOK /\ VotesSafe /\ OneValuePerBallot, where
-- TypeOK == /\ votes \in [Acceptor -> SUBSET (Ballot \X Value)]
--           /\ maxBal \in [Acceptor -> Ballot \cup {-1}]
-- VotesSafe == \A a \in Acceptor, b \in Ballot, v \in Value :
--                  VotedFor(a, b, v) => SafeAt(b, v)
-- OneValuePerBallot == \A a1, a2 \in Acceptor, b \in Ballot, v1, v2 \in Value :
--                  VotedFor(a1, b, v1) /\ VotedFor(a2, b, v2) => (v1 = v2)
ghost relation SourceInv :=
  -- TypeOK
  (∀ (a : acceptor) (v : value), isAcceptor a → isValue v → ¬ vote a noBallot v) ∧
  -- VotesSafe
  (∀ (a : acceptor) (b : ballot) (v : value), isAcceptor a → isValue v → b ≠ noBallot → vote a b v → SafeAt b v) ∧
  -- OneValuePerBallot
  (∀ (a1 a2 : acceptor) (b : ballot) (v1 v2 : value),
    isAcceptor a1 → isAcceptor a2 → isValue v1 → isValue v2 →
    b ≠ noBallot → vote a1 b v1 ∧ vote a2 b v2 → v1 = v2)

safety [AllSafeAtZero_T]
  ∀ (v : value) (c : ballot),
    isValue v → c ≠ noBallot ∧ ballotNumber c < 0 → NoneOtherChoosableAt c v

safety [ChoosableThm_T]
  ∀ (b : ballot) (v : value),
    isValue v → b ≠ noBallot → ChosenAt b v → NoneOtherChoosableAt b v

safety [ShowsSafety_T]
  ∀ (Q : quorum) (b : ballot) (v : value),
    isQuorum Q → isValue v → b ≠ noBallot → SourceInv → ShowsSafeAt Q b v → SafeAt b v

-- INVEIL_INVARIANTS
#gen_spec

-- Finite instance used by the validation profiles.
abbrev ConfiguredTheory := Theory (Fin 2) (Fin 2) (Fin 1) (Fin 3)

def configuredTheory : ConfiguredTheory where
  noBallot := 0
  ballotNumber b := (b.val : Int) - 1
  boundBallots := true
  ballotCap := 1
  isValue _ := true
  isAcceptor _ := true
  isQuorum _ := true
  member _ _ := true

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 2) (Fin 1) (Fin 3) configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i hmin hbound
  change (¬ true = true ∨ i ≤ 1) at hbound
  have hmax : i ≤ 1 := by simpa using hbound
  refine ⟨⟨(i + 1).toNat, by omega⟩, ?_⟩
  change ((i + 1).toNat : Int) - 1 = i
  omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 2) (Fin 1) (Fin 3) configuredTheory) :=
  ⟨configuredAssumptions⟩

/-- The temporal checker evaluates all assumption predicates. The finite
carrier can cover a bounded interval by checking each successive rank.
It cannot cover the unbounded naturals. -/
instance (th : ConfiguredTheory) : Decidable (BallotNumbersComplete th) := by
  change Decidable (∀ i : Int, 0 ≤ i → (¬ th.boundBallots = true ∨ i ≤ th.ballotCap) →
    ∃ b : Fin 3, th.ballotNumber b = i)
  by_cases bounded : th.boundBallots = true
  · let limit := (th.ballotCap + 1).toNat
    refine decidable_of_iff (∀ n : Fin limit, ∃ b : Fin 3, th.ballotNumber b = (n.val : Int)) ?_
    constructor
    · intro covers i nonnegative within
      have hi : i ≤ th.ballotCap := within.resolve_left (not_not_intro bounded)
      have index : i.toNat < limit := by dsimp [limit]; omega
      obtain ⟨b, rank⟩ := covers ⟨i.toNat, index⟩
      exact ⟨b, by simpa [Int.toNat_of_nonneg nonnegative] using rank⟩
    · intro covers n
      have hn := n.isLt
      dsimp [limit] at hn
      exact covers n.val (by omega) (Or.inr (by omega))
  · apply isFalse
    intro covers
    let largest := max 0 (max (th.ballotNumber 0) (max (th.ballotNumber 1) (th.ballotNumber 2)))
    have nonnegative : 0 ≤ largest := by dsimp [largest]; omega
    obtain ⟨b, rank⟩ := covers (largest + 1) (by omega) (Or.inl bounded)
    have below : th.ballotNumber b ≤ largest := by
      have ranks : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      rcases ranks with index | index | index
      · rw [show b = 0 from Fin.ext index]
        dsimp [largest]
        omega
      · rw [show b = 1 from Fin.ext index]
        dsimp [largest]
        omega
      · rw [show b = 2 from Fin.ext index]
        dsimp [largest]
        omega
    omega

-- INVEIL_CHECK
#register_module

end PaxosTuringVotingConcreteTheorems
