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

theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 1) (Fin 1) (Fin 3) configuredTheory := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i hmin hbound
  change (¬ true = true ∨ i ≤ 1) at hbound
  have hmax : i ≤ 1 := by simpa using hbound
  refine ⟨⟨(i + 1).toNat, by omega⟩, ?_⟩
  change ((i + 1).toNat : Int) - 1 = i
  omega

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory) (Fin 2) (Fin 1) (Fin 1) (Fin 3) configuredTheory) :=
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
