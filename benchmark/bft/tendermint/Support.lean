import VeilRefinement.TLA.FinSetOfTSet

abbrev SenderSet (α : Type) [Ord α] := OrdList α

instance {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (SenderSet α) := TLA.FinSet.ofLawfulTSet

abbrev configuredSorts (replica rnd value : Type) [Ord replica] : Instantiation where
  replica := replica
  rnd := rnd
  value := value
  senders := SenderSet replica

def numericRound (r : Fin (n + 2)) : Int := (r.val : Int) - 1
def initialRound : Fin (n + 2) := ⟨1, by omega⟩
def absentRound : Fin (n + 2) := ⟨0, by omega⟩
def absentValue : Fin (n + 1) := 0

def rotatingProposer (r : Fin (n + 2)) : Fin (m + 1) :=
  ⟨(r.val - 1) % (m + 1), Nat.mod_lt _ (by omega)⟩

def allFour : SenderSet (Fin 4) := ⟨[0, 1, 2, 3], by decide⟩
def correctF0 : SenderSet (Fin 4) := allFour
def faultyF0 : SenderSet (Fin 4) := FinSet.empty
def correctF1 : SenderSet (Fin 4) := ⟨[0, 1, 2], by decide⟩
def faultyF1 : SenderSet (Fin 4) := ⟨[3], by decide⟩
def correctF2 : SenderSet (Fin 4) := ⟨[0, 1], by decide⟩
def faultyF2 : SenderSet (Fin 4) := ⟨[2, 3], by decide⟩
def allThree : SenderSet (Fin 3) := ⟨[0, 1, 2], by decide⟩
def correctSmall : SenderSet (Fin 3) := ⟨[0, 1], by decide⟩
def faultySmall : SenderSet (Fin 3) := ⟨[2], by decide⟩
def validBinary (v : Fin n) : Bool := 1 ≤ v.val && v.val ≤ 2
def invalidBinary (v : Fin n) : Bool := v.val == 3

abbrev ConcreteTheory (replicas rounds values : Nat) :=
  Theory (Fin (replicas + 1)) (Fin (rounds + 2)) (Fin (values + 1))
    (SenderSet (Fin (replicas + 1))) Phase_IndT LastAction_IndT

theorem configuredAssumptions {replicas rounds values : Nat}
    (th : ConcreteTheory replicas rounds values)
    (hMax : th.maxRound = (rounds : Int))
    (hNumber : th.roundNumber = numericRound)
    (hZero : th.zeroRound = initialRound)
    (hNil : th.nilRound = absentRound)
    (disjoint : ∀ p, ¬ (FinSet.mem p th.corr ∧ FinSet.mem p th.faulty))
    (partition : ∀ p, FinSet.mem p th.allReplicas ↔ FinSet.mem p th.corr ∨ FinSet.mem p th.faulty)
    (count : FinSet.card th.allReplicas = th.replicaCount)
    (faults : FinSet.card th.faulty ≤ th.faultBound)
    (replicasBound : th.replicaCount ≤ 3 * th.faultBound + 1)
    (nilValid : ¬ th.validValues th.nilValue)
    (nilInvalid : ¬ th.invalidValues th.nilValue) :
    Assumptions (ρ := ConcreteTheory replicas rounds values)
      (Fin (replicas + 1)) (Fin (rounds + 2)) (Fin (values + 1))
      (SenderSet (Fin (replicas + 1))) Phase_IndT LastAction_IndT th := by
  have laws := @TLA.FinSet.ofLawfulTSet_lawful (Fin (replicas + 1))
    (SenderSet (Fin (replicas + 1))) _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, laws.mem_empty, laws.mem_insert, laws.mem_union,
    laws.card_empty, laws.card_insert, laws.card_le_of_subset,
    laws.mem_inter, laws.card_union, laws.card_nonneg, disjoint, partition, count, faults,
    replicasBound, nilValid, nilInvalid⟩
  · intro r
    rw [hMax, hNumber]
    unfold numericRound
    omega
  · intro i low high
    rw [hMax] at high
    rw [hNumber]
    refine ⟨⟨(i + 1).toNat, by omega⟩, ?_⟩
    simp only [numericRound, Int.toNat_of_nonneg (by omega : 0 ≤ i + 1)]
    omega
  · intro a b same
    rw [hNumber] at same
    apply Fin.ext
    unfold numericRound at same
    omega
  · change th.roundNumber th.zeroRound = 0
    rw [hZero, hNumber]
    rfl
  · change th.roundNumber th.nilRound = -1
    rw [hNil, hNumber]
    rfl

abbrev upstreamTheory (corr faulty : SenderSet (Fin 4)) : ConcreteTheory 3 3 3 where
  corr := corr
  faulty := faulty
  allReplicas := allFour
  replicaCount := 4
  faultBound := 1
  validValues := validBinary
  invalidValues := invalidBinary
  maxRound := 3
  proposer := rotatingProposer
  roundNumber := numericRound
  zeroRound := initialRound
  nilRound := absentRound
  nilValue := absentValue

def validSingleton (v : Fin 2) : Bool := v.val == 1
def invalidNone (_ : Fin 2) : Bool := false

abbrev faultCoverageTheory : ConcreteTheory 2 1 1 where
  corr := correctSmall
  faulty := faultySmall
  allReplicas := allThree
  replicaCount := 3
  faultBound := 1
  validValues := validSingleton
  invalidValues := invalidNone
  maxRound := 1
  proposer := rotatingProposer
  roundNumber := numericRound
  zeroRound := initialRound
  nilRound := absentRound
  nilValue := absentValue

def coverageProposer (r : Fin 4) : Fin 4 := if r.val = 1 then 3 else 0

abbrev coverageTheory : ConcreteTheory 3 2 1 where
  corr := correctF1
  faulty := faultyF0
  allReplicas := correctF1
  replicaCount := 3
  faultBound := 1
  validValues := validSingleton
  invalidValues := invalidNone
  maxRound := 2
  proposer := coverageProposer
  roundNumber := numericRound
  zeroRound := initialRound
  nilRound := absentRound
  nilValue := absentValue

abbrev UpstreamAssumptions :=
  Assumptions (ρ := ConcreteTheory 3 3 3)
    (Fin 4) (Fin 5) (Fin 4) (SenderSet (Fin 4)) Phase_IndT LastAction_IndT

abbrev CoverageAssumptions :=
  Assumptions (ρ := ConcreteTheory 3 2 1)
    (Fin 4) (Fin 4) (Fin 2) (SenderSet (Fin 4)) Phase_IndT LastAction_IndT

abbrev FaultCoverageAssumptions :=
  Assumptions (ρ := ConcreteTheory 2 1 1)
    (Fin 3) (Fin 3) (Fin 2) (SenderSet (Fin 3)) Phase_IndT LastAction_IndT

theorem f0Assumptions : UpstreamAssumptions (upstreamTheory correctF0 faultyF0) :=
  configuredAssumptions (upstreamTheory correctF0 faultyF0) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f1Assumptions : UpstreamAssumptions (upstreamTheory correctF1 faultyF1) :=
  configuredAssumptions (upstreamTheory correctF1 faultyF1) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem f2ExceedsFaultLimit : ¬ fault_limit (upstreamTheory correctF2 faultyF2) := by
  change ¬ ((FinSet.card faultyF2 : Int) ≤ 1)
  decide

theorem coverageAssumptions : CoverageAssumptions coverageTheory :=
  configuredAssumptions coverageTheory rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem faultCoverageAssumptions : FaultCoverageAssumptions faultCoverageTheory :=
  configuredAssumptions faultCoverageTheory rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (UpstreamAssumptions (upstreamTheory correctF0 faultyF0)) := ⟨f0Assumptions⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (UpstreamAssumptions (upstreamTheory correctF1 faultyF1)) := ⟨f1Assumptions⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (CoverageAssumptions coverageTheory) := ⟨coverageAssumptions⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (FaultCoverageAssumptions faultCoverageTheory) := ⟨faultCoverageAssumptions⟩
