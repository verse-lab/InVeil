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
