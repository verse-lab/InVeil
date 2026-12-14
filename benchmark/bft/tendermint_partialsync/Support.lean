/-! Executable instances of `TendermintPartialSync.lean`: validators `Fin np` (TLC's v1, v2, ...),
sets of validators `OrdList (Fin np)` with their own `TSet` operations as `TLA.FinSet`
(`TLA.FinSet.ofLawfulTSet`), values `Fin nv` with `nil` the last one, and rounds `-1..MaxRound` as
`rnd := Fin (MaxRound + 2)` with `roundOf i = i - 1`. The timing constants are those of the TLC
cfg. -/

abbrev configuredSorts (np nv nr : Nat) : Instantiation :=
  { node := Fin np, nodeSet := OrdList (Fin np), value := Fin nv, rnd := Fin nr }

instance configuredNodeSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

abbrev ConfiguredTheory (np nv nr : Nat) : Type :=
  Theory (Fin np) (OrdList (Fin np)) (Fin nv) (Fin nr) stepKind_IndT timerKind_IndT msgType_IndT

/-- TLC's `Proposer <- MCProposer`: `P0` at even rounds, `P1` at odd ones. -/
def alternating {np : Nat} (p0 p1 : Fin np) (r : Int) : Fin np := if r % 2 = 0 then p0 else p1

/-- The timing constants of a cfg. -/
structure Timing where
  delta : Int
  gst : Int
  t0Propose : Int
  t0Prevote : Int
  t0Precommit : Int
  tDelta : Int

/-- The theory of an instance: `Validators` and `Faulty` written out as sorted lists (so that
`decide` evaluates their membership and cardinality), `f`, the valid values, the proposers, the
timing constants and `MaxRound = nr - 2`; `nil` is the last value. -/
abbrev theoryOf (np nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr]
    (validators faulty : OrdList (Fin np)) (fB : Int) (valid : Fin nv → Bool) (p0 p1 : Fin np)
    (tm : Timing) : ConfiguredTheory np nv nr :=
  { Validators := validators, Valid := valid, Proposer := alternating p0 p1, Faulty := faulty,
    f := fB, Delta := tm.delta, GST := tm.gst, T0Propose := tm.t0Propose,
    T0Prevote := tm.t0Prevote, T0Precommit := tm.t0Precommit, TDelta := tm.tDelta,
    nilValue := Fin.ofNat nv (nv - 1), MaxRound := (nr : Int) - 2,
    roundOf := fun i => (i.val : Int) - 1 }

/-- Values = {x, y}, both valid: values 0 and 1, nil = 2. -/
def validXY (v : Fin 3) : Bool := decide (v.val < 2)

/-- The timing of every cfg: Delta = 1, GST = 1, T0Propose = 2, T0Prevote = T0Precommit = 1,
TDelta = 1. -/
def smallTiming : Timing :=
  { delta := 1, gst := 1, t0Propose := 2, t0Prevote := 1, t0Precommit := 1, tDelta := 1 }

/-- `reference/tlc/MC_n1r1.cfg`, the validation profile: Validators = {v1}, Faulty = {}, f = 0,
Values = {x, y} (both valid), MaxRound = 1 (`Fin 3`), Proposer = v1. -/
abbrev n1r1Theory : ConfiguredTheory 1 3 3 :=
  theoryOf 1 3 3 ⟨[0], by decide⟩ ⟨[], by decide⟩ 0 validXY 0 0 smallTiming

/-- `MC_n4f1r0.cfg`: Validators = {v1, .., v4}, Faulty = {v4} (validator 3), f = 1,
Values = {x, y} (both valid), MaxRound = 0 (`Fin 2`), Proposer = v1 at round 0. -/
abbrev n4f1r0Theory : ConfiguredTheory 4 3 2 :=
  theoryOf 4 3 2 ⟨[0, 1, 2, 3], by decide⟩ ⟨[3], by decide⟩ 1 validXY 0 1 smallTiming

/-- `MC_n4f0r0.cfg`: as `MC_n4f1r0` with Faulty = {}. -/
abbrev n4f0r0Theory : ConfiguredTheory 4 3 2 :=
  theoryOf 4 3 2 ⟨[0, 1, 2, 3], by decide⟩ ⟨[], by decide⟩ 1 validXY 0 1 smallTiming

-- The finite-set laws of TendermintPartialSync.lean hold for every `OrdList (Fin n)`.
namespace Executable
open TLA
variable {n : Nat}

theorem mem_eq (x : Fin n) (s : OrdList (Fin n)) : FinSet.mem x s = TSet.contains x s := rfl
theorem card_eq (s : OrdList (Fin n)) : FinSet.card s = (TSet.count s : Int) := rfl

theorem set_extensional (a b : OrdList (Fin n)) (h : ∀ x : Fin n, FinSet.mem x a = FinSet.mem x b) : a = b :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).ext a b h

theorem set_card_nonneg (s : OrdList (Fin n)) : 0 ≤ FinSet.card s := by
  rw [card_eq]; exact Int.natCast_nonneg _

theorem set_card_zero (s : OrdList (Fin n)) :
    FinSet.card s = 0 ↔ ∀ x : Fin n, ¬ FinSet.mem x s = true := by
  rw [card_eq]
  have h := LawfulTSet.count_eq_zero s
  constructor
  · intro hc x hx
    have := (h.mp (by exact_mod_cast hc)) x
    rw [mem_eq] at hx
    simp_all
  · intro hm
    have : TSet.count s = 0 := h.mpr (fun x => by
      have := hm x
      rw [mem_eq] at this
      simpa using this)
    simp [this]

theorem set_card_subset (a b : OrdList (Fin n))
    (h : ∀ x : Fin n, FinSet.mem x a = true → FinSet.mem x b = true) : FinSet.card a ≤ FinSet.card b := by
  simp only [card_eq]
  exact_mod_cast LawfulTSet.count_le_of_subset a b h

theorem set_inter (x : Fin n) (a b : OrdList (Fin n)) :
    FinSet.mem x (FinSet.inter a b) = true ↔ FinSet.mem x a = true ∧ FinSet.mem x b = true :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).mem_inter x a b

theorem set_card_union (a b : OrdList (Fin n)) :
    FinSet.card (TSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b := by
  simp only [card_eq]
  exact_mod_cast LawfulTSet.count_union_add_count_intersection a b

/-! The source's quorum ASSUMEs for the cardinality quorums, by pigeonhole (as the source's comment
says they hold): `all` is every validator, with `3f + 1` members, and `F` has at most `f`. -/

/-- `ByzQuorumIntersection`. -/
theorem byzQuorumIntersection (all F : OrdList (Fin n)) (f : Int) (hall : ∀ x, FinSet.mem x all = true)
    (hN : FinSet.card all = 3 * f + 1) (hF : FinSet.card F ≤ f) (Q1 Q2 : OrdList (Fin n))
    (h1 : FinSet.card Q1 ≥ 2 * f + 1) (h2 : FinSet.card Q2 ≥ 2 * f + 1) :
    ∃ x, FinSet.mem x Q1 = true ∧ FinSet.mem x Q2 = true ∧ ¬ FinSet.mem x F = true := by
  apply Classical.byContradiction
  intro hne
  have hsub : ∀ x, FinSet.mem x (FinSet.inter Q1 Q2) = true → FinSet.mem x F = true := by
    intro x hx
    rw [set_inter] at hx
    apply Classical.byContradiction
    intro h
    exact hne ⟨x, hx.1, hx.2, h⟩
  have c1 := set_card_subset _ _ hsub
  have c2 := set_card_subset (TSet.union Q1 Q2) all (fun x _ => hall x)
  have c3 := set_card_union Q1 Q2
  omega

/-- `WeakQuorumHasHonest`. -/
theorem weakQuorumHasHonest (F : OrdList (Fin n)) (f : Int) (hF : FinSet.card F ≤ f)
    (W : OrdList (Fin n)) (h : FinSet.card W ≥ f + 1) :
    ∃ x, FinSet.mem x W = true ∧ ¬ FinSet.mem x F = true := by
  apply Classical.byContradiction
  intro hne
  have hsub : ∀ x, FinSet.mem x W = true → FinSet.mem x F = true := by
    intro x hx
    apply Classical.byContradiction
    intro h'
    exact hne ⟨x, hx, h'⟩
  have := set_card_subset _ _ hsub
  omega

/-- `roundOf i = i - 1` reaches every round of `-1 .. nr - 2`. -/
theorem roundOf_onto (nr : Nat) (r : Int) (h1 : -1 ≤ r) (h2 : r ≤ (nr : Int) - 2) :
    ∃ i : Fin nr, (i.val : Int) - 1 = r :=
  ⟨⟨(r + 1).toNat, by omega⟩, by simp only; omega⟩

end Executable

abbrev ConfiguredAssumptions (np nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr]
    (th : ConfiguredTheory np nv nr) : Prop :=
  Assumptions (ρ := ConfiguredTheory np nv nr) (Fin np) (OrdList (Fin np)) (Fin nv) (Fin nr)
    stepKind_IndT timerKind_IndT msgType_IndT th

theorem n1r1Assumptions : ConfiguredAssumptions 1 3 3 n1r1Theory :=
  ⟨by decide, by decide, by decide, by decide,
   Executable.byzQuorumIntersection ⟨[0], by decide⟩ ⟨[], by decide⟩ 0 (by decide) (by decide) (by decide),
   Executable.weakQuorumHasHonest ⟨[], by decide⟩ 0 (by decide),
   ⟨⟨[0], by decide⟩, by decide⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, Executable.roundOf_onto 3, by decide,
   Executable.set_extensional, Executable.set_card_nonneg, Executable.set_card_zero,
   Executable.set_card_subset⟩
theorem n4f1r0Assumptions : ConfiguredAssumptions 4 3 2 n4f1r0Theory :=
  ⟨by decide, by decide, by decide, by decide,
   Executable.byzQuorumIntersection ⟨[0, 1, 2, 3], by decide⟩ ⟨[3], by decide⟩ 1 (by decide) (by decide)
     (by decide),
   Executable.weakQuorumHasHonest ⟨[3], by decide⟩ 1 (by decide),
   ⟨⟨[0, 1, 2], by decide⟩, by decide⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, Executable.roundOf_onto 2, by decide,
   Executable.set_extensional, Executable.set_card_nonneg, Executable.set_card_zero,
   Executable.set_card_subset⟩
theorem n4f0r0Assumptions : ConfiguredAssumptions 4 3 2 n4f0r0Theory :=
  ⟨by decide, by decide, by decide, by decide,
   Executable.byzQuorumIntersection ⟨[0, 1, 2, 3], by decide⟩ ⟨[], by decide⟩ 1 (by decide) (by decide)
     (by decide),
   Executable.weakQuorumHasHonest ⟨[], by decide⟩ 1 (by decide),
   ⟨⟨[0, 1, 2], by decide⟩, by decide⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, Executable.roundOf_onto 2, by decide,
   Executable.set_extensional, Executable.set_card_nonneg, Executable.set_card_zero,
   Executable.set_card_subset⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 n4f0r0Theory) :=
  ⟨n4f0r0Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 1 3 3 n1r1Theory) :=
  ⟨n1r1Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 n4f1r0Theory) :=
  ⟨n4f1r0Assumptions⟩

/-- The sorts of the instances. -/
abbrev n1v3r3Sorts : Instantiation := configuredSorts 1 3 3
abbrev n4v3r2Sorts : Instantiation := configuredSorts 4 3 2

/-- The sets of validators of the instances, for `instance.toml`. -/
abbrev NodeSet1 := OrdList (Fin 1)
abbrev NodeSet4 := OrdList (Fin 4)
