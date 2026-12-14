/-! Executable instances of `TendermintByzantine.lean`: validators `Fin np` (TLC's v1, v2, ...),
values `Fin nv` with `nil` the last one, rounds `-1..MaxRound` as `rnd := Fin (MaxRound + 2)` with
`roundOf i = i - 1`, and the quorums the sets of at least `b` validators (`SizedQuorum np b`), as the
TLC harness's `ByzSize` and `WeakSize` give them. -/

/-- The sets of at least `b` of the `np` validators. -/
abbrev SizedQuorum (np b : Nat) := BitVecAsFinset.Sized (Fin np) fun k => b ≤ k
/-- `b ≤ np`: the sets of at least `b` of `np` validators include the set of all of them. -/
class SizeFits (np b : Nat) : Prop where
  out : b ≤ np

/-- A quorum system's sort is inhabited when its size fits: the set of every validator. -/
instance {np b : Nat} [h : SizeFits np b] : Inhabited (SizedQuorum np b) :=
  ⟨⟨BitVecAsFinset.full, by
    show b ≤ (BitVecAsFinset.full : BitVecAsFinset (Fin np)).card
    rw [BitVecAsFinset.card_full]; exact h.out⟩⟩

instance : SizeFits 4 3 := ⟨by decide⟩
instance : SizeFits 4 2 := ⟨by decide⟩
instance : SizeFits 2 2 := ⟨by decide⟩
instance : SizeFits 2 1 := ⟨by decide⟩

/-- Four validators (f = 1): ByzQuorum the sets of at least 2f + 1 = 3, WeakQuorum of at least
f + 1 = 2, as upstream's MC. -/
abbrev ByzQuorum4 := SizedQuorum 4 3
abbrev WeakQuorum4 := SizedQuorum 4 2
/-- Two honest validators: ByzQuorum the set of both, WeakQuorum the sets of at least one. -/
abbrev ByzQuorum2 := SizedQuorum 2 2
abbrev WeakQuorum2 := SizedQuorum 2 1

/-- The sorts of an instance with `np` validators, quorum sizes `qb` and `qw`, `nv` values (including
`nil`) and `nr` round indices (`Rounds \cup {-1}`). -/
abbrev configuredSorts (np qb qw nv nr : Nat) [SizeFits np qb] [SizeFits np qw] : Instantiation :=
  { node := Fin np, value := Fin nv, rnd := Fin nr, byzQ := SizedQuorum np qb, weakQ := SizedQuorum np qw }

abbrev ConfiguredTheory (np qb qw nv nr : Nat) [SizeFits np qb] [SizeFits np qw] : Type :=
  Theory (Fin np) (Fin nv) (Fin nr) (SizedQuorum np qb) (SizedQuorum np qw) stepKind_IndT msgType_IndT

/-- TLC's `Proposer <- MCProposer`: `P0` at even rounds, `P1` at odd ones. -/
def alternating {np : Nat} (p0 p1 : Fin np) (r : Int) : Fin np := if r % 2 = 0 then p0 else p1

/-- The theory of an instance: the faulty validators, the valid values, the proposers and
`MaxRound = nr - 2`; `nil` is the last value. -/
abbrev theoryOf (np qb qw nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr] [SizeFits np qb]
    [SizeFits np qw] (faulty : Fin np → Bool)
    (valid : Fin nv → Bool) (p0 p1 : Fin np) : ConfiguredTheory np qb qw nv nr :=
  { Valid := valid, Proposer := alternating p0 p1, Faulty := faulty,
    nilValue := Fin.ofNat nv (nv - 1), MaxRound := (nr : Int) - 2,
    roundOf := fun i => (i.val : Int) - 1 }

/-- Values = {x, y}, both valid: values 0 and 1, nil = 2. -/
def validXY (v : Fin 3) : Bool := decide (v.val < 2)

/-- `reference/tlc/MC_n2f0r1.cfg`, the validation profile: Validators = {v1, v2}, Faulty = {},
ByzSize = 2, WeakSize = 1, Values = {x, y} (both valid), MaxRound = 1 (`Fin 3`),
Proposer = <<v1, v2>>. -/
abbrev n2f0r1Theory : ConfiguredTheory 2 2 1 3 3 :=
  theoryOf 2 2 1 3 3 (fun _ => false) validXY 0 1

/-- `MC_n2f1r1.cfg`: Validators = {v1, v2}, Faulty = {v2} (validator 1),
ByzSize = WeakSize = 2, Values = {x} (valid; value 0, nil = 1), MaxRound = 1 (`Fin 3`),
Proposer = <<v1, v2>>. -/
abbrev n2f1r1Theory : ConfiguredTheory 2 2 2 2 3 :=
  theoryOf 2 2 2 2 3 (fun n => decide (n = 1)) (fun v => decide (v = 0)) 0 1

/-- `MC_n4f1r0.cfg`: Validators = {v1, .., v4}, Faulty = {v4} (validator 3), ByzSize = 3,
WeakSize = 2, Values = {x, y} (both valid), MaxRound = 0 (`Fin 2`), Proposer = v1 at round 0. -/
abbrev n4f1r0Theory : ConfiguredTheory 4 3 2 3 2 :=
  theoryOf 4 3 2 3 2 (fun n => decide (n = 3)) validXY 0 1

/-- `MC_n4f1r0b.cfg`: as `MC_n4f1r0`, with the faulty v4 the proposer of round 0. -/
abbrev n4f1r0bTheory : ConfiguredTheory 4 3 2 3 2 :=
  theoryOf 4 3 2 3 2 (fun n => decide (n = 3)) validXY 3 3

/-- `MC_n4f1r1.cfg`: as `MC_n4f1r0` with MaxRound = 1 (`Fin 3`), Proposer = <<v1, v2>>. -/
abbrev n4f1r1Theory : ConfiguredTheory 4 3 2 3 3 :=
  theoryOf 4 3 2 3 3 (fun n => decide (n = 3)) validXY 0 1

/-- `MC_n4f1r0v1.cfg`: as `MC_n4f1r0` with the single value x (value 0, nil = 1). -/
abbrev n4f1r0v1Theory : ConfiguredTheory 4 3 2 2 2 :=
  theoryOf 4 3 2 2 2 (fun n => decide (n = 3)) (fun v => decide (v = 0)) 0 1

namespace Executable

/-- `roundOf i = i - 1` reaches every round of `-1 .. nr - 2`. -/
theorem roundOf_onto (nr : Nat) (r : Int) (h1 : -1 ≤ r) (h2 : r ≤ (nr : Int) - 2) :
    ∃ i : Fin nr, (i.val : Int) - 1 = r :=
  ⟨⟨(r + 1).toNat, by omega⟩, by simp only; omega⟩

end Executable

abbrev ConfiguredAssumptions (np qb qw nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr]
    [SizeFits np qb] [SizeFits np qw]
    (th : ConfiguredTheory np qb qw nv nr) : Prop :=
  Assumptions (ρ := ConfiguredTheory np qb qw nv nr) (Fin np) (Fin nv) (Fin nr) (SizedQuorum np qb)
    (SizedQuorum np qw) stepKind_IndT msgType_IndT th

theorem n2f0r1Assumptions : ConfiguredAssumptions 2 2 1 3 3 n2f0r1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 3,
   by decide⟩
theorem n2f1r1Assumptions : ConfiguredAssumptions 2 2 2 2 3 n2f1r1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 3,
   by decide⟩
theorem n4f1r0Assumptions : ConfiguredAssumptions 4 3 2 3 2 n4f1r0Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 2,
   by decide⟩
theorem n4f1r0bAssumptions : ConfiguredAssumptions 4 3 2 3 2 n4f1r0bTheory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 2,
   by decide⟩
theorem n4f1r1Assumptions : ConfiguredAssumptions 4 3 2 3 3 n4f1r1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 3,
   by decide⟩
theorem n4f1r0v1Assumptions : ConfiguredAssumptions 4 3 2 2 2 n4f1r0v1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, Executable.roundOf_onto 2,
   by decide⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 2 1 3 3 n2f0r1Theory) :=
  ⟨n2f0r1Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 2 2 2 3 n2f1r1Theory) :=
  ⟨n2f1r1Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 3 2 n4f1r0Theory) :=
  ⟨n4f1r0Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 3 2 n4f1r0bTheory) :=
  ⟨n4f1r0bAssumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 3 3 n4f1r1Theory) :=
  ⟨n4f1r1Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 2 2 n4f1r0v1Theory) :=
  ⟨n4f1r0v1Assumptions⟩

/-- The sorts of the instances. -/
abbrev n2v3r3Sorts : Instantiation := configuredSorts 2 2 1 3 3
abbrev n2v2r3Sorts : Instantiation := configuredSorts 2 2 2 2 3
abbrev n4v3r2Sorts : Instantiation := configuredSorts 4 3 2 3 2
abbrev n4v3r3Sorts : Instantiation := configuredSorts 4 3 2 3 3
abbrev n4v2r2Sorts : Instantiation := configuredSorts 4 3 2 2 2
