/-! Executable instances of `PaxosEpr.lean`, and the witness of its assumptions for every size:
nodes `Fin nn`, values `Fin nv`, quorums the majority sets of nodes of minimal size
(`MinQuorum (Fin nn)`, the sets of exactly `nn / 2 + 1` nodes), rounds `Fin nr` with `le` the order
of `Fin` and `none` the round 0 (the least element). -/

/-- The sorts of an instance with `nn` nodes, `nv` values and `nr` rounds (including `none`). -/
abbrev configuredSorts (nn nv nr : Nat) : Instantiation :=
  { node := Fin nn, value := Fin nv, quorum := MinQuorum (Fin nn), round := Fin nr }

abbrev ConfiguredTheory (nn nv nr : Nat) : Type :=
  Theory (Fin nn) (Fin nv) (MinQuorum (Fin nn)) (Fin nr)

/-- `none` is round 0, `le` the order of `Fin nr`, `member n q` the membership of `n` in `q`. -/
abbrev theoryOf (nn nv nr : Nat) [NeZero nr] : ConfiguredTheory nn nv nr :=
  { none := 0,
    le := fun x y => decide (x.val ≤ y.val),
    member := fun n q => decide (n ∈ q) }

abbrev ConfiguredAssumptions (nn nv nr : Nat) [NeZero nn] [NeZero nv] [NeZero nr]
    (th : ConfiguredTheory nn nv nr) : Prop :=
  Assumptions (ρ := ConfiguredTheory nn nv nr) (Fin nn) (Fin nv) (MinQuorum (Fin nn)) (Fin nr) th

/-- The witness: `theoryOf` satisfies the model's assumptions for every number of nodes, values
and rounds. -/
theorem theoryOf_assumptions (nn nv nr : Nat) [NeZero nn] [NeZero nv] [NeZero nr] :
    ConfiguredAssumptions nn nv nr (theoryOf nn nv nr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x y z; simp only [decide_eq_true_eq]; omega
  · intro x y; simp only [decide_eq_true_eq]; intro h; exact Fin.ext (by omega)
  · intro x y; simp only [decide_eq_true_eq]; omega
  · intro q1 q2
    obtain ⟨a, h1, h2⟩ := MinQuorum.quorum_intersection q1 q2
    exact ⟨a, by simpa using h1, by simpa using h2⟩

/-- The validation profile: three nodes (quorums the three pairs), two values, `none` and two
rounds. -/
abbrev n3v2r3Sorts : Instantiation := configuredSorts 3 2 3
abbrev n3v2r3Theory : ConfiguredTheory 3 2 3 := theoryOf 3 2 3

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 3 2 3 n3v2r3Theory) :=
  ⟨theoryOf_assumptions 3 2 3⟩

/-- An instance for the mypyvy comparison: three nodes, two values, `none` and one round. -/
abbrev n3v2r2Sorts : Instantiation := configuredSorts 3 2 2
abbrev n3v2r2Theory : ConfiguredTheory 3 2 2 := theoryOf 3 2 2

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 3 2 2 n3v2r2Theory) :=
  ⟨theoryOf_assumptions 3 2 2⟩

/-- An instance for the mypyvy comparison: two nodes (the one quorum is both), two values, `none`
and two rounds. -/
abbrev n2v2r3Sorts : Instantiation := configuredSorts 2 2 3
abbrev n2v2r3Theory : ConfiguredTheory 2 2 3 := theoryOf 2 2 3

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 2 2 3 n2v2r3Theory) :=
  ⟨theoryOf_assumptions 2 2 3⟩
