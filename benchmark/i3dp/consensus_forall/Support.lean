/-! Executable instances of `ConsensusForall.lean`: nodes `Fin n` (TLC's n1, n2, ...), values
`Fin v` (v1, v2, ...) and quorums `MinQuorum (Fin n)`, the sets of exactly `n / 2 + 1` nodes. For
`n = 3` these are the cfg's `Quorum = {{n1,n2},{n1,n3},{n2,n3}}`. The model has no constants other
than its sorts, so its theory is empty. -/

/-- The theory of an instance with `n` nodes and `v` values. -/
abbrev ConfiguredTheory (n v : Nat) [NeZero n] [NeZero v] : Type :=
  Theory (Fin n) (Fin v) (MinQuorum (Fin n))

abbrev configuredTheory (n v : Nat) [NeZero n] [NeZero v] : ConfiguredTheory n v := {}

/-- The model's assumptions hold for every number of nodes and values: two sets of `n / 2 + 1`
of the `n` nodes intersect (`MinQuorum.quorum_intersection`, proved for every `n`). -/
theorem configuredAssumptions (n v : Nat) [NeZero n] [NeZero v] :
    Assumptions (ρ := ConfiguredTheory n v) (Fin n) (Fin v) (MinQuorum (Fin n))
      (configuredTheory n v) := by
  dsimp only [Assumptions, QuorumIntersection]
  exact MinQuorum.quorum_intersection

/-- The validation profile's instance, the TLC cfg `reference/consensus_forall.cfg`: three nodes,
two values. -/
abbrev n3v2Theory : ConfiguredTheory 3 2 := configuredTheory 3 2

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory 3 2) (Fin 3) (Fin 2) (MinQuorum (Fin 3)) n3v2Theory) :=
  ⟨configuredAssumptions 3 2⟩
