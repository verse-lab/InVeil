/-! Executable instances of `MongoLoglessDynamicRaft.lean`: servers are `Fin n` (TLC's `n1`, `n2`,
... as `0`, `1`, ...), configurations (`SUBSET Server`) are `OrdList (Fin n)` with their own `TSet`
operations as `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), and the theory gives `InitTerm`,
`MaxTerm` and `MaxConfigVersion` as in a TLC cfg. -/

/-- Sets of servers: sorted lists without duplicates, one per set. -/
abbrev ServerSet (α : Type) [Ord α] := OrdList α

instance {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (ServerSet α) := TLA.FinSet.ofLawfulTSet

abbrev configuredSorts (α : Type) [Ord α] : Instantiation where
  node := α
  nodeSet := ServerSet α

abbrev ConfiguredTheory (n : Nat) := Theory (Fin n) (ServerSet (Fin n)) serverState_IndT

/-- The theory of a TLC instance: `InitTerm`, `MaxTerm`, `MaxConfigVersion`. -/
abbrev theoryOf (n : Nat) (initTerm maxTerm maxConfigVersion : Int) : ConfiguredTheory n :=
  { InitTerm := initTerm, MaxTerm := maxTerm, MaxConfigVersion := maxConfigVersion }

/-- `reference/tlc/MC_n3t2v2.cfg`, the validation profile: Server = {n1, n2, n3}, InitTerm = 0,
MaxTerm = 2, MaxConfigVersion = 2. -/
abbrev n3t2v2Theory : ConfiguredTheory 3 := theoryOf 3 0 2 2

/-- `reference/tlc/MC_n3t3v3.cfg`: Server = {n1, n2, n3}, InitTerm = 0, MaxTerm = 3,
MaxConfigVersion = 3 (the upstream bounds on three servers). -/
abbrev n3t3v3Theory : ConfiguredTheory 3 := theoryOf 3 0 3 3

/-- The model's finite-set laws hold for every `OrdList (Fin n)`, from `TLA.LawfulTSet`
(`TLA.FinSet.ofLawfulTSet_lawful`); the theory's numbers appear in no assumption. -/
theorem configuredAssumptions (n : Nat) [NeZero n] (th : ConfiguredTheory n) :
    Assumptions (ρ := ConfiguredTheory n) (Fin n) (ServerSet (Fin n)) serverState_IndT th := by
  have L := @TLA.FinSet.ofLawfulTSet_lawful (Fin n) (ServerSet (Fin n)) _ _
  exact ⟨L.mem_empty, L.mem_inter, L.mem_union, L.card_nonneg, L.card_empty, L.card_union,
    L.card_le_of_subset⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory 3) (Fin 3) (ServerSet (Fin 3)) serverState_IndT n3t2v2Theory) :=
  ⟨configuredAssumptions 3 n3t2v2Theory⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := ConfiguredTheory 3) (Fin 3) (ServerSet (Fin 3)) serverState_IndT n3t3v3Theory) :=
  ⟨configuredAssumptions 3 n3t3v3Theory⟩
