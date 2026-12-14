/-! Executable instances of `Dbft.lean`: nodes `Fin np` (`idx` the value, so `RM = 0..np-1`), sets
of nodes `OrdList (Fin np)` with their own `TSet` operations as `TLA.FinSet`
(`TLA.FinSet.ofLawfulTSet`), and views `vw := Fin (MaxView + 1)` with `viewOf` the value. -/

instance configuredNodeSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

abbrev ConfiguredTheory (np nv : Nat) : Type :=
  Theory (Fin np) (OrdList (Fin np)) (Fin nv) rmKind_IndT msgKind_IndT

/-- `np` nodes 0..np-1 (`RM` all of them), `fault` and `dead` the sets `RMFault` and `RMDead`
(literal sorted lists, so that `decide` evaluates the assumptions), and `MaxView = nv - 1`.
`N = np`, `F = f` and `M = N - F`; `[F_def]` checks `f = (np - 1) \div 3`. -/
abbrev theoryOf (np nv : Nat) [NeZero np] [NeZero nv] (f : Int) (all fault dead : OrdList (Fin np)) :
    ConfiguredTheory np nv :=
  { RM := all, RMFault := fault, RMDead := dead, MaxView := (nv : Int) - 1,
    nN := np, fF := f, mM := (np : Int) - f,
    idx := fun r => (r.val : Int), viewOf := fun v => (v.val : Int), setUnion := TSet.union }

/-- RM = {0, 1, 2, 3} (N = 4, F = 1). -/
abbrev rm4 : OrdList (Fin 4) := ⟨[0, 1, 2, 3], by decide⟩

/-- reference/tlc/MC_n4v1.cfg, the launch model AllGoodModel: RMFault = RMDead = {}, MaxView = 1. -/
abbrev n4v1Theory : ConfiguredTheory 4 2 := theoryOf 4 2 1 rm4 ⟨[], by decide⟩ ⟨[], by decide⟩
/-- MC_n4fd1v0.cfg: RMFault = RMDead = {1}, MaxView = 0. -/
abbrev n4fd1v0Theory : ConfiguredTheory 4 1 := theoryOf 4 1 1 rm4 ⟨[1], by decide⟩ ⟨[1], by decide⟩
/-- MC_n4fd1v1.cfg: RMFault = RMDead = {1}, MaxView = 1. -/
abbrev n4fd1v1Theory : ConfiguredTheory 4 2 := theoryOf 4 2 1 rm4 ⟨[1], by decide⟩ ⟨[1], by decide⟩

-- The finite-set laws of Dbft.lean hold for every `OrdList (Fin n)`.
namespace Executable
open TLA
variable {n : Nat}

theorem mem_eq (x : Fin n) (s : OrdList (Fin n)) : FinSet.mem x s = TSet.contains x s := rfl
theorem card_eq (s : OrdList (Fin n)) : FinSet.card s = (TSet.count s : Int) := rfl
theorem inter_eq (a b : OrdList (Fin n)) : FinSet.inter a b = TSet.intersection a b := rfl

theorem set_extensional (a b : OrdList (Fin n)) (h : ∀ x : Fin n, FinSet.mem x a = FinSet.mem x b) : a = b :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).ext a b h

theorem set_inter (x : Fin n) (a b : OrdList (Fin n)) :
    FinSet.mem x (FinSet.inter a b) = true ↔ FinSet.mem x a = true ∧ FinSet.mem x b = true :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).mem_inter x a b

theorem set_union (x : Fin n) (a b : OrdList (Fin n)) :
    FinSet.mem x (TSet.union a b) = true ↔ FinSet.mem x a = true ∨ FinSet.mem x b = true := by
  simp only [mem_eq, TSet.contains_union, Bool.or_eq_true]

theorem set_card_nonneg (s : OrdList (Fin n)) : 0 ≤ FinSet.card s := by
  rw [card_eq]; exact Int.natCast_nonneg _

theorem set_card_subset (a b : OrdList (Fin n))
    (h : ∀ x : Fin n, FinSet.mem x a = true → FinSet.mem x b = true) : FinSet.card a ≤ FinSet.card b := by
  simp only [card_eq]
  exact_mod_cast LawfulTSet.count_le_of_subset a b h

theorem set_card_union (a b : OrdList (Fin n)) :
    FinSet.card (TSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b := by
  simp only [card_eq, inter_eq]
  exact_mod_cast LawfulTSet.count_union_add_count_intersection a b

/-- `Cardinality(a \cup b) <= f` from a literal superset `c` of the union (`TSet.union` does not
reduce under `decide`). -/
theorem union_card_le (a b c : OrdList (Fin n)) (f : Int)
    (h : ∀ x : Fin n, FinSet.mem x a = true ∨ FinSet.mem x b = true → FinSet.mem x c = true)
    (hc : FinSet.card c ≤ f) : FinSet.card (TSet.union a b) ≤ f :=
  Int.le_trans (set_card_subset _ _ (fun x hx => h x ((set_union x a b).mp hx))) hc

/-- The value of `Fin m` reaches every integer of `0 .. m - 1`. -/
theorem val_onto (m : Nat) (x : Int) (h1 : 0 ≤ x) (h2 : x ≤ (m : Int) - 1) :
    ∃ i : Fin m, (i.val : Int) = x :=
  ⟨⟨x.toNat, by omega⟩, by simp only; omega⟩

end Executable

abbrev ConfiguredAssumptions (np nv : Nat) [NeZero np] [NeZero nv] (th : ConfiguredTheory np nv) : Prop :=
  Assumptions (ρ := ConfiguredTheory np nv) (Fin np) (OrdList (Fin np)) (Fin nv) rmKind_IndT msgKind_IndT th

theorem n4v1Assumptions : ConfiguredAssumptions 4 2 n4v1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.union_card_le _ _ ⟨[], by decide⟩ 1 (by decide) (by decide),
   by decide, by decide, by decide, by decide, by decide, Executable.val_onto 2, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union, Executable.set_card_nonneg,
   Executable.set_card_subset, Executable.set_card_union⟩
theorem n4fd1v0Assumptions : ConfiguredAssumptions 4 1 n4fd1v0Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.union_card_le _ _ ⟨[1], by decide⟩ 1 (by decide) (by decide),
   by decide, by decide, by decide, by decide, by decide, Executable.val_onto 1, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union, Executable.set_card_nonneg,
   Executable.set_card_subset, Executable.set_card_union⟩
theorem n4fd1v1Assumptions : ConfiguredAssumptions 4 2 n4fd1v1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.union_card_le _ _ ⟨[1], by decide⟩ 1 (by decide) (by decide),
   by decide, by decide, by decide, by decide, by decide, Executable.val_onto 2, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union, Executable.set_card_nonneg,
   Executable.set_card_subset, Executable.set_card_union⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 n4v1Theory) :=
  ⟨n4v1Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 1 n4fd1v0Theory) :=
  ⟨n4fd1v0Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 n4fd1v1Theory) :=
  ⟨n4fd1v1Assumptions⟩

/-- The sorts of an instance with `np` nodes and `nv` views. -/
abbrev configuredSorts (np nv : Nat) : Instantiation :=
  { node := Fin np, nodeSet := OrdList (Fin np), vw := Fin nv }

/-- Four nodes and views 0..1 (MaxView = 1). -/
abbrev n4mv1Sorts : Instantiation := configuredSorts 4 2
/-- Four nodes and view 0 (MaxView = 0). -/
abbrev n4mv0Sorts : Instantiation := configuredSorts 4 1

/-- The sets of nodes of the instances, for `instance.toml`. -/
abbrev NodeSet4 := OrdList (Fin 4)
