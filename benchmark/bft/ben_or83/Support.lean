-- Executable instances of BenOr83.lean: replicas are `Fin n`, sets of
-- replicas are `OrdList`s with their own `TSet` operations as `TLA.FinSet`
-- (`TLA.FinSet.ofLawfulTSet`), values are `Fin 3` (`val0 = 0`, `val1 = 1`,
-- `NO_DECISION = 2`), and `ROUNDS = 1..k` is `roundOf` on `Fin k`.

abbrev configuredSorts (replicas vals rounds : Type) [Ord replicas] [Std.TransOrd replicas]
    [Std.LawfulEqOrd replicas] : Instantiation :=
  { replica := replicas
    replicaSet := OrdList replicas
    val := vals
    roundIdx := rounds }

instance configuredReplicaSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

abbrev ConfiguredTheory (n k : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin 3) (Fin k) STEP_IndT

/-- The rounds `1 .. k`: `roundOf i = i + 1` on `Fin k`. -/
def roundsUpTo (k : Nat) (i : Fin k) : Int := (i.val : Int) + 1

/-- `N`, `T`, `F`, `CORRECT`, `FAULTY` and `ROUNDS = 1..k` of one instance.
The sets are written out as sorted lists, so that `decide` evaluates their
membership and cardinality. -/
abbrev theoryOf (n k : Nat) (t f : Int) (correct faulty : OrdList (Fin n)) : ConfiguredTheory n k :=
  { nN := n, tT := t, fF := f, CORRECT := correct, FAULTY := faulty, roundOf := roundsUpTo k
    val0 := 0, val1 := 1, NO_DECISION := 2, setUnion := TSet.union }

/-- The validation profile's instance: N = 3, T = 0, F = 0,
CORRECT = {r0, r1, r2}, FAULTY = {}, ROUNDS = 1..2. -/
abbrev n3t0f0Theory : ConfiguredTheory 3 2 :=
  theoryOf 3 2 0 0 ⟨[0, 1, 2], by decide⟩ ⟨[], by decide⟩

/-- The upstream `MC_n6t1f1` sizes: N = 6, T = 1, F = 1,
CORRECT = {r0, .., r4}, FAULTY = {r5}, ROUNDS = 1..2. -/
abbrev n6t1f1Theory : ConfiguredTheory 6 2 :=
  theoryOf 6 2 1 1 ⟨[0, 1, 2, 3, 4], by decide⟩ ⟨[5], by decide⟩

-- The finite-set laws of BenOr83.lean hold for every `OrdList (Fin n)`.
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

theorem set_card_union (a b : OrdList (Fin n)) :
    FinSet.card (TSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b := by
  simp only [card_eq, inter_eq]
  exact_mod_cast LawfulTSet.count_union_add_count_intersection a b

theorem set_card_subset (a b : OrdList (Fin n))
    (h : ∀ x : Fin n, FinSet.mem x a = true → FinSet.mem x b = true) : FinSet.card a ≤ FinSet.card b := by
  simp only [card_eq]
  exact_mod_cast LawfulTSet.count_le_of_subset a b h

end Executable

abbrev ConfiguredAssumptions (n k : Nat) [NeZero n] [NeZero k] (th : ConfiguredTheory n k) : Prop :=
  Assumptions (ρ := ConfiguredTheory n k) (Fin n) (OrdList (Fin n)) (Fin 3) (Fin k) STEP_IndT th

theorem n3t0f0Assumptions : ConfiguredAssumptions 3 2 n3t0f0Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset⟩

theorem n6t1f1Assumptions : ConfiguredAssumptions 6 2 n6t1f1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 3 2 n3t0f0Theory) :=
  ⟨n3t0f0Assumptions⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 6 2 n6t1f1Theory) :=
  ⟨n6t1f1Assumptions⟩
