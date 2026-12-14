/-! Executable instances of `TendermintAccountability.lean`: processes `Fin np`, values `Fin nv` with
`NilValue` the last one, rounds `-1..MaxRound` as `rnd := Fin (MaxRound + 2)` with
`roundOf i = i - 1`, the message keys `Fin` of the product of their fields' sizes (the fields are
the mixed-radix digits of the key), and every finite set an `OrdList` with its own `TSet` operations
as `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`). -/

instance configuredFinSets (n : Nat) : TLA.FinSet (Fin n) (OrdList (Fin n)) :=
  TLA.FinSet.ofLawfulTSet

/-- `\E S \in SUBSET X` for a set `X` of keys given by a predicate `R`. Veil extracts the model
generically, with each sort still a parameter, so an instance for `OrdList (Fin n)` would never be
found: this one is stated for any `TLA.FinSet α κ`. Its candidates are the sets built with
`FinSet.insert` from `FinSet.empty` out of each sublist of the keys satisfying `R` (2^|X| of them,
instead of a filter over every set of keys), each kept only if it satisfies the predicate, which makes
the list sound by construction (`PartialCandidates`). It is also complete on the instances here
(every `OrdList (Fin n)` whose members satisfy `R` is one of them), but is not proved so; the
extraction is therefore partial (`#refinement_partial_executable`, which the tools add when a setup
mentions `PartialCandidates`, and Validate.check.lean states). -/
instance (priority := high + 300) finSetSubsetCandidates {α κ : Type} [TLA.FinSet α κ]
    [Veil.Enumeration α] (R : α → Prop) [DecidablePred R] :
    MultiExtractor.PartialCandidates (fun s : κ => ∀ x : α, TLA.FinSet.mem x s = true → R x) where
  find _ :=
    (((Veil.Enumeration.allValues (α := α)).filter fun x => decide (R x)).sublists.map
      fun l => l.foldr TLA.FinSet.insert TLA.FinSet.empty).filter
      fun s => (Veil.Enumeration.allValues (α := α)).all fun x => !TLA.FinSet.mem x s || decide (R x)
  find_then s hs x hx := by
    have h := (List.mem_filter.mp hs).2
    have := List.all_eq_true.mp h x (Veil.Enumeration.complete x)
    simpa [hx] using this

/-- The sorts of an instance with `np` processes, `nv` values (including `NilValue`) and `nr` round
indices (`RoundsOrNil`). -/
abbrev configuredSorts (np nv nr : Nat) : Instantiation :=
  { proc := Fin np, procSet := OrdList (Fin np), value := Fin nv, rnd := Fin nr,
    propMsg := Fin (nr * np * nv * nr), propMsgSet := OrdList (Fin (nr * np * nv * nr)),
    preMsg := Fin (nr * np * nv), preMsgSet := OrdList (Fin (nr * np * nv)) }

/-- The fields of a PREVOTE/PRECOMMIT key (the key's mixed-radix digits). -/
abbrev preSrcOf (np nv nr : Nat) [NeZero np] (x : Fin (nr * np * nv)) : Fin np := Fin.ofNat np (x.val / nv)
abbrev preIdOf (np nv nr : Nat) [NeZero nv] (x : Fin (nr * np * nv)) : Fin nv := Fin.ofNat nv x.val

/-- `keySrcs s v`, the senders of the keys of `s` with id `v`: the processes `q` for which some key
of `s` has src `q` and id `v`, inserted one by one into the empty set. -/
def keySrcsOf {np m nv : Nat} (src : Fin m → Fin np) (id : Fin m → Fin nv) (s : OrdList (Fin m))
    (v : Fin nv) : OrdList (Fin np) :=
  ((List.finRange np).filter fun q =>
      (List.finRange m).any fun x => TLA.FinSet.mem x s && decide (src x = q) && decide (id x = v)).foldr
    TLA.FinSet.insert TLA.FinSet.empty

abbrev ConfiguredTheory (np nv nr : Nat) : Type :=
  Theory (Fin np) (OrdList (Fin np)) (Fin nv) (Fin nr) (Fin (nr * np * nv * nr))
    (OrdList (Fin (nr * np * nv * nr))) (Fin (nr * np * nv)) (OrdList (Fin (nr * np * nv)))
    stepKind_IndT actionLabel_IndT

/-- The theory of an instance: `Corr` and `Faulty` as sorted lists, `T`, the valid and invalid
values, the proposer of each round, and `AllProcs` (every process), all sets as literal sorted lists so
that `decide` evaluates the assumptions; `N` is the number of processes and `MaxRound = nr - 2`. -/
abbrev theoryOf (np nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr] (corr faulty allProcs : OrdList (Fin np))
    (t : Int) (valid invalid : Fin nv → Bool) (proposer : Int → Fin np) : ConfiguredTheory np nv nr :=
  { Corr := corr, Faulty := faulty, nN := np, tT := t, ValidValues := valid, InvalidValues := invalid,
    MaxRound := (nr : Int) - 2, Proposer := proposer, NilValue := Fin.ofNat nv (nv - 1),
    roundOf := fun i => (i.val : Int) - 1,
    propRound := fun x => Fin.ofNat nr (x.val / (np * nv * nr)),
    propSrc := fun x => Fin.ofNat np (x.val / (nv * nr)),
    propProposal := fun x => Fin.ofNat nv (x.val / nr),
    propValidRound := fun x => Fin.ofNat nr x.val,
    preRound := fun x => Fin.ofNat nr (x.val / (np * nv)),
    preSrc := preSrcOf np nv nr,
    preId := preIdOf np nv nr,
    setUnion := TSet.union,
    keySrcs := keySrcsOf (preSrcOf np nv nr) (preIdOf np nv nr),
    AllProcs := allProcs }

/-- One valid value: `ValidValues = {v0}` as value 0, `InvalidValues = {}`, `NilValue` value 1. -/
abbrev validV1 (v : Fin 2) : Bool := decide (v.val < 1)
/-- Two valid values: `ValidValues = {v0, v1}` as values 0 and 1, `InvalidValues = {}`, `NilValue`
value 2. -/
abbrev validV2 (v : Fin 3) : Bool := decide (v.val < 2)

/-- The validation profile's instance: N = 4, T = 1, Corr = {c0, c1}, Faulty = {f2, f3},
ValidValues = {v0}, MaxRound = 0, Proposer = <<c0>>. -/
abbrev n4f2v1r0cTheory : ConfiguredTheory 4 2 2 :=
  theoryOf 4 2 2 ⟨[0, 1], by decide⟩ ⟨[2, 3], by decide⟩ ⟨[0, 1, 2, 3], by decide⟩ 1 validV1
    (fun _ => false) (fun _ => 0)

/-- N = 4, T = 1, Corr = {c0, c1}, Faulty = {f2, f3}, ValidValues = {v0, v1}, MaxRound = 0, with
the proposer of round 0 `prop`. -/
abbrev n4f2r0Theory (prop : Fin 4) : ConfiguredTheory 4 3 2 :=
  theoryOf 4 3 2 ⟨[0, 1], by decide⟩ ⟨[2, 3], by decide⟩ ⟨[0, 1, 2, 3], by decide⟩ 1 validV2
    (fun _ => false) (fun _ => prop)
/-- Round 0's proposer is the correct c0. -/
abbrev n4f2r0cTheory : ConfiguredTheory 4 3 2 := n4f2r0Theory 0
/-- Round 0's proposer is the faulty f2. -/
abbrev n4f2r0fTheory : ConfiguredTheory 4 3 2 := n4f2r0Theory 2

-- The finite-set laws of TendermintAccountability.lean hold for every `OrdList (Fin n)`.
namespace Executable
open TLA
variable {n : Nat}

theorem mem_eq (x : Fin n) (s : OrdList (Fin n)) : FinSet.mem x s = TSet.contains x s := rfl
theorem card_eq (s : OrdList (Fin n)) : FinSet.card s = (TSet.count s : Int) := rfl
theorem inter_eq (a b : OrdList (Fin n)) : FinSet.inter a b = TSet.intersection a b := rfl

theorem set_extensional (a b : OrdList (Fin n)) (h : ∀ x : Fin n, FinSet.mem x a = FinSet.mem x b) : a = b :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).ext a b h

theorem set_empty (x : Fin n) : ¬ FinSet.mem x (FinSet.empty : OrdList (Fin n)) = true :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).mem_empty x

theorem mem_foldr_insert (l : List (Fin n)) (q : Fin n) :
    FinSet.mem q (l.foldr FinSet.insert (FinSet.empty : OrdList (Fin n))) = true ↔ q ∈ l := by
  induction l with
  | nil => simpa using set_empty q
  | cons y t ih =>
    rw [List.foldr_cons,
      (TLA.FinSet.ofLawfulTSet_lawful (α := Fin n) (κ := OrdList (Fin n))).mem_insert, ih]
    simp

theorem keySrcs_mem {m nv : Nat} (src : Fin m → Fin n) (id : Fin m → Fin nv) (q : Fin n)
    (s : OrdList (Fin m)) (v : Fin nv) :
    FinSet.mem q (keySrcsOf src id s v) = true ↔ ∃ x : Fin m, FinSet.mem x s = true ∧ src x = q ∧ id x = v := by
  unfold keySrcsOf
  rw [mem_foldr_insert]
  simp [List.mem_filter, List.any_eq_true, Bool.and_eq_true, and_assoc]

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

/-- `roundOf i = i - 1` reaches every round of `-1 .. nr - 2`. -/
theorem roundOf_onto (nr : Nat) (r : Int) (h1 : -1 ≤ r) (h2 : r ≤ (nr : Int) - 2) :
    ∃ i : Fin nr, (i.val : Int) - 1 = r :=
  ⟨⟨(r + 1).toNat, by omega⟩, by simp only; omega⟩

end Executable

abbrev ConfiguredAssumptions (np nv nr : Nat) [NeZero np] [NeZero nv] [NeZero nr]
    (th : ConfiguredTheory np nv nr) : Prop :=
  Assumptions (ρ := ConfiguredTheory np nv nr) (Fin np) (OrdList (Fin np)) (Fin nv) (Fin nr)
    (Fin (nr * np * nv * nr)) (OrdList (Fin (nr * np * nv * nr))) (Fin (nr * np * nv))
    (OrdList (Fin (nr * np * nv))) stepKind_IndT actionLabel_IndT th

theorem n4f2v1r0cAssumptions : ConfiguredAssumptions 4 2 2 n4f2v1r0cTheory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, Executable.roundOf_onto 2, by decide, by decide, by decide,
   Executable.set_extensional, Executable.set_empty, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.keySrcs_mem _ _⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 2 n4f2v1r0cTheory) :=
  ⟨n4f2v1r0cAssumptions⟩

theorem n4f2r0cAssumptions : ConfiguredAssumptions 4 3 2 n4f2r0cTheory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, Executable.roundOf_onto 2, by decide, by decide, by decide,
   Executable.set_extensional, Executable.set_empty, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.keySrcs_mem _ _⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 n4f2r0cTheory) :=
  ⟨n4f2r0cAssumptions⟩

theorem n4f2r0fAssumptions : ConfiguredAssumptions 4 3 2 n4f2r0fTheory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, Executable.roundOf_onto 2, by decide, by decide, by decide,
   Executable.set_extensional, Executable.set_empty, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.keySrcs_mem _ _⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 3 2 n4f2r0fTheory) :=
  ⟨n4f2r0fAssumptions⟩

/-- The sorts of the profile's instance (4 processes, 2 values, 2 round indices) and its message
keys (2 * 4 * 2 * 2 proposals, 2 * 4 * 2 prevotes/precommits). -/
abbrev n4v1r0Sorts : Instantiation := configuredSorts 4 2 2
abbrev PropMsg422 : Type := Fin (2 * 4 * 2 * 2)
abbrev PreMsg422 : Type := Fin (2 * 4 * 2)
/-- The sorts of the two-value MaxRound = 0 instances and their message keys. -/
abbrev n4r0Sorts : Instantiation := configuredSorts 4 3 2
abbrev PropMsg432 : Type := Fin (2 * 4 * 3 * 2)
abbrev PreMsg432 : Type := Fin (2 * 4 * 3)
