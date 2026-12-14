/-! Executable instances of `Pbft.lean`: replicas `Fin np` (`idx` the value), `num := Fin (MaxT + 1)`
and `vw := Fin (MaxView + 1)` with `numOf` and `viewOf` the value, every finite set of replicas an
`OrdList` with its own `TSet` operations as `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), and each record
sort a Lean structure whose constructor and fields are the model's `mk…` and field reads, with its
sets `OrdList`s (Veil's `TSet` instance for the sets of view-change and new-view messages, and
`TLA.FinSet.ofLawfulTSet` for the others). A message is its content: the structure of its fields.

The sets of view-change and new-view messages are too large to enumerate (a view-change message holds
sets of checkpoint messages and of prepare proofs). Every choice and quantifier over their members
visits the stored members of a set instead (`tsetBall`, `tsetBex`, the candidate lists below): the
enumerations of these sorts, which Veil requires of every sort, are never computed. -/

/-- Every `OrdList` of a lawfully ordered type, with its own `TSet` operations, is a `TLA.FinSet`: the
sets of replicas, checkpoint messages, prepare proofs and pre-prepares. -/
instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

/-! ### Records -/

/-- CheckpointMessages: [n, d, i]. -/
structure Ck (np nt : Nat) where
  n : Fin nt
  d : Fin nt
  i : Fin np
deriving DecidableEq, Ord, Hashable, Repr, Std.TransOrd, Std.LawfulEqOrd, Veil.Enumeration

/-- PrepareProof: the pre-prepare [v, p, n, d] and the senders of its prepares. -/
structure Prf (np nt nv : Nat) where
  v : Fin nv
  p : Fin np
  n : Fin nt
  d : Fin nt
  s : OrdList (Fin np)
deriving DecidableEq, Ord, Hashable, Repr, Std.TransOrd, Std.LawfulEqOrd, Veil.Enumeration

/-- PrePrepareMessages: [v, p, n, d]. -/
structure PP (np nt nv : Nat) where
  v : Fin nv
  p : Fin np
  n : Fin nt
  d : Fin nt
deriving DecidableEq, Ord, Hashable, Repr, Std.TransOrd, Std.LawfulEqOrd, Veil.Enumeration

/-- ViewChangeMessages: [v, n, c, p, i]. -/
structure VC (np nt nv : Nat) where
  v : Fin nv
  n : Fin nt
  c : OrdList (Ck np nt)
  p : OrdList (Prf np nt nv)
  i : Fin np
deriving DecidableEq, Ord, Hashable, Repr, Std.TransOrd, Std.LawfulEqOrd

/-- NewViewMessages: [v, vc, o, p]. -/
structure NV (np nt nv : Nat) where
  v : Fin nv
  vc : OrdList (VC np nt nv)
  o : OrdList (PP np nt nv)
  p : Fin np
deriving DecidableEq, Ord, Hashable, Repr, Std.TransOrd, Std.LawfulEqOrd

section Records
variable {np nt nv : Nat}

instance [NeZero np] [NeZero nt] : Inhabited (Ck np nt) := ⟨⟨0, 0, 0⟩⟩
instance [NeZero np] [NeZero nt] [NeZero nv] : Inhabited (Prf np nt nv) := ⟨⟨0, 0, 0, 0, default⟩⟩
instance [NeZero np] [NeZero nt] [NeZero nv] : Inhabited (PP np nt nv) := ⟨⟨0, 0, 0, 0⟩⟩
instance [NeZero np] [NeZero nt] [NeZero nv] : Inhabited (VC np nt nv) := ⟨⟨0, 0, default, default, 0⟩⟩
instance [NeZero np] [NeZero nt] [NeZero nv] : Inhabited (NV np nt nv) := ⟨⟨0, default, default, 0⟩⟩

end Records

/-! ### Enumerations, never computed -/

section Enumerations
variable {np nt nv : Nat}

/-- Every view-change message. -/
def VC.values (np nt nv : Nat) : List (VC np nt nv) :=
  (Veil.Enumeration.allValues (α := Fin nv)).flatMap fun v =>
  (Veil.Enumeration.allValues (α := Fin nt)).flatMap fun n =>
  (Veil.Enumeration.allValues (α := OrdList (Ck np nt))).flatMap fun c =>
  (Veil.Enumeration.allValues (α := OrdList (Prf np nt nv))).flatMap fun p =>
  (Veil.Enumeration.allValues (α := Fin np)).map fun i => ⟨v, n, c, p, i⟩

instance : Veil.Enumeration (VC np nt nv) where
  allValues := VC.values np nt nv
  complete x := by
    rcases x with ⟨v, n, c, p, i⟩
    simp [VC.values, Veil.Enumeration.complete]

/-- Every new-view message. -/
def NV.values (np nt nv : Nat) : List (NV np nt nv) :=
  (Veil.Enumeration.allValues (α := Fin nv)).flatMap fun v =>
  (Veil.Enumeration.allValues (α := OrdList (VC np nt nv))).flatMap fun vc =>
  (Veil.Enumeration.allValues (α := OrdList (PP np nt nv))).flatMap fun o =>
  (Veil.Enumeration.allValues (α := Fin np)).map fun p => ⟨v, vc, o, p⟩

instance : Veil.Enumeration (NV np nt nv) where
  allValues := NV.values np nt nv
  complete x := by
    rcases x with ⟨v, vc, o, p⟩
    simp [NV.values, Veil.Enumeration.complete]

end Enumerations

/-! ### Choices and quantifiers over the members of a `TSet`

Each decides or lists exactly on the stored members (`TSet.toList`). A candidate list holds the sets
that satisfy the choice, each checked when listed (`PartialCandidates`), so the list is sound by
construction; it holds every such set as well, which the per-depth agreement with TLC checks
(PORTING_NOTES.md). -/
section TSetMembers
variable {α κ : Type} [TSet α κ]

theorem mem_iff_toList (a : α) (k : κ) : a ∈ k ↔ a ∈ TSet.toList k := TSet.toList_contains_iff a k

/-- `∀ a ∈ k, P a`. -/
instance (priority := high + 300) tsetBall (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a : α, a ∈ k → P a) :=
  decidable_of_iff ((TSet.toList k).all fun a => decide (P a)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `∃ a ∈ k, P a`. -/
instance (priority := high + 300) tsetBex (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a : α, a ∈ k ∧ P a) :=
  decidable_of_iff ((TSet.toList k).any fun a => decide (P a)) (by
    simp only [List.any_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `let a :| a ∈ k`: the stored members. -/
instance (priority := high + 300) tsetMemberCandidates (k : κ) :
    MultiExtractor.Candidates (fun a : α => a ∈ k) where
  find _ := TSet.toList k
  find_iff a := (mem_iff_toList a k).symm

/-- `let s :| ∀ a, a ∈ s ↔ a ∈ k ∧ P a`: `k` filtered by `P`. -/
instance (priority := high + 400) tsetFilterCandidates [DecidableEq α] (k : κ) (P : α → Prop)
    [DecidablePred P] : MultiExtractor.PartialCandidates (fun s : κ => ∀ a : α, a ∈ s ↔ a ∈ k ∧ P a) where
  find _ := [TSet.filter k (fun a => decide (P a))].filter fun s =>
    (TSet.toList s).all (fun a => decide (a ∈ k) && decide (P a)) &&
      (TSet.toList k).all (fun a => !decide (P a) || decide (a ∈ s))
  find_then s hs a := by
    have h := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    constructor
    · intro ha; exact h.1 a ((mem_iff_toList a s).mp ha)
    · rintro ⟨hk, hp⟩
      rcases h.2 a ((mem_iff_toList a k).mp hk) with h' | h'
      · exact absurd hp h'
      · exact h'

/-- `let s :| ∀ a, a ∈ s → a ∈ k ∧ R a`: the subsets of `k` filtered by `R`. -/
instance (priority := high + 400) tsetStoredSubsetCandidates [DecidableEq α] (k : κ) (R : α → Prop)
    [DecidablePred R] :
    MultiExtractor.PartialCandidates (fun s : κ => ∀ a : α, a ∈ s → a ∈ k ∧ R a) where
  find _ := (TSet.subsets (TSet.filter k (fun a => decide (R a)))).filter fun s =>
    (TSet.toList s).all fun a => decide (a ∈ k) && decide (R a)
  find_then s hs a ha := by
    have h := List.all_eq_true.mp (List.mem_filter.mp hs).2 a ((mem_iff_toList a s).mp ha)
    simpa using h

end TSetMembers

/-! ### Choices of a `TLA.FinSet` of an enumerated sort -/
section FinSetChoices
variable {α κ : Type} [TLA.FinSet α κ] [Veil.Enumeration α]

/-- `let s :| ∀ a, a ∈ s ↔ P a`: the set of the values satisfying `P`, checked on every value. -/
instance (priority := high + 300) finSetCompCandidates (P : α → Prop) [DecidablePred P] :
    MultiExtractor.PartialCandidates (fun s : κ => ∀ a : α, TLA.FinSet.mem a s = true ↔ P a) where
  find _ := [((Veil.Enumeration.allValues (α := α)).filter fun a => decide (P a)).foldr TLA.FinSet.insert
      TLA.FinSet.empty].filter fun s =>
    (Veil.Enumeration.allValues (α := α)).all fun a => TLA.FinSet.mem a s == decide (P a)
  find_then s hs a := by
    have h := List.all_eq_true.mp (List.mem_filter.mp hs).2 a (Veil.Enumeration.complete a)
    have h' : TLA.FinSet.mem a s = decide (P a) := by simpa using h
    rw [h']
    exact decide_eq_true_iff

/-- `let s :| ∀ a, a ∈ s → R a`: the sets of values satisfying `R`, each checked. -/
instance (priority := high + 300) finSetSubsetCandidates (R : α → Prop) [DecidablePred R] :
    MultiExtractor.PartialCandidates (fun s : κ => ∀ a : α, TLA.FinSet.mem a s = true → R a) where
  find _ :=
    (((Veil.Enumeration.allValues (α := α)).filter fun a => decide (R a)).sublists.map
      fun l => l.foldr TLA.FinSet.insert TLA.FinSet.empty).filter
      fun s => (Veil.Enumeration.allValues (α := α)).all fun a => !TLA.FinSet.mem a s || decide (R a)
  find_then s hs a ha := by
    have h := List.all_eq_true.mp (List.mem_filter.mp hs).2 a (Veil.Enumeration.complete a)
    simpa [ha] using h

end FinSetChoices

/-! ### Theories -/

abbrev ConfiguredTheory (np nt nv : Nat) : Type :=
  Theory (Fin np) (OrdList (Fin np)) (Fin nt) (Fin nv) (Ck np nt) (OrdList (Ck np nt))
    (Prf np nt nv) (OrdList (Prf np nt nv)) (VC np nt nv) (OrdList (VC np nt nv))
    (PP np nt nv) (OrdList (PP np nt nv)) (NV np nt nv) (OrdList (NV np nt nv))

/-- `np` replicas 0..np-1 (`allR` all of them, `f` = F), `byz` the Byzantine ones and `ckpts` the
checkpoint sequence numbers (sets as literal sorted lists, so that `decide` evaluates the
assumptions), Tstamps = 1..nt-1 and Views = 0..nv-1; the records are the structures. -/
abbrev theoryOf (np nt nv : Nat) [NeZero np] [NeZero nt] [NeZero nv] (allR byz : OrdList (Fin np))
    (f : Int) (ckpts : Fin nt → Bool) : ConfiguredTheory np nt nv :=
  { AllR := allR, ByzR := byz, Checkpoints := ckpts, nN := np, fF := f,
    idx := fun i => (i.val : Int), MaxT := (nt : Int) - 1, numOf := fun n => (n.val : Int),
    MaxView := (nv : Int) - 1, viewOf := fun v => (v.val : Int), setUnion := TSet.union,
    mkCk := Ck.mk, ckN := Ck.n, ckD := Ck.d, ckI := Ck.i,
    mkPrf := Prf.mk, prfV := Prf.v, prfP := Prf.p, prfN := Prf.n, prfD := Prf.d, prfS := Prf.s,
    mkVC := VC.mk, vcV := VC.v, vcN := VC.n, vcC := VC.c, vcP := VC.p, vcI := VC.i,
    mkPP := PP.mk, ppV := PP.v, ppP := PP.p, ppN := PP.n, ppD := PP.d,
    mkNV := NV.mk, nvV := NV.v, nvVC := NV.vc, nvO := NV.o, nvP := NV.p }

/-- reference/tlc/MC_n1b0t2c1.cfg: R = {0} (F = 0), ByzR = {}, Checkpoints = {1}, Tstamps = 1..2,
Views = 0..1. -/
abbrev n1b0t2c1Theory : ConfiguredTheory 1 3 2 :=
  theoryOf 1 3 2 ⟨[0], by decide⟩ ⟨[], by decide⟩ 0 (fun n => decide (n = 1))
/-- MC_n4b0t1c1.cfg: R = {0, 1, 2, 3} (F = 1), ByzR = {}, Checkpoints = {1}, Tstamps = 1..1,
Views = 0..1. -/
abbrev n4b0t1c1Theory : ConfiguredTheory 4 2 2 :=
  theoryOf 4 2 2 ⟨[0, 1, 2, 3], by decide⟩ ⟨[], by decide⟩ 1 (fun n => decide (n = 1))
/-- MC_n4b1t1c1.cfg: R = {0, 1, 2, 3} (F = 1), ByzR = {1}, Checkpoints = {1}, Tstamps = 1..1,
Views = 0..1. -/
abbrev n4b1t1c1Theory : ConfiguredTheory 4 2 2 :=
  theoryOf 4 2 2 ⟨[0, 1, 2, 3], by decide⟩ ⟨[1], by decide⟩ 1 (fun n => decide (n = 1))

-- The finite-set laws of Pbft.lean hold for every `OrdList (Fin n)`.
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

/-- Sets of records with the same members are equal. -/
theorem record_set_extensional {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    (a b : OrdList α) (h : ∀ x : α, FinSet.mem x a = FinSet.mem x b) : a = b :=
  (TLA.FinSet.ofLawfulTSet_lawful (α := α) (κ := OrdList α)).ext a b h

/-- The value of `Fin m` reaches every integer of `0 .. m - 1`. -/
theorem val_onto (m : Nat) (x : Int) (h1 : 0 ≤ x) (h2 : x ≤ (m : Int) - 1) :
    ∃ i : Fin m, (i.val : Int) = x :=
  ⟨⟨x.toNat, by omega⟩, by simp only; omega⟩

end Executable

abbrev ConfiguredAssumptions (np nt nv : Nat) [NeZero np] [NeZero nt] [NeZero nv]
    (th : ConfiguredTheory np nt nv) : Prop :=
  Assumptions (ρ := ConfiguredTheory np nt nv) (Fin np) (OrdList (Fin np)) (Fin nt) (Fin nv)
    (Ck np nt) (OrdList (Ck np nt)) (Prf np nt nv) (OrdList (Prf np nt nv)) (VC np nt nv)
    (OrdList (VC np nt nv)) (PP np nt nv) (OrdList (PP np nt nv)) (NV np nt nv) (OrdList (NV np nt nv)) th

theorem n1b0t2c1Assumptions : ConfiguredAssumptions 1 3 2 n1b0t2c1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.val_onto 3, by decide, by decide, by decide, Executable.val_onto 2, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.record_set_extensional, Executable.record_set_extensional,
   Executable.record_set_extensional,
   fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
   fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
   fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 1 3 2 n1b0t2c1Theory) :=
  ⟨n1b0t2c1Assumptions⟩

theorem n4b0t1c1Assumptions : ConfiguredAssumptions 4 2 2 n4b0t1c1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.val_onto 2, by decide, by decide, by decide, Executable.val_onto 2, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.record_set_extensional, Executable.record_set_extensional,
   Executable.record_set_extensional,
   fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
   fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
   fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 2 n4b0t1c1Theory) :=
  ⟨n4b0t1c1Assumptions⟩

theorem n4b1t1c1Assumptions : ConfiguredAssumptions 4 2 2 n4b1t1c1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   Executable.val_onto 2, by decide, by decide, by decide, Executable.val_onto 2, by decide,
   Executable.set_extensional, Executable.set_inter, Executable.set_union,
   Executable.set_card_nonneg, Executable.set_card_zero, Executable.set_card_union,
   Executable.set_card_subset, Executable.record_set_extensional, Executable.record_set_extensional,
   Executable.record_set_extensional,
   fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl,
   fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
   fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 2 n4b1t1c1Theory) :=
  ⟨n4b1t1c1Assumptions⟩

/-- The sorts of an instance with `np` replicas, `nt` values of `num` and `nv` views. -/
abbrev configuredSorts (np nt nv : Nat) : Instantiation :=
  { replica := Fin np, replicaSet := OrdList (Fin np), num := Fin nt, vw := Fin nv,
    ckMsg := Ck np nt, ckSet := OrdList (Ck np nt), prf := Prf np nt nv, prfSet := OrdList (Prf np nt nv),
    vcMsg := VC np nt nv, vcSet := OrdList (VC np nt nv), ppMsg := PP np nt nv,
    ppSet := OrdList (PP np nt nv), nvMsg := NV np nt nv, nvSet := OrdList (NV np nt nv) }
abbrev n1t2v2Sorts : Instantiation := configuredSorts 1 3 2
abbrev n4t1v2Sorts : Instantiation := configuredSorts 4 2 2

/-- The record sorts of each instance, for the cfg's `ref`s. -/
abbrev CkN1 := Ck 1 3
abbrev PrfN1 := Prf 1 3 2
abbrev VCN1 := VC 1 3 2
abbrev PPN1 := PP 1 3 2
abbrev NVN1 := NV 1 3 2
abbrev CkN4 := Ck 4 2
abbrev PrfN4 := Prf 4 2 2
abbrev VCN4 := VC 4 2 2
abbrev PPN4 := PP 4 2 2
abbrev NVN4 := NV 4 2 2
