import Veil.Frontend.Std
import VeilRefinement.TLA

/-!
# Set and multiset laws assumed by the models

`instantiate s : TSet α κ` makes the set implementation a module parameter,
so `#check_invariants` checks a model against every instance of the class.
Veil's `TSet` class (`Veil/Frontend/Std.lean`) fixes `count` only for
`empty`, `insert` and `remove`. It says nothing about the members of `filter`
or `intersection`, and it has no extensionality. The `count` laws of
`TMultiset` are commented out. An instance that breaks these laws is still an
instance, and on it TLA+'s `Cardinality`, set equality and bag arithmetic
would mean something else. The models whose properties depend on these laws
therefore state them as `assumption`s.

This file checks, against the pinned Veil, that those assumptions are
faithful (the laws `TLA.LawfulTSet` and `TLA.LawfulTMultiset` in
`VeilRefinement/TLA` share are proved there, once):

1. Every assumed law holds for each concrete instance Veil provides:
   `instTSetOrdList`, `instTSetOrdArray`, `instTSetExtTreeSet`, and
   `instTMultiSetWithExtTreeMap` (`instTMultisetForFin` is a special case of
   it). So the assumptions rule out no implementation a model can run on.
2. The laws give the TLA+ meaning. `count` is the number of distinct members,
   which is `Cardinality`. Folding `insert` or `remove` over a list adds or
   subtracts that list's multiplicities, which is TLA+'s bag `(+)` and `(-)`.

Check it from this directory with `lake env lean StdLaws.lean`. It must finish without
errors, and no `#print axioms` line may list `sorryAx`. Rerun it after moving
Veil to another commit.

| Law here | Assumption in the model |
| --- | --- |
| `toList_nodup` | `sSet_toList_nodup` (etcd_raft, HashicorpRaft) |
| `count_eq_length` | `sSet_count_lawful` (etcd_raft, HashicorpRaft) |
| `count_eq_eraseDups_length` | `*_count_lawful` (CCF, DiskStateQueue, PirateShip) |
| `filter_contains` | `*_filter_lawful` (CCF, etcd_raft, HashicorpRaft, PirateShip) |
| `intersection_contains` | `sSet_inter_lawful` (CCF) |
| `ext` | `sSet_ext` (HashicorpRaft), `sSet_ext_lawful` (CCF) |
| `TMultisetLaws` | `mBag_*` (etcd_raft, HashicorpRaft; `toList_count` in etcd_raft only) |
-/

open Std

set_option linter.unusedSectionVars false

namespace TLAPSBench.StdLaws

/-- The `TSet` laws the models assume, beyond the class's own. -/
structure TSetLaws (α κ : Type) [DecidableEq α] [TSet α κ] : Prop where
  toList_nodup : ∀ s : κ, (TSet.toList s).Nodup
  count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length
  count_eq_eraseDups_length : ∀ s : κ, TSet.count s = (TSet.toList s).eraseDups.length
  filter_contains : ∀ (s : κ) (p : α → Bool) (x : α),
    TSet.contains x (TSet.filter s p) = (TSet.contains x s && p x)
  intersection_contains : ∀ (a b : κ) (x : α),
    TSet.contains x (TSet.intersection a b) = (TSet.contains x a && TSet.contains x b)
  ext : ∀ a b : κ, (∀ x, TSet.contains x a = TSet.contains x b) → a = b

/-- The `TMultiset` laws the models assume. -/
structure TMultisetLaws (α κ : Type) [DecidableEq α] [TMultiset α κ] : Prop where
  contains_count : ∀ (m : α) (b : κ),
    TMultiset.contains m b = decide (TMultiset.count m b > 0)
  count_insert_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.insert m b) = TMultiset.count m b + 1
  count_insert_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.insert m' b) = TMultiset.count m b
  count_remove_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.remove m b) = TMultiset.count m b - 1
  count_remove_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.remove m' b) = TMultiset.count m b
  toList_count : ∀ (m : α) (b : κ),
    (TMultiset.toList b).count m = TMultiset.count m b

/-! ## List facts -/

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.2 ⟨?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length

theorem eraseDups_of_nodup {α} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => by simp
  | a :: as, h => by
    rw [List.eraseDups_cons]
    have ha : a ∉ as := (List.nodup_cons.1 h).1
    have hf : (as.filter fun b => !b == a) = as := by
      apply List.filter_eq_self.2
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simpa using this
    rw [hf, eraseDups_of_nodup (List.nodup_cons.1 h).2]

/-! ## 1. The laws hold for every concrete instance -/

section Sets
variable {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α] [DecidableEq α]

theorem ordList_laws : TSetLaws α (OrdList α) where
  toList_nodup := TLA.LawfulTSet.toList_nodup
  count_eq_length := TLA.LawfulTSet.count_eq_length
  count_eq_eraseDups_length s := by
    rw [TLA.LawfulTSet.count_eq_length, eraseDups_of_nodup (TLA.LawfulTSet.toList_nodup s)]
  filter_contains s p x := by
    show OrdList.sortedContains x (s.val.filter p) = (OrdList.sortedContains x s.val && p x)
    have hf := OrdList.sorted_filter s.val p s.property
    apply Bool.eq_iff_iff.mpr
    rw [OrdList.sortedContains_iff _ _ hf, Bool.and_eq_true,
      OrdList.sortedContains_iff _ _ s.property, List.mem_filter]
  intersection_contains := TLA.LawfulTSet.intersection_contains
  ext := TLA.LawfulTSet.ext

theorem ordArray_laws : TSetLaws α (OrdArray α) where
  toList_nodup := TLA.LawfulTSet.toList_nodup
  count_eq_length := TLA.LawfulTSet.count_eq_length
  count_eq_eraseDups_length s := by
    rw [TLA.LawfulTSet.count_eq_length, eraseDups_of_nodup (TLA.LawfulTSet.toList_nodup s)]
  filter_contains s p x := by
    show OrdList.sortedContains x (s.val.filter p).toList =
      (OrdList.sortedContains x s.val.toList && p x)
    rw [Array.toList_filter]
    apply Bool.eq_iff_iff.mpr
    rw [OrdList.sortedContains_iff _ _ (OrdList.sorted_filter s.val.toList p s.property),
      Bool.and_eq_true, OrdList.sortedContains_iff _ _ s.property, List.mem_filter]
  intersection_contains := TLA.LawfulTSet.intersection_contains
  ext := TLA.LawfulTSet.ext

theorem extTreeSet_laws : TSetLaws α (ExtTreeSet α) where
  toList_nodup := TLA.LawfulTSet.toList_nodup
  count_eq_length := TLA.LawfulTSet.count_eq_length
  count_eq_eraseDups_length s := by
    rw [TLA.LawfulTSet.count_eq_length, eraseDups_of_nodup (TLA.LawfulTSet.toList_nodup s)]
  filter_contains s p x := by
    show (s.filter p).contains x = (s.contains x && p x)
    apply Bool.eq_iff_iff.mpr
    rw [ExtTreeSet.contains_iff_mem, ← ExtTreeSet.mem_toList, ExtTreeSet.toList_filter,
      List.mem_filter, Bool.and_eq_true, ExtTreeSet.contains_iff_mem, ← ExtTreeSet.mem_toList]
  intersection_contains := TLA.LawfulTSet.intersection_contains
  ext := TLA.LawfulTSet.ext

end Sets

section Multisets
variable {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α] [DecidableEq α]

theorem tmapMultiset_laws : TMultisetLaws α (TMapMultiset α) where
  contains_count m b := by
    have h := TLA.LawfulTMultiset.contains_count (κ := TMapMultiset α) m b
    cases hc : TMultiset.contains m b <;> simp_all
  count_insert_self := TLA.LawfulTMultiset.count_insert_self
  count_insert_other := TLA.LawfulTMultiset.count_insert_other
  count_remove_self := TLA.LawfulTMultiset.count_remove_self
  count_remove_other := TLA.LawfulTMultiset.count_remove_other
  toList_count := TLA.LawfulTMultiset.toList_count

/-- `instTMultisetForFin` is `instTMultiSetWithExtTreeMap` at `Fin n`. -/
example (n : Nat) : TMultisetLaws (Fin n) (TMapMultiset (Fin n)) := tmapMultiset_laws

end Multisets

/-! ## 2. The laws give the TLA+ meaning, for any instance satisfying them -/

section Cardinality
variable {α κ : Type} [DecidableEq α] [TSet α κ]

/-- With `count_eq_eraseDups_length`, `count s` is the length of any
duplicate-free list whose members are exactly those of `s`: TLA+'s
`Cardinality`. -/
theorem count_is_cardinality
    (hc : ∀ s : κ, TSet.count s = (TSet.toList s).eraseDups.length)
    (s : κ) (l : List α) (hl : l.Nodup) (hm : ∀ x, x ∈ l ↔ TSet.contains x s = true) :
    TSet.count s = l.length := by
  rw [hc]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nodup_eraseDups _) hl).2
  intro x
  rw [List.mem_eraseDups, ← TSet.toList_contains_iff, hm]

/-- The two-law form used by the Raft models implies the one-law form. -/
theorem count_eq_eraseDups_length_of
    (hn : ∀ s : κ, (TSet.toList s).Nodup) (hc : ∀ s : κ, TSet.count s = (TSet.toList s).length)
    (s : κ) : TSet.count s = (TSet.toList s).eraseDups.length := by
  rw [hc, eraseDups_of_nodup (hn s)]

/-- `Cardinality({x \in S : p(x)})`. -/
theorem count_filter
    (hn : ∀ s : κ, (TSet.toList s).Nodup) (hc : ∀ s : κ, TSet.count s = (TSet.toList s).length)
    (hf : ∀ (s : κ) (p : α → Bool) (x : α),
      TSet.contains x (TSet.filter s p) = (TSet.contains x s && p x))
    (s : κ) (p : α → Bool) :
    TSet.count (TSet.filter s p) = ((TSet.toList s).filter p).length := by
  rw [hc]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (hn _) ((hn s).filter p)]
  intro x
  rw [← TSet.toList_contains_iff, hf, List.mem_filter, ← TSet.toList_contains_iff,
    Bool.and_eq_true]

/-- With `count_eq_eraseDups_length`, `isEmpty` means "no members". -/
theorem isEmpty_iff_no_members
    (hc : ∀ s : κ, TSet.count s = (TSet.toList s).eraseDups.length) (s : κ) :
    TSet.isEmpty s = true ↔ ∀ x, TSet.contains x s = false := by
  rw [TSet.isEmpty_iff_count_zero, count_is_cardinality hc s _ (nodup_eraseDups (TSet.toList s))
    (fun x => by rw [List.mem_eraseDups, TSet.toList_contains_iff])]
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h x
    cases hx : TSet.contains x s
    · rfl
    · exact absurd (by rw [List.mem_eraseDups, ← TSet.toList_contains_iff]; exact hx) (h x)
  · intro h x hx
    rw [List.mem_eraseDups, ← TSet.toList_contains_iff, h x] at hx
    exact Bool.false_ne_true hx

end Cardinality

section Bags
variable {α κ : Type} [DecidableEq α] [TMultiset α κ]
  (h_ins_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.insert m b) = TMultiset.count m b + 1)
  (h_ins_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.insert m' b) = TMultiset.count m b)
  (h_rem_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.remove m b) = TMultiset.count m b - 1)
  (h_rem_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.remove m' b) = TMultiset.count m b)
  (h_toList : ∀ (m : α) (b : κ), (TMultiset.toList b).count m = TMultiset.count m b)

include h_ins_self h_ins_other in
/-- Bag `(+)`: inserting a list adds its multiplicities. -/
theorem fold_insert_count (m : α) (l : List α) (b : κ) :
    TMultiset.count m (l.foldl (fun acc x => TMultiset.insert x acc) b) =
      TMultiset.count m b + l.count m := by
  induction l generalizing b with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases hx : m = x
    · subst hx; rw [h_ins_self]; simp; omega
    · rw [h_ins_other _ _ _ hx]; simp [Ne.symm hx]

include h_rem_self h_rem_other in
/-- Bag `(-)`: removing a list subtracts its multiplicities, stopping at zero. -/
theorem fold_remove_count (m : α) (l : List α) (b : κ) :
    TMultiset.count m (l.foldl (fun acc x => TMultiset.remove x acc) b) =
      TMultiset.count m b - l.count m := by
  induction l generalizing b with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    by_cases hx : m = x
    · subst hx; rw [h_rem_self]; simp; omega
    · rw [h_rem_other _ _ _ hx]; simp [Ne.symm hx]

include h_ins_self h_ins_other h_rem_self h_rem_other h_toList in
/-- etcd_raft's `Ready(i)`: the records of `pend` selected by `q` move to
`msgs` with their multiplicities, and nothing else changes. -/
theorem move_selected (q : α → Bool) (msgs pend : κ) (m : α) :
    let mine := (TMultiset.toList pend).filter q
    TMultiset.count m (mine.foldl (fun acc x => TMultiset.insert x acc) msgs) =
        TMultiset.count m msgs + (if q m then TMultiset.count m pend else 0) ∧
    TMultiset.count m (mine.foldl (fun acc x => TMultiset.remove x acc) pend) =
        (if q m then 0 else TMultiset.count m pend) := by
  intro mine
  rw [fold_insert_count h_ins_self h_ins_other, fold_remove_count h_rem_self h_rem_other]
  by_cases hq : q m
  · have : mine.count m = TMultiset.count m pend := by
      simp only [mine]; rw [List.count_filter hq, h_toList]
    simp [hq, this]
  · have : mine.count m = 0 := by
      simp only [mine]; rw [List.count_eq_zero, List.mem_filter]; exact fun h => hq h.2
    simp [hq, this]

end Bags

end TLAPSBench.StdLaws

#print axioms TLAPSBench.StdLaws.ordList_laws
#print axioms TLAPSBench.StdLaws.ordArray_laws
#print axioms TLAPSBench.StdLaws.extTreeSet_laws
#print axioms TLAPSBench.StdLaws.tmapMultiset_laws
#print axioms TLAPSBench.StdLaws.count_is_cardinality
#print axioms TLAPSBench.StdLaws.count_filter
#print axioms TLAPSBench.StdLaws.isEmpty_iff_no_members
#print axioms TLAPSBench.StdLaws.move_selected
