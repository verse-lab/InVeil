import Veil.Frontend.Std

/-!
# TLA+ `FiniteSets`, first-order

Veil's `TSet α κ` (`Veil/Frontend/Std.lean`) is a finite set of `α` as a sort
`κ`, with `count` for TLA+'s `Cardinality`. Its own laws fix `count` only for
`empty`, `insert` and `remove`, say nothing of the members of `filter` or
`intersection`, and have no extensionality, so on an arbitrary instance set
equality and `Cardinality` need not mean what they mean in TLA+.

`filter` (TLA+'s `{x \in S : P(x)}`) has no law here: a law about it
quantifies over the predicate, which SMT cannot take.

`LawfulTSet α κ` adds those laws, and the cardinality laws reasoning about
quorums needs. It is for executable counterparts, whose sets are a `TSet`: a
model's sets are `TLA.FinSet` (`TLA/FinSet.lean`), never an instantiated `TSet`,
and `TLA.FinSet.ofLawfulTSet` (`TLA/FinSetOfTSet.lean`) reads a lawful `TSet`
as one. Its `List`-valued fields (`toList_nodup`, `count_eq_length`) are for
hand proofs and for deriving the others; SMT cannot use them.

`LawfulTSet.ofCore` derives the cardinality laws from the others, once for
every instance, and each of Veil's concrete sets (`OrdList`, `OrdArray`,
`ExtTreeSet`) is one, so the laws exclude no implementation a model runs on.
-/

open Std

namespace TLA

/-- The laws of TLA+'s finite sets that `TSet` leaves out (see the module doc). -/
class LawfulTSet (α : outParam Type) (κ : Type) [TSet α κ] : Prop where
  toList_nodup : ∀ s : κ, (TSet.toList s).Nodup
  count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length
  intersection_contains : ∀ (a b : κ) (x : α),
    TSet.contains x (TSet.intersection a b) = (TSet.contains x a && TSet.contains x b)
  /-- Sets with the same members are equal. -/
  ext : ∀ a b : κ, (∀ x, TSet.contains x a = TSet.contains x b) → a = b
  /-- `Cardinality(S) = 0` exactly for the empty set. -/
  count_eq_zero : ∀ s : κ, TSet.count s = 0 ↔ ∀ x, TSet.contains x s = false
  /-- `S \subseteq T => Cardinality(S) <= Cardinality(T)`. -/
  count_le_of_subset : ∀ a b : κ, (∀ x, TSet.contains x a = true → TSet.contains x b = true) →
    TSet.count a ≤ TSet.count b
  /-- `Cardinality(S \cup T) + Cardinality(S \cap T) = Cardinality(S) + Cardinality(T)`. -/
  count_union_add_count_intersection : ∀ a b : κ,
    TSet.count (TSet.union a b) + TSet.count (TSet.intersection a b) = TSet.count a + TSet.count b
  /-- `Cardinality(S \ T) + Cardinality(S \cap T) = Cardinality(S)`. -/
  count_diff_add_count_intersection : ∀ a b : κ,
    TSet.count (TSet.diff a b) + TSet.count (TSet.intersection a b) = TSet.count a

namespace LawfulTSet

variable {α κ : Type} [TSet α κ]

/-- The number of members of `s` is the length of any list without duplicates
that has exactly its members. -/
theorem count_eq_of_mem_iff
    (nodup : ∀ s : κ, (TSet.toList s).Nodup)
    (count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length)
    (s : κ) (l : List α) (hl : l.Nodup) (h : ∀ x, x ∈ l ↔ TSet.contains x s = true) :
    TSet.count s = l.length := by
  rw [count_eq_length]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nodup s) hl).mpr
  intro x
  rw [h, TSet.toList_contains_iff]

/-- A `LawfulTSet` from the laws other than the cardinality laws, which follow from them. -/
theorem ofCore
    (toList_nodup : ∀ s : κ, (TSet.toList s).Nodup)
    (count_eq_length : ∀ s : κ, TSet.count s = (TSet.toList s).length)
    (intersection_contains : ∀ (a b : κ) (x : α),
      TSet.contains x (TSet.intersection a b) = (TSet.contains x a && TSet.contains x b))
    (ext : ∀ a b : κ, (∀ x, TSet.contains x a = TSet.contains x b) → a = b) :
    LawfulTSet α κ := by
  have mem (s : κ) (x : α) : x ∈ TSet.toList s ↔ TSet.contains x s = true :=
    (TSet.toList_contains_iff x s).symm
  have count_eq := count_eq_of_mem_iff toList_nodup count_eq_length
  -- `a`'s members in `b`, and those not in `b`.
  have inter_count (a b : κ) :
      TSet.count (TSet.intersection a b) = ((TSet.toList a).filter (TSet.contains · b)).length := by
    apply count_eq _ _ ((toList_nodup a).sublist List.filter_sublist)
    intro x
    rw [List.mem_filter, mem, intersection_contains, Bool.and_eq_true]
  have diff_count (a b : κ) :
      TSet.count (TSet.diff a b) =
        ((TSet.toList a).filter (fun x => ¬ TSet.contains x b)).length := by
    apply count_eq _ _ ((toList_nodup a).sublist List.filter_sublist)
    intro x
    rw [List.mem_filter, mem, TSet.contains_diff]
    simp
  have split (a b : κ) :
      TSet.count a = ((TSet.toList a).filter (TSet.contains · b)).length +
        ((TSet.toList a).filter (fun x => ¬ TSet.contains x b)).length := by
    rw [count_eq_length, List.length_eq_countP_add_countP (TSet.contains · b),
      List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact {
    toList_nodup, count_eq_length, intersection_contains, ext
    count_eq_zero := fun s => by
      rw [count_eq_length, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      constructor
      · intro h x
        have := h x
        rw [mem] at this
        simpa using this
      · intro h x hx
        rw [mem, h x] at hx
        cases hx
    count_le_of_subset := fun a b h => by
      rw [count_eq_length, count_eq_length]
      apply (toList_nodup a).length_le_of_subset
      intro x hx
      rw [mem] at hx ⊢
      exact h x hx
    count_union_add_count_intersection := fun a b => by
      -- `a ∪ b` is `b` and `a`'s members not in `b`, without overlap.
      have hu : TSet.count (TSet.union a b) =
          (TSet.toList b ++ (TSet.toList a).filter (fun x => ¬ TSet.contains x b)).length := by
        apply count_eq
        · rw [List.nodup_append]
          refine ⟨toList_nodup b, (toList_nodup a).sublist List.filter_sublist, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rw [List.mem_filter] at hy
          rw [mem] at hx
          simp [hx] at hy
        · intro x
          rw [List.mem_append, List.mem_filter, mem, mem, TSet.contains_union]
          cases TSet.contains x a <;> cases TSet.contains x b <;> simp
      rw [hu, inter_count, List.length_append, split a b]
      rw [count_eq_length b]
      omega
    count_diff_add_count_intersection := fun a b => by
      rw [diff_count, inter_count, split a b]
      omega }

end LawfulTSet

/-! ## Veil's concrete sets are lawful -/

section Instances
variable {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α] [DecidableEq α]

instance lawfulOrdList : LawfulTSet α (OrdList α) :=
  LawfulTSet.ofCore
    (fun s => OrdList.sorted_nodup s.property)
    (fun _ => rfl)
    (fun a b x => OrdList.sortedIntersectNoDup_contains x a.val b.val a.property b.property)
    (fun a b h => by
      apply Subtype.ext
      apply OrdList.sorted_unique a.property b.property
      intro x
      have := h x
      change OrdList.sortedContains x a.val = OrdList.sortedContains x b.val at this
      rw [← OrdList.sortedContains_iff _ _ a.property, ← OrdList.sortedContains_iff _ _ b.property,
        this])

instance lawfulOrdArray : LawfulTSet α (OrdArray α) :=
  LawfulTSet.ofCore
    (fun s => OrdList.sorted_nodup s.property)
    (fun s => by
      show s.val.size = s.val.toList.length
      simp)
    (fun a b x => by
      show OrdList.sortedContains x (OrdArray.ordArrayIntersect a.val b.val).toList =
        (OrdList.sortedContains x a.val.toList && OrdList.sortedContains x b.val.toList)
      rw [OrdArray.ordArrayIntersect_toList]
      exact OrdList.sortedIntersectNoDup_contains x _ _ a.property b.property)
    (fun a b h => by
      apply Subtype.ext
      apply Array.toList_inj.mp
      apply OrdList.sorted_unique a.property b.property
      intro x
      have := h x
      change OrdList.sortedContains x a.val.toList = OrdList.sortedContains x b.val.toList at this
      rw [← OrdList.sortedContains_iff _ _ a.property, ← OrdList.sortedContains_iff _ _ b.property,
        this])

omit [DecidableEq α] in
private theorem extTreeSet_nodup (s : ExtTreeSet α) : s.toList.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (ExtTreeSet.distinct_toList (t := s)).imp (fun h heq => h (by subst heq; simp))

instance lawfulExtTreeSet : LawfulTSet α (ExtTreeSet α) :=
  LawfulTSet.ofCore
    extTreeSet_nodup
    (fun s => by
      show s.size = s.toList.length
      simp)
    (fun a b x => by
      show (a.filter (b.contains ·)).contains x = (a.contains x && b.contains x)
      apply Bool.eq_iff_iff.mpr
      rw [ExtTreeSet.contains_iff_mem, ← ExtTreeSet.mem_toList, ExtTreeSet.toList_filter,
        List.mem_filter, Bool.and_eq_true, ExtTreeSet.contains_iff_mem, ← ExtTreeSet.mem_toList]
      rw [ExtTreeSet.contains_iff_mem, ← ExtTreeSet.mem_toList])
    (fun _ _ h => ExtTreeSet.ext_contains h)

end Instances

end TLA
