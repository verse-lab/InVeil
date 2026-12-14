import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FiniteSets

/-!
# A lawful `TSet` is a `TLA.FinSet`

`FinSet.ofLawfulTSet`: Veil's `TSet` with `TLA.LawfulTSet` (so `OrdList`,
`OrdArray`, `ExtTreeSet`) gives `TLA.FinSet` with its own operations:
membership `contains`, `empty`, `insert`, `remove`, `intersection`, `union`, `diff` and
`Cardinality` the `count`, as an `Int`. A model whose sets are an abstract
`FinSet` sort can so be read on an executable counterpart whose sets are a
`TSet`, e.g. by a port map's `instance : FinSet α κ := FinSet.ofLawfulTSet`.

A `def`, not an instance: a global `TSet → FinSet` instance would be tried
for every `FinSet` goal. This file is apart from `FinSet.lean` (which must
not import Veil) and `FiniteSets.lean` (which must not import Mathlib).
-/

namespace TLA

/-- `TLA.FinSet` from a lawful `TSet`, with the set's own operations. -/
@[reducible] def FinSet.ofLawfulTSet {α κ : Type} [TSet α κ] [LawfulTSet α κ] : FinSet α κ where
  mem x s := TSet.contains x s
  empty := TSet.empty
  insert x s := TSet.insert x s
  remove x s := TSet.remove x s
  inter a b := TSet.intersection a b
  union a b := TSet.union a b
  diff a b := TSet.diff a b
  card s := (TSet.count s : Int)

section
variable {α κ : Type} [TSet α κ] [LawfulTSet α κ]
attribute [local instance] FinSet.ofLawfulTSet
private theorem t_mem (x : α) (s : κ) : FinSet.mem x s = TSet.contains x s := rfl
private theorem t_empty : (FinSet.empty : κ) = TSet.empty := rfl
private theorem t_insert (x : α) (s : κ) : FinSet.insert x s = TSet.insert x s := rfl
private theorem t_remove (x : α) (s : κ) : FinSet.remove x s = TSet.remove x s := rfl
private theorem t_inter (a b : κ) : FinSet.inter a b = TSet.intersection a b := rfl
private theorem t_union (a b : κ) : FinSet.union a b = TSet.union a b := rfl
private theorem t_diff (a b : κ) : FinSet.diff a b = TSet.diff a b := rfl
private theorem t_card (s : κ) : FinSet.card s = (TSet.count s : Int) := rfl

/-- `FinSet.ofLawfulTSet`'s operations satisfy the laws. -/
theorem FinSet.ofLawfulTSet_lawful : @LawfulFinSet α κ FinSet.ofLawfulTSet := by
  refine {
  ext a b h := LawfulTSet.ext a b (by simpa only [t_mem] using h)
  mem_empty x := by simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]; simp [TSet.empty_contains]
  mem_insert x y s := by
    simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]
    by_cases h : x = y
    · subst h; simp [TSet.contains_insert_self]
    · simp [TSet.contains_insert_other x y s h, h]
  mem_remove x y s := by
    simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]
    by_cases h : x = y
    · subst h; simp [TSet.contains_remove_self]
    · simp [TSet.contains_remove_other x y s h, h]
  mem_inter x a b := by simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]; simp [LawfulTSet.intersection_contains]
  mem_union x a b := by simp only [t_mem, t_union]; simp [TSet.contains_union]
  mem_diff x a b := by simp only [t_mem, t_diff]; simp [TSet.contains_diff]
  card_nonneg s := by simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]; exact Int.natCast_nonneg _
  card_empty := by simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]; simp [TSet.empty_count]
  card_insert x s := by
    simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]
    rw [TSet.count_insert]
    split <;> simp_all
  card_remove x s := by
    simp only [t_mem, t_empty, t_insert, t_remove, t_inter, t_card]
    show ((TSet.count (TSet.remove x s) : Nat) : Int) =
      (TSet.count s : Int) - if TSet.contains x s = true then 1 else 0
    rw [TSet.count_remove]
    by_cases h : TSet.contains x s = true
    · have : TSet.count s ≠ 0 := fun h0 => by
        have := (LawfulTSet.count_eq_zero s).mp h0 x
        simp_all
      simp only [h, ↓reduceIte]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega
  card_union a b := by
    simp only [t_card, t_union, t_inter]
    exact_mod_cast LawfulTSet.count_union_add_count_intersection a b
  card_diff a b := by
    simp only [t_card, t_diff, t_inter]
    exact_mod_cast LawfulTSet.count_diff_add_count_intersection a b
  card_le_of_subset a b h := by
    simp only [t_card, t_mem] at h ⊢
    exact_mod_cast LawfulTSet.count_le_of_subset a b h }

end

end TLA
