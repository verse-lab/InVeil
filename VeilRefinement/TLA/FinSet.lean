import Mathlib.Data.Finset.Card

/-!
# TLA+ finite sets of an abstract sort, first-order

`FinSet α κ`: finite sets of `α` as a sort `κ`, with membership, `{}`,
`S \cup {x}`, `S \ {x}`, `S \cap T`, `S \cup T`, `S \ T` and `Cardinality`
(an `Int`), and the
laws that fix them as TLA+ does (`LawfulFinSet`), for `instantiate s : TLA.FinSet α κ`
in a Veil model, which states the laws it uses as its own `assumption`s.
SMT sees
an uninterpreted sort, functions and the model's laws; with
`prove_on_instantiation { κ := Finset α }` a hand proof sees Mathlib's
`Finset` (`finsetFinSet` below), whose lemmas apply.

Unlike Veil's `TSet` (and `TLA.LawfulTSet`), it needs only `DecidableEq α`,
so it fits a model's abstract sorts, and it has no `List`- or
predicate-valued operation, which SMT cannot take. Every law is first-order.
-/

namespace TLA

/-- TLA+ finite sets of `α` (see the module doc). -/
class FinSet (α : outParam Type) (κ : Type) where
  mem : α → κ → Bool
  empty : κ
  insert : α → κ → κ
  remove : α → κ → κ
  inter : κ → κ → κ
  union : κ → κ → κ
  diff : κ → κ → κ
  card : κ → Int

/-- The laws of TLA+'s finite sets for `FinSet`'s operations. A model does not
instantiate it: it states the laws it uses as its own `assumption`s, so the
SMT query keeps the model's form (see the module doc); `LawfulFinSet` proves
them for an instance (`finsetLawful`), as a model's witness needs. -/
class LawfulFinSet (α : outParam Type) (κ : Type) [FinSet α κ] : Prop where
  /-- Sets with the same members are equal. -/
  ext : ∀ a b : κ, (∀ x, FinSet.mem x a = FinSet.mem x b) → a = b
  mem_empty : ∀ x, ¬ FinSet.mem x (FinSet.empty : κ)
  mem_insert : ∀ x y (s : κ), FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
  mem_remove : ∀ x y (s : κ), FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s
  mem_inter : ∀ x (a b : κ), FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
  mem_union : ∀ x (a b : κ), FinSet.mem x (FinSet.union a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
  mem_diff : ∀ x (a b : κ), FinSet.mem x (FinSet.diff a b) ↔ FinSet.mem x a ∧ ¬ FinSet.mem x b
  card_nonneg : ∀ s : κ, 0 ≤ FinSet.card s
  card_empty : FinSet.card (FinSet.empty : κ) = 0
  card_insert : ∀ x (s : κ), FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
  card_remove : ∀ x (s : κ), FinSet.card (FinSet.remove x s) = FinSet.card s - if FinSet.mem x s then 1 else 0
  /-- `Cardinality(S \cup T) + Cardinality(S \cap T) = Cardinality(S) + Cardinality(T)`. -/
  card_union : ∀ a b : κ,
    FinSet.card (FinSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
  /-- `Cardinality(S \ T) + Cardinality(S \cap T) = Cardinality(S)`. -/
  card_diff : ∀ a b : κ, FinSet.card (FinSet.diff a b) + FinSet.card (FinSet.inter a b) = FinSet.card a
  /-- `S \subseteq T => Cardinality(S) <= Cardinality(T)`. -/
  card_le_of_subset : ∀ a b : κ, (∀ x, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b

/-- Mathlib's `Finset α` is a `FinSet`: `Cardinality` is `Finset.card`. -/
instance finsetFinSet {α : Type} [DecidableEq α] : FinSet α (Finset α) where
  mem x s := decide (x ∈ s)
  empty := ∅
  insert x s := Insert.insert x s
  remove x s := s.erase x
  inter a b := a ∩ b
  union a b := a ∪ b
  diff a b := a \ b
  card s := (s.card : Int)

section
variable {α : Type} [DecidableEq α]
@[simp] theorem finset_mem (x : α) (s : Finset α) : FinSet.mem x s = decide (x ∈ s) := rfl
@[simp] theorem finset_empty : (FinSet.empty : Finset α) = ∅ := rfl
@[simp] theorem finset_insert (x : α) (s : Finset α) : FinSet.insert x s = Insert.insert x s := rfl
@[simp] theorem finset_remove (x : α) (s : Finset α) : FinSet.remove x s = s.erase x := rfl
@[simp] theorem finset_inter (a b : Finset α) : FinSet.inter a b = a ∩ b := rfl
@[simp] theorem finset_union (a b : Finset α) : FinSet.union a b = a ∪ b := rfl
@[simp] theorem finset_diff (a b : Finset α) : FinSet.diff a b = a \ b := rfl
@[simp] theorem finset_card (s : Finset α) : FinSet.card s = (s.card : Int) := rfl
end

/-- `Finset`'s operations satisfy the laws. -/
instance finsetLawful {α : Type} [DecidableEq α] : LawfulFinSet α (Finset α) where
  ext a b h := by
    ext x
    have := h x
    simpa using this
  mem_empty x := by simp
  mem_insert x y s := by simp
  mem_remove x y s := by simp
  mem_inter x a b := by simp
  mem_union x a b := by simp
  mem_diff x a b := by simp
  card_nonneg s := by simp
  card_empty := by simp
  card_insert x s := by
    by_cases h : x ∈ s
    · simp [h]
    · simp [h, Finset.card_insert_of_notMem h]
  card_remove x s := by
    by_cases h : x ∈ s
    · simp [h, Finset.card_erase_of_mem h]
      have := Finset.card_pos.mpr ⟨x, h⟩
      omega
    · simp [h]
  card_union a b := by
    simp only [finset_card, finset_union, finset_inter]
    exact_mod_cast Finset.card_union_add_card_inter a b
  card_diff a b := by
    simp only [finset_card, finset_diff, finset_inter]
    exact_mod_cast Finset.card_sdiff_add_card_inter a b
  card_le_of_subset a b h := by
    simp only [finset_card, finset_mem, decide_eq_true_eq] at h ⊢
    exact_mod_cast Finset.card_le_card h

end TLA
