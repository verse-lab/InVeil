import Mathlib.Data.Finmap

/-!
# TLA+ functions with a changing domain, first-order

`FinMap α β μ`: finite maps from `α` to `β` as a sort `μ`, i.e. TLA+ functions
whose `DOMAIN` changes, with the operations a protocol observes:
`DOMAIN` membership (`has`), application (`lookup`), `f @@ (k :> v)` /
`[f EXCEPT ![k] = v]` (`put`), removing a key (`erase`), and the empty map.

Like `TLA.FinSet` and `TLA.TSeq`, the class is vocabulary only. A model states
the laws it uses as its own `assumption`s. `LawfulFinMap` holds the laws; models do not instantiate it. It is
proved for Mathlib's `Finmap` (`finmapLawful`), which witnesses use.

`lookup m k` is fixed by the laws only for `k` in the domain, as TLA+'s `f[k]`;
`Finmap`'s instance returns `default` elsewhere. Operations a model needs beyond
these (a projection of a record value, a bulk update, the domain as a set) stay
model functions with their own laws.
-/

namespace TLA

/-- TLA+ functions with a changing domain (see the module doc). -/
class FinMap (α : outParam Type) (β : outParam Type) (μ : Type) where
  empty : μ
  has : α → μ → Bool
  lookup : μ → α → β
  put : μ → α → β → μ
  erase : μ → α → μ

/-- The laws of TLA+'s functions for `FinMap`'s operations (see the module doc). -/
class LawfulFinMap (α : outParam Type) (β : outParam Type) (μ : Type) [FinMap α β μ] : Prop where
  /-- Maps with the same domain and the same values on it are equal. -/
  ext : ∀ a b : μ, (∀ k, FinMap.has k a = FinMap.has k b) →
    (∀ k, FinMap.has k a → FinMap.lookup a k = FinMap.lookup b k) → a = b
  has_empty : ∀ k, ¬ FinMap.has k (FinMap.empty : μ)
  has_put : ∀ (m : μ) k k' v, FinMap.has k (FinMap.put m k' v) ↔ k = k' ∨ FinMap.has k m
  lookup_put_self : ∀ (m : μ) k v, FinMap.lookup (FinMap.put m k v) k = v
  lookup_put_other : ∀ (m : μ) k k' v, k ≠ k' → FinMap.lookup (FinMap.put m k' v) k = FinMap.lookup m k
  has_erase : ∀ (m : μ) k k', FinMap.has k (FinMap.erase m k') ↔ k ≠ k' ∧ FinMap.has k m
  lookup_erase_other : ∀ (m : μ) k k', k ≠ k' → FinMap.lookup (FinMap.erase m k') k = FinMap.lookup m k

section
variable {α β : Type} [DecidableEq α] [Inhabited β]

/-- Mathlib's `Finmap` is a `FinMap`: `f[k]` is the stored value, `default` outside the domain. -/
instance finmapFinMap : FinMap α β (Finmap (fun _ : α => β)) where
  empty := ∅
  has k m := decide (k ∈ m)
  lookup m k := (m.lookup k).getD default
  put m k v := m.insert k v
  erase m k := m.erase k

@[simp] theorem finmap_empty : (FinMap.empty : Finmap (fun _ : α => β)) = ∅ := rfl
@[simp] theorem finmap_has (k : α) (m : Finmap (fun _ : α => β)) : FinMap.has k m = decide (k ∈ m) := rfl
@[simp] theorem finmap_lookup (m : Finmap (fun _ : α => β)) (k : α) :
    FinMap.lookup m k = (m.lookup k).getD default := rfl
@[simp] theorem finmap_put (m : Finmap (fun _ : α => β)) (k : α) (v : β) :
    FinMap.put m k v = m.insert k v := rfl
@[simp] theorem finmap_erase (m : Finmap (fun _ : α => β)) (k : α) : FinMap.erase m k = m.erase k := rfl

/-- `Finmap`'s operations satisfy the laws. -/
instance finmapLawful : LawfulFinMap α β (Finmap (fun _ : α => β)) where
  ext a b hdom hval := by
    apply Finmap.ext_lookup
    intro k
    have hd := hdom k
    simp only [finmap_has, decide_eq_decide] at hd
    by_cases hk : k ∈ a
    · have hv := hval k (by simpa using hk)
      simp only [finmap_lookup] at hv
      obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hk)
      obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (hd.mp hk))
      rw [hva, hvb] at hv ⊢
      simp only [Option.getD_some] at hv
      rw [hv]
    · rw [Finmap.lookup_eq_none.mpr hk, Finmap.lookup_eq_none.mpr (fun h => hk (hd.mpr h))]
  has_empty k := by simp [Finmap.notMem_empty]
  has_put m k k' v := by simp [Finmap.mem_insert]
  lookup_put_self m k v := by simp [Finmap.lookup_insert]
  lookup_put_other m k k' v h := by simp [Finmap.lookup_insert_of_ne _ h]
  has_erase m k k' := by simp [Finmap.mem_erase]
  lookup_erase_other m k k' h := by simp [Finmap.lookup_erase_ne h]

end

end TLA
