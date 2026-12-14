import Veil.Frontend.Std

/-!
# TLA+ `Bags`, first-order

Veil's `TMultiset α κ` (`Veil/Frontend/Std.lean`) is a bag of `α` as a sort
`κ`; its laws on `count` are commented out, so on an arbitrary instance a
bag's multiplicities need not follow `insert` and `remove`.

`LawfulTMultiset α κ` adds them, for `instantiate bl : LawfulTMultiset α κ`
beside `instantiate b : TMultiset α κ` in a Veil module: `count m b` is TLA+'s
`CopiesIn(m, b)`, `insert` adds one copy (`b (+) SetToBag({m})`) and `remove`
takes one away (`b (-) SetToBag({m})`). `toList_count` is for hand proofs;
SMT cannot use it. Laws are stated without `decide` or `max`, which SMT
cannot take. Veil's concrete bag (`TMapMultiset`) is lawful.
-/

open Std

namespace TLA

/-- Bag membership and a complete enumeration of its stored members.
The enumeration carries its own proof, so the SMT context sees no list law. -/
class BagMembership (α : outParam Type) (κ : Type) where
  contains : α → κ → Bool
  enumerate (bag : κ) : Veil.Enumeration { x : α // contains x bag = true }

instance {α κ : Type} [TMultiset α κ] : BagMembership α κ where
  contains := TMultiset.contains
  enumerate bag := {
    allValues := (TMultiset.toList bag).attachWith _ fun x hx =>
      (TMultiset.toList_contains_iff x bag).mpr hx
    complete := by simp [TMultiset.toList_contains_iff]
  }

instance {α κ : Type} [BagMembership α κ] (bag : κ) :
    Veil.Enumeration { x : α // BagMembership.contains x bag = true } :=
  BagMembership.enumerate bag

/-- The laws of TLA+'s bags that `TMultiset` leaves out (see the module doc). -/
class LawfulTMultiset (α : outParam Type) (κ : Type) [TMultiset α κ] : Prop where
  contains_count : ∀ (m : α) (b : κ),
    TMultiset.contains m b = true ↔ TMultiset.count m b > 0
  count_insert_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.insert m b) = TMultiset.count m b + 1
  count_insert_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.insert m' b) = TMultiset.count m b
  count_remove_self : ∀ (m : α) (b : κ),
    TMultiset.count m (TMultiset.remove m b) = TMultiset.count m b - 1
  count_remove_other : ∀ (m m' : α) (b : κ), m ≠ m' →
    TMultiset.count m (TMultiset.remove m' b) = TMultiset.count m b
  toList_count : ∀ [DecidableEq α] (m : α) (b : κ),
    (TMultiset.toList b).count m = TMultiset.count m b

section CountedUpdates

variable {α κ : Type} [DecidableEq α] [TMultiset α κ] [LawfulTMultiset α κ]

/-- Insert one occurrence per list entry, including duplicate payloads. -/
def addMessages (b : κ) (messages : List α) : κ :=
  messages.foldl (fun acc m => TMultiset.insert m acc) b

theorem count_addMessages (m : α) (b : κ) (messages : List α) :
    TMultiset.count m (addMessages b messages) = TMultiset.count m b + messages.count m := by
  induction messages generalizing b with
  | nil => simp [addMessages]
  | cons q rest ih =>
    change TMultiset.count m (addMessages (TMultiset.insert q b) rest) =
      TMultiset.count m b + (q :: rest).count m
    rw [ih, List.count_cons]
    by_cases h : m = q
    · subst q
      rw [LawfulTMultiset.count_insert_self]
      simp; omega
    · rw [LawfulTMultiset.count_insert_other _ _ _ h]
      simp [h, Ne.symm h]

theorem count_filtered (p : α → Bool) (m : α) (messages : List α) :
    (messages.filter p).count m = if p m then messages.count m else 0 := by
  by_cases h : p m = true
  · simp [h, List.count_filter h]
  · rw [if_neg h, List.count_eq_zero]
    exact fun hm => h (List.mem_filter.mp hm).2

end CountedUpdates

section Instances
variable {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α]

private theorem tmap_count (m : α) (s : TMapMultiset α) :
    TMultiset.count m s = (match s.val[m]? with | some n => n.succ | none => 0) := rfl

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
private theorem foldl_append_replicate (l : List (α × Nat)) (acc : List α) :
    l.foldl (fun a b => a ++ List.replicate b.2.succ b.1) acc =
      acc ++ l.flatMap (fun b => List.replicate b.2.succ b.1) := by
  induction l generalizing acc with
  | nil => simp
  | cons b t ih => simp [ih, List.append_assoc]

omit [Ord α] [TransOrd α] [LawfulEqOrd α] in
private theorem count_flatMap_zero [DecidableEq α] (m : α) (l : List (α × Nat))
    (h : ∀ b ∈ l, b.1 ≠ m) :
    (l.flatMap (fun b => List.replicate b.2.succ b.1)).count m = 0 := by
  rw [List.count_eq_zero]
  simp only [List.mem_flatMap, List.mem_replicate, not_exists, not_and]
  intro b hb _ heq
  exact h b hb heq.symm

private theorem tmap_toList (s : TMapMultiset α) :
    TMultiset.toList s = s.val.toList.flatMap (fun b => List.replicate b.2.succ b.1) := by
  show s.val.foldl (fun acc elem count => acc ++ List.replicate count.succ elem) [] = _
  rw [ExtTreeMap.foldl_eq_foldl_toList, foldl_append_replicate]
  simp

instance lawfulTMapMultiset : LawfulTMultiset α (TMapMultiset α) where
  contains_count m s := by
    show s.val.contains m = true ↔ _
    rw [tmap_count, ExtTreeMap.contains_eq_isSome_getElem?]
    cases s.val[m]? <;> simp
  count_insert_self m s := by
    show (match (s.val.alter m _)[m]? with | some n => n.succ | none => 0) = _
    rw [ExtTreeMap.getElem?_alter_self, tmap_count]
    cases s.val[m]? <;> rfl
  count_insert_other m m' s h := by
    show (match (s.val.alter m' _)[m]? with | some n => n.succ | none => 0) = _
    rw [ExtTreeMap.getElem?_alter, tmap_count]
    have : ¬ compare m' m = .eq := fun h' => h (LawfulEqOrd.eq_of_compare h').symm
    simp [this]
  count_remove_self m s := by
    show (match (s.val.alter m _)[m]? with | some n => n.succ | none => 0) = _
    rw [ExtTreeMap.getElem?_alter_self, tmap_count]
    rcases s.val[m]? with _ | n
    · rfl
    · cases n <;> simp
  count_remove_other m m' s h := by
    show (match (s.val.alter m' _)[m]? with | some n => n.succ | none => 0) = _
    rw [ExtTreeMap.getElem?_alter, tmap_count]
    have : ¬ compare m' m = .eq := fun h' => h (LawfulEqOrd.eq_of_compare h').symm
    simp [this]
  toList_count m s := by
    rw [tmap_toList, tmap_count]
    rcases hm : s.val[m]? with _ | v
    · apply count_flatMap_zero
      intro b hb heq
      have : s.val[b.1]? = some b.2 := ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hb
      rw [heq, hm] at this
      cases this
    · have hmem : (m, v) ∈ s.val.toList := ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hm
      obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem
      have hd := ExtTreeMap.distinct_keys_toList (t := s.val)
      rw [hl, List.pairwise_append, List.pairwise_cons] at hd
      obtain ⟨_, ⟨h₂, _⟩, h₁⟩ := hd
      rw [hl, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append,
        count_flatMap_zero m l₁, count_flatMap_zero m l₂, List.count_replicate_self]
      · simp
      · intro b hb heq
        exact h₂ b hb (by rw [← heq]; exact ReflCmp.compare_self)
      · intro b hb heq
        exact h₁ b hb (m, v) (by simp) (by rw [heq]; exact ReflCmp.compare_self)

end Instances

end TLA
