import Smt.Reconstruct.Prop.Core

/-! Maps between the ordered lists of constructors on the two sides of step 0. -/

namespace VeilChain

/-- Veil emits a right-associated disjunction of equalities for an enum's completeness axiom,
ending in the equality for the final constructor. This is definitionally the same as `orN`. -/
private theorem mem_of_orN {α : Type u} (xs : List α) (x : α) :
    orN (xs.map (x = ·)) → x ∈ xs := by
  induction xs with
  | nil => simp [orN]
  | cons a xs ih =>
    rw [List.map_cons, orN_cons_append]
    exact fun h => h.elim (fun e => e ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem a (ih h))

structure EnumValues (α : Type u) where
  values : List α
  nodup : values.Nodup
  complete : ∀ x, x ∈ values

/-- View the two fields of Veil's generated enum class as facts about its ordered list. -/
def EnumValues.ofVeil {α : Type u} (values : List α) (distinct : distinctN values)
    (complete : ∀ x, orN (values.map (x = ·))) : EnumValues α where
  values := values
  nodup := (distinctN_pairwise_neq values).mp distinct
  complete := fun x => mem_of_orN values x (complete x)

section
variable {α : Type u} {β : Type v} (cs : EnumValues α) (es : EnumValues β)
  (size_eq : cs.values.length = es.values.length)

/-- Read the target value at the position of the source value. A Veil enum sort supplies classical
equality here, while concrete inductives can use their executable equality. -/
def enumMap [DecidableEq α] (x : α) : β :=
  es.values[cs.values.idxOf x]'(size_eq ▸ List.idxOf_lt_length_of_mem (cs.complete x))

/-- The inverse uses only the target's decidable equality, even when the source sort is abstract. -/
def enumInv [DecidableEq β] (y : β) : α :=
  cs.values[es.values.idxOf y]'(size_eq.symm ▸ List.idxOf_lt_length_of_mem (es.complete y))

theorem enumMap_get [DecidableEq α] (i : Nat) (hi : i < cs.values.length) :
    enumMap cs es size_eq cs.values[i] = es.values[i]'(size_eq ▸ hi) := by
  unfold enumMap
  simp only [cs.nodup.idxOf_getElem]

theorem enumInv_get [DecidableEq β] (i : Nat) (hi : i < es.values.length) :
    enumInv cs es size_eq es.values[i] = cs.values[i]'(size_eq.symm ▸ hi) := by
  unfold enumInv
  simp only [es.nodup.idxOf_getElem]

variable [DecidableEq α] [DecidableEq β]

theorem enumInv_enumMap (x : α) : enumInv cs es size_eq (enumMap cs es size_eq x) = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (cs.complete x)
  rw [enumMap_get, enumInv_get]

theorem enumMap_enumInv (y : β) : enumMap cs es size_eq (enumInv cs es size_eq y) = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (es.complete y)
  rw [enumInv_get, enumMap_get]

end

theorem eq_iff_of_leftInverse {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (gf : ∀ x, g (f x) = x) (a b : α) : f a = f b ↔ a = b := by
  constructor
  · intro h
    simpa only [gf] using congrArg g h
  · exact congrArg f

theorem eq_iff_of_image {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (gf : ∀ x, g (f x) = x) {b : α} {y : β} (image : f b = y) (a : α) :
    f a = y ↔ a = b :=
  image ▸ eq_iff_of_leftInverse gf a b

theorem eq_iff_of_inverses {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (x : α) (y : β) :
    f x = y ↔ x = g y :=
  ⟨fun h => (gf x).symm.trans (congrArg g h), fun h => (congrArg f h).trans (fg y)⟩

theorem eq_iff_of_inverses_symm {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) (x : α) (y : β) :
    y = f x ↔ g y = x :=
  (eq_comm.trans (eq_iff_of_inverses gf fg x y)).trans eq_comm

theorem map_ite {α : Type u} {β : Type v} (f : α → β) (c : Prop) {_ : Decidable c}
    (a b : α) : f (if c then a else b) = if c then f a else f b := by
  split <;> rfl

theorem forall_of_rightInverse {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (fg : ∀ y, f (g y) = y) (p : β → Prop) :
    (∀ y, p y) ↔ ∀ x, p (f x) :=
  ⟨fun h x => h (f x), fun h y => fg y ▸ h (g y)⟩

theorem exists_of_rightInverse {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (fg : ∀ y, f (g y) = y) (p : β → Prop) :
    (∃ y, p y) ↔ ∃ x, p (f x) :=
  ⟨fun ⟨y, h⟩ => ⟨g y, (fg y).symm ▸ h⟩, fun ⟨x, h⟩ => ⟨f x, h⟩⟩

theorem list_map_inv {α : Type u} {β : Type v} {f : α → β} {g : β → α}
    (gf : ∀ x, g (f x) = x) (xs : List α) : (xs.map f).map g = xs := by
  simp only [List.map_map, Function.comp_def, gf, List.map_id_fun', id_eq]

end VeilChain
