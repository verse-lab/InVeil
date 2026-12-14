/-! Decision procedures that let the finite search evaluate the given clauses as written.
They add no state, transition or assumption: each instance decides a quantifier by listing a
finite range it ranges over (a set's members through `TLA.FinSetMembers`, or an integer
interval) and proves the listing complete. -/
namespace GivenFiniteChecks

private theorem enum_mem {α κ : Type} [TLA.FinSet α κ] [m : TLA.FinSetMembers α κ] (s : κ)
    (x : α) (h : TLA.FinSet.mem x s = true) : (⟨x, h⟩ : { x : α // TLA.FinSet.mem x s = true }) ∈
      (m.enumerate s).allValues :=
  (m.enumerate s).complete _

instance setForall {α κ : Type} [TLA.FinSet α κ] [m : TLA.FinSetMembers α κ] (s : κ)
    (p : α → Prop) [DecidablePred p] : Decidable (∀ x : α, TLA.FinSet.mem x s = true → p x) :=
  decidable_of_iff (∀ y ∈ (m.enumerate s).allValues, p y.val)
    ⟨fun h x hx => h ⟨x, hx⟩ (enum_mem s x hx), fun h y _ => h y.val y.property⟩

instance setForall2 {α κ : Type} [TLA.FinSet α κ] [m : TLA.FinSetMembers α κ] (s : κ)
    (p : α → α → Prop) [∀ x y, Decidable (p x y)] :
    Decidable (∀ x y : α, TLA.FinSet.mem x s = true → TLA.FinSet.mem y s = true → p x y) :=
  decidable_of_iff (∀ a ∈ (m.enumerate s).allValues, ∀ b ∈ (m.enumerate s).allValues, p a.val b.val)
    ⟨fun h x y hx hy => h ⟨x, hx⟩ (enum_mem s x hx) ⟨y, hy⟩ (enum_mem s y hy),
     fun h a _ b _ => h a.val b.val a.property b.property⟩

instance setExists {α κ : Type} [TLA.FinSet α κ] [m : TLA.FinSetMembers α κ] (s : κ)
    (p : α → Prop) [DecidablePred p] : Decidable (∃ x : α, TLA.FinSet.mem x s = true ∧ p x) :=
  decidable_of_iff (∃ y ∈ (m.enumerate s).allValues, p y.val)
    ⟨fun ⟨y, _, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, enum_mem s x hx, hp⟩⟩

def indices (lo hi : Int) : List Int :=
  (List.range (hi + 1 - lo).toNat).map fun (j : Nat) => lo + (j : Int)

theorem mem_indices (lo hi i : Int) : i ∈ indices lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [indices, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj
    omega
  · intro h
    exact ⟨(i - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

instance boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → p i) :=
  decidable_of_iff (∀ i ∈ indices lo hi, p i) (by simp [mem_indices, and_imp])

end GivenFiniteChecks
