/-! Decision procedures that let the finite search evaluate the finite clauses. They add no
state, transition or assumption. Each instance decides one quantifier shape over the stored
messages of a bag by the bag's own complete enumeration (`TLA.BagMembership.enumerate`), and
proves the equivalence. -/
namespace GivenFiniteChecks

section Bags
variable {α κ : Type} [TLA.BagMembership α κ]

/-- The members of `b`, from its complete enumeration. -/
def stored (b : κ) : List α := (TLA.BagMembership.enumerate b).allValues.map Subtype.val

theorem mem_stored (b : κ) (m : α) : m ∈ stored b ↔ TLA.BagMembership.contains m b = true := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact x.property
  · intro h
    exact List.mem_map.mpr ⟨⟨m, h⟩, (TLA.BagMembership.enumerate b).complete _, rfl⟩

/-- `∀ m, m ∈ b → P m`. -/
instance (priority := high + 400) bagForall (b : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ m, TLA.BagMembership.contains m b = true → P m) :=
  decidable_of_iff (∀ m ∈ stored b, P m) (by simp only [mem_stored])

/-- `∀ m, (m ∈ b ∨ m ∈ b') → P m`. -/
instance (priority := high + 400) bagForall₂ (b b' : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ m, (TLA.BagMembership.contains m b = true ∨ TLA.BagMembership.contains m b' = true) → P m) :=
  decidable_of_iff ((∀ m ∈ stored b, P m) ∧ (∀ m ∈ stored b', P m)) (by
    simp only [mem_stored]
    constructor
    · rintro ⟨h, h'⟩ m (hm | hm)
      · exact h m hm
      · exact h' m hm
    · intro h
      exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩)

/-- `∃ m, m ∈ b ∧ P m`. -/
instance (priority := high + 400) bagExists (b : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ m, TLA.BagMembership.contains m b = true ∧ P m) :=
  decidable_of_iff (∃ m ∈ stored b, P m) (by simp only [mem_stored])

/-- `∃ m, (m ∈ b ∨ m ∈ b') ∧ P m`. -/
instance (priority := high + 400) bagExists₂ (b b' : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ m, (TLA.BagMembership.contains m b = true ∨ TLA.BagMembership.contains m b' = true) ∧ P m) :=
  decidable_of_iff ((∃ m ∈ stored b, P m) ∨ (∃ m ∈ stored b', P m)) (by
    simp only [mem_stored]
    constructor
    · rintro (⟨m, hm, hp⟩ | ⟨m, hm, hp⟩)
      · exact ⟨m, Or.inl hm, hp⟩
      · exact ⟨m, Or.inr hm, hp⟩
    · rintro ⟨m, hm | hm, hp⟩
      · exact Or.inl ⟨m, hm, hp⟩
      · exact Or.inr ⟨m, hm, hp⟩)
end Bags

section StoredSets

/-- `∃ x, x ∈ s ∧ p x` for a stored set (a history), as the package's `storedSetForall` decides `∀`. -/
instance (priority := high + 400) storedSetExists {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    [DecidableEq α] (s : OrdList α) (p : α → Prop) [DecidablePred p] :
    Decidable (∃ x, @TLA.FinSet.mem α (OrdList α) TLA.FinSet.ofLawfulTSet x s = true ∧ p x) :=
  decidable_of_iff (∃ x ∈ s.val, p x) (by
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, (TSet.toList_contains_iff x s).mpr hx, hp⟩
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, (TSet.toList_contains_iff x s).mp hx, hp⟩)
end StoredSets

end GivenFiniteChecks
open GivenFiniteChecks

