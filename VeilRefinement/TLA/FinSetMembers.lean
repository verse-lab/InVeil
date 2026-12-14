import VeilRefinement.TLA.FinSetOfTSet

/-!
# Picking a member of a `TLA.FinSet`

`TLA.FinSet` has membership but no way to list a set's members, so the
executable search cannot run a pick such as `let v :| FinSet.mem v s` when
the element sort cannot be enumerated (`Int`, or records holding one).
`FinSetMembers α κ` lists them: a model that picks from such a set adds
`instantiate m : TLA.FinSetMembers α κ` beside its `TLA.FinSet`, and writes
the pick as `let v :| FinSet.mem v s`.

It is a class of its own so that `TLA.FinSet` stays first-order. Its one
field is an enumeration with its own completeness proof, which states no law
to SMT; a model that only tests membership does not instantiate it.

Instances:
- `FinSetMembers.ofLawfulTSet`: an executable counterpart whose sets are a
  `TSet` read through `TLA.FinSet.ofLawfulTSet` lists them by `TSet.toList`.
  A `def`, as `FinSet.ofLawfulTSet` is.
- `Finset α`: for `prove_on_instantiation { κ := Finset α }`; noncomputable,
  for proofs only.
-/

namespace TLA

/-- A complete enumeration of each set's members (see the module doc). -/
class FinSetMembers (α : outParam Type) (κ : Type) [FinSet α κ] where
  enumerate (s : κ) : Veil.Enumeration { x : α // FinSet.mem x s = true }

instance {α κ : Type} [FinSet α κ] [FinSetMembers α κ] (s : κ) :
    Veil.Enumeration { x : α // FinSet.mem x s = true } :=
  FinSetMembers.enumerate s

section
attribute [local instance] FinSet.ofLawfulTSet

/-- A lawful `TSet`, read as a `FinSet` by `FinSet.ofLawfulTSet`, lists its
members by `TSet.toList`. -/
@[reducible] def FinSetMembers.ofLawfulTSet {α κ : Type} [TSet α κ] [LawfulTSet α κ] :
    FinSetMembers α κ where
  enumerate s := {
    allValues := (TSet.toList s).attachWith _ fun x hx => (TSet.toList_contains_iff x s).mpr hx
    complete := by simp [FinSet.mem, TSet.toList_contains_iff] }
end

/-- Mathlib's `Finset α` lists its members (noncomputably: proofs only). -/
noncomputable instance finsetMembers {α : Type} [DecidableEq α] : FinSetMembers α (Finset α) where
  enumerate s := {
    allValues := s.toList.attachWith _ fun x hx => by simpa using hx
    complete := by rintro ⟨a, h⟩; simpa using h }

end TLA
