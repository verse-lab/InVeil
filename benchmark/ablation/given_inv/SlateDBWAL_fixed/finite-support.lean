/-! Decision procedures that let the finite search evaluate the given clauses' finite counterpart
(`finite-clauses.lean`). They add no state, transition or assumption. `boundedExists` decides a
bounded `∃` over Int by enumerating the interval and proves the equivalence. `keyBoundedForall`
decides a quantifier over a map's keys guarded by the model's key bounds: when `useKeyBounds`
holds it enumerates the interval and proves the equivalence; otherwise it stops the search. -/
namespace GivenFiniteChecks

def ivRange (lo hi : Int) : List Int := (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem mem_ivRange (lo hi x : Int) : x ∈ ivRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [ivRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨(x - lo).toNat, by omega, by omega⟩

instance (priority := high + 400) boundedExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ i : Int, (lo ≤ i ∧ i ≤ hi) ∧ p i) :=
  decidable_of_iff ((ivRange lo hi).any fun i => decide (p i)) (by
    simp only [List.any_eq_true, mem_ivRange, decide_eq_true_eq])

unsafe def unboundedCaseImpl (p : Prop) : Decidable p :=
  have : Inhabited (Decidable p) := ⟨unsafeCast (isFalse id : Decidable False)⟩
  panic! "given clauses: a key quantifier without the model's key bounds; the check is not done"

@[implemented_by unboundedCaseImpl]
def unboundedCase (p : Prop) : Decidable p := Classical.propDecidable p

instance (priority := high + 400) keyBoundedForall (B : Prop) [Decidable B] (lo hi : Int)
    (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, (¬ B ∨ (lo ≤ k ∧ k ≤ hi)) → p k) :=
  if hB : B then
    decidable_of_iff ((ivRange lo hi).all fun i => decide (p i)) (by
      simp only [List.all_eq_true, mem_ivRange, decide_eq_true_eq]
      constructor
      · intro h k hk
        exact h k (hk.resolve_left (not_not.mpr hB))
      · intro h k hk
        exact h k (Or.inr hk))
  else unboundedCase _

end GivenFiniteChecks

