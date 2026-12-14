import VeilRefinement.TLA.FinSet
import Mathlib.Data.Fintype.EquivFin

namespace BarriersCardinality

open TLA

/-- The process indices fix the carrier to exactly the source's ProcSet.
    Lean indices start at zero, whereas the source starts at one. -/
noncomputable def processEquiv {proc : Type} (n : Nat) (index : proc → Nat)
    (bound : ∀ p, index p < n)
    (injective : ∀ p q, index p = index q → p = q)
    (onto : ∀ i, i < n → ∃ p, index p = i) : proc ≃ Fin n :=
  Equiv.ofBijective (fun p => ⟨index p, bound p⟩)
    ⟨fun _ _ h => injective _ _ (congrArg Fin.val h), fun i => by
      obtain ⟨p, h⟩ := onto i.val i.isLt
      exact ⟨p, Fin.ext h⟩⟩

/-- Empty and insertion produce a representation of every finite set,
    with the same size at each construction step. -/
theorem existsSet {proc sets : Type} [DecidableEq proc] [FinSet proc sets]
    (emptyMem : ∀ p : proc, ¬ FinSet.mem p (FinSet.empty : sets))
    (insertMem : ∀ (s : sets) (p q : proc),
      FinSet.mem q (FinSet.insert p s) ↔ q = p ∨ FinSet.mem q s)
    (emptyCard : FinSet.card (FinSet.empty : sets) = 0)
    (insertCard : ∀ (s : sets) (p : proc),
      FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s then 0 else 1)
    (members : Finset proc) :
    ∃ s : sets, (∀ p, FinSet.mem p s ↔ p ∈ members) ∧ FinSet.card s = (members.card : Int) := by
  induction members using Finset.induction_on with
  | empty => exact ⟨FinSet.empty, fun p => by simp [emptyMem p], by simpa using emptyCard⟩
  | @insert p members hp ih =>
    obtain ⟨s, hmem, hcard⟩ := ih
    have hnot : ¬ FinSet.mem p s := fun h => hp ((hmem p).mp h)
    refine ⟨FinSet.insert p s, fun q => by
      rw [insertMem, hmem, Finset.mem_insert], ?_⟩
    rw [insertCard, ite_eq_right hnot, hcard, Finset.card_insert_of_notMem hp]
    omega

/-- The first-order universal test on a represented subset is exactly a
    test on its TLA cardinality. The witness ensures the test cannot be vacuous. -/
theorem exactCardinality {proc sets : Type} [DecidableEq proc] [Fintype proc] [FinSet proc sets]
    (ext : ∀ s t : sets, (∀ p, FinSet.mem p s = FinSet.mem p t) → s = t)
    (emptyMem : ∀ p : proc, ¬ FinSet.mem p (FinSet.empty : sets))
    (insertMem : ∀ (s : sets) (p q : proc),
      FinSet.mem q (FinSet.insert p s) ↔ q = p ∨ FinSet.mem q s)
    (emptyCard : FinSet.card (FinSet.empty : sets) = 0)
    (insertCard : ∀ (s : sets) (p : proc),
      FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s then 0 else 1)
    (member : proc → Prop) [DecidablePred member] (test : Int → Prop) :
    (∀ s : sets, (∀ p, FinSet.mem p s ↔ member p) → test (FinSet.card s)) ↔
      test ((Finset.univ.filter member).card : Int) := by
  obtain ⟨representation, hmem, hcard⟩ :=
    existsSet emptyMem insertMem emptyCard insertCard (Finset.univ.filter member)
  have hmember (p : proc) : FinSet.mem p representation ↔ member p := by
    simpa using hmem p
  constructor
  · intro h
    simpa only [hcard] using h representation hmember
  · intro h s hs
    have hsame : s = representation := ext s representation fun p =>
      Bool.eq_iff_iff.mpr ((hs p).trans (hmember p).symm)
    simpa [hsame, hcard] using h

end BarriersCardinality

#print axioms BarriersCardinality.exactCardinality
