import VeilRefinement.TLA.Arrays
import Veil

namespace TLA

/-- Exact finite choices at a given length. Veil extracts actions over the
abstract carrier, before specializing the checker to Lean arrays. This
capability lets extraction enumerate one length over a finite alphabet. -/
class ArrayEnumeration (α : outParam Type) (σ : Type) [TArray α σ] where
  sized [Veil.Enumeration α] (n : Int) :
    MultiExtractor.Candidates (fun a : σ => TArray.len a = n)

instance (priority := high + 500) [TArray α σ] [ArrayEnumeration α σ]
    [Veil.Enumeration α] (n : Int) :
    MultiExtractor.Candidates (fun a : σ => TArray.len a = n) :=
  ArrayEnumeration.sized n

def arraysOfLength [Veil.Enumeration α] (n : Int) : List (Array α) :=
  if n < 0 then [] else
    (Veil.Enumeration.allValues (α := Fin n.toNat → α)).map Array.ofFn

theorem mem_arraysOfLength [Veil.Enumeration α] (n : Int) (a : Array α) :
    a ∈ arraysOfLength n ↔ (a.size : Int) = n := by
  unfold arraysOfLength
  split
  · simp; omega
  · simp only [List.mem_map]
    constructor
    · rintro ⟨f, _, rfl⟩
      simp; omega
    · intro heq
      have hs : a.size = n.toNat := by omega
      let f (i : Fin n.toNat) := a[i.val]'(by omega)
      exact ⟨f, Veil.Enumeration.complete f, Array.ext (by simp [hs]) (by intros; simp [f])⟩

instance [ArrayOutside α] : ArrayEnumeration α (Array α) where
  sized n := ⟨fun _ => arraysOfLength n, mem_arraysOfLength n⟩

end TLA
