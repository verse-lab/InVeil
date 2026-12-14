-- Every comparison vector is realized by an integer-valued promise map.
open ConsensusVotingConcrete

private theorem forallPromiseComparisons {a : Type} (b : Int) (P : (a → Bool) → Prop) :
    (∀ m : a → Int, P (higherAt b m)) ↔ ∀ h, P h := by
  constructor
  · intro all h
    have eq : higherAt b (fun x => if h x then b + 1 else b) = h := by
      funext x
      cases hx : h x <;> simp [higherAt, hx]
      omega
    exact eq ▸ all (fun x => if h x then b + 1 else b)
  · intro all m
    exact all _

local instance {a q b v : Type} (qs : q → Bool) (mem : a → q → Bool) (vals : v → Bool)
    (votes : a → b → v → Bool) (n : Int) (round : b) (val : v)
    [Decidable (∀ h, noneOtherAt qs mem vals votes h round val)] :
    Decidable (∀ m : a → Int, noneOtherAt qs mem vals votes (higherAt n m) round val) :=
  decidable_of_iff _ (forallPromiseComparisons n (fun h => noneOtherAt qs mem vals votes h round val)).symm
