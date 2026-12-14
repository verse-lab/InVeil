import Veil

/-- The values `raise` may pick, for every current count `x`: the runner executes the choice by trying each. -/
instance nextCounts (x : Int) : MultiExtractor.Candidates (fun b : Int => x < b ∧ b ≤ x + 2) where
  find _ := [x + 1, x + 2]
  find_iff b := by simp; omega

/-- `member`, the theory symbol, on the instance `node := Fin 2`, `quorum := Fin 2`: node `i` is in quorum `i`. -/
def memberOf (n : Fin 2) (q : Fin 2) : Bool := decide (n.val = q.val)

/-- A clause that quantifies over `Int` (`below_count`) runs only with a decision procedure for it: here,
for a quantifier bounded by `0 ≤ k → k < n`, the same statement over `Fin n.toNat`. -/
instance decBoundedIntForall (n : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, 0 ≤ k → k < n → p k) :=
  decidable_of_iff (∀ i : Fin n.toNat, p (i : Int)) (by
    constructor
    · intro h k h0 hn
      have := h ⟨k.toNat, by omega⟩
      simpa [Int.toNat_of_nonneg h0] using this
    · intro h i
      exact h i (by omega) (by have := i.isLt; omega))
