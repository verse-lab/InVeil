import Veil.Frontend.Std

/-!
# Orders over TLA+'s `Int` and `Nat`

A sort used only through `<=` and `+ 1` (terms, indices, versions) can be an
abstract sort with these laws; `prove_on_instantiation { t := Int }` keeps
TLA+'s `Int` for hand proofs, and `smt_sees { t }` gives SMT `Int` itself.

* `TotalOrder Int`: Veil's `TotalOrder` (`Veil/Frontend/Std.lean`) has
  instances for `Nat` and `Fin n`; this adds `Int`.
* `SuccOrder t`: a total order with a successor, `x + 1`. Discreteness
  (`succ_le_of_lt`: nothing lies strictly between `x` and `x + 1`) is what a
  counter's step needs, and what an order alone cannot show.
-/

namespace TLA

/-- `Int` is a total order. -/
instance totalOrderInt : TotalOrder Int where
  le x y := x ≤ y
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total

/-- A total order with a successor, `x + 1` (see the module doc). -/
class SuccOrder (t : Type) where
  le : t → t → Prop
  succ : t → t
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_total : ∀ x y, le x y ∨ le y x
  le_succ : ∀ x, le x (succ x)
  succ_ne : ∀ x, succ x ≠ x
  /-- Nothing lies strictly between `x` and `succ x`. -/
  succ_le_of_lt : ∀ x y, le x y → x ≠ y → le (succ x) y

instance succOrderInt : SuccOrder Int where
  le x y := x ≤ y
  succ x := x + 1
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total
  le_succ x := by omega
  succ_ne x := by omega
  succ_le_of_lt x y h1 h2 := by omega

instance succOrderNat : SuccOrder Nat where
  le x y := x ≤ y
  succ x := x + 1
  le_refl := Nat.le_refl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ := Nat.le_antisymm
  le_total := Nat.le_total
  le_succ x := by omega
  succ_ne x := by omega
  succ_le_of_lt x y h1 h2 := by omega

end TLA
