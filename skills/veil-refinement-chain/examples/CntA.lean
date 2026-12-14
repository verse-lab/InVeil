import VeilChain.Bridge
import VeilRefinement.Registry

/-! The counter over an abstract sort with a zero, a successor and an order, and two of the order's
laws. -/
veil module CntA
type tm
immutable individual zero : tm
immutable function succ : tm → tm
immutable relation le : tm → tm → Bool
individual t : tm
#gen_state
assumption [le_refl] ∀ x, le x x
assumption [le_succ] ∀ x, le x (succ x)
after_init {
  t := zero
}
action Inc {
  t := succ t
}
#gen_spec
-- A lemma in the module's namespace whose name a step's file also declares (`proved.lean`): as an
-- inference certificate of a head has its lemma library's theorems.
theorem nat_le_refl_law : ∀ x : Nat, decide (x ≤ x) = true := by simp
#register_module
end CntA
