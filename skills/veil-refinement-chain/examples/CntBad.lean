import VeilChain.Bridge
import VeilRefinement.Registry

/-! CntA whose increment takes two steps: not the counter instantiated (a deliberate violation). -/
veil module CntBad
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
  t := succ (succ t)
}
#gen_spec
#register_module
end CntBad
