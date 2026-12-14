import VeilChain.Bridge
import VeilRefinement.Registry

/-! A counter on `Nat`. -/
veil module CntC
individual t : Nat
#gen_state
after_init {
  t := 0
}
action Inc {
  t := t + 1
}
#gen_spec
#register_module
end CntC
