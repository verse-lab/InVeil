import VeilChain.Bridge
import VeilRefinement.Registry
open Int (emod)

/-! A clock that advances by a fixed increment modulo 7. It names `Int.emod` as `emod` (`open Int (emod)`). -/
veil module ClockC
immutable individual inc : Int
individual cur : Int
#gen_state
after_init {
  cur := 0
}
action Tick {
  cur := emod (cur + inc) 7
}
#gen_spec
#register_module
end ClockC
