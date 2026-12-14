import VeilChain.Bridge
import VeilRefinement.Registry
open Int (emod)

/-! ClockC with `Tick` told whether it wraps to `0`, under a guard that it does exactly then. -/
veil module ClockA
immutable individual inc : Int
individual cur : Int
#gen_state
after_init {
  cur := 0
}
action Tick (wraps : Bool) {
  require wraps = decide (emod (cur + inc) 7 = 0)
  cur := emod (cur + inc) 7
}
#gen_spec
#register_module
end ClockA
