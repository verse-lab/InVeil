import VeilChain.Bridge
import VeilRefinement.Registry

/-! NetA with a new guard on receive (not implied by NetC): a deliberate violation. -/
veil module NetBad
type msg
relation inNet : msg → Bool
relation sent : msg → Bool
relation got : msg → Bool
#gen_state
after_init {
  inNet M := false
  sent M := false
  got M := false
}
action Send (m : msg) {
  inNet m := true
  sent m := true
}
action Recv {
  let m :| sent m
  require ¬ got m
  inNet m := false
  got m := true
}
#gen_spec
#register_module
end NetBad
