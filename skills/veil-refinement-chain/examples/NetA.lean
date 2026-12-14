import VeilChain.Bridge
import VeilRefinement.Registry

/-! NetC with receive weakened: it takes any message ever sent. -/
veil module NetA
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
  inNet m := false
  got m := true
}
#gen_spec
#register_module
end NetA
