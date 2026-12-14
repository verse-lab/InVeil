import VeilChain.Bridge
import VeilRefinement.Registry

/-! A network and a ghost record of what was sent; receive takes from the network. -/
veil module NetC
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
  let m :| inNet m
  inNet m := false
  got m := true
}
invariant [net_sent] inNet M → sent M
#gen_spec
#register_module
end NetC
