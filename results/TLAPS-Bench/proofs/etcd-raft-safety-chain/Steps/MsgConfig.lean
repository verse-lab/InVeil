import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V1
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option chain.leafSeconds 240
set_option chain.nativeSeconds 60

set_option chain.relativeProofNames true in
#check_chain_invariant MsgConfig : etcd_raft_v1 [pend_coupling, net_coupling, config_const, const_zero]

end
