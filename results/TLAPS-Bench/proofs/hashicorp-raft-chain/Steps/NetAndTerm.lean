import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V4
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option chain.leafSeconds 480
set_option chain.nativeSeconds 180

set_option chain.relativeProofNames true in
#check_chain_invariant NetAndTerm : HashicorpRaft_v4 [NetSent, PersistedTermEq]

end
