import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V1
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false

set_option chain.relativeProofNames true in
#check_chain_invariant Prevote : CCF_v1 [prevote_disabled, no_prevote_candidate]

end
