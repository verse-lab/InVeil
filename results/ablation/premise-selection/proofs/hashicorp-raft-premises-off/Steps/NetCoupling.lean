import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«hashicorp-raft-premises-off».V5
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option chain.leafSeconds 240
set_option chain.nativeSeconds 60

set_option chain.relativeProofNames true in
#check_chain_invariant NetCoupling : HashicorpRaft_v5 [msgs_sent, term_persisted]

end
