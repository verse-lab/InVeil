import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V2
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false

set_option chain.relativeProofNames true in
#check_chain_invariant WaitCount : OpenAddress_v2 [cnt_below_zero, cnt_step, cnt_above_top, cnt_is_waitcnt, stack_full_inside_evict]

end
