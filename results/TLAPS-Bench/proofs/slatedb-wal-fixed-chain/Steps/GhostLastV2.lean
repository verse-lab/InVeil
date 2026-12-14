import VeilChain
import VeilRefinement
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Original
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».V2

/-! ## 3. Relate the original and extended states -/

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 200000
set_option veil.smt.trust false

set_option chain.relativeProofNames true in
#chain_ghost GhostLastV2 : SlateDBWAL_v0 => SlateDBWAL_v2
  preserve [TypeOK, ValidWriters, ConsistentMachineData, ManifestRepresentsCommittedLog] from [TypeOK, ValidWriters, ConsistentMachineData, ManifestRepresentsCommittedLog]
end
