---- MODULE SimpleAllocator_proof ----
EXTENDS SimpleAllocator_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Mutex == SimpleAllocator => []ResourceMutex
\* BEGIN AGENT PROOF tlaplus_examples_allocator/SimpleAllocator_proof_Mutex.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_allocator/SimpleAllocator_proof_Mutex.tla
====
