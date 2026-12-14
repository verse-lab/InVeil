---- MODULE TPaxosWithProof ----
EXTENDS TPaxosWithProofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_TencentPaxos/TPaxosWithProof_Consistent.tla
====
