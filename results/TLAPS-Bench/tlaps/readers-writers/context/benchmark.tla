---- MODULE ReadersWriters_proof ----
EXTENDS ReadersWriters_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM SafetyCorrect == Spec => []Safety
\* BEGIN AGENT PROOF tlaplus_examples_ReadersWriters/ReadersWriters_proof_SafetyCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_ReadersWriters/ReadersWriters_proof_SafetyCorrect.tla
====
