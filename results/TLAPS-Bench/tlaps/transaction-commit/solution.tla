---- MODULE TCommit_proof ----
EXTENDS TCommit_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TCorrect == TCSpec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_transaction_commit/TCommit_proof_TCorrect.tla
<1>1. TCInit => Inv
  BY SMTT("r10") DEF TCInit, Inv, TCTypeOK, TCConsistent
<1>2. Inv /\ [TCNext]_rmState => Inv'
  BY SMTT("r10") DEF Inv, TCTypeOK, TCConsistent, TCNext, Prepare, Decide,
                     canCommit, notCommitted
<1>3. QED
  BY <1>1, <1>2, PTL DEF TCSpec
\* END AGENT PROOF tlaplus_examples_transaction_commit/TCommit_proof_TCorrect.tla
====
