---- MODULE PaxosCommit_proof ----
EXTENDS PaxosCommit_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TypeOK_Init == PCSpec => PCTypeOK
\* BEGIN AGENT PROOF tlaplus_examples_transaction_commit/PaxosCommit_proof_TypeOK_Init.tla
<1>1. PCInit => PCTypeOK
  <2> SUFFICES ASSUME PCInit PROVE PCTypeOK
    BY Zenon
  <2>1. rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
    BY Zenon DEF PCInit
  <2>2. aState \in [RM -> [Acceptor -> [mbal : Ballot,
                                         bal  : Ballot \cup {-1},
                                         val  : {"prepared", "aborted", "none"}]]]
    BY PaxosCommitAssumptions, Zenon DEF PCInit
  <2>3. msgs \in SUBSET Message
    BY Zenon DEF PCInit
  <2>4. QED
    BY <2>1, <2>2, <2>3, Zenon DEF PCTypeOK
<1>2. QED
  BY <1>1, PTL DEF PCSpec
\* END AGENT PROOF tlaplus_examples_transaction_commit/PaxosCommit_proof_TypeOK_Init.tla
====
