---- MODULE Paxos ----
EXTENDS PaxosDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF Paxos/Paxos_Consistent.tla
PROOF OMITTED
\* END AGENT PROOF Paxos/Paxos_Consistent.tla

THEOREM Refinement == Spec => C!Spec
\* BEGIN AGENT PROOF Paxos/Paxos_Refinement.tla
PROOF OMITTED
\* END AGENT PROOF Paxos/Paxos_Refinement.tla
====
