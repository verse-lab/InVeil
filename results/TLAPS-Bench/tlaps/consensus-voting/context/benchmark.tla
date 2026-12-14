---- MODULE Voting ----
EXTENDS VotingDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Invariant == Spec => []Inv
\* BEGIN AGENT PROOF Consensus/Voting_Invariant.tla
PROOF OMITTED
\* END AGENT PROOF Consensus/Voting_Invariant.tla

THEOREM Consistent == Spec => []Consistency
\* BEGIN AGENT PROOF Consensus/Voting_Consistent.tla
PROOF OMITTED
\* END AGENT PROOF Consensus/Voting_Consistent.tla

THEOREM Refinement == Spec => C!Spec
\* BEGIN AGENT PROOF Consensus/Voting_Refinement.tla
PROOF OMITTED
\* END AGENT PROOF Consensus/Voting_Refinement.tla
====
