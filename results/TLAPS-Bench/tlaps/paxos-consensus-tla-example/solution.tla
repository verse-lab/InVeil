---- MODULE Consensus ----
EXTENDS ConsensusDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Invariance == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_Paxos/Consensus_Invariance.tla
<1>1. Init => Inv
  BY FS_EmptySet, SMTT("r30") DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_chosen => Inv'
  BY FS_Singleton, SMTT("r30") DEF Next, Inv, TypeOK
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_Paxos/Consensus_Invariance.tla

THEOREM LivenessTheorem == LiveSpec =>  Success
\* BEGIN AGENT PROOF tlaplus_examples_Paxos/Consensus_LivenessTheorem.tla
<1>1. ~(chosen # {}) => ENABLED <<Next>>_chosen
  BY ValuesNonempty, ExpandENABLED, Zenon DEF Next
<1>2. <<Next>>_chosen => (chosen # {})'
  BY Zenon DEF Next
<1>3. QED
  BY <1>1, <1>2, PTL DEF LiveSpec, Success
\* END AGENT PROOF tlaplus_examples_Paxos/Consensus_LivenessTheorem.tla
====
