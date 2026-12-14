---- MODULE Consensus ----
EXTENDS ConsensusDefs

\* BEGIN AGENT HELPERS
LOCAL ConsFST == INSTANCE FiniteSetTheorems

\* The instantiated library operator ConsFST!Cardinality is a distinct
\* symbol for the backends, so bridge it to the local Cardinality.
LEMMA ConsCardBridge == \A S : ConsFST!Cardinality(S) = Cardinality(S)
  BY Zenon DEF ConsFST!Cardinality, Cardinality

LEMMA ConsCardEmpty == Cardinality({}) = 0
  BY ConsFST!FS_EmptySet, ConsCardBridge, Zenon

LEMMA ConsCardSingleton == \A x : Cardinality({x}) = 1
  BY ConsFST!FS_Singleton, ConsCardBridge, Zenon
\* END AGENT HELPERS

THEOREM Spec => []Inv
\* BEGIN AGENT PROOF Paxos/Consensus_Inv.tla
<1>1. Init => Inv
  BY ConsCardEmpty, SMTT("r10") DEF Init, Inv
<1>2. Inv /\ [Next]_chosen => Inv'
  BY ConsCardSingleton, SMTT("r10") DEF Inv, Next
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF Paxos/Consensus_Inv.tla
====
