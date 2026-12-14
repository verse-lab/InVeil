---- MODULE Consensus ----
EXTENDS ConsensusDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Invariance  ==  Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Consensus_Invariance.tla
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv
    OBVIOUS
  <2>1. chosen = {}
    BY DEF Init
  <2>2. IsFiniteSet(chosen) /\ Cardinality(chosen) = 0
    BY <2>1, FS_EmptySet
  <2>3. QED
    BY <2>1, <2>2, SMTT("r10") DEF Inv, TypeOK
<1>2. Inv /\ [Next]_chosen => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_chosen PROVE Inv'
    OBVIOUS
  <2>1. CASE Next
    <3>1. PICK v \in Value : chosen' = {v}
      BY <2>1 DEF Next
    <3>2. IsFiniteSet({v}) /\ Cardinality({v}) = 1
      BY FS_Singleton
    <3>3. QED
      BY <3>1, <3>2, SMTT("r10") DEF Inv, TypeOK
  <2>2. CASE UNCHANGED chosen
    BY <2>2 DEF Inv, TypeOK
  <2>3. QED
    BY <2>1, <2>2
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_PaxosHowToWinATuringAward/Consensus_Invariance.tla
====
