---- MODULE Consensus ----
EXTENDS ConsensusDefs

\* BEGIN AGENT HELPERS
LEMMA ConsEmptySetFacts == IsFiniteSet({}) /\ Cardinality({}) = 0
<1>1. 1..0 = {}
  BY SMTT("r5")
<1>2. IsBijection([i \in 1..0 |-> 0], 1..0, {})
  BY <1>1, SMTT("r5") DEF IsBijection
<1>3. IsFiniteSet({})
  BY <1>2, SMTT("r5") DEF IsFiniteSet
<1>4. 0 = Cardinality({})
  BY <1>2, <1>3, CardinalityAxiom, SMTT("r5")
<1> QED
  BY <1>3, <1>4, SMTT("r5")

LEMMA ConsSingletonFacts ==
  ASSUME NEW x
  PROVE  IsFiniteSet({x}) /\ Cardinality({x}) = 1
<1>1. 1..1 = {1}
  BY SMTT("r5")
<1>2. IsBijection([i \in 1..1 |-> x], 1..1, {x})
  BY <1>1, SMTT("r5") DEF IsBijection
<1>3. IsFiniteSet({x})
  BY <1>2, SMTT("r5") DEF IsFiniteSet
<1>4. 1 = Cardinality({x})
  BY <1>2, <1>3, CardinalityAxiom, SMTT("r5")
<1> QED
  BY <1>3, <1>4, SMTT("r5")
\* END AGENT HELPERS

THEOREM Invariance == Spec => []Inv
\* BEGIN AGENT PROOF Consensus/Consensus_Invariance.tla
<1>1. Init => Inv
  BY ConsEmptySetFacts, SMTT("r5") DEF Init, Inv
<1>2. Inv /\ [Next]_chosen => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_chosen PROVE Inv'
    BY SMTT("r5")
  <2>1. CASE Next
    <3>1. PICK v \in Value : chosen' = {v}
      BY <2>1, SMTT("r5") DEF Next
    <3>2. QED
      BY <3>1, ConsSingletonFacts, SMTT("r5") DEF Inv
  <2>2. CASE UNCHANGED chosen
    BY <2>2, SMTT("r5") DEF Inv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r5")
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF Consensus/Consensus_Invariance.tla
====
