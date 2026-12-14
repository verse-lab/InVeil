---- MODULE SpanTree_proof ----
EXTENDS SpanTree_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TypeCorrect == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_SpanningTree/SpanTree_proof_TypeCorrect.tla
<1>1. Init => TypeOK
  BY ConstantsAssumption, SMTT("r10") DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  <2> SUFFICES ASSUME TypeOK, [Next]_vars PROVE TypeOK'
    BY SMTT("r10")
  <2>1. CASE Next
    <3> PICK n \in Nodes : \E m \in Nbrs(n) :
             /\ dist[m] < 1 + dist[n]
             /\ \E d \in (dist[m]+1) .. (dist[n] - 1) :
                    /\ dist' = [dist EXCEPT ![n] = d]
                    /\ mom'  = [mom  EXCEPT ![n] = m]
      BY <2>1, SMTT("r10") DEF Next
    <3> PICK m \in Nbrs(n) :
             /\ dist[m] < 1 + dist[n]
             /\ \E d \in (dist[m]+1) .. (dist[n] - 1) :
                    /\ dist' = [dist EXCEPT ![n] = d]
                    /\ mom'  = [mom  EXCEPT ![n] = m]
      BY SMTT("r10")
    <3> PICK d \in (dist[m]+1) .. (dist[n] - 1) :
                    /\ dist' = [dist EXCEPT ![n] = d]
                    /\ mom'  = [mom  EXCEPT ![n] = m]
      BY SMTT("r10")
    <3>1. m \in Nodes
      BY SMTT("r10") DEF Nbrs
    <3>2. d \in Nat
      BY <3>1, SMTT("r10") DEF TypeOK
    <3> QED
      BY <3>1, <3>2, SMTT("r10") DEF TypeOK
  <2>2. CASE UNCHANGED vars
    BY <2>2, SMTT("r10") DEF TypeOK, vars
  <2> QED
    BY <2>1, <2>2, SMTT("r10")
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_SpanningTree/SpanTree_proof_TypeCorrect.tla
====
