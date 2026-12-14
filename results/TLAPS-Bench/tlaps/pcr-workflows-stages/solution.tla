---- MODULE stages_proof ----
EXTENDS stages_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TypeCorrect == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_glowingRaccoon/stages_proof_TypeCorrect.tla
PROOF
<1>1. Init => TypeOK
  BY ConstantsAreNat DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  <2> SUFFICES ASSUME TypeOK, [Next]_vars PROVE TypeOK'
    OBVIOUS
  <2>1. CASE heat
    BY <2>1 DEF TypeOK, heat
  <2>2. CASE cool
    BY <2>2 DEF TypeOK, cool
  <2>3. CASE anneal
    <3>1. PICK k \in 1..natMin(primer, template) :
                /\ primer' = primer - k
                /\ template' = template - k
                /\ hybrid' = hybrid + k
      BY <2>3 DEF anneal
    <3>2. k \in Nat /\ k <= primer /\ k <= template
      BY <3>1 DEF natMin, TypeOK
    <3>3. primer' \in Nat /\ template' \in Nat /\ hybrid' \in Nat
      BY <3>1, <3>2 DEF TypeOK
    <3> QED
      BY <2>3, <3>3 DEF anneal, TypeOK
  <2>4. CASE extend
    BY <2>4 DEF TypeOK, extend
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF TypeOK, vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_glowingRaccoon/stages_proof_TypeCorrect.tla
====
