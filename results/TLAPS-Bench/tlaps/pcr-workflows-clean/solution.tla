---- MODULE clean_proof ----
EXTENDS clean_proofDefs

\* BEGIN AGENT HELPERS
AgentTypeOK == /\ primer \in Nat
               /\ dna \in Nat
               /\ template \in Nat
               /\ hybrid \in Nat

AgentInv == AgentTypeOK /\ preservationInvariant

LEMMA AgentInvInit == Init => AgentInv
  BY ConstantsAreNat, SMTT("r30")
     DEF Init, AgentInv, AgentTypeOK, preservationInvariant

LEMMA AgentInvStep == AgentInv /\ [Next]_vars => AgentInv'
<1> SUFFICES ASSUME AgentInv, [Next]_vars
             PROVE  AgentInv'
  BY Zenon
<1>1. CASE heat
  BY <1>1, SMTT("r30")
     DEF AgentInv, AgentTypeOK, preservationInvariant, heat
<1>2. CASE cool
  BY <1>2, SMTT("r30")
     DEF AgentInv, AgentTypeOK, preservationInvariant, cool
<1>3. CASE anneal
  <2>1. PICK k \in 1..natMin(primer, template) :
               /\ primer' = primer - k
               /\ template' = template - k
               /\ hybrid' = hybrid + k
    BY <1>3, Zenon DEF anneal
  <2>2. dna' = dna
    BY <1>3, Zenon DEF anneal
  <2>. QED
    BY <2>1, <2>2, SMTT("r30")
       DEF AgentInv, AgentTypeOK, preservationInvariant, natMin
<1>4. CASE extend
  BY <1>4, SMTT("r30")
     DEF AgentInv, AgentTypeOK, preservationInvariant, extend
<1>5. CASE UNCHANGED vars
  BY <1>5, SMTT("r30")
     DEF AgentInv, AgentTypeOK, preservationInvariant, vars
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, Zenon DEF Next

LEMMA AgentInvSpec == Spec => []AgentInv
  BY AgentInvInit, AgentInvStep, PTL DEF Spec
\* END AGENT HELPERS

THEOREM PrimerPositive == Spec => []primerPositive
\* BEGIN AGENT PROOF tlaplus_examples_glowingRaccoon/clean_proof_PrimerPositive.tla
<1>1. AgentInv => primerPositive
  BY SMTT("r30") DEF AgentInv, AgentTypeOK, primerPositive
<1>. QED
  BY <1>1, AgentInvSpec, PTL
\* END AGENT PROOF tlaplus_examples_glowingRaccoon/clean_proof_PrimerPositive.tla

THEOREM Preservation == Spec => []preservationInvariant
\* BEGIN AGENT PROOF tlaplus_examples_glowingRaccoon/clean_proof_Preservation.tla
<1>1. AgentInv => preservationInvariant
  BY Zenon DEF AgentInv
<1>. QED
  BY <1>1, AgentInvSpec, PTL
\* END AGENT PROOF tlaplus_examples_glowingRaccoon/clean_proof_Preservation.tla
====
