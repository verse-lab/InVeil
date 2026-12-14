---- MODULE VoucherLifeCycle_proof ----
EXTENDS VoucherLifeCycle_proofDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Spec_TypeOK_Consistent == VSpec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_byihive/VoucherLifeCycle_proof_Spec_TypeOK_Consistent.tla
<1>1. VInit => Inv
  BY SMTT("r10") DEF VInit, Inv, VTypeOK, VConsistent
<1>2. Inv /\ [VNext]_<<vState, vlcState>> => Inv'
  <2> SUFFICES ASSUME Inv, [VNext]_<<vState, vlcState>> PROVE Inv'
    BY Zenon
  <2>1. CASE UNCHANGED <<vState, vlcState>>
    BY <2>1, SMTT("r10") DEF Inv, VTypeOK, VConsistent
  <2>2. CASE VNext
    <3> PICK w \in V : Issue(w) \/ Redeem(w) \/ Transfer(w) \/ Cancel(w)
      BY <2>2, Zenon DEF VNext
    <3>1. CASE Issue(w)
      BY <3>1, SMTT("r10") DEF Inv, VTypeOK, VConsistent, Issue
    <3>2. CASE Redeem(w)
      BY <3>2, SMTT("r10") DEF Inv, VTypeOK, VConsistent, Redeem
    <3>3. CASE Transfer(w)
      BY <3>3, SMTT("r10") DEF Inv, VTypeOK, VConsistent, Transfer
    <3>4. CASE Cancel(w)
      BY <3>4, SMTT("r10") DEF Inv, VTypeOK, VConsistent, Cancel
    <3> QED
      BY <3>1, <3>2, <3>3, <3>4, Zenon
  <2> QED
    BY <2>1, <2>2, Zenon
<1> QED
  BY <1>1, <1>2, PTL DEF VSpec
\* END AGENT PROOF tlaplus_examples_byihive/VoucherLifeCycle_proof_Spec_TypeOK_Consistent.tla
====
