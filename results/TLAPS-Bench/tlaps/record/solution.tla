---- MODULE Record ----
EXTENDS RecordDefs

\* BEGIN AGENT HELPERS
RecTypeOK == state \in [Participant -> [Participant -> [maxBal : Nat, maxVBal : Nat]]]

LEMMA RecTypeInv == Spec => []RecTypeOK
<1>1. Init => RecTypeOK
  BY SMTT("r10") DEF Init, RecTypeOK, InitState
<1>2. RecTypeOK /\ [Next]_state => RecTypeOK'
  BY SMTT("r10") DEF RecTypeOK, Next, Prepare
<1>. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM Spec => SV!Spec
\* BEGIN AGENT PROOF Record/Record_SV_Spec.tla
<1>1. Init => SV!Init
  BY SMTT("r10") DEF Init, SV!Init, maxBal, InitState
<1>2. RecTypeOK /\ [Next]_state => [SV!Next]_maxBal
  <2>. SUFFICES ASSUME RecTypeOK, [Next]_state PROVE [SV!Next]_maxBal
    BY SMTT("r10")
  <2>1. CASE Next
    <3>. PICK p \in Participant, b \in Nat : Prepare(p, b)
      BY <2>1, SMTT("r10") DEF Next
    <3>1. maxBal[p] < b
      BY SMTT("r10") DEF Prepare, maxBal
    <3>2. \A q \in Participant : state'[q][q].maxBal = IF q = p THEN b ELSE state[q][q].maxBal
      BY SMTT("r10") DEF Prepare, RecTypeOK
    <3>3. maxBal' = [maxBal EXCEPT ![p] = b]
      BY <3>2, SMTT("r10") DEF maxBal
    <3>4. SV!IncreaseMaxBal(p, b)
      BY <3>1, <3>3, SMTT("r10") DEF SV!IncreaseMaxBal
    <3>. QED
      BY <3>4, SMTT("r10") DEF SV!Next
  <2>2. CASE UNCHANGED state
    BY <2>2, SMTT("r10") DEF maxBal
  <2>. QED
    BY <2>1, <2>2, SMTT("r10")
<1>. QED
  BY <1>1, <1>2, RecTypeInv, PTL DEF Spec, SV!Spec
\* END AGENT PROOF Record/Record_SV_Spec.tla
====
