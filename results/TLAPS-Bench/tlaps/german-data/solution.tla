---- MODULE GermanData ----
EXTENDS GermanDataDefs

\* BEGIN AGENT HELPERS
LOCAL GDTL == INSTANCE TLAPS

GDDataVal == DATA \cup {NoData}

GDTypeOK ==
  /\ cache \in [NODE -> [state : {"I", "S", "E"}, data : GDDataVal]]
  /\ chan1 \in [NODE -> [cmd : {"Empty", "ReqS", "ReqE"}, data : GDDataVal]]
  /\ chan2 \in [NODE -> [cmd : {"Empty", "Inv", "GntS", "GntE"}, data : GDDataVal]]
  /\ chan3 \in [NODE -> [cmd : {"Empty", "InvAck"}, data : GDDataVal]]
  /\ invSet \subseteq NODE
  /\ shrSet \subseteq NODE
  /\ exGntd \in BOOLEAN
  /\ curCmd \in {"Empty", "ReqS", "ReqE"}
  /\ curPtr \in NODE \cup {NoNode}
  /\ memData \in GDDataVal
  /\ auxData \in DATA

GDNodeInv(i) ==
  /\ cache[i].state # "I" => (i \in shrSet /\ cache[i].data = auxData)
  /\ chan2[i].cmd # "Empty" => i \in shrSet
  /\ chan3[i].cmd = "InvAck" => i \in shrSet
  /\ i \in shrSet => \/ cache[i].state # "I"
                     \/ chan2[i].cmd \in {"GntS", "GntE"}
                     \/ chan3[i].cmd = "InvAck"
  /\ chan2[i].cmd \in {"GntS", "GntE"} => chan2[i].data = auxData
  /\ (cache[i].state = "E" \/ chan2[i].cmd = "GntE") => exGntd = TRUE
  /\ (cache[i].state = "S" \/ chan2[i].cmd = "GntS") => exGntd = FALSE
  /\ cache[i].state = "E" => chan2[i].cmd \in {"Empty", "Inv"}
  /\ chan2[i].cmd = "Inv" => /\ i \notin invSet
                              /\ chan3[i].cmd = "Empty"
                              /\ cache[i].state # "I"
  /\ chan3[i].cmd = "InvAck" => /\ i \notin invSet
                                 /\ chan2[i].cmd = "Empty"
                                 /\ cache[i].state = "I"
                                 /\ (exGntd = TRUE => chan3[i].data = auxData)
  /\ (chan2[i].cmd = "Inv" \/ chan3[i].cmd = "InvAck") =>
         (curCmd = "ReqE" \/ (curCmd = "ReqS" /\ exGntd = TRUE))

GDInv ==
  /\ GDTypeOK
  /\ (curCmd = "Empty") <=> (curPtr = NoNode)
  /\ invSet \subseteq shrSet
  /\ exGntd = TRUE => \A i, j \in shrSet : i = j
  /\ exGntd = FALSE => memData = auxData
  /\ \A i \in NODE : GDNodeInv(i)

LEMMA GDInitInv == Init => GDInv
  BY NoDataNotInDATA, NoNodeNotInNODE, GDTL!SMTT("r10")
     DEF Init, GDInv, GDTypeOK, GDNodeInv, GDDataVal

LEMMA GDNextInv == GDInv /\ [Next]_vars => GDInv'
<1> SUFFICES ASSUME GDInv, [Next]_vars PROVE GDInv'
  BY GDTL!SMTT("r5")
<1> USE NoDataNotInDATA, NoNodeNotInNODE DEF GDInv, GDTypeOK, GDDataVal
<1>1. ASSUME NEW i \in NODE, NEW d \in DATA, Store(i, d) PROVE GDInv'
  BY <1>1, GDTL!SMTT("r30") DEF Store, GDNodeInv
<1>2. ASSUME NEW i \in NODE, SendReq(i) PROVE GDInv'
  BY <1>2, GDTL!SMTT("r30") DEF SendReq, GDNodeInv
<1>3. ASSUME NEW i \in NODE, RecvReq(i) PROVE GDInv'
  BY <1>3, GDTL!SMTT("r30") DEF RecvReq, GDNodeInv
<1>4. ASSUME NEW i \in NODE, SendInv(i) PROVE GDInv'
  BY <1>4, GDTL!SMTT("r30") DEF SendInv, GDNodeInv
<1>5. ASSUME NEW i \in NODE, SendInvAck(i) PROVE GDInv'
  BY <1>5, GDTL!SMTT("r30") DEF SendInvAck, GDNodeInv
<1>6. ASSUME NEW i \in NODE, RecvInvAck(i) PROVE GDInv'
  BY <1>6, GDTL!SMTT("r30") DEF RecvInvAck, GDNodeInv
<1>7. ASSUME NEW i \in NODE, SendGnt(i) PROVE GDInv'
  BY <1>7, GDTL!SMTT("r30") DEF SendGnt, GDNodeInv
<1>8. ASSUME NEW i \in NODE, RecvGnt(i) PROVE GDInv'
  BY <1>8, GDTL!SMTT("r30") DEF RecvGnt, GDNodeInv
<1>9. CASE UNCHANGED vars
  BY <1>9, GDTL!SMTT("r30") DEF vars, GDNodeInv
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, GDTL!SMTT("r10")
     DEF Next

LEMMA GDInvSpec == Spec => []GDInv
  BY GDInitInv, GDNextInv, GDTL!PTL DEF Spec
\* END AGENT HELPERS

THEOREM Spec => []DataProp
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_DataProp.tla
<1>1. GDInv => DataProp
  BY GDTL!SMTT("r10") DEF GDInv, GDTypeOK, GDNodeInv, DataProp
<1>2. QED
  BY <1>1, GDInvSpec, GDTL!PTL
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_DataProp.tla

THEOREM Spec => []TransactionConsistency
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_TransactionConsistency.tla
<1>1. GDInv => TransactionConsistency
  BY GDTL!SMTT("r10") DEF GDInv, TransactionConsistency
<1>2. QED
  BY <1>1, GDInvSpec, GDTL!PTL
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_TransactionConsistency.tla

THEOREM Spec => []DirectoryAccurate
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_DirectoryAccurate.tla
<1>1. GDInv => DirectoryAccurate
  BY GDTL!SMTT("r10") DEF GDInv, GDTypeOK, GDNodeInv, DirectoryAccurate
<1>2. QED
  BY <1>1, GDInvSpec, GDTL!PTL
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_DirectoryAccurate.tla

THEOREM Spec => []ExclusiveIsolation
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_ExclusiveIsolation.tla
<1>1. GDInv => ExclusiveIsolation
  BY GDTL!SMTT("r20") DEF GDInv, GDTypeOK, GDNodeInv, ExclusiveIsolation
<1>2. QED
  BY <1>1, GDInvSpec, GDTL!PTL
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_ExclusiveIsolation.tla

THEOREM Spec => []WritebackCarriesLatest
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_WritebackCarriesLatest.tla
<1>1. GDInv => WritebackCarriesLatest
  BY GDTL!SMTT("r20") DEF GDInv, GDTypeOK, GDNodeInv, WritebackCarriesLatest
<1>2. QED
  BY <1>1, GDInvSpec, GDTL!PTL
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_WritebackCarriesLatest.tla

THEOREM Spec => Refinement
\* BEGIN AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_Refinement.tla
<1>1. Init => Abstract!Init
  BY GDTL!SMTT("r10") DEF Init, Abstract!Init
<1>2. GDInv /\ [Next]_vars => [Abstract!Next]_Abstract!vars
  <2> SUFFICES ASSUME GDInv, [Next]_vars
               PROVE  [Abstract!Next]_Abstract!vars
    BY GDTL!SMTT("r5")
  <2> USE DEF GDInv, GDTypeOK, GDDataVal
  <2>1. ASSUME NEW i \in NODE, NEW d \in DATA, Store(i, d)
        PROVE  UNCHANGED Abstract!vars
    BY <2>1, GDTL!SMTT("r30") DEF Store, Abstract!vars
  <2>2. ASSUME NEW i \in NODE, SendReq(i) PROVE Abstract!Next
    <3>1. Abstract!SendReq(i)
      BY <2>2, GDTL!SMTT("r30") DEF SendReq, Abstract!SendReq
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>3. ASSUME NEW i \in NODE, RecvReq(i) PROVE Abstract!Next
    <3>1. Abstract!RecvReq(i)
      BY <2>3, GDTL!SMTT("r30") DEF RecvReq, Abstract!RecvReq
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>4. ASSUME NEW i \in NODE, SendInv(i) PROVE Abstract!Next
    <3>1. Abstract!SendInv(i)
      BY <2>4, GDTL!SMTT("r30") DEF SendInv, Abstract!SendInv
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>5. ASSUME NEW i \in NODE, SendInvAck(i) PROVE Abstract!Next
    <3>1. Abstract!SendInvAck(i)
      BY <2>5, GDTL!SMTT("r30") DEF SendInvAck, Abstract!SendInvAck
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>6. ASSUME NEW i \in NODE, RecvInvAck(i) PROVE Abstract!Next
    <3>1. Abstract!RecvInvAck(i)
      BY <2>6, GDTL!SMTT("r30") DEF RecvInvAck, Abstract!RecvInvAck
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>7. ASSUME NEW i \in NODE, SendGnt(i) PROVE Abstract!Next
    <3>1. Abstract!SendGnt(i)
      BY <2>7, GDTL!SMTT("r30") DEF SendGnt, Abstract!SendGnt
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>8. ASSUME NEW i \in NODE, RecvGnt(i) PROVE Abstract!Next
    <3>1. Abstract!RecvGnt(i)
      BY <2>8, GDTL!SMTT("r30") DEF RecvGnt, Abstract!RecvGnt
    <3>2. QED
      BY <3>1, GDTL!SMTT("r10") DEF Abstract!Next
  <2>9. CASE UNCHANGED vars
    BY <2>9, GDTL!SMTT("r30") DEF vars, Abstract!vars
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, GDTL!SMTT("r10")
       DEF Next
<1>3. QED
  BY <1>1, <1>2, GDInvSpec, GDTL!PTL DEF Spec, Refinement, Abstract!Spec
\* END AGENT PROOF tlaplus_examples_GermanProtocol/GermanData_Refinement.tla
====
