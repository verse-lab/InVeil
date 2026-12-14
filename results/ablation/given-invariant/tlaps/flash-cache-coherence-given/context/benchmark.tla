---- MODULE FlashWithMutex ----
EXTENDS FlashWithMutexDefs

IsE(p) == Proc[p].CacheState = "CACHE_E"
IsS(p) == Proc[p].CacheState = "CACHE_S"
IsPutX(q) == UniMsg[q].Cmd = "UNI_PutX"
WbT == WbMsg.Cmd = "WB_Wb"
ShWbT == ShWbMsg.Cmd = "SHWB_ShWb"
HomePut == UniMsg[Home].Cmd = "UNI_Put"
FwdReq(n) == UniMsg[n].Cmd \in {"UNI_Get", "UNI_GetX"} /\ UniMsg[n].Proc # Home
Recorded(q) == (Dir.HeadVld /\ Dir.HeadPtr = q) \/ (q \in Dir.ShrSet /\ RpMsg[q].Cmd = "RP_None")

InvOwner ==
  /\ \A p \in NODE \ {Home} : IsE(p) =>
        Dir.HeadVld /\ (Dir.HeadPtr = p \/ (ShWbMsg.Cmd = "SHWB_FAck" /\ ShWbMsg.Proc = p))
  /\ \A p \in NODE \ {Home} : IsPutX(p) =>
        Dir.HeadVld /\ (Dir.HeadPtr = p \/ (ShWbMsg.Cmd = "SHWB_FAck" /\ ShWbMsg.Proc = p))
  /\ WbT => /\ WbMsg.Proc \in NODE \ {Home}
            /\ Dir.HeadVld
            /\ (Dir.HeadPtr = WbMsg.Proc \/ (ShWbMsg.Cmd = "SHWB_FAck" /\ ShWbMsg.Proc = WbMsg.Proc))
  /\ \A n \in NODE : FwdReq(n) => (Dir.Dirty => (Dir.HeadVld /\ Dir.HeadPtr = UniMsg[n].Proc))
  /\ ShWbMsg.Cmd = "SHWB_FAck" =>
        (Dir.Dirty => (IsE(ShWbMsg.Proc) \/ IsPutX(ShWbMsg.Proc) \/ (WbT /\ WbMsg.Proc = ShWbMsg.Proc)))

InvHome ==
  /\ InvMsg[Home].Cmd = "INV_None"
  /\ RpMsg[Home].Cmd = "RP_None"
  /\ Home \notin Dir.ShrSet
  /\ Home \notin Dir.InvSet

InvDir ==
  /\ Dir.HeadVld => Dir.HeadPtr \in NODE \ {Home}
  /\ Dir.ShrVld => Dir.HeadVld
  /\ ~Dir.ShrVld => Dir.ShrSet = {}
  /\ Dir.Dirty => ~Dir.ShrVld
  /\ Dir.Dirty /\ ~Dir.Local => Dir.HeadVld
  /\ Dir.Dirty /\ Dir.Local => IsE(Home)
  /\ IsE(Home) => Dir.Dirty /\ Dir.Local
  /\ IsS(Home) => Dir.Local /\ ~Dir.Dirty /\ ~Collecting

InvProcUni == \A n \in NODE :
  /\ (Proc[n].ProcCmd = "NODE_None") <=> (UniMsg[n].Cmd = "UNI_None")
  /\ UniMsg[n].Cmd \in {"UNI_Get", "UNI_Put"} => Proc[n].ProcCmd = "NODE_Get"
  /\ UniMsg[n].Cmd \in {"UNI_GetX", "UNI_PutX"} => Proc[n].ProcCmd = "NODE_GetX"
  /\ Proc[n].InvMarked => Proc[n].ProcCmd = "NODE_Get"
  /\ Proc[n].ProcCmd # "NODE_None" => Proc[n].CacheState = "CACHE_I"
  /\ UniMsg[n].Cmd \in {"UNI_Get", "UNI_GetX"} =>
        /\ UniMsg[n].Proc \in NODE
        /\ UniMsg[n].Proc # n
  /\ (UniMsg[n].Cmd = "UNI_Put" /\ n # Home) => RpMsg[n].Cmd = "RP_None"
  /\ (FwdReq(n) /\ UniMsg[n].Cmd = "UNI_Get") => RpMsg[n].Cmd = "RP_None"

InvFwd == \A n \in NODE :
  FwdReq(n) =>
     /\ Dir.Pending /\ ~Dir.Local /\ ~Collecting
     /\ PendReqSrc = n
     /\ FwdCmd = UniMsg[n].Cmd
     /\ NakcMsg.Cmd = "NAKC_None"
     /\ ShWbMsg.Cmd = "SHWB_None"
     /\ UniMsg[Home].Cmd \notin {"UNI_Put", "UNI_PutX"}

InvFwdCmd ==
  /\ FwdCmd \in {"UNI_None", "UNI_Get", "UNI_GetX"}
  /\ FwdCmd # "UNI_None" => PendReqSrc \in NODE /\ FwdReq(PendReqSrc)

InvPending ==
  /\ Dir.Pending <=> (\/ Collecting
                      \/ FwdCmd # "UNI_None"
                      \/ NakcMsg.Cmd = "NAKC_Nakc"
                      \/ ShWbMsg.Cmd # "SHWB_None"
                      \/ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"})
  /\ Collecting => /\ FwdCmd = "UNI_None"
                   /\ NakcMsg.Cmd = "NAKC_None"
                   /\ ShWbMsg.Cmd = "SHWB_None"
                   /\ UniMsg[Home].Cmd \notin {"UNI_Put", "UNI_PutX"}
  /\ NakcMsg.Cmd = "NAKC_Nakc" => /\ ShWbMsg.Cmd = "SHWB_None"
                                  /\ UniMsg[Home].Cmd \notin {"UNI_Put", "UNI_PutX"}
  /\ ShWbMsg.Cmd # "SHWB_None" => /\ UniMsg[Home].Cmd \notin {"UNI_Put", "UNI_PutX"}
                                  /\ ShWbMsg.Proc \in NODE \ {Home}

InvColl ==
  Collecting =>
     /\ ~Dir.ShrVld
     /\ Dir.InvSet # {}
     /\ \A q \in NODE : UniMsg[q].Cmd \in {"UNI_Get", "UNI_GetX"} => UniMsg[q].Proc = Home
     /\ \A q \in NODE : IsPutX(q) => UniMsg[q].Proc = Home /\ PendReqSrc = q

InvInvMsg == \A p \in NODE :
  (InvMsg[p].Cmd # "INV_None") <=> (Collecting /\ p \in Dir.InvSet)

InvExcl ==
  /\ \A p \in NODE : IsE(p) => /\ Dir.Dirty /\ ~WbT /\ ~ShWbT /\ ~HomePut
                               /\ \A q \in NODE : ~IsPutX(q)
                               /\ \A q \in NODE : q # p => ~IsE(q)
  /\ \A p \in NODE : IsPutX(p) => /\ Dir.Dirty /\ ~WbT /\ ~ShWbT /\ ~HomePut
                                  /\ \A q \in NODE : q # p => ~IsPutX(q)
  /\ WbT => Dir.Dirty /\ ~ShWbT /\ ~HomePut
  /\ ShWbT => Dir.Dirty /\ ~HomePut
  /\ HomePut => Dir.Dirty

InvData ==
  /\ \A p \in NODE : IsE(p) => Proc[p].CacheData = CurrData
  /\ \A p \in NODE : IsPutX(p) => UniMsg[p].Data = CurrData
  /\ WbT => WbMsg.Data = CurrData
  /\ ShWbT => ShWbMsg.Data = CurrData
  /\ HomePut => UniMsg[Home].Data = CurrData
  /\ ~Dir.Dirty => MemData = CurrData
  /\ \A p \in NODE : IsS(p) =>
        /\ (Collecting => Proc[p].CacheData = PrevData)
        /\ (~Collecting => Proc[p].CacheData = CurrData)
  /\ \A p \in NODE : (UniMsg[p].Cmd = "UNI_Put" /\ ~Proc[p].InvMarked) =>
        /\ (Collecting => UniMsg[p].Data = PrevData)
        /\ (~Collecting => UniMsg[p].Data = CurrData)

InvShare ==
  /\ \A q \in NODE : IsS(q) => (~Dir.Dirty \/ Collecting \/ ShWbT \/ HomePut)
  /\ \A q \in NODE \ {Home} : (IsS(q) /\ Collecting) => InvMsg[q].Cmd = "INV_Inv"
  /\ \A q \in NODE \ {Home} : (IsS(q) /\ ~Collecting) =>
        \/ Dir.HeadVld /\ Dir.HeadPtr = q
        \/ q \in Dir.ShrSet /\ RpMsg[q].Cmd = "RP_None"
        \/ ShWbT /\ ShWbMsg.Proc = q /\ RpMsg[q].Cmd = "RP_None"
  /\ \A q \in NODE \ {Home} : (UniMsg[q].Cmd = "UNI_Put" /\ ~Proc[q].InvMarked /\ Collecting) =>
        InvMsg[q].Cmd = "INV_Inv"
  /\ \A q \in NODE \ {Home} : (UniMsg[q].Cmd = "UNI_Put" /\ ~Proc[q].InvMarked /\ ~Collecting) =>
        \/ ~Dir.Dirty /\ Recorded(q)
        \/ ShWbT /\ ShWbMsg.Proc = q

Inv ==
  /\ TypeOK
  /\ InvOwner
  /\ InvHome
  /\ InvDir
  /\ InvProcUni
  /\ InvFwd
  /\ InvFwdCmd
  /\ InvPending
  /\ InvColl
  /\ InvInvMsg
  /\ InvExcl
  /\ InvData
  /\ InvShare

GivenInvariant == Inv

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM TypeCorrect == /\ (Spec => []TypeOK)
    /\ (GivenInvariant => TypeOK)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla

THEOREM ReqProgressCorrect == FairSpec => ReqProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla

THEOREM DirProgressCorrect == FairSpec => DirProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla

THEOREM UniProgressCorrect == FairSpec => UniProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla

THEOREM InvProgressCorrect == FairSpec => InvProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla

THEOREM RpProgressCorrect == FairSpec => RpProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla

THEOREM WbProgressCorrect == FairSpec => WbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla

THEOREM ShWbProgressCorrect == FairSpec => ShWbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla

THEOREM NakcProgressCorrect == FairSpec => NakcProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla

THEOREM CacheDataCorrect == /\ (Spec => []CacheDataProp)
    /\ (GivenInvariant => CacheDataProp)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla

THEOREM MemDataCorrect == /\ (Spec => []MemDataProp)
    /\ (GivenInvariant => MemDataProp)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla

THEOREM Lemma_1_Correct == /\ (Spec => []Lemma_1)
    /\ (GivenInvariant => Lemma_1)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla

THEOREM Lemma_2_Correct == /\ (Spec => []Lemma_2)
    /\ (GivenInvariant => Lemma_2)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla

THEOREM Lemma_3_Correct == /\ (Spec => []Lemma_3)
    /\ (GivenInvariant => Lemma_3)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla

THEOREM Lemma_4_Correct == /\ (Spec => []Lemma_4)
    /\ (GivenInvariant => Lemma_4)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
PROOF OMITTED
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
====
