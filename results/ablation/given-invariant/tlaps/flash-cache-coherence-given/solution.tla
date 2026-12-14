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
LOCAL TLP == INSTANCE TLAPS
LOCAL FST == INSTANCE FiniteSetTheorems

WInv == Inv
WNext == Next
WHU(n) == HandleUni(n)
WHI(n) == HandleInv(n)
WHS == HandleShWb
WRep(n) == NI_Replace(n)
WWb == NI_Wb
WNC == NI_Nak_Clear
WA_Store(src, data) == Store(src, data)
WA_PIRemote(src, c) == PI_Remote(src, c)
WA_PIRemoteReplace(src) == PI_Remote_Replace(src)
WA_NILocalGetNak(src) == NI_Local_Get_Nak(src)
WA_NILocalGetGet(src) == NI_Local_Get_Get(src)
WA_NILocalGetPut(src) == NI_Local_Get_Put(src)
WA_NILocalGetXNak(src) == NI_Local_GetX_Nak(src)
WA_NILocalGetXGetX(src) == NI_Local_GetX_GetX(src)
WA_NILocalGetXPutX(src) == NI_Local_GetX_PutX(src)
WA_NIInvAck(src) == NI_InvAck(src)
WA_NIReplace(src) == NI_Replace(src)
WA_PIRemotePutX(dst) == PI_Remote_PutX(dst)
WA_NINak(dst) == NI_Nak(dst)
WA_NIRemotePut(dst) == NI_Remote_Put(dst)
WA_NIRemotePutX(dst) == NI_Remote_PutX(dst)
WA_NIInv(dst) == NI_Inv(dst)
WA_NIRemoteNak(src, dst) == NI_Remote_Nak(src, dst)
WA_NIRemoteGetPut(src, dst) == NI_Remote_Get_Put(src, dst)
WA_NIRemoteGetXPutX(src, dst) == NI_Remote_GetX_PutX(src, dst)
WA_PILocalGetGet == PI_Local_Get_Get
WA_PILocalGetPut == PI_Local_Get_Put
WA_PILocalGetXGetX == PI_Local_GetX_GetX
WA_PILocalGetXPutX == PI_Local_GetX_PutX
WA_PILocalPutX == PI_Local_PutX
WA_PILocalReplace == PI_Local_Replace
WA_NINakClear == NI_Nak_Clear
WA_NILocalPut == NI_Local_Put
WA_NILocalPutXAcksDone == NI_Local_PutXAcksDone
WA_NIWb == NI_Wb
WA_NIFAck == NI_FAck
WA_NIShWb == NI_ShWb

LEMMA IA_Store == ASSUME WInv, NEW src \in NODE, NEW data \in DATA, WA_Store(src, data) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. Store(src, data) BY TLP!Zenon DEF WA_Store
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      Store, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PIRemote == ASSUME WInv, NEW src \in NODE, NEW c \in ReqCmd, WA_PIRemote(src, c) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Remote(src, c) BY TLP!Zenon DEF WA_PIRemote
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote, ReqCmd, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PIRemoteReplace == ASSUME WInv, NEW src \in NODE, WA_PIRemoteReplace(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Remote_Replace(src) BY TLP!Zenon DEF WA_PIRemoteReplace
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetNak == ASSUME WInv, NEW src \in NODE, WA_NILocalGetNak(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_Get_Nak(src) BY TLP!Zenon DEF WA_NILocalGetNak
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetGet == ASSUME WInv, NEW src \in NODE, WA_NILocalGetGet(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_Get_Get(src) BY TLP!Zenon DEF WA_NILocalGetGet
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetPut == ASSUME WInv, NEW src \in NODE, WA_NILocalGetPut(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_Get_Put(src) BY TLP!Zenon DEF WA_NILocalGetPut
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetXNak == ASSUME WInv, NEW src \in NODE, WA_NILocalGetXNak(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_GetX_Nak(src) BY TLP!Zenon DEF WA_NILocalGetXNak
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetXGetX == ASSUME WInv, NEW src \in NODE, WA_NILocalGetXGetX(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_GetX_GetX(src) BY TLP!Zenon DEF WA_NILocalGetXGetX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalGetXPutX == ASSUME WInv, NEW src \in NODE, WA_NILocalGetXPutX(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_GetX_PutX(src) BY TLP!Zenon DEF WA_NILocalGetXPutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK'
<2> USE <1>a, <1>b, UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint
<2>0. /\ UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, FwdCmd, FwdSrc>>
      /\ src # Home
  BY TLP!Zenon DEF NI_Local_GetX_PutX, fwdVars
<2>1. CASE NI_Local_GetX_PutX_Dirty(src)
  BY <2>0, <2>1, TLP!SMTT("r30") DEF TypeOK, NI_Local_GetX_PutX_Dirty, ProcHomeInvalid, pendVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<2>2. CASE NI_Local_GetX_PutX_Grant(src)
  <3> USE <2>0, <2>2 DEF NI_Local_GetX_PutX_Grant
  <3>2. Dir' \in [Pending : BOOLEAN, Local : BOOLEAN, Dirty : BOOLEAN,
                  HeadVld : BOOLEAN, HeadPtr : NodeU, ShrVld : BOOLEAN,
                  ShrSet : SUBSET NODE, InvSet : SUBSET NODE]
    BY TLP!SMTT("r30") DEF TypeOK, NodeU
  <3>3. UniMsg' \in [NODE -> [Cmd : UNI_CMD, Proc : NodeU, Data : DataU]]
    BY TLP!SMTT("r30") DEF TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
  <3>4. Proc' \in [NODE -> [ProcCmd : NODE_CMD, InvMarked : BOOLEAN,
                          CacheState : CACHE_STATE, CacheData : DataU]]
    <4>1. CASE Dir.Local
      BY <4>1, TLP!SMTT("r30") DEF TypeOK, ProcHomeInvalidMarked, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
    <4>2. CASE ~Dir.Local
      BY <4>2, TLP!SMTT("r30") DEF TypeOK, ProcHomeInvalid, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
    <4> QED BY <4>1, <4>2, TLP!Zenon
  <3>6. /\ InvMsg' \in [NODE -> [Cmd : INV_CMD]]
        /\ PendReqSrc' \in NodeU /\ PendReqCmd' \in UniU /\ Collecting' \in BOOLEAN /\ PrevData' \in DATA
    BY TLP!SMTT("r30") DEF TypeOK, pendVars
  <3> QED BY <3>2, <3>3, <3>4, <3>6, TLP!SMTT("r30") DEF TypeOK, pendVars
<2>3. CASE NI_Local_GetX_PutX_Inv(src)
  <3>1. InvNodes({Home, src}) \in SUBSET NODE BY TLP!Zenon DEF InvNodes
  <3> USE <2>0, <2>3 DEF NI_Local_GetX_PutX_Inv
  <3>2. Dir' \in [Pending : BOOLEAN, Local : BOOLEAN, Dirty : BOOLEAN,
                  HeadVld : BOOLEAN, HeadPtr : NodeU, ShrVld : BOOLEAN,
                  ShrSet : SUBSET NODE, InvSet : SUBSET NODE]
    BY <3>1, TLP!SMTT("r30") DEF NodeU
  <3>3. UniMsg' \in [NODE -> [Cmd : UNI_CMD, Proc : NodeU, Data : DataU]]
    BY TLP!SMTT("r30") DEF TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
  <3>4. Proc' \in [NODE -> [ProcCmd : NODE_CMD, InvMarked : BOOLEAN,
                          CacheState : CACHE_STATE, CacheData : DataU]]
    BY TLP!SMTT("r30") DEF TypeOK, ProcHomeInvalidMarked, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
  <3>5. InvMsg' \in [NODE -> [Cmd : INV_CMD]]
    BY TLP!SMTT("r30") DEF INV_CMD
  <3>6. /\ PendReqSrc' \in NodeU /\ PendReqCmd' \in UniU /\ Collecting' \in BOOLEAN /\ PrevData' \in DATA
    BY TLP!SMTT("r30") DEF TypeOK, pendVars, NodeU, UniU, UNI_CMD
  <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6, TLP!SMTT("r30") DEF TypeOK, pendVars
<2> QED BY <2>1, <2>2, <2>3, TLP!Zenon DEF NI_Local_GetX_PutX
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIInvAck == ASSUME WInv, NEW src \in NODE, WA_NIInvAck(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_InvAck(src) BY TLP!Zenon DEF WA_NIInvAck
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_InvAck, NI_InvAck_More, NI_InvAck_Last, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIReplace == ASSUME WInv, NEW src \in NODE, WA_NIReplace(src) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Replace(src) BY TLP!Zenon DEF WA_NIReplace
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PIRemotePutX == ASSUME WInv, NEW dst \in NODE, WA_PIRemotePutX(dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Remote_PutX(dst) BY TLP!Zenon DEF WA_PIRemotePutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NINak == ASSUME WInv, NEW dst \in NODE, WA_NINak(dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Nak(dst) BY TLP!Zenon DEF WA_NINak
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIRemotePut == ASSUME WInv, NEW dst \in NODE, WA_NIRemotePut(dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Remote_Put(dst) BY TLP!Zenon DEF WA_NIRemotePut
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIRemotePutX == ASSUME WInv, NEW dst \in NODE, WA_NIRemotePutX(dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Remote_PutX(dst) BY TLP!Zenon DEF WA_NIRemotePutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIInv == ASSUME WInv, NEW dst \in NODE, WA_NIInv(dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Inv(dst) BY TLP!Zenon DEF WA_NIInv
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Inv, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIRemoteNak == ASSUME WInv, NEW src \in NODE, NEW dst \in NODE, WA_NIRemoteNak(src, dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Remote_Nak(src, dst) BY TLP!Zenon DEF WA_NIRemoteNak
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Nak, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIRemoteGetPut == ASSUME WInv, NEW src \in NODE, NEW dst \in NODE, WA_NIRemoteGetPut(src, dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Remote_Get_Put(src, dst) BY TLP!Zenon DEF WA_NIRemoteGetPut
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIRemoteGetXPutX == ASSUME WInv, NEW src \in NODE, NEW dst \in NODE, WA_NIRemoteGetXPutX(src, dst) PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Remote_GetX_PutX(src, dst) BY TLP!Zenon DEF WA_NIRemoteGetXPutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Remote_GetX_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalGetGet == ASSUME WInv, WA_PILocalGetGet PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_Get_Get BY TLP!Zenon DEF WA_PILocalGetGet
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Get, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalGetPut == ASSUME WInv, WA_PILocalGetPut PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_Get_Put BY TLP!Zenon DEF WA_PILocalGetPut
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Get_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalGetXGetX == ASSUME WInv, WA_PILocalGetXGetX PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_GetX_GetX BY TLP!Zenon DEF WA_PILocalGetXGetX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_GetX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalGetXPutX == ASSUME WInv, WA_PILocalGetXPutX PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_GetX_PutX BY TLP!Zenon DEF WA_PILocalGetXPutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalPutX == ASSUME WInv, WA_PILocalPutX PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_PutX BY TLP!Zenon DEF WA_PILocalPutX
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_PutX, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_PILocalReplace == ASSUME WInv, WA_PILocalReplace PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. PI_Local_Replace BY TLP!Zenon DEF WA_PILocalReplace
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      PI_Local_Replace, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NINakClear == ASSUME WInv, WA_NINakClear PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Nak_Clear BY TLP!Zenon DEF WA_NINakClear
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Nak_Clear, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalPut == ASSUME WInv, WA_NILocalPut PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_Put BY TLP!Zenon DEF WA_NILocalPut
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_Put, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NILocalPutXAcksDone == ASSUME WInv, WA_NILocalPutXAcksDone PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Local_PutXAcksDone BY TLP!Zenon DEF WA_NILocalPutXAcksDone
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Local_PutXAcksDone, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIWb == ASSUME WInv, WA_NIWb PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_Wb BY TLP!Zenon DEF WA_NIWb
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_Wb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIFAck == ASSUME WInv, WA_NIFAck PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_FAck BY TLP!Zenon DEF WA_NIFAck
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>a, <1>b, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF TypeOK, NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_FAck, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA IA_NIShWb == ASSUME WInv, WA_NIShWb PROVE WInv'
<1>0. Inv BY TLP!Zenon DEF WInv
<1>a. NI_ShWb BY TLP!Zenon DEF WA_NIShWb
<1>b. TypeOK BY <1>0, TLP!Zenon DEF Inv
<1>1. TypeOK' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare' BY <1>0, <1>a, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded,
      NI_ShWb, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>c. Inv' BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv
<1> QED BY <1>c, TLP!Zenon DEF WInv

LEMMA InitInv == Init => WInv
<1> SUFFICES ASSUME Init PROVE Inv BY TLP!Zenon DEF WInv
<1>0. PICK h \in NODE, d \in DATA : Init!(h, d) BY TLP!Zenon DEF Init
<1>1. TypeOK BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>3. InvHome BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>4. InvDir BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>5. InvProcUni BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. InvFwd BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>7. InvFwdCmd BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>8. InvPending BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>9. InvColl BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>10. InvInvMsg BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>11. InvExcl BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>12. InvData BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>13. InvShare BY <1>0, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TLP!Zenon DEF Inv

LEMMA NextInv == WInv /\ WNext => WInv'
<1> SUFFICES ASSUME WInv, Next PROVE WInv' BY TLP!Zenon DEF WNext
<1>1. CASE \E src \in NODE, data \in DATA : Store(src, data)
  BY <1>1, IA_Store, TLP!Zenon DEF WA_Store
<1>2. CASE \E src \in NODE :
         \/ \E c \in ReqCmd : PI_Remote(src, c)
         \/ PI_Remote_Replace(src)
         \/ NI_Local_Get_Nak(src) \/ NI_Local_Get_Get(src) \/ NI_Local_Get_Put(src)
         \/ NI_Local_GetX_Nak(src) \/ NI_Local_GetX_GetX(src) \/ NI_Local_GetX_PutX(src)
         \/ NI_InvAck(src) \/ NI_Replace(src)
  BY <1>2, IA_PIRemote, IA_PIRemoteReplace, IA_NILocalGetNak, IA_NILocalGetGet, IA_NILocalGetPut, IA_NILocalGetXNak, IA_NILocalGetXGetX, IA_NILocalGetXPutX, IA_NIInvAck, IA_NIReplace, TLP!Zenon DEF WA_PIRemote, WA_PIRemoteReplace, WA_NILocalGetNak, WA_NILocalGetGet, WA_NILocalGetPut, WA_NILocalGetXNak, WA_NILocalGetXGetX, WA_NILocalGetXPutX, WA_NIInvAck, WA_NIReplace
<1>3. CASE \E dst \in NODE :
         \/ PI_Remote_PutX(dst)
         \/ NI_Nak(dst) \/ NI_Remote_Put(dst) \/ NI_Remote_PutX(dst) \/ NI_Inv(dst)
  BY <1>3, IA_PIRemotePutX, IA_NINak, IA_NIRemotePut, IA_NIRemotePutX, IA_NIInv, TLP!Zenon DEF WA_PIRemotePutX, WA_NINak, WA_NIRemotePut, WA_NIRemotePutX, WA_NIInv
<1>4. CASE \E src \in NODE, dst \in NODE :
         \/ NI_Remote_Nak(src, dst) \/ NI_Remote_Get_Put(src, dst)
         \/ NI_Remote_GetX_PutX(src, dst)
  BY <1>4, IA_NIRemoteNak, IA_NIRemoteGetPut, IA_NIRemoteGetXPutX, TLP!Zenon DEF WA_NIRemoteNak, WA_NIRemoteGetPut, WA_NIRemoteGetXPutX
<1>5. CASE \/ PI_Local_Get_Get \/ PI_Local_Get_Put
           \/ PI_Local_GetX_GetX \/ PI_Local_GetX_PutX
           \/ PI_Local_PutX \/ PI_Local_Replace
  BY <1>5, IA_PILocalGetGet, IA_PILocalGetPut, IA_PILocalGetXGetX, IA_PILocalGetXPutX, IA_PILocalPutX, IA_PILocalReplace, TLP!Zenon DEF WA_PILocalGetGet, WA_PILocalGetPut, WA_PILocalGetXGetX, WA_PILocalGetXPutX, WA_PILocalPutX, WA_PILocalReplace
<1>6. CASE \/ NI_Nak_Clear \/ NI_Local_Put \/ NI_Local_PutXAcksDone
           \/ NI_Wb \/ NI_FAck \/ NI_ShWb
  BY <1>6, IA_NINakClear, IA_NILocalPut, IA_NILocalPutXAcksDone, IA_NIWb, IA_NIFAck, IA_NIShWb, TLP!Zenon DEF WA_NINakClear, WA_NILocalPut, WA_NILocalPutXAcksDone, WA_NIWb, WA_NIFAck, WA_NIShWb
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, TLP!Zenon DEF Next

LEMMA StutterInv == WInv /\ UNCHANGED vars => WInv'
<1> SUFFICES ASSUME WInv, UNCHANGED vars PROVE WInv' BY TLP!Zenon
<1>1. Inv BY TLP!Zenon DEF WInv
<1>2. Inv' BY <1>1, TLP!SMTT("r30") DEF vars, pendVars, fwdVars, Inv, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1> QED BY <1>2, TLP!Zenon DEF WInv

LEMMA SpecInv == Spec => []WInv
<1>1. Init => WInv BY InitInv
<1>2. WInv /\ [Next]_vars => WInv' BY NextInv, StutterInv, TLP!Zenon DEF WNext
<1> QED BY <1>1, <1>2, TLP!PTL DEF Spec

LEMMA FairInv == FairSpec => []WInv
BY SpecInv, TLP!PTL DEF FairSpec, Spec

LEMMA WInvInv == WInv => Inv
BY TLP!Zenon DEF WInv


LU_None(n) == UniMsg[n].Cmd = "UNI_None"
LU_Nak(n)  == UniMsg[n].Cmd = "UNI_Nak"
LU_Put(n)  == UniMsg[n].Cmd = "UNI_Put"
LU_PutX(n) == UniMsg[n].Cmd = "UNI_PutX"
LU_GH(n)   == UniMsg[n].Cmd = "UNI_Get" /\ UniMsg[n].Proc = Home
LU_GHR(n)  == LU_GH(n) /\ RpMsg[n].Cmd = "RP_Replace"
LU_GHok(n) == LU_GH(n) /\ RpMsg[n].Cmd # "RP_Replace"
LU_GXH(n)  == UniMsg[n].Cmd = "UNI_GetX" /\ UniMsg[n].Proc = Home
LU_FG(n)   == UniMsg[n].Cmd = "UNI_Get" /\ UniMsg[n].Proc # Home
LU_FGX(n)  == UniMsg[n].Cmd = "UNI_GetX" /\ UniMsg[n].Proc # Home

NLXPDirty_W(src) ==
    /\ src # Home
    /\ UniMsg[src].Cmd = "UNI_GetX"
    /\ UniMsg[src].Proc = Home
    /\ ~Dir.Pending
    /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
    /\ NI_Local_GetX_PutX_Dirty(src)
    /\ UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>>

NLXPGrant_W(src) ==
    /\ src # Home
    /\ UniMsg[src].Cmd = "UNI_GetX"
    /\ UniMsg[src].Proc = Home
    /\ ~Dir.Pending
    /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
    /\ NI_Local_GetX_PutX_Grant(src)
    /\ UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>>

NLXPInv_W(src) ==
    /\ src # Home
    /\ UniMsg[src].Cmd = "UNI_GetX"
    /\ UniMsg[src].Proc = Home
    /\ ~Dir.Pending
    /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
    /\ NI_Local_GetX_PutX_Inv(src)
    /\ UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>>

NIAckMore_W(src) ==
    /\ src # Home
    /\ InvMsg[src].Cmd = "INV_InvAck"
    /\ Dir.Pending /\ src \in Dir.InvSet
    /\ InvMsg' = [InvMsg EXCEPT ![src] = [Cmd |-> "INV_None"]]
    /\ NI_InvAck_More(src)
    /\ UNCHANGED <<Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                   CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars>>

NIAckLast_W(src) ==
    /\ src # Home
    /\ InvMsg[src].Cmd = "INV_InvAck"
    /\ Dir.Pending /\ src \in Dir.InvSet
    /\ InvMsg' = [InvMsg EXCEPT ![src] = [Cmd |-> "INV_None"]]
    /\ NI_InvAck_Last(src)
    /\ UNCHANGED <<Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                   CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars>>

LD_HomeP(x) == Dir.Pending /\ Home = x /\ UniMsg[x].Cmd \in {"UNI_Put", "UNI_PutX"}
LD_Fwd(x)   == Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc = x
LD_Mid      == Dir.Pending /\ (\/ NakcMsg.Cmd = "NAKC_Nakc"
                               \/ ShWbMsg.Cmd # "SHWB_None"
                               \/ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"})
LD_CS(S)    == Collecting /\ Dir.InvSet \subseteq S

LEMMA LP_Nak == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_Nak(n)) /\ [WNext]_vars => (LU_Nak(n))' \/ (LU_None(n))'
    /\ WInv /\ (LU_Nak(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
<1>1. WInv /\ (LU_Nak(n)) /\ [WNext]_vars => (LU_Nak(n))' \/ (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_Nak(n), [WNext]_vars PROVE (LU_Nak(n))' \/ (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_Nak, LU_None, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_Nak(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_Nak(n), <<WHU(n)>>_vars PROVE (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_Nak, LU_None, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Put == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_Put(n)) /\ [WNext]_vars => (LU_Put(n))' \/ (LU_None(n))'
    /\ WInv /\ (LU_Put(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
<1>1. WInv /\ (LU_Put(n)) /\ [WNext]_vars => (LU_Put(n))' \/ (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_Put(n), [WNext]_vars PROVE (LU_Put(n))' \/ (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_Put, LU_None, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_Put(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_Put(n), <<WHU(n)>>_vars PROVE (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_Put, LU_None, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_PutX == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_PutX(n)) /\ [WNext]_vars => (LU_PutX(n))' \/ (LU_None(n))'
    /\ WInv /\ (LU_PutX(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
<1>1. WInv /\ (LU_PutX(n)) /\ [WNext]_vars => (LU_PutX(n))' \/ (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_PutX(n), [WNext]_vars PROVE (LU_PutX(n))' \/ (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_PutX, LU_None, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_PutX(n)) /\ <<WHU(n)>>_vars => (LU_None(n))'
  <2> SUFFICES ASSUME WInv, LU_PutX(n), <<WHU(n)>>_vars PROVE (LU_None(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_PutX, LU_None, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_FG == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_FG(n)) /\ [WNext]_vars => (LU_FG(n))' \/ (LU_Nak(n) \/ LU_Put(n))'
    /\ WInv /\ (LU_FG(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n))'
<1>1. WInv /\ (LU_FG(n)) /\ [WNext]_vars => (LU_FG(n))' \/ (LU_Nak(n) \/ LU_Put(n))'
  <2> SUFFICES ASSUME WInv, LU_FG(n), [WNext]_vars PROVE (LU_FG(n))' \/ (LU_Nak(n) \/ LU_Put(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_FG, LU_Nak, LU_Put, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_FG(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n))'
  <2> SUFFICES ASSUME WInv, LU_FG(n), <<WHU(n)>>_vars PROVE (LU_Nak(n) \/ LU_Put(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_FG, LU_Nak, LU_Put, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_FGX == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_FGX(n)) /\ [WNext]_vars => (LU_FGX(n))' \/ (LU_Nak(n) \/ LU_PutX(n))'
    /\ WInv /\ (LU_FGX(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n))'
<1>1. WInv /\ (LU_FGX(n)) /\ [WNext]_vars => (LU_FGX(n))' \/ (LU_Nak(n) \/ LU_PutX(n))'
  <2> SUFFICES ASSUME WInv, LU_FGX(n), [WNext]_vars PROVE (LU_FGX(n))' \/ (LU_Nak(n) \/ LU_PutX(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_FGX, LU_Nak, LU_PutX, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_FGX(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n))'
  <2> SUFFICES ASSUME WInv, LU_FGX(n), <<WHU(n)>>_vars PROVE (LU_Nak(n) \/ LU_PutX(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_FGX, LU_Nak, LU_PutX, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_GHR == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_GHR(n)) /\ [WNext]_vars => (LU_GHR(n))' \/ (LU_GHok(n))'
    /\ WInv /\ (LU_GHR(n)) /\ <<WRep(n)>>_vars => (LU_GHok(n))'
<1>1. WInv /\ (LU_GHR(n)) /\ [WNext]_vars => (LU_GHR(n))' \/ (LU_GHok(n))'
  <2> SUFFICES ASSUME WInv, LU_GHR(n), [WNext]_vars PROVE (LU_GHR(n))' \/ (LU_GHok(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_GHR, LU_GHok, LU_GH, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_GHR(n)) /\ <<WRep(n)>>_vars => (LU_GHok(n))'
  <2> SUFFICES ASSUME WInv, LU_GHR(n), <<WRep(n)>>_vars PROVE (LU_GHok(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<NI_Replace(n)>>_vars BY TLP!Zenon DEF WRep
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LU_GHR, LU_GHok, LU_GH, NI_Replace, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_GHok == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_GHok(n)) /\ [WNext]_vars => (LU_GHok(n))' \/ (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))'
    /\ WInv /\ (LU_GHok(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))'
<1>1. WInv /\ (LU_GHok(n)) /\ [WNext]_vars => (LU_GHok(n))' \/ (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))'
  <2> SUFFICES ASSUME WInv, LU_GHok(n), [WNext]_vars PROVE (LU_GHok(n))' \/ (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvDir, LU_GHok, LU_GH, LU_Nak, LU_Put, LU_FG, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_GHok(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))'
  <2> SUFFICES ASSUME WInv, LU_GHok(n), <<WHU(n)>>_vars PROVE (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvDir, LU_GHok, LU_GH, LU_Nak, LU_Put, LU_FG, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_GXH == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LU_GXH(n)) /\ [WNext]_vars => (LU_GXH(n))' \/ (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))'
    /\ WInv /\ (LU_GXH(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))'
<1>1. WInv /\ (LU_GXH(n)) /\ [WNext]_vars => (LU_GXH(n))' \/ (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))'
  <2> SUFFICES ASSUME WInv, LU_GXH(n), [WNext]_vars PROVE (LU_GXH(n))' \/ (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvDir, LU_GXH, LU_Nak, LU_PutX, LU_FGX, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LU_GXH(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))'
  <2> SUFFICES ASSUME WInv, LU_GXH(n), <<WHU(n)>>_vars PROVE (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvDir, LU_GXH, LU_Nak, LU_PutX, LU_FGX, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Inv1 == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_Inv")' \/ (InvMsg[n].Cmd = "INV_InvAck")'
    /\ WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_InvAck")'
<1>1. WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_Inv")' \/ (InvMsg[n].Cmd = "INV_InvAck")'
  <2> SUFFICES ASSUME WInv, InvMsg[n].Cmd = "INV_Inv", [WNext]_vars PROVE (InvMsg[n].Cmd = "INV_Inv")' \/ (InvMsg[n].Cmd = "INV_InvAck")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvHome, InvInvMsg, InvPending, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_InvAck")'
  <2> SUFFICES ASSUME WInv, InvMsg[n].Cmd = "INV_Inv", <<WHI(n)>>_vars PROVE (InvMsg[n].Cmd = "INV_InvAck")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleInv(n)>>_vars BY TLP!Zenon DEF WHI
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvHome, HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Inv2 == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_InvAck")' \/ (InvMsg[n].Cmd = "INV_None")'
    /\ WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_None")'
<1>1. WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_InvAck")' \/ (InvMsg[n].Cmd = "INV_None")'
  <2> SUFFICES ASSUME WInv, InvMsg[n].Cmd = "INV_InvAck", [WNext]_vars PROVE (InvMsg[n].Cmd = "INV_InvAck")' \/ (InvMsg[n].Cmd = "INV_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvHome, InvInvMsg, InvPending, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_None")'
  <2> SUFFICES ASSUME WInv, InvMsg[n].Cmd = "INV_InvAck", <<WHI(n)>>_vars PROVE (InvMsg[n].Cmd = "INV_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleInv(n)>>_vars BY TLP!Zenon DEF WHI
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvHome, HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_ShWb == 
    /\ WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (ShWbMsg.Cmd # "SHWB_None")' \/ (ShWbMsg.Cmd = "SHWB_None")'
    /\ WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (ShWbMsg.Cmd = "SHWB_None")'
<1>1. WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (ShWbMsg.Cmd # "SHWB_None")' \/ (ShWbMsg.Cmd = "SHWB_None")'
  <2> SUFFICES ASSUME WInv, ShWbMsg.Cmd # "SHWB_None", [WNext]_vars PROVE (ShWbMsg.Cmd # "SHWB_None")' \/ (ShWbMsg.Cmd = "SHWB_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (ShWbMsg.Cmd = "SHWB_None")'
  <2> SUFFICES ASSUME WInv, ShWbMsg.Cmd # "SHWB_None", <<WHS>>_vars PROVE (ShWbMsg.Cmd = "SHWB_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleShWb>>_vars BY TLP!Zenon DEF WHS
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, HandleShWb, NI_FAck, NI_ShWb, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Rp == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ [WNext]_vars => (RpMsg[n].Cmd = "RP_Replace")' \/ (RpMsg[n].Cmd = "RP_None")'
    /\ WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ <<WRep(n)>>_vars => (RpMsg[n].Cmd = "RP_None")'
<1>1. WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ [WNext]_vars => (RpMsg[n].Cmd = "RP_Replace")' \/ (RpMsg[n].Cmd = "RP_None")'
  <2> SUFFICES ASSUME WInv, RpMsg[n].Cmd = "RP_Replace", [WNext]_vars PROVE (RpMsg[n].Cmd = "RP_Replace")' \/ (RpMsg[n].Cmd = "RP_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ <<WRep(n)>>_vars => (RpMsg[n].Cmd = "RP_None")'
  <2> SUFFICES ASSUME WInv, RpMsg[n].Cmd = "RP_Replace", <<WRep(n)>>_vars PROVE (RpMsg[n].Cmd = "RP_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<NI_Replace(n)>>_vars BY TLP!Zenon DEF WRep
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Replace, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Wb == 
    /\ WInv /\ (WbMsg.Cmd = "WB_Wb") /\ [WNext]_vars => (WbMsg.Cmd = "WB_Wb")' \/ (WbMsg.Cmd = "WB_None")'
    /\ WInv /\ (WbMsg.Cmd = "WB_Wb") /\ <<WWb>>_vars => (WbMsg.Cmd = "WB_None")'
<1>1. WInv /\ (WbMsg.Cmd = "WB_Wb") /\ [WNext]_vars => (WbMsg.Cmd = "WB_Wb")' \/ (WbMsg.Cmd = "WB_None")'
  <2> SUFFICES ASSUME WInv, WbMsg.Cmd = "WB_Wb", [WNext]_vars PROVE (WbMsg.Cmd = "WB_Wb")' \/ (WbMsg.Cmd = "WB_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (WbMsg.Cmd = "WB_Wb") /\ <<WWb>>_vars => (WbMsg.Cmd = "WB_None")'
  <2> SUFFICES ASSUME WInv, WbMsg.Cmd = "WB_Wb", <<WWb>>_vars PROVE (WbMsg.Cmd = "WB_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<NI_Wb>>_vars BY TLP!Zenon DEF WWb
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Wb, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LP_Nakc == 
    /\ WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (NakcMsg.Cmd = "NAKC_Nakc")' \/ (NakcMsg.Cmd = "NAKC_None")'
    /\ WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (NakcMsg.Cmd = "NAKC_None")'
<1>1. WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (NakcMsg.Cmd = "NAKC_Nakc")' \/ (NakcMsg.Cmd = "NAKC_None")'
  <2> SUFFICES ASSUME WInv, NakcMsg.Cmd = "NAKC_Nakc", [WNext]_vars PROVE (NakcMsg.Cmd = "NAKC_Nakc")' \/ (NakcMsg.Cmd = "NAKC_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (NakcMsg.Cmd = "NAKC_None")'
  <2> SUFFICES ASSUME WInv, NakcMsg.Cmd = "NAKC_Nakc", <<WNC>>_vars PROVE (NakcMsg.Cmd = "NAKC_None")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<NI_Nak_Clear>>_vars BY TLP!Zenon DEF WNC
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Nak_Clear, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_NakcL == 
    /\ WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")' \/ (~Dir.Pending)'
    /\ WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (~Dir.Pending)'
<1>1. WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")' \/ (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc", [WNext]_vars PROVE (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")' \/ (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc", <<WNC>>_vars PROVE (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<NI_Nak_Clear>>_vars BY TLP!Zenon DEF WNC
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Nak_Clear, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_ShWbL == 
    /\ WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")' \/ (~Dir.Pending)'
    /\ WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (~Dir.Pending)'
<1>1. WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")' \/ (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None", [WNext]_vars PROVE (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")' \/ (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None", <<WHS>>_vars PROVE (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleShWb>>_vars BY TLP!Zenon DEF WHS
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, HandleShWb, NI_FAck, NI_ShWb, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_HomePL == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LD_HomeP(n)) /\ [WNext]_vars => (LD_HomeP(n))' \/ (~Dir.Pending)'
    /\ WInv /\ (LD_HomeP(n)) /\ <<WHU(n)>>_vars => (~Dir.Pending)'
<1>1. WInv /\ (LD_HomeP(n)) /\ [WNext]_vars => (LD_HomeP(n))' \/ (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_HomeP(n), [WNext]_vars PROVE (LD_HomeP(n))' \/ (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LD_HomeP, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LD_HomeP(n)) /\ <<WHU(n)>>_vars => (~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_HomeP(n), <<WHU(n)>>_vars PROVE (~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, LD_HomeP, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_FwdL == ASSUME NEW n \in NODE PROVE
    /\ WInv /\ (LD_Fwd(n)) /\ [WNext]_vars => (LD_Fwd(n))' \/ (LD_Mid \/ ~Dir.Pending)'
    /\ WInv /\ (LD_Fwd(n)) /\ <<WHU(n)>>_vars => (LD_Mid \/ ~Dir.Pending)'
<1>1. WInv /\ (LD_Fwd(n)) /\ [WNext]_vars => (LD_Fwd(n))' \/ (LD_Mid \/ ~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_Fwd(n), [WNext]_vars PROVE (LD_Fwd(n))' \/ (LD_Mid \/ ~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvFwd, InvFwdCmd, InvPending, FwdReq, LD_Fwd, LD_Mid, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LD_Fwd(n)) /\ <<WHU(n)>>_vars => (LD_Mid \/ ~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_Fwd(n), <<WHU(n)>>_vars PROVE (LD_Mid \/ ~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleUni(n)>>_vars BY TLP!Zenon DEF WHU
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvProcUni, InvFwd, InvFwdCmd, InvPending, FwdReq, LD_Fwd, LD_Mid, HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_CI1 == ASSUME NEW S \in SUBSET NODE, NEW n \in NODE PROVE
    /\ WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv")' \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")'
    /\ WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")'
<1>1. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv")' \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")'
  <2> SUFFICES ASSUME WInv, LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv", [WNext]_vars PROVE (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv")' \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvColl, InvInvMsg, InvPending, InvHome, LD_CS, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")'
  <2> SUFFICES ASSUME WInv, LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv", <<WHI(n)>>_vars PROVE (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleInv(n)>>_vars BY TLP!Zenon DEF WHI
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvColl, InvInvMsg, InvPending, InvHome, LD_CS, HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA LPD_CI2 == ASSUME NEW S \in SUBSET NODE, NEW n \in NODE PROVE
    /\ WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' \/ (LD_CS(S) \/ ~Dir.Pending)'
    /\ WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (LD_CS(S) \/ ~Dir.Pending)'
<1>1. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' \/ (LD_CS(S) \/ ~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck", [WNext]_vars PROVE (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' \/ (LD_CS(S) \/ ~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. [Next]_vars BY TLP!Zenon DEF WNext
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvColl, InvInvMsg, InvPending, InvHome, LD_CS, Next, vars, pendVars, fwdVars, InvNodes, NI_FAck, NI_Inv, NI_InvAck, NI_InvAck_Last, NI_InvAck_More, NI_Local_GetX_GetX, NI_Local_GetX_Nak, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Local_Get_Get, NI_Local_Get_Nak, NI_Local_Get_Put, NI_Local_Put, NI_Local_PutXAcksDone, NI_Nak, NI_Nak_Clear, NI_Remote_GetX_PutX, NI_Remote_Get_Put, NI_Remote_Nak, NI_Remote_Put, NI_Remote_PutX, NI_Replace, NI_ShWb, NI_Wb, NoOtherSharers, PI_Local_GetX_GetX, PI_Local_GetX_PutX, PI_Local_GetX_PutX_Grant, PI_Local_GetX_PutX_Inv, PI_Local_Get_Get, PI_Local_Get_Put, PI_Local_PutX, PI_Local_Replace, PI_Remote, PI_Remote_PutX, PI_Remote_Replace, ProcHomeInvalid, ProcHomeInvalidMarked, ReqCmd, Store
<1>2. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (LD_CS(S) \/ ~Dir.Pending)'
  <2> SUFFICES ASSUME WInv, LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck", <<WHI(n)>>_vars PROVE (LD_CS(S) \/ ~Dir.Pending)' BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2>2. <<HandleInv(n)>>_vars BY TLP!Zenon DEF WHI
  <2> QED BY <2>1, <2>2, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, InvColl, InvInvMsg, InvPending, InvHome, LD_CS, HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, vars, pendVars, fwdVars
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA BrU_Nak == \A n \in NODE : ENABLED (NI_Nak(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LGN == \A n \in NODE : ENABLED (NI_Local_Get_Nak(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI1, rule disjI1, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LGG == \A n \in NODE : ENABLED (NI_Local_Get_Get(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI1, rule disjI1, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LGP == \A n \in NODE : ENABLED (NI_Local_Get_Put(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI1, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LXN == \A n \in NODE : ENABLED (NI_Local_GetX_Nak(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI1, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LXG == \A n \in NODE : ENABLED (NI_Local_GetX_GetX(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI1, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LXPD == \A n \in NODE : ENABLED (NLXPDirty_W(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (intro conjI), assumption+, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NLXPDirty_W, vars, pendVars, fwdVars

LEMMA BrU_LXPG == \A n \in NODE : ENABLED (NLXPGrant_W(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (intro conjI), assumption+, rule disjI2, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NLXPGrant_W, vars, pendVars, fwdVars

LEMMA BrU_LXPI == \A n \in NODE : ENABLED (NLXPInv_W(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (intro conjI), assumption+, rule disjI2, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, NLXPInv_W, vars, pendVars, fwdVars

LEMMA BrU_RP == \A n \in NODE : ENABLED (NI_Remote_Put(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_RPX == \A n \in NODE : ENABLED (NI_Remote_PutX(n) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LP == \A n \in NODE : n = Home => (ENABLED (NI_Local_Put /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars)
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, (intro conjI), assumption, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_LPX == \A n \in NODE : n = Home => (ENABLED (NI_Local_PutXAcksDone /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars)
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, (intro conjI), assumption, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_RN == \A n, d \in NODE : ENABLED (NI_Remote_Nak(n, d) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule bExI[rotated], (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_RGP == \A n, d \in NODE : ENABLED (NI_Remote_Get_Put(n, d) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule bExI[rotated], (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrU_RGXP == \A n, d \in NODE : ENABLED (NI_Remote_GetX_PutX(n, d) /\ UniMsg' # UniMsg) => ENABLED <<HandleUni(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule bExI[rotated], (intro conjI), assumption+, blast)", 200) DEF HandleUni, NI_Nak, NI_Local_Get_Nak, NI_Local_Get_Get, NI_Local_Get_Put, NI_Local_GetX_Nak, NI_Local_GetX_GetX, NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NI_Remote_Put, NI_Remote_PutX, NI_Local_Put, NI_Local_PutXAcksDone, NI_Remote_Nak, NI_Remote_Get_Put, NI_Remote_GetX_PutX, vars, pendVars, fwdVars

LEMMA BrI_Inv == \A n \in NODE : ENABLED (NI_Inv(n) /\ InvMsg' # InvMsg) => ENABLED <<HandleInv(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, vars, pendVars, fwdVars

LEMMA BrI_More == \A n \in NODE : ENABLED (NIAckMore_W(n) /\ InvMsg' # InvMsg) => ENABLED <<HandleInv(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, (intro conjI), assumption+, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, NIAckMore_W, vars, pendVars, fwdVars

LEMMA BrI_Last == \A n \in NODE : ENABLED (NIAckLast_W(n) /\ InvMsg' # InvMsg) => ENABLED <<HandleInv(n)>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, (intro conjI), assumption+, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleInv, NI_Inv, NI_InvAck, NI_InvAck_More, NI_InvAck_Last, NIAckLast_W, vars, pendVars, fwdVars

LEMMA BrS_FAck == ENABLED (NI_FAck /\ ShWbMsg' # ShWbMsg) => ENABLED <<HandleShWb>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI1, (intro conjI), assumption+, blast)", 200) DEF HandleShWb, NI_FAck, NI_ShWb, vars, pendVars, fwdVars

LEMMA BrS_ShWb == ENABLED (NI_ShWb /\ ShWbMsg' # ShWbMsg) => ENABLED <<HandleShWb>>_vars
BY TLP!ExpandENABLED, TLP!IsaMT("(intro bAllI impI, elim exE conjE, intro exI conjI, rule disjI2, (intro conjI), assumption+, blast)", 200) DEF HandleShWb, NI_FAck, NI_ShWb, vars, pendVars, fwdVars

LEMMA EnW_Nak == ASSUME NEW n \in NODE, WInv, LU_Nak(n)
    PROVE ENABLED (NI_Nak(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Nak

LEMMA EnW_RP == ASSUME NEW n \in NODE, WInv, LU_Put(n), n # Home
    PROVE ENABLED (NI_Remote_Put(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_Put

LEMMA EnW_LP == ASSUME NEW n \in NODE, WInv, LU_Put(n), n = Home
    PROVE ENABLED (NI_Local_Put /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_Put

LEMMA EnW_RPX == ASSUME NEW n \in NODE, WInv, LU_PutX(n), n # Home
    PROVE ENABLED (NI_Remote_PutX(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_PutX

LEMMA EnW_LPX == ASSUME NEW n \in NODE, WInv, LU_PutX(n), n = Home
    PROVE ENABLED (NI_Local_PutXAcksDone /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_PutXAcksDone

LEMMA EnW_RNG == ASSUME NEW n \in NODE, NEW d \in NODE, WInv, LU_FG(n), UniMsg[n].Proc = d, Proc[d].CacheState # "CACHE_E"
    PROVE ENABLED (NI_Remote_Nak(n, d) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_Nak

LEMMA EnW_RGP == ASSUME NEW n \in NODE, NEW d \in NODE, WInv, LU_FG(n), UniMsg[n].Proc = d, Proc[d].CacheState = "CACHE_E"
    PROVE ENABLED (NI_Remote_Get_Put(n, d) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_Get_Put

LEMMA EnW_RNGX == ASSUME NEW n \in NODE, NEW d \in NODE, WInv, LU_FGX(n), UniMsg[n].Proc = d, Proc[d].CacheState # "CACHE_E"
    PROVE ENABLED (NI_Remote_Nak(n, d) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_Nak

LEMMA EnW_RGXP == ASSUME NEW n \in NODE, NEW d \in NODE, WInv, LU_FGX(n), UniMsg[n].Proc = d, Proc[d].CacheState = "CACHE_E"
    PROVE ENABLED (NI_Remote_GetX_PutX(n, d) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Remote_GetX_PutX

LEMMA EnW_LGN == ASSUME NEW n \in NODE, WInv, LU_GHok(n), \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
    PROVE ENABLED (NI_Local_Get_Nak(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_Get_Nak

LEMMA EnW_LGG == ASSUME NEW n \in NODE, WInv, LU_GHok(n), ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
    PROVE ENABLED (NI_Local_Get_Get(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_Get_Get

LEMMA EnW_LGP == ASSUME NEW n \in NODE, WInv, LU_GHok(n), ~Dir.Pending /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
    PROVE ENABLED (NI_Local_Get_Put(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_Get_Put

LEMMA EnW_LXN == ASSUME NEW n \in NODE, WInv, LU_GXH(n), \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
    PROVE ENABLED (NI_Local_GetX_Nak(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_GetX_Nak

LEMMA EnW_LXG == ASSUME NEW n \in NODE, WInv, LU_GXH(n), ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
    PROVE ENABLED (NI_Local_GetX_GetX(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Local_GetX_GetX

LEMMA EnW_LXPD == ASSUME NEW n \in NODE, WInv, LU_GXH(n), ~Dir.Pending, Dir.Dirty, Dir.Local /\ Proc[Home].CacheState = "CACHE_E"
    PROVE ENABLED (NLXPDirty_W(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NLXPDirty_W, NI_Local_GetX_PutX_Dirty

LEMMA EnW_LXPG == ASSUME NEW n \in NODE, WInv, LU_GXH(n), ~Dir.Pending, ~Dir.Dirty, NoOtherSharers(n)
    PROVE ENABLED (NLXPGrant_W(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NLXPGrant_W, NI_Local_GetX_PutX_Grant

LEMMA EnW_LXPI == ASSUME NEW n \in NODE, WInv, LU_GXH(n), ~Dir.Pending, ~Dir.Dirty, ~NoOtherSharers(n)
    PROVE ENABLED (NLXPInv_W(n) /\ UniMsg' # UniMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NLXPInv_W, NI_Local_GetX_PutX_Inv

LEMMA EnW_Inv == ASSUME NEW n \in NODE, WInv, InvMsg[n].Cmd = "INV_Inv"
    PROVE ENABLED (NI_Inv(n) /\ InvMsg' # InvMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_Inv

LEMMA EnW_More == ASSUME NEW n \in NODE, WInv, InvMsg[n].Cmd = "INV_InvAck", Dir.InvSet \ {n} # {}
    PROVE ENABLED (NIAckMore_W(n) /\ InvMsg' # InvMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NIAckMore_W, NI_InvAck_More

LEMMA EnW_Last == ASSUME NEW n \in NODE, WInv, InvMsg[n].Cmd = "INV_InvAck", Dir.InvSet \ {n} = {}
    PROVE ENABLED (NIAckLast_W(n) /\ InvMsg' # InvMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NIAckLast_W, NI_InvAck_Last

LEMMA EnW_FAck == ASSUME WInv, ShWbMsg.Cmd = "SHWB_FAck"
    PROVE ENABLED (NI_FAck /\ ShWbMsg' # ShWbMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_FAck

LEMMA EnW_ShWb == ASSUME WInv, ShWbMsg.Cmd = "SHWB_ShWb"
    PROVE ENABLED (NI_ShWb /\ ShWbMsg' # ShWbMsg)
<1>1. Inv BY TLP!Zenon DEF WInv
<1> QED BY <1>1, TLP!ExpandENABLED, TLP!SMTT("r30"), UndefNotInNODE, UndefNotInDATA, NODEDATADisjoint DEF Inv, TypeOK, InvProcUni, InvDir, InvHome, InvInvMsg, InvPending, LU_None, LU_Nak, LU_Put, LU_PutX, LU_GH, LU_GHR, LU_GHok, LU_GXH, LU_FG, LU_FGX, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, NI_ShWb

LEMMA EnHU_Nak == ASSUME NEW n \in NODE, WInv, LU_Nak(n) PROVE ENABLED <<HandleUni(n)>>_vars
BY EnW_Nak, BrU_Nak, TLP!Zenon

LEMMA EnHU_Put == ASSUME NEW n \in NODE, WInv, LU_Put(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. CASE n # Home BY <1>1, EnW_RP, BrU_RP, TLP!Zenon
<1>2. CASE n = Home BY <1>2, EnW_LP, BrU_LP, TLP!Zenon
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA EnHU_PutX == ASSUME NEW n \in NODE, WInv, LU_PutX(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. CASE n # Home BY <1>1, EnW_RPX, BrU_RPX, TLP!Zenon
<1>2. CASE n = Home BY <1>2, EnW_LPX, BrU_LPX, TLP!Zenon
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA EnHU_FG == ASSUME NEW n \in NODE, WInv, LU_FG(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>0. UniMsg[n].Proc \in NODE BY WInvInv, TLP!SMTT("r30") DEF Inv, InvProcUni, LU_FG
<1>1. CASE Proc[UniMsg[n].Proc].CacheState # "CACHE_E" BY <1>0, <1>1, EnW_RNG, BrU_RN, TLP!Zenon
<1>2. CASE Proc[UniMsg[n].Proc].CacheState = "CACHE_E" BY <1>0, <1>2, EnW_RGP, BrU_RGP, TLP!Zenon
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA EnHU_FGX == ASSUME NEW n \in NODE, WInv, LU_FGX(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>0. UniMsg[n].Proc \in NODE BY WInvInv, TLP!SMTT("r30") DEF Inv, InvProcUni, LU_FGX
<1>1. CASE Proc[UniMsg[n].Proc].CacheState # "CACHE_E" BY <1>0, <1>1, EnW_RNGX, BrU_RN, TLP!Zenon
<1>2. CASE Proc[UniMsg[n].Proc].CacheState = "CACHE_E" BY <1>0, <1>2, EnW_RGXP, BrU_RGXP, TLP!Zenon
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA EnHU_GHok == ASSUME NEW n \in NODE, WInv, LU_GHok(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. CASE \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
  BY <1>1, EnW_LGN, BrU_LGN, TLP!Zenon
<1>2. CASE ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
  BY <1>2, EnW_LGG, BrU_LGG, TLP!Zenon
<1>3. CASE ~Dir.Pending /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
  BY <1>3, EnW_LGP, BrU_LGP, TLP!Zenon
<1> QED BY <1>1, <1>2, <1>3, TLP!Zenon

LEMMA EnHU_GXH == ASSUME NEW n \in NODE, WInv, LU_GXH(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. CASE \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
  BY <1>1, EnW_LXN, BrU_LXN, TLP!Zenon
<1>2. CASE ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
  BY <1>2, EnW_LXG, BrU_LXG, TLP!Zenon
<1>3. CASE ~Dir.Pending /\ Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState = "CACHE_E"
  BY <1>3, EnW_LXPD, BrU_LXPD, TLP!Zenon
<1>4. CASE ~Dir.Pending /\ ~Dir.Dirty /\ NoOtherSharers(n)
  BY <1>4, EnW_LXPG, BrU_LXPG, TLP!Zenon
<1>5. CASE ~Dir.Pending /\ ~Dir.Dirty /\ ~NoOtherSharers(n)
  BY <1>5, EnW_LXPI, BrU_LXPI, TLP!Zenon
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, TLP!Zenon

LEMMA EnHI_Inv == ASSUME NEW n \in NODE, WInv, InvMsg[n].Cmd = "INV_Inv" PROVE ENABLED <<HandleInv(n)>>_vars
BY EnW_Inv, BrI_Inv, TLP!Zenon

LEMMA EnHI_Ack == ASSUME NEW n \in NODE, WInv, InvMsg[n].Cmd = "INV_InvAck" PROVE ENABLED <<HandleInv(n)>>_vars
<1>1. CASE Dir.InvSet \ {n} # {} BY <1>1, EnW_More, BrI_More, TLP!Zenon
<1>2. CASE Dir.InvSet \ {n} = {} BY <1>2, EnW_Last, BrI_Last, TLP!Zenon
<1> QED BY <1>1, <1>2, TLP!Zenon

LEMMA EnHS == ASSUME WInv, ShWbMsg.Cmd # "SHWB_None" PROVE ENABLED <<HandleShWb>>_vars
<1>0. ShWbMsg.Cmd = "SHWB_FAck" \/ ShWbMsg.Cmd = "SHWB_ShWb" BY WInvInv, TLP!SMTT("r30") DEF Inv, TypeOK, SHWB_CMD
<1>1. CASE ShWbMsg.Cmd = "SHWB_FAck" BY <1>1, EnW_FAck, BrS_FAck, TLP!Zenon
<1>2. CASE ShWbMsg.Cmd = "SHWB_ShWb" BY <1>2, EnW_ShWb, BrS_ShWb, TLP!Zenon
<1> QED BY <1>0, <1>1, <1>2, TLP!Zenon

LEMMA LS_Nak == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_Nak(n)) ~> (LU_None(n)))
<1>1. WInv /\ (LU_Nak(n)) /\ [WNext]_vars => (LU_Nak(n))' \/ (LU_None(n))' BY LP_Nak, TLP!Zenon
<1>2. WInv /\ (LU_Nak(n)) /\ <<WHU(n)>>_vars => (LU_None(n))' BY LP_Nak, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_Nak(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_Nak, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_Put == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_Put(n)) ~> (LU_None(n)))
<1>1. WInv /\ (LU_Put(n)) /\ [WNext]_vars => (LU_Put(n))' \/ (LU_None(n))' BY LP_Put, TLP!Zenon
<1>2. WInv /\ (LU_Put(n)) /\ <<WHU(n)>>_vars => (LU_None(n))' BY LP_Put, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_Put(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_Put, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_PutX == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_PutX(n)) ~> (LU_None(n)))
<1>1. WInv /\ (LU_PutX(n)) /\ [WNext]_vars => (LU_PutX(n))' \/ (LU_None(n))' BY LP_PutX, TLP!Zenon
<1>2. WInv /\ (LU_PutX(n)) /\ <<WHU(n)>>_vars => (LU_None(n))' BY LP_PutX, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_PutX(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_PutX, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_FG == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_FG(n)) ~> (LU_Nak(n) \/ LU_Put(n)))
<1>1. WInv /\ (LU_FG(n)) /\ [WNext]_vars => (LU_FG(n))' \/ (LU_Nak(n) \/ LU_Put(n))' BY LP_FG, TLP!Zenon
<1>2. WInv /\ (LU_FG(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n))' BY LP_FG, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_FG(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_FG, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_FGX == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_FGX(n)) ~> (LU_Nak(n) \/ LU_PutX(n)))
<1>1. WInv /\ (LU_FGX(n)) /\ [WNext]_vars => (LU_FGX(n))' \/ (LU_Nak(n) \/ LU_PutX(n))' BY LP_FGX, TLP!Zenon
<1>2. WInv /\ (LU_FGX(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n))' BY LP_FGX, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_FGX(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_FGX, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_GHR == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_GHR(n)) ~> (LU_GHok(n)))
<1>1. WInv /\ (LU_GHR(n)) /\ [WNext]_vars => (LU_GHR(n))' \/ (LU_GHok(n))' BY LP_GHR, TLP!Zenon
<1>2. WInv /\ (LU_GHR(n)) /\ <<WRep(n)>>_vars => (LU_GHok(n))' BY LP_GHR, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<NI_Replace(n)>>_vars => <<WRep(n)>>_vars BY TLP!Zenon DEF WRep
<1>5. WInv /\ (LU_GHR(n)) => ENABLED <<NI_Replace(n)>>_vars
  <2> SUFFICES ASSUME WInv, LU_GHR(n) PROVE ENABLED <<NI_Replace(n)>>_vars BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2> QED BY <2>1, TLP!ExpandENABLED, TLP!SMTT("r30") DEF Inv, TypeOK, LU_GHR, LU_GH, NI_Replace, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. FairSpec => WF_vars(NI_Replace(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_GHok == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_GHok(n)) ~> (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n)))
<1>1. WInv /\ (LU_GHok(n)) /\ [WNext]_vars => (LU_GHok(n))' \/ (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))' BY LP_GHok, TLP!Zenon
<1>2. WInv /\ (LU_GHok(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))' BY LP_GHok, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_GHok(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_GHok, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_GXH == ASSUME NEW n \in NODE PROVE FairSpec => ((LU_GXH(n)) ~> (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n)))
<1>1. WInv /\ (LU_GXH(n)) /\ [WNext]_vars => (LU_GXH(n))' \/ (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))' BY LP_GXH, TLP!Zenon
<1>2. WInv /\ (LU_GXH(n)) /\ <<WHU(n)>>_vars => (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))' BY LP_GXH, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LU_GXH(n)) => ENABLED <<HandleUni(n)>>_vars
  BY EnHU_GXH, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec

LEMMA UniLive == ASSUME NEW n \in NODE
                 PROVE FairSpec => ((UniMsg[n].Cmd # "UNI_None") ~> (UniMsg[n].Cmd = "UNI_None"))
<1>1. FairSpec => (LU_Nak(n) ~> LU_None(n)) BY LS_Nak, TLP!Zenon
<1>2. FairSpec => (LU_Put(n) ~> LU_None(n)) BY LS_Put, TLP!Zenon
<1>3. FairSpec => (LU_PutX(n) ~> LU_None(n)) BY LS_PutX, TLP!Zenon
<1>4. FairSpec => (LU_FG(n) ~> (LU_Nak(n) \/ LU_Put(n))) BY LS_FG, TLP!Zenon
<1>5. FairSpec => (LU_FGX(n) ~> (LU_Nak(n) \/ LU_PutX(n))) BY LS_FGX, TLP!Zenon
<1>6. FairSpec => (LU_GHR(n) ~> LU_GHok(n)) BY LS_GHR, TLP!Zenon
<1>7. FairSpec => (LU_GHok(n) ~> (LU_Nak(n) \/ LU_Put(n) \/ LU_FG(n))) BY LS_GHok, TLP!Zenon
<1>8. FairSpec => (LU_GXH(n) ~> (LU_Nak(n) \/ LU_PutX(n) \/ LU_FGX(n))) BY LS_GXH, TLP!Zenon
<1>9. Inv => ((UniMsg[n].Cmd # "UNI_None") =>
              (LU_Nak(n) \/ LU_Put(n) \/ LU_PutX(n) \/ LU_FG(n) \/ LU_FGX(n) \/ LU_GHR(n) \/ LU_GHok(n) \/ LU_GXH(n)))
  BY TLP!SMTT("r30") DEF Inv, TypeOK, UNI_CMD, LU_Nak, LU_Put, LU_PutX, LU_FG, LU_FGX, LU_GHR, LU_GHok, LU_GXH, LU_GH
<1>10. LU_None(n) <=> (UniMsg[n].Cmd = "UNI_None") BY TLP!Zenon DEF LU_None
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, WInvInv, FairInv, TLP!PTL

LEMMA LS_Inv1 == ASSUME NEW n \in NODE PROVE FairSpec => ((InvMsg[n].Cmd = "INV_Inv") ~> (InvMsg[n].Cmd = "INV_InvAck"))
<1>1. WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_Inv")' \/ (InvMsg[n].Cmd = "INV_InvAck")' BY LP_Inv1, TLP!Zenon
<1>2. WInv /\ (InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_InvAck")' BY LP_Inv1, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleInv(n)>>_vars => <<WHI(n)>>_vars BY TLP!Zenon DEF WHI
<1>5. WInv /\ (InvMsg[n].Cmd = "INV_Inv") => ENABLED <<HandleInv(n)>>_vars
  BY EnHI_Inv, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleInv(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_Inv2 == ASSUME NEW n \in NODE PROVE FairSpec => ((InvMsg[n].Cmd = "INV_InvAck") ~> (InvMsg[n].Cmd = "INV_None"))
<1>1. WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (InvMsg[n].Cmd = "INV_InvAck")' \/ (InvMsg[n].Cmd = "INV_None")' BY LP_Inv2, TLP!Zenon
<1>2. WInv /\ (InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (InvMsg[n].Cmd = "INV_None")' BY LP_Inv2, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleInv(n)>>_vars => <<WHI(n)>>_vars BY TLP!Zenon DEF WHI
<1>5. WInv /\ (InvMsg[n].Cmd = "INV_InvAck") => ENABLED <<HandleInv(n)>>_vars
  BY EnHI_Ack, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleInv(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_ShWb == FairSpec => ((ShWbMsg.Cmd # "SHWB_None") ~> (ShWbMsg.Cmd = "SHWB_None"))
<1>1. WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (ShWbMsg.Cmd # "SHWB_None")' \/ (ShWbMsg.Cmd = "SHWB_None")' BY LP_ShWb, TLP!Zenon
<1>2. WInv /\ (ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (ShWbMsg.Cmd = "SHWB_None")' BY LP_ShWb, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleShWb>>_vars => <<WHS>>_vars BY TLP!Zenon DEF WHS
<1>5. WInv /\ (ShWbMsg.Cmd # "SHWB_None") => ENABLED <<HandleShWb>>_vars
  BY EnHS, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleShWb) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_Rp == ASSUME NEW n \in NODE PROVE FairSpec => ((RpMsg[n].Cmd = "RP_Replace") ~> (RpMsg[n].Cmd = "RP_None"))
<1>1. WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ [WNext]_vars => (RpMsg[n].Cmd = "RP_Replace")' \/ (RpMsg[n].Cmd = "RP_None")' BY LP_Rp, TLP!Zenon
<1>2. WInv /\ (RpMsg[n].Cmd = "RP_Replace") /\ <<WRep(n)>>_vars => (RpMsg[n].Cmd = "RP_None")' BY LP_Rp, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<NI_Replace(n)>>_vars => <<WRep(n)>>_vars BY TLP!Zenon DEF WRep
<1>5. WInv /\ (RpMsg[n].Cmd = "RP_Replace") => ENABLED <<NI_Replace(n)>>_vars
  <2> SUFFICES ASSUME WInv, RpMsg[n].Cmd = "RP_Replace" PROVE ENABLED <<NI_Replace(n)>>_vars BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2> QED BY <2>1, TLP!ExpandENABLED, TLP!SMTT("r30") DEF Inv, TypeOK, NI_Replace, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. FairSpec => WF_vars(NI_Replace(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_Wb == FairSpec => ((WbMsg.Cmd = "WB_Wb") ~> (WbMsg.Cmd = "WB_None"))
<1>1. WInv /\ (WbMsg.Cmd = "WB_Wb") /\ [WNext]_vars => (WbMsg.Cmd = "WB_Wb")' \/ (WbMsg.Cmd = "WB_None")' BY LP_Wb, TLP!Zenon
<1>2. WInv /\ (WbMsg.Cmd = "WB_Wb") /\ <<WWb>>_vars => (WbMsg.Cmd = "WB_None")' BY LP_Wb, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<NI_Wb>>_vars => <<WWb>>_vars BY TLP!Zenon DEF WWb
<1>5. WInv /\ (WbMsg.Cmd = "WB_Wb") => ENABLED <<NI_Wb>>_vars
  <2> SUFFICES ASSUME WInv, WbMsg.Cmd = "WB_Wb" PROVE ENABLED <<NI_Wb>>_vars BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2> QED BY <2>1, TLP!ExpandENABLED, TLP!SMTT("r30") DEF Inv, TypeOK, NI_Wb, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. FairSpec => WF_vars(NI_Wb) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LS_Nakc == FairSpec => ((NakcMsg.Cmd = "NAKC_Nakc") ~> (NakcMsg.Cmd = "NAKC_None"))
<1>1. WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (NakcMsg.Cmd = "NAKC_Nakc")' \/ (NakcMsg.Cmd = "NAKC_None")' BY LP_Nakc, TLP!Zenon
<1>2. WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (NakcMsg.Cmd = "NAKC_None")' BY LP_Nakc, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<NI_Nak_Clear>>_vars => <<WNC>>_vars BY TLP!Zenon DEF WNC
<1>5. WInv /\ (NakcMsg.Cmd = "NAKC_Nakc") => ENABLED <<NI_Nak_Clear>>_vars
  <2> SUFFICES ASSUME WInv, NakcMsg.Cmd = "NAKC_Nakc" PROVE ENABLED <<NI_Nak_Clear>>_vars BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2> QED BY <2>1, TLP!ExpandENABLED, TLP!SMTT("r30") DEF Inv, TypeOK, NI_Nak_Clear, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. FairSpec => WF_vars(NI_Nak_Clear) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_NakcL == FairSpec => ((Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") ~> (~Dir.Pending))
<1>1. WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ [WNext]_vars => (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")' \/ (~Dir.Pending)' BY LPD_NakcL, TLP!Zenon
<1>2. WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") /\ <<WNC>>_vars => (~Dir.Pending)' BY LPD_NakcL, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<NI_Nak_Clear>>_vars => <<WNC>>_vars BY TLP!Zenon DEF WNC
<1>5. WInv /\ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") => ENABLED <<NI_Nak_Clear>>_vars
  <2> SUFFICES ASSUME WInv, Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc" PROVE ENABLED <<NI_Nak_Clear>>_vars BY TLP!Zenon
  <2>1. Inv BY TLP!Zenon DEF WInv
  <2> QED BY <2>1, TLP!ExpandENABLED, TLP!SMTT("r30") DEF Inv, TypeOK, NI_Nak_Clear, vars, pendVars, fwdVars, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>6. FairSpec => WF_vars(NI_Nak_Clear) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_ShWbL == FairSpec => ((Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") ~> (~Dir.Pending))
<1>1. WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ [WNext]_vars => (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")' \/ (~Dir.Pending)' BY LPD_ShWbL, TLP!Zenon
<1>2. WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") /\ <<WHS>>_vars => (~Dir.Pending)' BY LPD_ShWbL, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleShWb>>_vars => <<WHS>>_vars BY TLP!Zenon DEF WHS
<1>5. WInv /\ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") => ENABLED <<HandleShWb>>_vars
  BY EnHS, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleShWb) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_HomePL == ASSUME NEW n \in NODE PROVE FairSpec => ((LD_HomeP(n)) ~> (~Dir.Pending))
<1>1. WInv /\ (LD_HomeP(n)) /\ [WNext]_vars => (LD_HomeP(n))' \/ (~Dir.Pending)' BY LPD_HomePL, TLP!Zenon
<1>2. WInv /\ (LD_HomeP(n)) /\ <<WHU(n)>>_vars => (~Dir.Pending)' BY LPD_HomePL, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LD_HomeP(n)) => ENABLED <<HandleUni(n)>>_vars
  <2> SUFFICES ASSUME WInv, LD_HomeP(n) PROVE ENABLED <<HandleUni(n)>>_vars BY TLP!Zenon
  <2>1. LU_Put(n) \/ LU_PutX(n) BY TLP!Zenon DEF LD_HomeP, LU_Put, LU_PutX
  <2> QED BY <2>1, EnHU_Put, EnHU_PutX, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_FwdL == ASSUME NEW n \in NODE PROVE FairSpec => ((LD_Fwd(n)) ~> (LD_Mid \/ ~Dir.Pending))
<1>1. WInv /\ (LD_Fwd(n)) /\ [WNext]_vars => (LD_Fwd(n))' \/ (LD_Mid \/ ~Dir.Pending)' BY LPD_FwdL, TLP!Zenon
<1>2. WInv /\ (LD_Fwd(n)) /\ <<WHU(n)>>_vars => (LD_Mid \/ ~Dir.Pending)' BY LPD_FwdL, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleUni(n)>>_vars => <<WHU(n)>>_vars BY TLP!Zenon DEF WHU
<1>5. WInv /\ (LD_Fwd(n)) => ENABLED <<HandleUni(n)>>_vars
  <2> SUFFICES ASSUME WInv, LD_Fwd(n) PROVE ENABLED <<HandleUni(n)>>_vars BY TLP!Zenon
  <2>1. LU_FG(n) \/ LU_FGX(n) BY WInvInv, TLP!SMTT("r30") DEF Inv, InvFwdCmd, FwdReq, LD_Fwd, LU_FG, LU_FGX
  <2> QED BY <2>1, EnHU_FG, EnHU_FGX, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleUni(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_CI1 == ASSUME NEW S \in SUBSET NODE, NEW n \in NODE PROVE FairSpec => ((LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") ~> (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck"))
<1>1. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv")' \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' BY LPD_CI1, TLP!Zenon
<1>2. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") /\ <<WHI(n)>>_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' BY LPD_CI1, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleInv(n)>>_vars => <<WHI(n)>>_vars BY TLP!Zenon DEF WHI
<1>5. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") => ENABLED <<HandleInv(n)>>_vars
  BY EnHI_Inv, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleInv(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec
LEMMA LD_CI2 == ASSUME NEW S \in SUBSET NODE, NEW n \in NODE PROVE FairSpec => ((LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") ~> (LD_CS(S) \/ ~Dir.Pending))
<1>1. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ [WNext]_vars => (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck")' \/ (LD_CS(S) \/ ~Dir.Pending)' BY LPD_CI2, TLP!Zenon
<1>2. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") /\ <<WHI(n)>>_vars => (LD_CS(S) \/ ~Dir.Pending)' BY LPD_CI2, TLP!Zenon
<1>3. [Next]_vars => [WNext]_vars BY TLP!Zenon DEF WNext
<1>4. <<HandleInv(n)>>_vars => <<WHI(n)>>_vars BY TLP!Zenon DEF WHI
<1>5. WInv /\ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") => ENABLED <<HandleInv(n)>>_vars
  BY EnHI_Ack, TLP!Zenon
<1>6. FairSpec => WF_vars(HandleInv(n)) BY TLP!IsaMT("blast", 100) DEF FairSpec, Fairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, FairInv, TLP!PTL DEF FairSpec

LEMMA FinBridge == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
BY TLP!Zenon DEF FST!IsFiniteSet, IsFiniteSet

LEMMA LD_CollL == FairSpec => (Collecting ~> ~Dir.Pending)
<1> DEFINE R(S) == FairSpec => (LD_CS(S) ~> ~Dir.Pending)
<1>1. R({})
  <2>1. Inv => ~LD_CS({}) BY TLP!SMTT("r30") DEF Inv, InvColl, LD_CS
  <2> QED BY <2>1, WInvInv, FairInv, TLP!PTL
<1>2. ASSUME NEW S \in SUBSET NODE, NEW n \in NODE \ S PROVE R(S) => R(S \cup {n})
  <2>1. FairSpec => ((LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv") ~>
                     (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck"))
    BY LD_CI1, TLP!Zenon
  <2>2. FairSpec => ((LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck") ~>
                     (LD_CS(S) \/ ~Dir.Pending))
    BY LD_CI2, TLP!Zenon
  <2>3. Inv => (LD_CS(S \cup {n}) =>
                 \/ LD_CS(S)
                 \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_Inv")
                 \/ (LD_CS(S \cup {n}) /\ n \in Dir.InvSet /\ InvMsg[n].Cmd = "INV_InvAck"))
    BY TLP!SMTT("r30") DEF Inv, TypeOK, InvInvMsg, LD_CS, INV_CMD
  <2> QED BY <2>1, <2>2, <2>3, WInvInv, FairInv, TLP!PTL
<1> HIDE DEF R
<1>3. R(NODE) BY <1>1, <1>2, FST!FS_Induction, NODEFinite, FinBridge, TLP!IsaMT("blast", 100)
<1>4. Inv => (Collecting => LD_CS(NODE)) BY TLP!SMTT("r30") DEF Inv, TypeOK, LD_CS
<1> QED BY <1>3, <1>4, WInvInv, FairInv, TLP!PTL DEF R

LEMMA LD_FwdAll == FairSpec => ((Dir.Pending /\ FwdCmd # "UNI_None") ~> (LD_Mid \/ ~Dir.Pending))
<1> DEFINE R(S) == FairSpec => ((Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc \in S) ~> (LD_Mid \/ ~Dir.Pending))
<1>1. R({})
  <2>1. ~(Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc \in {}) BY TLP!Zenon
  <2> QED BY <2>1, TLP!PTL
<1>2. ASSUME NEW S \in SUBSET NODE, NEW n \in NODE \ S PROVE R(S) => R(S \cup {n})
  <2>1. FairSpec => (LD_Fwd(n) ~> (LD_Mid \/ ~Dir.Pending)) BY LD_FwdL, TLP!Zenon
  <2>2. (Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc \in S \cup {n}) =>
          ((Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc \in S) \/ LD_Fwd(n))
    BY TLP!Zenon DEF LD_Fwd
  <2> QED BY <2>1, <2>2, TLP!PTL
<1> HIDE DEF R
<1>3. R(NODE) BY <1>1, <1>2, FST!FS_Induction, NODEFinite, FinBridge, TLP!IsaMT("blast", 100)
<1>4. Inv => ((Dir.Pending /\ FwdCmd # "UNI_None") => (Dir.Pending /\ FwdCmd # "UNI_None" /\ PendReqSrc \in NODE))
  BY TLP!SMTT("r30") DEF Inv, InvFwdCmd
<1> QED BY <1>3, <1>4, WInvInv, FairInv, TLP!PTL DEF R

LEMMA LD_HomeAll == FairSpec => ((Dir.Pending /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) ~> ~Dir.Pending)
<1> DEFINE R(S) == FairSpec => ((Dir.Pending /\ Home \in S /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) ~> ~Dir.Pending)
<1>1. R({})
  <2>1. ~(Dir.Pending /\ Home \in {} /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) BY TLP!Zenon
  <2> QED BY <2>1, TLP!PTL
<1>2. ASSUME NEW S \in SUBSET NODE, NEW n \in NODE \ S PROVE R(S) => R(S \cup {n})
  <2>1. FairSpec => (LD_HomeP(n) ~> ~Dir.Pending) BY LD_HomePL, TLP!Zenon
  <2>2. (Dir.Pending /\ Home \in S \cup {n} /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) =>
          ((Dir.Pending /\ Home \in S /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) \/ LD_HomeP(n))
    BY TLP!Zenon DEF LD_HomeP
  <2> QED BY <2>1, <2>2, TLP!PTL
<1> HIDE DEF R
<1>3. R(NODE) BY <1>1, <1>2, FST!FS_Induction, NODEFinite, FinBridge, TLP!IsaMT("blast", 100)
<1>4. Inv => ((Dir.Pending /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) =>
              (Dir.Pending /\ Home \in NODE /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}))
  BY TLP!SMTT("r30") DEF Inv, TypeOK
<1> QED BY <1>3, <1>4, WInvInv, FairInv, TLP!PTL DEF R

LEMMA DirLive == FairSpec => (Dir.Pending ~> ~Dir.Pending)
<1>1. FairSpec => (Collecting ~> ~Dir.Pending) BY LD_CollL, TLP!Zenon
<1>2. FairSpec => ((Dir.Pending /\ FwdCmd # "UNI_None") ~> (LD_Mid \/ ~Dir.Pending)) BY LD_FwdAll, TLP!Zenon
<1>3. FairSpec => ((Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc") ~> ~Dir.Pending) BY LD_NakcL, TLP!Zenon
<1>4. FairSpec => ((Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None") ~> ~Dir.Pending) BY LD_ShWbL, TLP!Zenon
<1>5. FairSpec => ((Dir.Pending /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}) ~> ~Dir.Pending) BY LD_HomeAll, TLP!Zenon
<1>6. Inv => (Dir.Pending => \/ Collecting
                             \/ (Dir.Pending /\ FwdCmd # "UNI_None")
                             \/ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")
                             \/ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")
                             \/ (Dir.Pending /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}))
  BY TLP!SMTT("r30") DEF Inv, InvPending
<1>7. LD_Mid => \/ (Dir.Pending /\ NakcMsg.Cmd = "NAKC_Nakc")
                \/ (Dir.Pending /\ ShWbMsg.Cmd # "SHWB_None")
                \/ (Dir.Pending /\ UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"})
  BY TLP!Zenon DEF LD_Mid
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, WInvInv, FairInv, TLP!PTL
\* END AGENT HELPERS

THEOREM TypeCorrect == /\ (Spec => []TypeOK)
    /\ (GivenInvariant => TypeOK)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla
<1>1. Spec => []TypeOK
  <2>1. Inv => TypeOK BY TLP!Zenon DEF Inv
  <2> QED BY SpecInv, WInvInv, <2>1, TLP!PTL
<1>2. GivenInvariant => TypeOK BY TLP!Zenon DEF GivenInvariant, Inv
<1>3. Init => GivenInvariant BY InitInv, TLP!Zenon DEF GivenInvariant, WInv
<1>4. [][GivenInvariant /\ Next => GivenInvariant']_vars
  <2>1. GivenInvariant /\ Next => GivenInvariant' BY NextInv, TLP!Zenon DEF GivenInvariant, WInv, WNext
  <2> QED BY <2>1, TLP!PTL
<1> QED BY <1>1, <1>2, <1>3, <1>4, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla

THEOREM ReqProgressCorrect == FairSpec => ReqProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla
<1> SUFFICES ASSUME NEW n \in NODE
              PROVE FairSpec => ((Proc[n].ProcCmd # "NODE_None") ~> (Proc[n].ProcCmd = "NODE_None"))
  BY TLP!Zenon DEF ReqProgress
<1>1. FairSpec => ((UniMsg[n].Cmd # "UNI_None") ~> (UniMsg[n].Cmd = "UNI_None")) BY UniLive, TLP!Zenon
<1>2. Inv => ((Proc[n].ProcCmd = "NODE_None") <=> (UniMsg[n].Cmd = "UNI_None")) BY TLP!SMTT("r30") DEF Inv, InvProcUni
<1>3. Inv => ((Proc[n].ProcCmd # "NODE_None") => (UniMsg[n].Cmd # "UNI_None")) BY TLP!SMTT("r30") DEF Inv, InvProcUni
<1> QED BY <1>1, <1>2, <1>3, WInvInv, FairInv, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla

THEOREM DirProgressCorrect == FairSpec => DirProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla
BY DirLive, TLP!PTL DEF DirProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla

THEOREM UniProgressCorrect == FairSpec => UniProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla
BY UniLive, TLP!Zenon DEF UniProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla

THEOREM InvProgressCorrect == FairSpec => InvProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla
<1> SUFFICES ASSUME NEW n \in NODE
              PROVE FairSpec => ((InvMsg[n].Cmd # "INV_None") ~> (InvMsg[n].Cmd = "INV_None"))
  BY TLP!Zenon DEF InvProgress
<1>1. FairSpec => ((InvMsg[n].Cmd = "INV_Inv") ~> (InvMsg[n].Cmd = "INV_InvAck")) BY LS_Inv1, TLP!Zenon
<1>2. FairSpec => ((InvMsg[n].Cmd = "INV_InvAck") ~> (InvMsg[n].Cmd = "INV_None")) BY LS_Inv2, TLP!Zenon
<1>3. Inv => ((InvMsg[n].Cmd # "INV_None") => (InvMsg[n].Cmd = "INV_Inv" \/ InvMsg[n].Cmd = "INV_InvAck"))
  BY TLP!SMTT("r30") DEF Inv, TypeOK, INV_CMD
<1> QED BY <1>1, <1>2, <1>3, WInvInv, FairInv, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla

THEOREM RpProgressCorrect == FairSpec => RpProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla
<1> SUFFICES ASSUME NEW n \in NODE
              PROVE FairSpec => ((RpMsg[n].Cmd = "RP_Replace") ~> (RpMsg[n].Cmd = "RP_None"))
  BY TLP!Zenon DEF RpProgress
<1> QED BY LS_Rp, TLP!Zenon
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla

THEOREM WbProgressCorrect == FairSpec => WbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla
BY LS_Wb, TLP!Zenon DEF WbProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla

THEOREM ShWbProgressCorrect == FairSpec => ShWbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla
BY LS_ShWb, TLP!Zenon DEF ShWbProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla

THEOREM NakcProgressCorrect == FairSpec => NakcProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla
BY LS_Nakc, TLP!Zenon DEF NakcProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla

THEOREM CacheDataCorrect == /\ (Spec => []CacheDataProp)
    /\ (GivenInvariant => CacheDataProp)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla
<1>1. Inv => CacheDataProp BY TLP!SMTT("r30") DEF Inv, InvData, CacheDataProp, IsE, IsS
<1>2. Spec => []CacheDataProp BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => CacheDataProp BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla

THEOREM MemDataCorrect == /\ (Spec => []MemDataProp)
    /\ (GivenInvariant => MemDataProp)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla
<1>1. Inv => MemDataProp BY TLP!SMTT("r30") DEF Inv, InvData, MemDataProp
<1>2. Spec => []MemDataProp BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => MemDataProp BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla

THEOREM Lemma_1_Correct == /\ (Spec => []Lemma_1)
    /\ (GivenInvariant => Lemma_1)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla
<1>1. Inv => Lemma_1 BY TLP!SMTT("r30") DEF Inv, InvExcl, Lemma_1, IsE, IsPutX, WbT, ShWbT, HomePut
<1>2. Spec => []Lemma_1 BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => Lemma_1 BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla

THEOREM Lemma_2_Correct == /\ (Spec => []Lemma_2)
    /\ (GivenInvariant => Lemma_2)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla
<1>1. Inv => Lemma_2 BY TLP!SMTT("r30") DEF Inv, InvFwd, FwdReq, Lemma_2
<1>2. Spec => []Lemma_2 BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => Lemma_2 BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla

THEOREM Lemma_3_Correct == /\ (Spec => []Lemma_3)
    /\ (GivenInvariant => Lemma_3)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla
<1>1. Inv => Lemma_3 BY TLP!SMTT("r30") DEF Inv, InvFwd, FwdReq, Lemma_3
<1>2. Spec => []Lemma_3 BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => Lemma_3 BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla

THEOREM Lemma_4_Correct == /\ (Spec => []Lemma_4)
    /\ (GivenInvariant => Lemma_4)
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
<1>1. Inv => Lemma_4 BY TLP!SMTT("r30") DEF Inv, TypeOK, InvInvMsg, InvPending, InvColl, Lemma_4, IsPutX, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. Spec => []Lemma_4 BY <1>1, WInvInv, SpecInv, TLP!PTL
<1>3. GivenInvariant => Lemma_4 BY <1>1, TLP!Zenon DEF GivenInvariant
<1> QED BY <1>2, <1>3, TLP!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
====
