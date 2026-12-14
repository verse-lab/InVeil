---- MODULE FlashWithMutex ----
EXTENDS FlashWithMutexDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS
LOCAL FST == INSTANCE FiniteSetTheorems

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

TOKa == /\ Home \in NODE
        /\ Proc \in [NODE -> [ProcCmd : NODE_CMD, InvMarked : BOOLEAN,
                              CacheState : CACHE_STATE, CacheData : DataU]]
TOKb == Dir \in [Pending : BOOLEAN, Local : BOOLEAN, Dirty : BOOLEAN,
                 HeadVld : BOOLEAN, HeadPtr : NodeU, ShrVld : BOOLEAN,
                 ShrSet : SUBSET NODE, InvSet : SUBSET NODE]
TOKc == /\ MemData \in DATA
        /\ UniMsg \in [NODE -> [Cmd : UNI_CMD, Proc : NodeU, Data : DataU]]
        /\ InvMsg \in [NODE -> [Cmd : INV_CMD]]
        /\ RpMsg  \in [NODE -> [Cmd : RP_CMD]]
TOKd == /\ WbMsg   \in [Cmd : WB_CMD, Proc : NodeU, Data : DataU]
        /\ ShWbMsg \in [Cmd : SHWB_CMD, Proc : NodeU, Data : DataU]
        /\ NakcMsg \in [Cmd : NAKC_CMD]
        /\ CurrData \in DATA
        /\ PrevData \in DATA
        /\ PendReqSrc \in NodeU
        /\ PendReqCmd \in UniU
        /\ Collecting \in BOOLEAN
        /\ FwdCmd \in UNI_CMD
        /\ FwdSrc \in NodeU

LEMMA TOKFoldP == ASSUME TOKa', TOKb', TOKc', TOKd' PROVE TypeOK'
  BY TL!Zenon DEF TypeOK, TOKa, TOKb, TOKc, TOKd

LEMMA InvExp == Inv => (TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare)
  BY TL!Zenon DEF Inv

LEMMA InvFold == (TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare) => Inv
  BY TL!Zenon DEF Inv

LEMMA InvFoldP == ASSUME TypeOK', InvOwner', InvHome', InvDir', InvProcUni', InvFwd', InvFwdCmd', InvPending', InvColl', InvInvMsg', InvExcl', InvData', InvShare' PROVE Inv'
  BY TL!Zenon DEF Inv

\* ---------------- ENABLED infrastructure ----------------
GXGuard(n) == /\ n # Home
              /\ UniMsg[n].Cmd = "UNI_GetX"
              /\ UniMsg[n].Proc = Home
              /\ ~Dir.Pending
              /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
GXUnch == UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>>
GXDirtyA(n) == GXGuard(n) /\ NI_Local_GetX_PutX_Dirty(n) /\ GXUnch
GXGrantA(n) == GXGuard(n) /\ NI_Local_GetX_PutX_Grant(n) /\ GXUnch
GXInvA(n) == GXGuard(n) /\ NI_Local_GetX_PutX_Inv(n) /\ GXUnch

IAGuard(n) == /\ n # Home
              /\ InvMsg[n].Cmd = "INV_InvAck"
              /\ Dir.Pending /\ n \in Dir.InvSet
              /\ InvMsg' = [InvMsg EXCEPT ![n] = [Cmd |-> "INV_None"]]
IAUnch == UNCHANGED <<Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg,
                      CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars>>
IAMoreA(n) == IAGuard(n) /\ NI_InvAck_More(n) /\ IAUnch
IALastA(n) == IAGuard(n) /\ NI_InvAck_Last(n) /\ IAUnch

\* ---------------- Liveness stage predicates ----------------
UFin(n) == UniMsg[n].Cmd \in {"UNI_Put", "UNI_PutX", "UNI_Nak"}
UNone(n) == UniMsg[n].Cmd = "UNI_None"
UGetXH(n) == UniMsg[n].Cmd = "UNI_GetX" /\ UniMsg[n].Proc = Home
UGetH(n) == UniMsg[n].Cmd = "UNI_Get" /\ UniMsg[n].Proc = Home /\ RpMsg[n].Cmd # "RP_Replace"
UGetHR(n) == UniMsg[n].Cmd = "UNI_Get" /\ UniMsg[n].Proc = Home /\ RpMsg[n].Cmd = "RP_Replace"
UMid(n) == UFin(n) \/ FwdReq(n)
DNakc == NakcMsg.Cmd = "NAKC_Nakc"
DShWb == ShWbMsg.Cmd # "SHWB_None"
DHomeP == UniMsg[Home].Cmd \in {"UNI_Put", "UNI_PutX"}
DMid == DNakc \/ DShWb \/ DHomeP
CA(T, x) == Collecting /\ Dir.InvSet \subseteq T \cup {x} /\ InvMsg[x].Cmd = "INV_Inv"
CB(T, x) == Collecting /\ Dir.InvSet \subseteq T \cup {x} /\ InvMsg[x].Cmd = "INV_InvAck"
CG(T) == (Collecting /\ Dir.InvSet \subseteq T) \/ ~Dir.Pending
IvInv(n) == InvMsg[n].Cmd = "INV_Inv"
IvAck(n) == InvMsg[n].Cmd = "INV_InvAck"
IvNone(n) == InvMsg[n].Cmd = "INV_None"
DHP(n) == n = Home /\ UniMsg[n].Cmd \in {"UNI_Put", "UNI_PutX"}
DMidN(n) == DNakc \/ DShWb \/ DHP(n)

LEMMA EnMU_Nak == ASSUME NEW n PROVE ENABLED <<NI_Nak(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GetNak == ASSUME NEW n PROVE ENABLED <<NI_Local_Get_Nak(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI1, rule disjI1, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GetGet == ASSUME NEW n PROVE ENABLED <<NI_Local_Get_Get(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI1, rule disjI1, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GetPut == ASSUME NEW n PROVE ENABLED <<NI_Local_Get_Put(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI1, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GetXNak == ASSUME NEW n PROVE ENABLED <<NI_Local_GetX_Nak(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI1, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GetXGetX == ASSUME NEW n PROVE ENABLED <<NI_Local_GetX_GetX(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI1, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GXDirty == ASSUME NEW n PROVE ENABLED <<GXDirtyA(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (assumption | rule conjI | rule disjI1)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GXGrant == ASSUME NEW n PROVE ENABLED <<GXGrantA(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (assumption | rule conjI | (rule disjI2, rule disjI1))+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_GXInv == ASSUME NEW n PROVE ENABLED <<GXInvA(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (assumption | rule conjI | rule disjI2)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_RemPut == ASSUME NEW n PROVE ENABLED <<NI_Remote_Put(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_RemPutX == ASSUME NEW n PROVE ENABLED <<NI_Remote_PutX(n)>>_vars => ENABLED <<HandleUni(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleUni, vars, GXDirtyA, GXGrantA, GXInvA, GXGuard, GXUnch

LEMMA EnMU_RemNak == ASSUME NEW n, NEW d PROVE d \in NODE => (ENABLED <<NI_Remote_Nak(n, d)>>_vars => ENABLED <<HandleUni(n)>>_vars)
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule bExI[rotated], (assumption | rule conjI)+)", 120) DEF HandleUni, vars

LEMMA EnMU_RemGetPut == ASSUME NEW n, NEW d PROVE d \in NODE => (ENABLED <<NI_Remote_Get_Put(n, d)>>_vars => ENABLED <<HandleUni(n)>>_vars)
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule bExI[rotated], (assumption | rule conjI)+)", 120) DEF HandleUni, vars

LEMMA EnMU_RemGetXPutX == ASSUME NEW n, NEW d PROVE d \in NODE => (ENABLED <<NI_Remote_GetX_PutX(n, d)>>_vars => ENABLED <<HandleUni(n)>>_vars)
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule bExI[rotated], (assumption | rule conjI)+)", 120) DEF HandleUni, vars

LEMMA EnMI_Inv == ASSUME NEW n PROVE ENABLED <<NI_Inv(n)>>_vars => ENABLED <<HandleInv(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleInv, vars

LEMMA EnMI_More == ASSUME NEW n PROVE ENABLED <<IAMoreA(n)>>_vars => ENABLED <<HandleInv(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, (assumption | rule conjI | rule disjI1)+)", 120) DEF HandleInv, vars, IAMoreA, IAGuard, IAUnch

LEMMA EnMI_Last == ASSUME NEW n PROVE ENABLED <<IALastA(n)>>_vars => ENABLED <<HandleInv(n)>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, (assumption | rule conjI | rule disjI2)+)", 120) DEF HandleInv, vars, IALastA, IAGuard, IAUnch

LEMMA EnMU_LocPut == ASSUME NEW n PROVE n = Home => (ENABLED <<NI_Local_Put>>_vars => ENABLED <<HandleUni(n)>>_vars)
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule conjI, assumption, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleUni, vars

LEMMA EnMU_LocPutX == ASSUME NEW n PROVE n = Home => (ENABLED <<NI_Local_PutXAcksDone>>_vars => ENABLED <<HandleUni(n)>>_vars)
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule disjI1, rule conjI, assumption, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleUni, vars

LEMMA EnMS_FAck == ENABLED <<NI_FAck>>_vars => ENABLED <<HandleShWb>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI1, (assumption | rule conjI)+)", 120) DEF HandleShWb, vars

LEMMA EnMS_ShWb == ENABLED <<NI_ShWb>>_vars => ENABLED <<HandleShWb>>_vars
  BY TL!ExpandENABLED, TL!AutoUSE, TL!IsaMT("(rule impI, elim exE conjE, (rule exI)+, rule conjI, rule disjI2, (assumption | rule conjI)+)", 120) DEF HandleShWb, vars

LEMMA EnA_Nak == ASSUME Inv, NEW n \in NODE, UniMsg[n].Cmd = "UNI_Nak" PROVE ENABLED <<NI_Nak(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GetNak == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_Get", UniMsg[n].Proc = Home, RpMsg[n].Cmd # "RP_Replace", \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n) PROVE ENABLED <<NI_Local_Get_Nak(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GetGet == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_Get", UniMsg[n].Proc = Home, RpMsg[n].Cmd # "RP_Replace", ~Dir.Pending, Dir.Dirty, ~Dir.Local, Dir.HeadPtr # n PROVE ENABLED <<NI_Local_Get_Get(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GetPut == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_Get", UniMsg[n].Proc = Home, RpMsg[n].Cmd # "RP_Replace", ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")) PROVE ENABLED <<NI_Local_Get_Put(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GetXNak == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = Home, \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E") \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n) PROVE ENABLED <<NI_Local_GetX_Nak(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GetXGetX == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = Home, ~Dir.Pending, Dir.Dirty, ~Dir.Local, Dir.HeadPtr # n PROVE ENABLED <<NI_Local_GetX_GetX(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_GXDirty == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), Dir.Dirty PROVE ENABLED <<GXDirtyA(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, GXDirtyA, GXGuard, GXUnch

LEMMA EnA_GXGrant == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), ~Dir.Dirty, NoOtherSharers(n) PROVE ENABLED <<GXGrantA(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, GXGrantA, GXGuard, GXUnch

LEMMA EnA_GXInv == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), ~Dir.Dirty, ~NoOtherSharers(n) PROVE ENABLED <<GXInvA(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, GXInvA, GXGuard, GXUnch

LEMMA EnA_RemPut == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_Put" PROVE ENABLED <<NI_Remote_Put(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_RemPutX == ASSUME Inv, NEW n \in NODE, n # Home, UniMsg[n].Cmd = "UNI_PutX", Proc[n].ProcCmd = "NODE_GetX" PROVE ENABLED <<NI_Remote_PutX(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_LocPut == ASSUME Inv, Home \in NODE, UniMsg[Home].Cmd = "UNI_Put" PROVE ENABLED <<NI_Local_Put>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_LocPutX == ASSUME Inv, Home \in NODE, UniMsg[Home].Cmd = "UNI_PutX" PROVE ENABLED <<NI_Local_PutXAcksDone>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_RemNak == ASSUME Inv, NEW n \in NODE, NEW d \in NODE, n # d, d # Home, UniMsg[n].Cmd \in {"UNI_Get", "UNI_GetX"}, UniMsg[n].Proc = d, Proc[d].CacheState # "CACHE_E" PROVE ENABLED <<NI_Remote_Nak(n, d)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_RemGetPut == ASSUME Inv, NEW n \in NODE, NEW d \in NODE, n # d, d # Home, UniMsg[n].Cmd = "UNI_Get", UniMsg[n].Proc = d, Proc[d].CacheState = "CACHE_E" PROVE ENABLED <<NI_Remote_Get_Put(n, d)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_RemGetXPutX == ASSUME Inv, NEW n \in NODE, NEW d \in NODE, n # d, d # Home, UniMsg[n].Cmd = "UNI_GetX", UniMsg[n].Proc = d, Proc[d].CacheState = "CACHE_E" PROVE ENABLED <<NI_Remote_GetX_PutX(n, d)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_Inv == ASSUME Inv, NEW n \in NODE, n # Home, InvMsg[n].Cmd = "INV_Inv" PROVE ENABLED <<NI_Inv(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_IAMore == ASSUME Inv, NEW n \in NODE, n # Home, InvMsg[n].Cmd = "INV_InvAck", Dir.Pending, n \in Dir.InvSet, Dir.InvSet \ {n} # {} PROVE ENABLED <<IAMoreA(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, IAMoreA, IAGuard, IAUnch

LEMMA EnA_IALast == ASSUME Inv, NEW n \in NODE, n # Home, InvMsg[n].Cmd = "INV_InvAck", Dir.Pending, n \in Dir.InvSet, Dir.InvSet \ {n} = {} PROVE ENABLED <<IALastA(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, IALastA, IAGuard, IAUnch

LEMMA EnA_Replace == ASSUME Inv, NEW n \in NODE, RpMsg[n].Cmd = "RP_Replace" PROVE ENABLED <<NI_Replace(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_NakClear == ASSUME Inv, TRUE, NakcMsg.Cmd = "NAKC_Nakc" PROVE ENABLED <<NI_Nak_Clear>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_Wb == ASSUME Inv, TRUE, WbMsg.Cmd = "WB_Wb" PROVE ENABLED <<NI_Wb>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_FAck == ASSUME Inv, TRUE, ShWbMsg.Cmd = "SHWB_FAck" PROVE ENABLED <<NI_FAck>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA EnA_ShWb == ASSUME Inv, TRUE, ShWbMsg.Cmd = "SHWB_ShWb" PROVE ENABLED <<NI_ShWb>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, TL!ExpandENABLED, TL!AutoUSE, TL!SMTT("r30") DEF vars, TypeOK, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU

LEMMA IA_Store == ASSUME Inv, NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, Store
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_PIRemote == ASSUME Inv, NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE c = "Get"
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote, ReqCmd
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote, ReqCmd
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote, ReqCmd
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote, ReqCmd
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE c = "GetX"
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote, ReqCmd
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30") DEF ReqCmd

LEMMA IA_PIRemoteReplace == ASSUME Inv, NEW src \in NODE, PI_Remote_Replace(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote_Replace
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote_Replace
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote_Replace
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote_Replace
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetNak == ASSUME Inv, NEW src \in NODE, NI_Local_Get_Nak(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Nak
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetGet == ASSUME Inv, NEW src \in NODE, NI_Local_Get_Get(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Get
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetPut == ASSUME Inv, NEW src \in NODE, NI_Local_Get_Put(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Dirty
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvData, InvPending, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.Dirty /\ Dir.HeadVld
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>3. CASE ~Dir.Dirty /\ ~Dir.HeadVld
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Get_Put
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r30")

LEMMA IA_NILocalGetXNak == ASSUME Inv, NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_Nak
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetXGetX == ASSUME Inv, NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_GetX
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetXPutXDirty == ASSUME Inv, NEW src \in NODE, src # Home, UniMsg[src].Cmd = "UNI_GetX", UniMsg[src].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), NI_Local_GetX_PutX_Dirty(src), UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvData, InvPending, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Dirty, ProcHomeInvalid
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Dirty, ProcHomeInvalid
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Dirty, ProcHomeInvalid
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Dirty, ProcHomeInvalid
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NILocalGetXPutXGrant == ASSUME Inv, NEW src \in NODE, src # Home, UniMsg[src].Cmd = "UNI_GetX", UniMsg[src].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), NI_Local_GetX_PutX_Grant(src), UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Local
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.Local
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Grant, NoOtherSharers, ProcHomeInvalid, ProcHomeInvalidMarked
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NILocalGetXPutXInv == ASSUME Inv, NEW src \in NODE, src # Home, UniMsg[src].Cmd = "UNI_GetX", UniMsg[src].Proc = Home, ~Dir.Pending, (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E")), NI_Local_GetX_PutX_Inv(src), UNCHANGED <<Home, MemData, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Local
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.Local
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalidMarked
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIInvAckMore == ASSUME Inv, NEW src \in NODE, src # Home, InvMsg[src].Cmd = "INV_InvAck", Dir.Pending, src \in Dir.InvSet, InvMsg' = [InvMsg EXCEPT ![src] = [Cmd |-> "INV_None"]], NI_InvAck_More(src), UNCHANGED <<Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_More
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NIInvAckLast == ASSUME Inv, NEW src \in NODE, src # Home, InvMsg[src].Cmd = "INV_InvAck", Dir.Pending, src \in Dir.InvSet, InvMsg' = [InvMsg EXCEPT ![src] = [Cmd |-> "INV_None"]], NI_InvAck_Last(src), UNCHANGED <<Home, Proc, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PrevData, PendReqSrc, PendReqCmd, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Local /\ ~Dir.Dirty
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_Last
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_Last
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_Last
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_Last
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~(Dir.Local /\ ~Dir.Dirty)
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_InvAck_Last
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIReplace == ASSUME Inv, NEW src \in NODE, NI_Replace(src) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.ShrVld
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Replace
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.ShrVld
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Replace
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_PIRemotePutX == ASSUME Inv, NEW dst \in NODE, PI_Remote_PutX(dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Remote_PutX
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NINak == ASSUME Inv, NEW dst \in NODE, NI_Nak(dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Nak
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Nak
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Nak
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Nak
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NIRemotePut == ASSUME Inv, NEW dst \in NODE, NI_Remote_Put(dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Proc[dst].InvMarked
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Proc[dst].InvMarked
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIRemotePutX == ASSUME Inv, NEW dst \in NODE, NI_Remote_PutX(dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_PutX
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_PutX
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_PutX
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_PutX
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NIInv == ASSUME Inv, NEW dst \in NODE, NI_Inv(dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Proc[dst].ProcCmd = "NODE_Get"
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE Proc[dst].ProcCmd # "NODE_Get"
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Inv
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIRemoteNak == ASSUME Inv, NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Nak
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NIRemoteGetPut == ASSUME Inv, NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE src = Home
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE src # Home
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_Get_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIRemoteGetXPutX == ASSUME Inv, NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE src = Home
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE src # Home
  <2>1. TypeOK'
    <3>1. TOKa' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKa, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>2. TOKb' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKb, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>3. TOKc' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKc, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>4. TOKd' BY <1>0, TL!SMTT("r30") DEF TypeOK, TOKd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, TOKFoldP, TL!Zenon
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Remote_GetX_PutX
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_PILocalGetGet == ASSUME Inv, PI_Local_Get_Get PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Get
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Get
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Get
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Get
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_PILocalGetPut == ASSUME Inv, PI_Local_Get_Put PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Proc[Home].InvMarked
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Put
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>2. CASE ~Proc[Home].InvMarked
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Get_Put
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_PILocalGetXGetX == ASSUME Inv, PI_Local_GetX_GetX PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_GetX
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_GetX
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_GetX
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_GetX
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_PILocalGetXPutXInv == ASSUME Inv, Proc[Home].ProcCmd = "NODE_None", Proc[Home].CacheState \in {"CACHE_I", "CACHE_S"}, ~Dir.Pending, ~Dir.Dirty, Proc' = [Proc EXCEPT ![Home] = [ProcCmd |-> "NODE_None", InvMarked |-> FALSE, CacheState |-> "CACHE_E", CacheData |-> MemData]], PI_Local_GetX_PutX_Inv, UNCHANGED <<Home, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PendReqCmd, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Inv, InvNodes
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Inv, InvNodes
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Inv, InvNodes
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Inv, InvNodes
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_PILocalGetXPutXGrant == ASSUME Inv, Proc[Home].ProcCmd = "NODE_None", Proc[Home].CacheState \in {"CACHE_I", "CACHE_S"}, ~Dir.Pending, ~Dir.Dirty, Proc' = [Proc EXCEPT ![Home] = [ProcCmd |-> "NODE_None", InvMarked |-> FALSE, CacheState |-> "CACHE_E", CacheData |-> MemData]], PI_Local_GetX_PutX_Grant, UNCHANGED <<Home, MemData, UniMsg, RpMsg, WbMsg, ShWbMsg, NakcMsg, CurrData, PendReqCmd, fwdVars>> PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Grant
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Grant
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Grant
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_GetX_PutX_Grant
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_PILocalPutX == ASSUME Inv, PI_Local_PutX PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Pending
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvData, InvPending, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_PutX
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_PutX
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_PutX
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_PutX
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.Pending
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_PutX
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_PILocalReplace == ASSUME Inv, PI_Local_Replace PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Replace
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Replace
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Replace
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, PI_Local_Replace
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NINakClear == ASSUME Inv, NI_Nak_Clear PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Nak_Clear
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NILocalPut == ASSUME Inv, NI_Local_Put PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Proc[Home].InvMarked
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvData, InvPending, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>2. CASE ~Proc[Home].InvMarked
  <2>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvData, InvPending, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>4. InvExcl' /\ InvData' /\ InvShare' BY <2>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_Put
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NILocalPutXAcksDone == ASSUME Inv, NI_Local_PutXAcksDone PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' BY <1>0, TL!SMTT("r30") DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_PutXAcksDone
<1>2. InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_PutXAcksDone
<1>3. InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_PutXAcksDone
<1>4. InvExcl' /\ InvData' /\ InvShare' BY <1>1, <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Local_PutXAcksDone
<1>. QED BY <1>1, <1>2, <1>3, <1>4, InvFoldP, TL!Zenon

LEMMA IA_NIWb == ASSUME Inv, NI_Wb PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_Wb
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA IA_NIFAck == ASSUME Inv, NI_FAck PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. CASE Dir.Dirty
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_FAck
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>2. CASE ~Dir.Dirty
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_FAck
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA IA_NIShWb == ASSUME Inv, NI_ShWb PROVE Inv'
<1>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
<1>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>0, TL!SMTT("r30") DEF TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, pendVars, fwdVars, NI_ShWb
<1>. QED BY <1>1, InvFoldP, TL!Zenon

LEMMA InitInv == Init => Inv
<1>. SUFFICES ASSUME Init PROVE Inv BY TL!Zenon
<1>1. TypeOK BY TL!SMTT("r30") DEF Init, TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU
<1>2. InvOwner BY TL!SMTT("r30") DEF Init, InvOwner, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>3. InvHome BY TL!SMTT("r30") DEF Init, InvHome, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>4. InvDir BY TL!SMTT("r30") DEF Init, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>5. InvProcUni BY TL!SMTT("r30") DEF Init, InvProcUni, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>6. InvFwd BY TL!SMTT("r30") DEF Init, InvFwd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>7. InvFwdCmd BY TL!SMTT("r30") DEF Init, InvFwdCmd, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>8. InvPending BY TL!SMTT("r30") DEF Init, InvPending, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>9. InvColl BY TL!SMTT("r30") DEF Init, InvColl, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>10. InvInvMsg BY TL!SMTT("r30") DEF Init, InvInvMsg, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>11. InvExcl BY TL!SMTT("r30") DEF Init, InvExcl, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>12. InvData BY TL!SMTT("r30") DEF Init, InvData, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>13. InvShare BY TL!SMTT("r30") DEF Init, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, InvFold, TL!Zenon

LEMMA NextInv == Inv /\ [Next]_vars => Inv'
<1>. SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' BY TL!Zenon
<1>1. CASE UNCHANGED vars
  <2>0. TypeOK /\ InvOwner /\ InvHome /\ InvDir /\ InvProcUni /\ InvFwd /\ InvFwdCmd /\ InvPending /\ InvColl /\ InvInvMsg /\ InvExcl /\ InvData /\ InvShare BY InvExp, TL!Zenon
  <2>1. TypeOK' /\ InvOwner' /\ InvHome' /\ InvDir' /\ InvProcUni' /\ InvFwd' /\ InvFwdCmd' /\ InvPending' /\ InvColl' /\ InvInvMsg' /\ InvExcl' /\ InvData' /\ InvShare' BY <1>1, <2>0, TL!SMTT("r30") DEF vars, TypeOK, InvOwner, InvHome, InvDir, InvProcUni, InvFwd, InvFwdCmd, InvPending, InvColl, InvInvMsg, InvExcl, InvData, InvShare, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded
  <2>. QED BY <2>1, InvFoldP, TL!Zenon
<1>2. CASE Next
  <2>1. ASSUME NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE Inv'
    BY <2>1, IA_Store, TL!Zenon
  <2>2. ASSUME NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE Inv'
    BY <2>2, IA_PIRemote, TL!Zenon
  <2>3. ASSUME NEW src \in NODE, PI_Remote_Replace(src) PROVE Inv'
    BY <2>3, IA_PIRemoteReplace, TL!Zenon
  <2>4. ASSUME NEW src \in NODE, NI_Local_Get_Nak(src) PROVE Inv'
    BY <2>4, IA_NILocalGetNak, TL!Zenon
  <2>5. ASSUME NEW src \in NODE, NI_Local_Get_Get(src) PROVE Inv'
    BY <2>5, IA_NILocalGetGet, TL!Zenon
  <2>6. ASSUME NEW src \in NODE, NI_Local_Get_Put(src) PROVE Inv'
    BY <2>6, IA_NILocalGetPut, TL!Zenon
  <2>7. ASSUME NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE Inv'
    BY <2>7, IA_NILocalGetXNak, TL!Zenon
  <2>8. ASSUME NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE Inv'
    BY <2>8, IA_NILocalGetXGetX, TL!Zenon
  <2>9. ASSUME NEW src \in NODE, NI_Local_GetX_PutX(src) PROVE Inv'
    <3>1. CASE NI_Local_GetX_PutX_Dirty(src)
      BY <2>9, <3>1, IA_NILocalGetXPutXDirty, TL!SMTT("r10") DEF NI_Local_GetX_PutX
    <3>2. CASE NI_Local_GetX_PutX_Grant(src)
      BY <2>9, <3>2, IA_NILocalGetXPutXGrant, TL!SMTT("r10") DEF NI_Local_GetX_PutX
    <3>3. CASE NI_Local_GetX_PutX_Inv(src)
      BY <2>9, <3>3, IA_NILocalGetXPutXInv, TL!SMTT("r10") DEF NI_Local_GetX_PutX
    <3>. QED BY <2>9, <3>1, <3>2, <3>3, TL!SMTT("r10") DEF NI_Local_GetX_PutX
  <2>10. ASSUME NEW src \in NODE, NI_InvAck(src) PROVE Inv'
    <3>1. CASE NI_InvAck_More(src)
      BY <2>10, <3>1, IA_NIInvAckMore, TL!SMTT("r10") DEF NI_InvAck
    <3>2. CASE NI_InvAck_Last(src)
      BY <2>10, <3>2, IA_NIInvAckLast, TL!SMTT("r10") DEF NI_InvAck
    <3>. QED BY <2>10, <3>1, <3>2, TL!SMTT("r10") DEF NI_InvAck
  <2>11. ASSUME NEW src \in NODE, NI_Replace(src) PROVE Inv'
    BY <2>11, IA_NIReplace, TL!Zenon
  <2>12. ASSUME NEW dst \in NODE, PI_Remote_PutX(dst) PROVE Inv'
    BY <2>12, IA_PIRemotePutX, TL!Zenon
  <2>13. ASSUME NEW dst \in NODE, NI_Nak(dst) PROVE Inv'
    BY <2>13, IA_NINak, TL!Zenon
  <2>14. ASSUME NEW dst \in NODE, NI_Remote_Put(dst) PROVE Inv'
    BY <2>14, IA_NIRemotePut, TL!Zenon
  <2>15. ASSUME NEW dst \in NODE, NI_Remote_PutX(dst) PROVE Inv'
    BY <2>15, IA_NIRemotePutX, TL!Zenon
  <2>16. ASSUME NEW dst \in NODE, NI_Inv(dst) PROVE Inv'
    BY <2>16, IA_NIInv, TL!Zenon
  <2>17. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE Inv'
    BY <2>17, IA_NIRemoteNak, TL!Zenon
  <2>18. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE Inv'
    BY <2>18, IA_NIRemoteGetPut, TL!Zenon
  <2>19. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE Inv'
    BY <2>19, IA_NIRemoteGetXPutX, TL!Zenon
  <2>20. CASE PI_Local_Get_Get BY <2>20, IA_PILocalGetGet, TL!Zenon
  <2>21. CASE PI_Local_Get_Put BY <2>21, IA_PILocalGetPut, TL!Zenon
  <2>22. CASE PI_Local_GetX_GetX BY <2>22, IA_PILocalGetXGetX, TL!Zenon
  <2>23. CASE PI_Local_GetX_PutX
    <3>1. CASE PI_Local_GetX_PutX_Inv
      BY <2>23, <3>1, IA_PILocalGetXPutXInv, TL!SMTT("r10") DEF PI_Local_GetX_PutX
    <3>2. CASE PI_Local_GetX_PutX_Grant
      BY <2>23, <3>2, IA_PILocalGetXPutXGrant, TL!SMTT("r10") DEF PI_Local_GetX_PutX
    <3>. QED BY <2>23, <3>1, <3>2, TL!SMTT("r10") DEF PI_Local_GetX_PutX
  <2>24. CASE PI_Local_PutX BY <2>24, IA_PILocalPutX, TL!Zenon
  <2>25. CASE PI_Local_Replace BY <2>25, IA_PILocalReplace, TL!Zenon
  <2>26. CASE NI_Nak_Clear BY <2>26, IA_NINakClear, TL!Zenon
  <2>27. CASE NI_Local_Put BY <2>27, IA_NILocalPut, TL!Zenon
  <2>28. CASE NI_Local_PutXAcksDone BY <2>28, IA_NILocalPutXAcksDone, TL!Zenon
  <2>29. CASE NI_Wb BY <2>29, IA_NIWb, TL!Zenon
  <2>30. CASE NI_FAck BY <2>30, IA_NIFAck, TL!Zenon
  <2>31. CASE NI_ShWb BY <2>31, IA_NIShWb, TL!Zenon
  <2>. QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10,
              <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, <2>17, <2>18, <2>19, <2>20,
              <2>21, <2>22, <2>23, <2>24, <2>25, <2>26, <2>27, <2>28, <2>29, <2>30, <2>31
           , TL!SMTT("r10") DEF Next
<1>. QED BY <1>1, <1>2, TL!Zenon

LEMMA SpecInv == Spec => []Inv
<1>1. Init => Inv BY InitInv, TL!Zenon
<1>2. Inv /\ [Next]_vars => Inv' BY NextInv, TL!Zenon
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec

LEMMA StepU == ASSUME Inv, NEW n \in NODE, [Next]_vars
   PROVE /\ (UFin(n) => (UFin(n)' \/ UNone(n)'))
          /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)'))
          /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)'))
          /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)'))
          /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)'))
          /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending'))
          /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
<1>0. TypeOK /\ InvProcUni /\ InvDir BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, InvProcUni, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE UNCHANGED vars BY <1>1, TL!SMTT("r30") DEF vars
<1>2. ASSUME NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>2, TL!SMTT("r30") DEF Store
<1>3. ASSUME NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>3, TL!SMTT("r30") DEF PI_Remote, ReqCmd
<1>4. ASSUME NEW src \in NODE, PI_Remote_Replace(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>4, TL!SMTT("r30") DEF PI_Remote_Replace
<1>5. ASSUME NEW src \in NODE, NI_Local_Get_Nak(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>5, TL!SMTT("r30") DEF NI_Local_Get_Nak
<1>6. ASSUME NEW src \in NODE, NI_Local_Get_Get(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>6, TL!SMTT("r30") DEF NI_Local_Get_Get
<1>7. ASSUME NEW src \in NODE, NI_Local_Get_Put(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>7, TL!SMTT("r30") DEF NI_Local_Get_Put
<1>8. ASSUME NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>8, TL!SMTT("r30") DEF NI_Local_GetX_Nak
<1>9. ASSUME NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>9, TL!SMTT("r30") DEF NI_Local_GetX_GetX
<1>10. ASSUME NEW src \in NODE, NI_Local_GetX_PutX(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>10, TL!SMTT("r30") DEF NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked
<1>11. ASSUME NEW src \in NODE, NI_InvAck(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>11, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>12. ASSUME NEW src \in NODE, NI_Replace(src) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>12, TL!SMTT("r30") DEF NI_Replace
<1>13. ASSUME NEW dst \in NODE, PI_Remote_PutX(dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>13, TL!SMTT("r30") DEF PI_Remote_PutX
<1>14. ASSUME NEW dst \in NODE, NI_Nak(dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>14, TL!SMTT("r30") DEF NI_Nak
<1>15. ASSUME NEW dst \in NODE, NI_Remote_Put(dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>15, TL!SMTT("r30") DEF NI_Remote_Put
<1>16. ASSUME NEW dst \in NODE, NI_Remote_PutX(dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>16, TL!SMTT("r30") DEF NI_Remote_PutX
<1>17. ASSUME NEW dst \in NODE, NI_Inv(dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>17, TL!SMTT("r30") DEF NI_Inv
<1>18. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>18, TL!SMTT("r30") DEF NI_Remote_Nak
<1>19. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>19, TL!SMTT("r30") DEF NI_Remote_Get_Put
<1>20. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE (UFin(n) => (UFin(n)' \/ UNone(n)')) /\ (FwdReq(n) => (FwdReq(n)' \/ UFin(n)')) /\ (UGetXH(n) => (UGetXH(n)' \/ UMid(n)')) /\ (UGetH(n) => (UGetH(n)' \/ UMid(n)')) /\ (UGetHR(n) => (UGetHR(n)' \/ UGetH(n)')) /\ (DHP(n) => (DHP(n)' \/ ~Dir.Pending')) /\ (FwdReq(n) => (FwdReq(n)' \/ DMidN(n)'))
  BY <1>20, TL!SMTT("r30") DEF NI_Remote_GetX_PutX
<1>21. CASE PI_Local_Get_Get BY <1>21, TL!SMTT("r30") DEF PI_Local_Get_Get
<1>22. CASE PI_Local_Get_Put BY <1>22, TL!SMTT("r30") DEF PI_Local_Get_Put
<1>23. CASE PI_Local_GetX_GetX BY <1>23, TL!SMTT("r30") DEF PI_Local_GetX_GetX
<1>24. CASE PI_Local_GetX_PutX BY <1>24, TL!SMTT("r30") DEF PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes
<1>25. CASE PI_Local_PutX BY <1>25, TL!SMTT("r30") DEF PI_Local_PutX
<1>26. CASE PI_Local_Replace BY <1>26, TL!SMTT("r30") DEF PI_Local_Replace
<1>27. CASE NI_Nak_Clear BY <1>27, TL!SMTT("r30") DEF NI_Nak_Clear
<1>28. CASE NI_Local_Put BY <1>28, TL!SMTT("r30") DEF NI_Local_Put
<1>29. CASE NI_Local_PutXAcksDone BY <1>29, TL!SMTT("r30") DEF NI_Local_PutXAcksDone
<1>30. CASE NI_Wb BY <1>30, TL!SMTT("r30") DEF NI_Wb
<1>31. CASE NI_FAck BY <1>31, TL!SMTT("r30") DEF NI_FAck
<1>32. CASE NI_ShWb BY <1>32, TL!SMTT("r30") DEF NI_ShWb
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, TL!Zenon DEF Next

LEMMA StepC == ASSUME Inv, NEW T, NEW n \in NODE, [Next]_vars
   PROVE /\ (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)'))
          /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
<1>0. TypeOK /\ InvPending /\ InvColl BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, InvPending, InvColl, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE UNCHANGED vars BY <1>1, TL!SMTT("r30") DEF vars
<1>2. ASSUME NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>2, TL!SMTT("r30") DEF Store
<1>3. ASSUME NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>3, TL!SMTT("r30") DEF PI_Remote, ReqCmd
<1>4. ASSUME NEW src \in NODE, PI_Remote_Replace(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>4, TL!SMTT("r30") DEF PI_Remote_Replace
<1>5. ASSUME NEW src \in NODE, NI_Local_Get_Nak(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>5, TL!SMTT("r30") DEF NI_Local_Get_Nak
<1>6. ASSUME NEW src \in NODE, NI_Local_Get_Get(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>6, TL!SMTT("r30") DEF NI_Local_Get_Get
<1>7. ASSUME NEW src \in NODE, NI_Local_Get_Put(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>7, TL!SMTT("r30") DEF NI_Local_Get_Put
<1>8. ASSUME NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>8, TL!SMTT("r30") DEF NI_Local_GetX_Nak
<1>9. ASSUME NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>9, TL!SMTT("r30") DEF NI_Local_GetX_GetX
<1>10. ASSUME NEW src \in NODE, NI_Local_GetX_PutX(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>10, TL!SMTT("r30") DEF NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked
<1>11. ASSUME NEW src \in NODE, NI_InvAck(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>11, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>12. ASSUME NEW src \in NODE, NI_Replace(src) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>12, TL!SMTT("r30") DEF NI_Replace
<1>13. ASSUME NEW dst \in NODE, PI_Remote_PutX(dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>13, TL!SMTT("r30") DEF PI_Remote_PutX
<1>14. ASSUME NEW dst \in NODE, NI_Nak(dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>14, TL!SMTT("r30") DEF NI_Nak
<1>15. ASSUME NEW dst \in NODE, NI_Remote_Put(dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>15, TL!SMTT("r30") DEF NI_Remote_Put
<1>16. ASSUME NEW dst \in NODE, NI_Remote_PutX(dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>16, TL!SMTT("r30") DEF NI_Remote_PutX
<1>17. ASSUME NEW dst \in NODE, NI_Inv(dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>17, TL!SMTT("r30") DEF NI_Inv
<1>18. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>18, TL!SMTT("r30") DEF NI_Remote_Nak
<1>19. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>19, TL!SMTT("r30") DEF NI_Remote_Get_Put
<1>20. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE (CA(T, n) => (CA(T, n)' \/ CB(T, n)' \/ CG(T)')) /\ (CB(T, n) => (CB(T, n)' \/ CG(T)'))
  BY <1>20, TL!SMTT("r30") DEF NI_Remote_GetX_PutX
<1>21. CASE PI_Local_Get_Get BY <1>21, TL!SMTT("r30") DEF PI_Local_Get_Get
<1>22. CASE PI_Local_Get_Put BY <1>22, TL!SMTT("r30") DEF PI_Local_Get_Put
<1>23. CASE PI_Local_GetX_GetX BY <1>23, TL!SMTT("r30") DEF PI_Local_GetX_GetX
<1>24. CASE PI_Local_GetX_PutX BY <1>24, TL!SMTT("r30") DEF PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes
<1>25. CASE PI_Local_PutX BY <1>25, TL!SMTT("r30") DEF PI_Local_PutX
<1>26. CASE PI_Local_Replace BY <1>26, TL!SMTT("r30") DEF PI_Local_Replace
<1>27. CASE NI_Nak_Clear BY <1>27, TL!SMTT("r30") DEF NI_Nak_Clear
<1>28. CASE NI_Local_Put BY <1>28, TL!SMTT("r30") DEF NI_Local_Put
<1>29. CASE NI_Local_PutXAcksDone BY <1>29, TL!SMTT("r30") DEF NI_Local_PutXAcksDone
<1>30. CASE NI_Wb BY <1>30, TL!SMTT("r30") DEF NI_Wb
<1>31. CASE NI_FAck BY <1>31, TL!SMTT("r30") DEF NI_FAck
<1>32. CASE NI_ShWb BY <1>32, TL!SMTT("r30") DEF NI_ShWb
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, TL!Zenon DEF Next

LEMMA StepI == ASSUME Inv, NEW n \in NODE, [Next]_vars
   PROVE /\ (IvInv(n) => (IvInv(n)' \/ IvAck(n)'))
          /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
<1>0. TypeOK /\ InvInvMsg /\ InvPending BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, InvInvMsg, InvPending, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE UNCHANGED vars BY <1>1, TL!SMTT("r30") DEF vars
<1>2. ASSUME NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>2, TL!SMTT("r30") DEF Store
<1>3. ASSUME NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>3, TL!SMTT("r30") DEF PI_Remote, ReqCmd
<1>4. ASSUME NEW src \in NODE, PI_Remote_Replace(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>4, TL!SMTT("r30") DEF PI_Remote_Replace
<1>5. ASSUME NEW src \in NODE, NI_Local_Get_Nak(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>5, TL!SMTT("r30") DEF NI_Local_Get_Nak
<1>6. ASSUME NEW src \in NODE, NI_Local_Get_Get(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>6, TL!SMTT("r30") DEF NI_Local_Get_Get
<1>7. ASSUME NEW src \in NODE, NI_Local_Get_Put(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>7, TL!SMTT("r30") DEF NI_Local_Get_Put
<1>8. ASSUME NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>8, TL!SMTT("r30") DEF NI_Local_GetX_Nak
<1>9. ASSUME NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>9, TL!SMTT("r30") DEF NI_Local_GetX_GetX
<1>10. ASSUME NEW src \in NODE, NI_Local_GetX_PutX(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>10, TL!SMTT("r30") DEF NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked
<1>11. ASSUME NEW src \in NODE, NI_InvAck(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>11, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>12. ASSUME NEW src \in NODE, NI_Replace(src) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>12, TL!SMTT("r30") DEF NI_Replace
<1>13. ASSUME NEW dst \in NODE, PI_Remote_PutX(dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>13, TL!SMTT("r30") DEF PI_Remote_PutX
<1>14. ASSUME NEW dst \in NODE, NI_Nak(dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>14, TL!SMTT("r30") DEF NI_Nak
<1>15. ASSUME NEW dst \in NODE, NI_Remote_Put(dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>15, TL!SMTT("r30") DEF NI_Remote_Put
<1>16. ASSUME NEW dst \in NODE, NI_Remote_PutX(dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>16, TL!SMTT("r30") DEF NI_Remote_PutX
<1>17. ASSUME NEW dst \in NODE, NI_Inv(dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>17, TL!SMTT("r30") DEF NI_Inv
<1>18. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>18, TL!SMTT("r30") DEF NI_Remote_Nak
<1>19. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>19, TL!SMTT("r30") DEF NI_Remote_Get_Put
<1>20. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE (IvInv(n) => (IvInv(n)' \/ IvAck(n)')) /\ (IvAck(n) => (IvAck(n)' \/ IvNone(n)'))
  BY <1>20, TL!SMTT("r30") DEF NI_Remote_GetX_PutX
<1>21. CASE PI_Local_Get_Get BY <1>21, TL!SMTT("r30") DEF PI_Local_Get_Get
<1>22. CASE PI_Local_Get_Put BY <1>22, TL!SMTT("r30") DEF PI_Local_Get_Put
<1>23. CASE PI_Local_GetX_GetX BY <1>23, TL!SMTT("r30") DEF PI_Local_GetX_GetX
<1>24. CASE PI_Local_GetX_PutX BY <1>24, TL!SMTT("r30") DEF PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes
<1>25. CASE PI_Local_PutX BY <1>25, TL!SMTT("r30") DEF PI_Local_PutX
<1>26. CASE PI_Local_Replace BY <1>26, TL!SMTT("r30") DEF PI_Local_Replace
<1>27. CASE NI_Nak_Clear BY <1>27, TL!SMTT("r30") DEF NI_Nak_Clear
<1>28. CASE NI_Local_Put BY <1>28, TL!SMTT("r30") DEF NI_Local_Put
<1>29. CASE NI_Local_PutXAcksDone BY <1>29, TL!SMTT("r30") DEF NI_Local_PutXAcksDone
<1>30. CASE NI_Wb BY <1>30, TL!SMTT("r30") DEF NI_Wb
<1>31. CASE NI_FAck BY <1>31, TL!SMTT("r30") DEF NI_FAck
<1>32. CASE NI_ShWb BY <1>32, TL!SMTT("r30") DEF NI_ShWb
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, TL!Zenon DEF Next

LEMMA StepD == ASSUME Inv, [Next]_vars
   PROVE /\ (DNakc => (DNakc' \/ ~Dir.Pending'))
          /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
<1>0. TypeOK BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE UNCHANGED vars BY <1>1, TL!SMTT("r30") DEF vars
<1>2. ASSUME NEW src \in NODE, NEW data \in DATA, Store(src, data) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>2, TL!SMTT("r30") DEF Store
<1>3. ASSUME NEW src \in NODE, NEW c \in ReqCmd, PI_Remote(src, c) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>3, TL!SMTT("r30") DEF PI_Remote, ReqCmd
<1>4. ASSUME NEW src \in NODE, PI_Remote_Replace(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>4, TL!SMTT("r30") DEF PI_Remote_Replace
<1>5. ASSUME NEW src \in NODE, NI_Local_Get_Nak(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>5, TL!SMTT("r30") DEF NI_Local_Get_Nak
<1>6. ASSUME NEW src \in NODE, NI_Local_Get_Get(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>6, TL!SMTT("r30") DEF NI_Local_Get_Get
<1>7. ASSUME NEW src \in NODE, NI_Local_Get_Put(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>7, TL!SMTT("r30") DEF NI_Local_Get_Put
<1>8. ASSUME NEW src \in NODE, NI_Local_GetX_Nak(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>8, TL!SMTT("r30") DEF NI_Local_GetX_Nak
<1>9. ASSUME NEW src \in NODE, NI_Local_GetX_GetX(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>9, TL!SMTT("r30") DEF NI_Local_GetX_GetX
<1>10. ASSUME NEW src \in NODE, NI_Local_GetX_PutX(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>10, TL!SMTT("r30") DEF NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked
<1>11. ASSUME NEW src \in NODE, NI_InvAck(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>11, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>12. ASSUME NEW src \in NODE, NI_Replace(src) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>12, TL!SMTT("r30") DEF NI_Replace
<1>13. ASSUME NEW dst \in NODE, PI_Remote_PutX(dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>13, TL!SMTT("r30") DEF PI_Remote_PutX
<1>14. ASSUME NEW dst \in NODE, NI_Nak(dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>14, TL!SMTT("r30") DEF NI_Nak
<1>15. ASSUME NEW dst \in NODE, NI_Remote_Put(dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>15, TL!SMTT("r30") DEF NI_Remote_Put
<1>16. ASSUME NEW dst \in NODE, NI_Remote_PutX(dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>16, TL!SMTT("r30") DEF NI_Remote_PutX
<1>17. ASSUME NEW dst \in NODE, NI_Inv(dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>17, TL!SMTT("r30") DEF NI_Inv
<1>18. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Nak(src, dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>18, TL!SMTT("r30") DEF NI_Remote_Nak
<1>19. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_Get_Put(src, dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>19, TL!SMTT("r30") DEF NI_Remote_Get_Put
<1>20. ASSUME NEW src \in NODE, NEW dst \in NODE, NI_Remote_GetX_PutX(src, dst) PROVE (DNakc => (DNakc' \/ ~Dir.Pending')) /\ (DShWb => (DShWb' \/ ~Dir.Pending'))
  BY <1>20, TL!SMTT("r30") DEF NI_Remote_GetX_PutX
<1>21. CASE PI_Local_Get_Get BY <1>21, TL!SMTT("r30") DEF PI_Local_Get_Get
<1>22. CASE PI_Local_Get_Put BY <1>22, TL!SMTT("r30") DEF PI_Local_Get_Put
<1>23. CASE PI_Local_GetX_GetX BY <1>23, TL!SMTT("r30") DEF PI_Local_GetX_GetX
<1>24. CASE PI_Local_GetX_PutX BY <1>24, TL!SMTT("r30") DEF PI_Local_GetX_PutX, PI_Local_GetX_PutX_Inv, PI_Local_GetX_PutX_Grant, InvNodes
<1>25. CASE PI_Local_PutX BY <1>25, TL!SMTT("r30") DEF PI_Local_PutX
<1>26. CASE PI_Local_Replace BY <1>26, TL!SMTT("r30") DEF PI_Local_Replace
<1>27. CASE NI_Nak_Clear BY <1>27, TL!SMTT("r30") DEF NI_Nak_Clear
<1>28. CASE NI_Local_Put BY <1>28, TL!SMTT("r30") DEF NI_Local_Put
<1>29. CASE NI_Local_PutXAcksDone BY <1>29, TL!SMTT("r30") DEF NI_Local_PutXAcksDone
<1>30. CASE NI_Wb BY <1>30, TL!SMTT("r30") DEF NI_Wb
<1>31. CASE NI_FAck BY <1>31, TL!SMTT("r30") DEF NI_FAck
<1>32. CASE NI_ShWb BY <1>32, TL!SMTT("r30") DEF NI_ShWb
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, TL!Zenon DEF Next

LEMMA ProgU == ASSUME Inv, NEW n \in NODE, <<HandleUni(n)>>_vars
   PROVE /\ (UFin(n) => UNone(n)')
          /\ (FwdReq(n) => UFin(n)')
          /\ (UGetXH(n) => UMid(n)')
          /\ (UGetH(n) => UMid(n)')
          /\ (FwdReq(n) => DMidN(n)')
          /\ (DHP(n) => ~Dir.Pending')
<1>0. TypeOK /\ InvDir BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, InvDir, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE NI_Nak(n) BY <1>1, TL!SMTT("r30") DEF NI_Nak
<1>2. CASE NI_Local_Get_Nak(n) BY <1>2, TL!SMTT("r30") DEF NI_Local_Get_Nak
<1>3. CASE NI_Local_Get_Get(n) BY <1>3, TL!SMTT("r30") DEF NI_Local_Get_Get
<1>4. CASE NI_Local_Get_Put(n) BY <1>4, TL!SMTT("r30") DEF NI_Local_Get_Put
<1>5. CASE NI_Local_GetX_Nak(n) BY <1>5, TL!SMTT("r30") DEF NI_Local_GetX_Nak
<1>6. CASE NI_Local_GetX_GetX(n) BY <1>6, TL!SMTT("r30") DEF NI_Local_GetX_GetX
<1>7. CASE NI_Local_GetX_PutX(n) BY <1>7, TL!SMTT("r30") DEF NI_Local_GetX_PutX, NI_Local_GetX_PutX_Dirty, NI_Local_GetX_PutX_Grant, NI_Local_GetX_PutX_Inv, NoOtherSharers, InvNodes, ProcHomeInvalid, ProcHomeInvalidMarked
<1>8. CASE NI_Remote_Put(n) BY <1>8, TL!SMTT("r30") DEF NI_Remote_Put
<1>9. CASE NI_Remote_PutX(n) BY <1>9, TL!SMTT("r30") DEF NI_Remote_PutX
<1>10. CASE n = Home /\ NI_Local_Put BY <1>10, TL!SMTT("r30") DEF NI_Local_Put
<1>11. CASE n = Home /\ NI_Local_PutXAcksDone BY <1>11, TL!SMTT("r30") DEF NI_Local_PutXAcksDone
<1>12. ASSUME NEW d \in NODE, NI_Remote_Nak(n, d) PROVE (UFin(n) => UNone(n)') /\ (FwdReq(n) => UFin(n)') /\ (UGetXH(n) => UMid(n)') /\ (UGetH(n) => UMid(n)') /\ (FwdReq(n) => DMidN(n)') /\ (DHP(n) => ~Dir.Pending')
  BY <1>12, TL!SMTT("r30") DEF NI_Remote_Nak
<1>13. ASSUME NEW d \in NODE, NI_Remote_Get_Put(n, d) PROVE (UFin(n) => UNone(n)') /\ (FwdReq(n) => UFin(n)') /\ (UGetXH(n) => UMid(n)') /\ (UGetH(n) => UMid(n)') /\ (FwdReq(n) => DMidN(n)') /\ (DHP(n) => ~Dir.Pending')
  BY <1>13, TL!SMTT("r30") DEF NI_Remote_Get_Put
<1>14. ASSUME NEW d \in NODE, NI_Remote_GetX_PutX(n, d) PROVE (UFin(n) => UNone(n)') /\ (FwdReq(n) => UFin(n)') /\ (UGetXH(n) => UMid(n)') /\ (UGetH(n) => UMid(n)') /\ (FwdReq(n) => DMidN(n)') /\ (DHP(n) => ~Dir.Pending')
  BY <1>14, TL!SMTT("r30") DEF NI_Remote_GetX_PutX
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, TL!SMTT("r30") DEF HandleUni

LEMMA ProgC == ASSUME Inv, NEW T, NEW n \in NODE, <<HandleInv(n)>>_vars
   PROVE /\ (CA(T, n) => (CB(T, n)' \/ CG(T)'))
          /\ (CB(T, n) => CG(T)')
<1>0. TypeOK BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE NI_Inv(n) BY <1>1, TL!SMTT("r30") DEF NI_Inv
<1>2. CASE NI_InvAck(n) BY <1>2, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>. QED BY <1>1, <1>2, TL!SMTT("r30") DEF HandleInv

LEMMA ProgI == ASSUME Inv, NEW n \in NODE, <<HandleInv(n)>>_vars
   PROVE /\ (IvInv(n) => IvAck(n)')
          /\ (IvAck(n) => IvNone(n)')
<1>0. TypeOK BY InvExp, TL!Zenon
<1>. USE <1>0 DEF TypeOK, IsE, IsS, IsPutX, WbT, ShWbT, HomePut, FwdReq, Recorded, CACHE_STATE, NODE_CMD, UNI_CMD, INV_CMD, RP_CMD, WB_CMD, SHWB_CMD, NAKC_CMD, DataU, NodeU, UniU, UFin, UNone, UGetXH, UGetH, UGetHR, UMid, DNakc, DShWb, DHomeP, DMid, DHP, DMidN, CA, CB, CG, IvInv, IvAck, IvNone, pendVars, fwdVars
<1>1. CASE NI_Inv(n) BY <1>1, TL!SMTT("r30") DEF NI_Inv
<1>2. CASE NI_InvAck(n) BY <1>2, TL!SMTT("r30") DEF NI_InvAck, NI_InvAck_More, NI_InvAck_Last
<1>. QED BY <1>1, <1>2, TL!SMTT("r30") DEF HandleInv

LEMMA ProgS5 == ASSUME Inv, NEW n \in NODE, UGetHR(n), <<NI_Replace(n)>>_vars PROVE UGetH(n)'
  BY InvExp, TL!SMTT("r30") DEF TypeOK, UGetHR, UGetH, NI_Replace, RP_CMD

LEMMA ProgD1 == ASSUME Inv, DNakc, <<NI_Nak_Clear>>_vars PROVE ~Dir.Pending'
  BY InvExp, TL!SMTT("r30") DEF TypeOK, DNakc, NI_Nak_Clear

LEMMA ProgD2 == ASSUME Inv, DShWb, <<HandleShWb>>_vars PROVE ~Dir.Pending'
  BY InvExp, TL!SMTT("r30") DEF TypeOK, DShWb, HandleShWb, NI_FAck, NI_ShWb

\* ---------------- ENABLED in each stage ----------------
LEMMA EnS1 == ASSUME Inv, NEW n \in NODE, UFin(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. CASE UniMsg[n].Cmd = "UNI_Nak"
  <2>1. ENABLED <<NI_Nak(n)>>_vars BY <1>1, <1>2, EnA_Nak, TL!Zenon
  <2>. QED BY <2>1, EnMU_Nak, TL!Zenon
<1>3. CASE UniMsg[n].Cmd = "UNI_Put" /\ n # Home
  <2>1. ENABLED <<NI_Remote_Put(n)>>_vars BY <1>1, <1>3, EnA_RemPut, TL!Zenon
  <2>. QED BY <2>1, EnMU_RemPut, TL!Zenon
<1>4. CASE UniMsg[n].Cmd = "UNI_Put" /\ n = Home
  <2>1. ENABLED <<NI_Local_Put>>_vars BY <1>1, <1>4, EnA_LocPut, TL!Zenon DEF TypeOK
  <2>2. n = Home => (ENABLED <<NI_Local_Put>>_vars => ENABLED <<HandleUni(n)>>_vars) BY EnMU_LocPut, TL!Zenon
  <2>. QED BY <2>1, <2>2, <1>4, TL!Zenon
<1>5. CASE UniMsg[n].Cmd = "UNI_PutX" /\ n # Home
  <2>0. Proc[n].ProcCmd = "NODE_GetX" BY <1>5, InvExp, TL!SMTT("r10") DEF InvProcUni
  <2>1. ENABLED <<NI_Remote_PutX(n)>>_vars BY <1>1, <1>5, <2>0, EnA_RemPutX, TL!Zenon
  <2>. QED BY <2>1, EnMU_RemPutX, TL!Zenon
<1>6. CASE UniMsg[n].Cmd = "UNI_PutX" /\ n = Home
  <2>1. ENABLED <<NI_Local_PutXAcksDone>>_vars BY <1>1, <1>6, EnA_LocPutX, TL!Zenon DEF TypeOK
  <2>2. n = Home => (ENABLED <<NI_Local_PutXAcksDone>>_vars => ENABLED <<HandleUni(n)>>_vars) BY EnMU_LocPutX, TL!Zenon
  <2>. QED BY <2>1, <2>2, <1>6, TL!Zenon
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, TL!SMTT("r10") DEF UFin

LEMMA EnS2 == ASSUME Inv, NEW n \in NODE, FwdReq(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. /\ UniMsg[n].Proc \in NODE
      /\ UniMsg[n].Proc # n
      /\ UniMsg[n].Proc # Home
  BY InvExp, TL!SMTT("r10") DEF InvProcUni, FwdReq
<1>a. PICK d \in NODE : d = UniMsg[n].Proc BY <1>2, TL!Zenon
<1>3. CASE Proc[d].CacheState # "CACHE_E"
  <2>1. ENABLED <<NI_Remote_Nak(n, d)>>_vars BY <1>a, <1>2, <1>3, EnA_RemNak, TL!Zenon DEF FwdReq
  <2>. QED BY <2>1, <1>a, EnMU_RemNak, TL!Zenon
<1>4. CASE Proc[d].CacheState = "CACHE_E" /\ UniMsg[n].Cmd = "UNI_Get"
  <2>1. ENABLED <<NI_Remote_Get_Put(n, d)>>_vars BY <1>a, <1>2, <1>4, EnA_RemGetPut, TL!Zenon DEF FwdReq
  <2>. QED BY <2>1, <1>a, EnMU_RemGetPut, TL!Zenon
<1>5. CASE Proc[d].CacheState = "CACHE_E" /\ UniMsg[n].Cmd = "UNI_GetX"
  <2>1. ENABLED <<NI_Remote_GetX_PutX(n, d)>>_vars BY <1>a, <1>2, <1>5, EnA_RemGetXPutX, TL!Zenon DEF FwdReq
  <2>. QED BY <2>1, <1>a, EnMU_RemGetXPutX, TL!Zenon
<1>. QED BY <1>a, <1>3, <1>4, <1>5, TL!SMTT("r10") DEF FwdReq

LEMMA EnS3 == ASSUME Inv, NEW n \in NODE, UGetXH(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. n # Home BY InvExp, TL!SMTT("r10") DEF InvProcUni, UGetXH
<1>3. CASE \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E")
           \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
  <2>1. ENABLED <<NI_Local_GetX_Nak(n)>>_vars BY <1>1, <1>2, <1>3, EnA_GetXNak, TL!Zenon DEF UGetXH
  <2>. QED BY <2>1, EnMU_GetXNak, TL!Zenon
<1>4. CASE ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
  <2>1. ENABLED <<NI_Local_GetX_GetX(n)>>_vars BY <1>1, <1>2, <1>4, EnA_GetXGetX, TL!Zenon DEF UGetXH
  <2>. QED BY <2>1, EnMU_GetXGetX, TL!Zenon
<1>5. CASE ~Dir.Pending /\ Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState = "CACHE_E"
  <2>1. ENABLED <<GXDirtyA(n)>>_vars BY <1>1, <1>2, <1>5, EnA_GXDirty, TL!Zenon DEF UGetXH
  <2>. QED BY <2>1, EnMU_GXDirty, TL!Zenon
<1>6. CASE ~Dir.Pending /\ ~Dir.Dirty /\ NoOtherSharers(n)
  <2>1. ENABLED <<GXGrantA(n)>>_vars BY <1>1, <1>2, <1>6, EnA_GXGrant, TL!Zenon DEF UGetXH
  <2>. QED BY <2>1, EnMU_GXGrant, TL!Zenon
<1>7. CASE ~Dir.Pending /\ ~Dir.Dirty /\ ~NoOtherSharers(n)
  <2>1. ENABLED <<GXInvA(n)>>_vars BY <1>1, <1>2, <1>7, EnA_GXInv, TL!Zenon DEF UGetXH
  <2>. QED BY <2>1, EnMU_GXInv, TL!Zenon
<1>. QED BY <1>1, <1>3, <1>4, <1>5, <1>6, <1>7, TL!SMTT("r10") DEF TypeOK

LEMMA EnS4 == ASSUME Inv, NEW n \in NODE, UGetH(n) PROVE ENABLED <<HandleUni(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. n # Home BY InvExp, TL!SMTT("r10") DEF InvProcUni, UGetH
<1>3. CASE \/ Dir.Pending \/ (Dir.Dirty /\ Dir.Local /\ Proc[Home].CacheState # "CACHE_E")
           \/ (Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr = n)
  <2>1. ENABLED <<NI_Local_Get_Nak(n)>>_vars BY <1>1, <1>2, <1>3, EnA_GetNak, TL!Zenon DEF UGetH
  <2>. QED BY <2>1, EnMU_GetNak, TL!Zenon
<1>4. CASE ~Dir.Pending /\ Dir.Dirty /\ ~Dir.Local /\ Dir.HeadPtr # n
  <2>1. ENABLED <<NI_Local_Get_Get(n)>>_vars BY <1>1, <1>2, <1>4, EnA_GetGet, TL!Zenon DEF UGetH
  <2>. QED BY <2>1, EnMU_GetGet, TL!Zenon
<1>5. CASE ~Dir.Pending /\ (Dir.Dirty => (Dir.Local /\ Proc[Home].CacheState = "CACHE_E"))
  <2>1. ENABLED <<NI_Local_Get_Put(n)>>_vars BY <1>1, <1>2, <1>5, EnA_GetPut, TL!Zenon DEF UGetH
  <2>. QED BY <2>1, EnMU_GetPut, TL!Zenon
<1>. QED BY <1>1, <1>3, <1>4, <1>5, TL!SMTT("r10") DEF TypeOK

LEMMA EnShWbH == ASSUME Inv, DShWb PROVE ENABLED <<HandleShWb>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. CASE ShWbMsg.Cmd = "SHWB_FAck"
  <2>1. ENABLED <<NI_FAck>>_vars BY <1>1, <1>2, EnA_FAck, TL!Zenon
  <2>. QED BY <2>1, EnMS_FAck, TL!Zenon
<1>3. CASE ShWbMsg.Cmd = "SHWB_ShWb"
  <2>1. ENABLED <<NI_ShWb>>_vars BY <1>1, <1>3, EnA_ShWb, TL!Zenon
  <2>. QED BY <2>1, EnMS_ShWb, TL!Zenon
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r10") DEF TypeOK, SHWB_CMD, DShWb

LEMMA EnInvI == ASSUME Inv, NEW n \in NODE, InvMsg[n].Cmd = "INV_Inv" PROVE ENABLED <<HandleInv(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. n # Home BY InvExp, TL!SMTT("r10") DEF InvHome
<1>3. ENABLED <<NI_Inv(n)>>_vars BY <1>1, <1>2, EnA_Inv, TL!Zenon
<1>. QED BY <1>3, EnMI_Inv, TL!Zenon

LEMMA EnInvA == ASSUME Inv, NEW n \in NODE, InvMsg[n].Cmd = "INV_InvAck" PROVE ENABLED <<HandleInv(n)>>_vars
<1>1. TypeOK BY InvExp, TL!Zenon
<1>2. n # Home /\ Dir.Pending /\ n \in Dir.InvSet
  BY InvExp, TL!SMTT("r10") DEF InvHome, InvInvMsg, InvPending
<1>3. CASE Dir.InvSet \ {n} # {}
  <2>1. ENABLED <<IAMoreA(n)>>_vars BY <1>1, <1>2, <1>3, EnA_IAMore, TL!Zenon
  <2>. QED BY <2>1, EnMI_More, TL!Zenon
<1>4. CASE Dir.InvSet \ {n} = {}
  <2>1. ENABLED <<IALastA(n)>>_vars BY <1>1, <1>2, <1>4, EnA_IALast, TL!Zenon
  <2>. QED BY <2>1, EnMI_Last, TL!Zenon
<1>. QED BY <1>3, <1>4, TL!Zenon

\* ---------------- Fairness instances ----------------
LEMMA FairInv == FairSpec => []Inv
  BY SpecInv, TL!PTL DEF FairSpec, Spec
LEMMA FairHU == ASSUME NEW n \in NODE PROVE FairSpec => WF_vars(HandleUni(n))
  BY TL!Isa DEF FairSpec, Fairness
LEMMA FairHI == ASSUME NEW n \in NODE PROVE FairSpec => WF_vars(HandleInv(n))
  BY TL!Isa DEF FairSpec, Fairness
LEMMA FairRp == ASSUME NEW n \in NODE PROVE FairSpec => WF_vars(NI_Replace(n))
  BY TL!Isa DEF FairSpec, Fairness

\* ---------------- WF1 leads-to steps ----------------
LEMMA LS1 == ASSUME NEW n \in NODE PROVE FairSpec => (UFin(n) ~> UNone(n))
<1>1. Inv /\ UFin(n) /\ [Next]_vars => UFin(n)' \/ UNone(n)' BY StepU, TL!Zenon
<1>2. Inv /\ UFin(n) /\ <<HandleUni(n)>>_vars => UNone(n)' BY ProgU, TL!Zenon
<1>3. Inv /\ UFin(n) => ENABLED <<HandleUni(n)>>_vars BY EnS1, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LS2 == ASSUME NEW n \in NODE PROVE FairSpec => (FwdReq(n) ~> UFin(n))
<1>1. Inv /\ FwdReq(n) /\ [Next]_vars => FwdReq(n)' \/ UFin(n)' BY StepU, TL!Zenon
<1>2. Inv /\ FwdReq(n) /\ <<HandleUni(n)>>_vars => UFin(n)' BY ProgU, TL!Zenon
<1>3. Inv /\ FwdReq(n) => ENABLED <<HandleUni(n)>>_vars BY EnS2, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LS3 == ASSUME NEW n \in NODE PROVE FairSpec => (UGetXH(n) ~> UMid(n))
<1>1. Inv /\ UGetXH(n) /\ [Next]_vars => UGetXH(n)' \/ UMid(n)' BY StepU, TL!Zenon
<1>2. Inv /\ UGetXH(n) /\ <<HandleUni(n)>>_vars => UMid(n)' BY ProgU, TL!Zenon
<1>3. Inv /\ UGetXH(n) => ENABLED <<HandleUni(n)>>_vars BY EnS3, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LS4 == ASSUME NEW n \in NODE PROVE FairSpec => (UGetH(n) ~> UMid(n))
<1>1. Inv /\ UGetH(n) /\ [Next]_vars => UGetH(n)' \/ UMid(n)' BY StepU, TL!Zenon
<1>2. Inv /\ UGetH(n) /\ <<HandleUni(n)>>_vars => UMid(n)' BY ProgU, TL!Zenon
<1>3. Inv /\ UGetH(n) => ENABLED <<HandleUni(n)>>_vars BY EnS4, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LS5 == ASSUME NEW n \in NODE PROVE FairSpec => (UGetHR(n) ~> UGetH(n))
<1>1. Inv /\ UGetHR(n) /\ [Next]_vars => UGetHR(n)' \/ UGetH(n)' BY StepU, TL!Zenon
<1>2. Inv /\ UGetHR(n) /\ <<NI_Replace(n)>>_vars => UGetH(n)' BY ProgS5, TL!Zenon
<1>3. Inv /\ UGetHR(n) => ENABLED <<NI_Replace(n)>>_vars
  <2>. SUFFICES ASSUME Inv, UGetHR(n) PROVE ENABLED <<NI_Replace(n)>>_vars BY TL!Zenon
  <2>1. TypeOK BY InvExp, TL!Zenon
  <2>. QED BY <2>1, EnA_Replace, TL!Zenon DEF UGetHR
<1>4. FairSpec => WF_vars(NI_Replace(n)) BY FairRp, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA UniN == ASSUME NEW n \in NODE
              PROVE FairSpec => ((UniMsg[n].Cmd # "UNI_None") ~> (UniMsg[n].Cmd = "UNI_None"))
<1>1. FairSpec => (UFin(n) ~> UNone(n)) BY LS1, TL!Zenon
<1>2. FairSpec => (FwdReq(n) ~> UFin(n)) BY LS2, TL!Zenon
<1>3. FairSpec => (UGetXH(n) ~> UMid(n)) BY LS3, TL!Zenon
<1>4. FairSpec => (UGetH(n) ~> UMid(n)) BY LS4, TL!Zenon
<1>5. FairSpec => (UGetHR(n) ~> UGetH(n)) BY LS5, TL!Zenon
<1>6. Inv => ((UniMsg[n].Cmd # "UNI_None") => (UFin(n) \/ FwdReq(n) \/ UGetXH(n) \/ UGetH(n) \/ UGetHR(n)))
  BY InvExp, TL!SMTT("r10") DEF TypeOK, UNI_CMD, UFin, FwdReq, UGetXH, UGetH, UGetHR
<1>7. UMid(n) <=> (UFin(n) \/ FwdReq(n)) BY TL!Zenon DEF UMid
<1>8. UNone(n) <=> (UniMsg[n].Cmd = "UNI_None") BY TL!Zenon DEF UNone
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, FairInv, TL!PTL

\* ---------------- DirProgress ----------------
LEMMA LD1 == FairSpec => (DNakc ~> ~Dir.Pending)
<1>1. Inv /\ DNakc /\ [Next]_vars => DNakc' \/ ~Dir.Pending' BY StepD, TL!Zenon
<1>2. Inv /\ DNakc /\ <<NI_Nak_Clear>>_vars => ~Dir.Pending' BY ProgD1, TL!Zenon
<1>3. Inv /\ DNakc => ENABLED <<NI_Nak_Clear>>_vars
  <2>. SUFFICES ASSUME Inv, DNakc PROVE ENABLED <<NI_Nak_Clear>>_vars BY TL!Zenon
  <2>1. TypeOK BY InvExp, TL!Zenon
  <2>. QED BY <2>1, EnA_NakClear, TL!Zenon DEF DNakc
<1>. QED BY <1>1, <1>2, <1>3, FairInv, TL!PTL DEF FairSpec, Fairness

LEMMA LD2 == FairSpec => (DShWb ~> ~Dir.Pending)
<1>1. Inv /\ DShWb /\ [Next]_vars => DShWb' \/ ~Dir.Pending' BY StepD, TL!Zenon
<1>2. Inv /\ DShWb /\ <<HandleShWb>>_vars => ~Dir.Pending' BY ProgD2, TL!Zenon
<1>3. Inv /\ DShWb => ENABLED <<HandleShWb>>_vars BY EnShWbH, TL!Zenon
<1>. QED BY <1>1, <1>2, <1>3, FairInv, TL!PTL DEF FairSpec, Fairness

LEMMA LDF == ASSUME NEW n \in NODE PROVE FairSpec => (FwdReq(n) ~> DMidN(n))
<1>1. Inv /\ FwdReq(n) /\ [Next]_vars => FwdReq(n)' \/ DMidN(n)' BY StepU, TL!Zenon
<1>2. Inv /\ FwdReq(n) /\ <<HandleUni(n)>>_vars => DMidN(n)' BY ProgU, TL!Zenon
<1>3. Inv /\ FwdReq(n) => ENABLED <<HandleUni(n)>>_vars BY EnS2, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LDH == ASSUME NEW n \in NODE PROVE FairSpec => (DHP(n) ~> ~Dir.Pending)
<1>1. Inv /\ DHP(n) /\ [Next]_vars => DHP(n)' \/ ~Dir.Pending' BY StepU, TL!Zenon
<1>2. Inv /\ DHP(n) /\ <<HandleUni(n)>>_vars => ~Dir.Pending' BY ProgU, TL!Zenon
<1>3. Inv /\ DHP(n) => ENABLED <<HandleUni(n)>>_vars
  <2>. SUFFICES ASSUME Inv, DHP(n) PROVE ENABLED <<HandleUni(n)>>_vars BY TL!Zenon
  <2>1. UFin(n) BY TL!SMTT("r10") DEF DHP, UFin
  <2>. QED BY <2>1, EnS1, TL!Zenon
<1>4. FairSpec => WF_vars(HandleUni(n)) BY FairHU, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

DirLT(n) == (FwdReq(n) \/ DHP(n)) ~> ~Dir.Pending
DirEA(T) == \E n \in T : FwdReq(n) \/ DHP(n)
DirPP(T) == (\A n \in T : DirLT(n)) => (DirEA(T) ~> ~Dir.Pending)

LEMMA DirN == ASSUME NEW n \in NODE PROVE FairSpec => DirLT(n)
<1>1. FairSpec => (FwdReq(n) ~> DMidN(n)) BY LDF, TL!Zenon
<1>2. FairSpec => (DHP(n) ~> ~Dir.Pending) BY LDH, TL!Zenon
<1>3. DMidN(n) <=> (DNakc \/ DShWb \/ DHP(n)) BY TL!Zenon DEF DMidN
<1>. QED BY <1>1, <1>2, <1>3, LD1, LD2, TL!PTL DEF DirLT

LEMMA FinBridge == \A S : IsFiniteSet(S) => FST!IsFiniteSet(S)
  BY TL!Zenon DEF IsFiniteSet, FST!IsFiniteSet

LEMMA DirPP0 == DirPP({})
<1>1. DirEA({}) <=> FALSE BY TL!SMTT("r10") DEF DirEA
<1>. QED BY <1>1, TL!PTL DEF DirPP

LEMMA DirPPStep == ASSUME NEW T, NEW y PROVE DirPP(T) => DirPP(T \cup {y})
<1>1. DirEA(T \cup {y}) <=> (DirEA(T) \/ (FwdReq(y) \/ DHP(y))) BY TL!SMTT("r10") DEF DirEA
<1>2. (\A n \in T \cup {y} : DirLT(n)) => ((\A n \in T : DirLT(n)) /\ DirLT(y)) BY TL!Zenon
<1>. QED BY <1>1, <1>2, TL!PTL DEF DirPP, DirLT

LEMMA DirPPStep2 == ASSUME NEW T \in SUBSET NODE, FST!IsFiniteSet(T), DirPP(T), NEW z \in NODE \ T
                    PROVE DirPP(T \cup {z})
<1>1. DirPP(T) => DirPP(T \cup {z}) BY DirPPStep, TL!Zenon
<1>. QED BY <1>1, TL!PTL

LEMMA DirAll == DirPP(NODE)
<1>1. FST!IsFiniteSet(NODE) BY FinBridge, NODEFinite, TL!Zenon
<1>. HIDE DEF DirPP
<1>. QED BY ONLY DirPP0, DirPPStep2, <1>1, FST!FS_Induction, TL!Isa

LEMMA DirFwdAll == FairSpec => (DirEA(NODE) ~> ~Dir.Pending)
<1>1. FairSpec => \A n \in NODE : DirLT(n) BY DirN, TL!Zenon
<1>. QED BY <1>1, DirAll, TL!Zenon DEF DirPP

CollLT(T) == FairSpec => ((Collecting /\ Dir.InvSet \subseteq T) ~> ~Dir.Pending)

LEMMA LC1 == ASSUME NEW T, NEW n \in NODE PROVE FairSpec => (CA(T, n) ~> (CB(T, n) \/ CG(T)))
<1>1. Inv /\ CA(T, n) /\ [Next]_vars => CA(T, n)' \/ CB(T, n)' \/ CG(T)' BY StepC, TL!Zenon
<1>2. Inv /\ CA(T, n) /\ <<HandleInv(n)>>_vars => CB(T, n)' \/ CG(T)' BY ProgC, TL!Zenon
<1>3. Inv /\ CA(T, n) => ENABLED <<HandleInv(n)>>_vars BY EnInvI, TL!Zenon DEF CA
<1>4. FairSpec => WF_vars(HandleInv(n)) BY FairHI, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LC2 == ASSUME NEW T, NEW n \in NODE PROVE FairSpec => (CB(T, n) ~> CG(T))
<1>1. Inv /\ CB(T, n) /\ [Next]_vars => CB(T, n)' \/ CG(T)' BY StepC, TL!Zenon
<1>2. Inv /\ CB(T, n) /\ <<HandleInv(n)>>_vars => CG(T)' BY ProgC, TL!Zenon
<1>3. Inv /\ CB(T, n) => ENABLED <<HandleInv(n)>>_vars BY EnInvA, TL!Zenon DEF CB
<1>4. FairSpec => WF_vars(HandleInv(n)) BY FairHI, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA Coll0 == CollLT({})
<1>1. Inv => ~(Collecting /\ Dir.InvSet \subseteq {}) BY InvExp, TL!SMTT("r10") DEF InvColl
<1>. QED BY <1>1, FairInv, TL!PTL DEF CollLT

LEMMA CollStep == ASSUME NEW T, NEW n \in NODE PROVE CollLT(T) => CollLT(T \cup {n})
<1>1. FairSpec => (CA(T, n) ~> (CB(T, n) \/ CG(T))) BY LC1, TL!Zenon
<1>2. FairSpec => (CB(T, n) ~> CG(T)) BY LC2, TL!Zenon
<1>3. Inv => ((Collecting /\ Dir.InvSet \subseteq T \cup {n}) =>
              ((Collecting /\ Dir.InvSet \subseteq T) \/ CA(T, n) \/ CB(T, n)))
  BY InvExp, TL!SMTT("r30") DEF TypeOK, InvInvMsg, INV_CMD, CA, CB
<1>4. CG(T) <=> ((Collecting /\ Dir.InvSet \subseteq T) \/ ~Dir.Pending) BY TL!Zenon DEF CG
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF CollLT

LEMMA CollStep2 == ASSUME NEW T \in SUBSET NODE, FST!IsFiniteSet(T), CollLT(T), NEW z \in NODE \ T
                   PROVE CollLT(T \cup {z})
<1>1. CollLT(T) => CollLT(T \cup {z}) BY CollStep, TL!Zenon
<1>. QED BY <1>1, TL!PTL

LEMMA CollAll == CollLT(NODE)
<1>1. FST!IsFiniteSet(NODE) BY FinBridge, NODEFinite, TL!Zenon
<1>. HIDE DEF CollLT
<1>. QED BY ONLY Coll0, CollStep2, <1>1, FST!FS_Induction, TL!Isa

LEMMA CollDone == FairSpec => (Collecting ~> ~Dir.Pending)
<1>1. Inv => (Collecting => (Collecting /\ Dir.InvSet \subseteq NODE)) BY InvExp, TL!SMTT("r10") DEF TypeOK
<1>. QED BY <1>1, CollAll, FairInv, TL!PTL DEF CollLT

LEMMA DirMain == FairSpec => (Dir.Pending ~> ~Dir.Pending)
<1>1. FairSpec => (Collecting ~> ~Dir.Pending) BY CollDone, TL!Zenon
<1>2. FairSpec => (DirEA(NODE) ~> ~Dir.Pending) BY DirFwdAll, TL!Zenon
<1>3. Inv => (Dir.Pending => (Collecting \/ DirEA(NODE) \/ DNakc \/ DShWb))
  BY InvExp, TL!SMTT("r30") DEF TypeOK, InvPending, InvFwdCmd, DirEA, DHP, DNakc, DShWb, FwdReq
<1>. QED BY <1>1, <1>2, <1>3, LD1, LD2, FairInv, TL!PTL

\* ---------------- InvProgress ----------------
LEMMA LI1 == ASSUME NEW n \in NODE PROVE FairSpec => (IvInv(n) ~> IvAck(n))
<1>1. Inv /\ IvInv(n) /\ [Next]_vars => IvInv(n)' \/ IvAck(n)' BY StepI, TL!Zenon
<1>2. Inv /\ IvInv(n) /\ <<HandleInv(n)>>_vars => IvAck(n)' BY ProgI, TL!Zenon
<1>3. Inv /\ IvInv(n) => ENABLED <<HandleInv(n)>>_vars BY EnInvI, TL!Zenon DEF IvInv
<1>4. FairSpec => WF_vars(HandleInv(n)) BY FairHI, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

LEMMA LI2 == ASSUME NEW n \in NODE PROVE FairSpec => (IvAck(n) ~> IvNone(n))
<1>1. Inv /\ IvAck(n) /\ [Next]_vars => IvAck(n)' \/ IvNone(n)' BY StepI, TL!Zenon
<1>2. Inv /\ IvAck(n) /\ <<HandleInv(n)>>_vars => IvNone(n)' BY ProgI, TL!Zenon
<1>3. Inv /\ IvAck(n) => ENABLED <<HandleInv(n)>>_vars BY EnInvA, TL!Zenon DEF IvAck
<1>4. FairSpec => WF_vars(HandleInv(n)) BY FairHI, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec

InvLT(n) == (InvMsg[n].Cmd # "INV_None") ~> (InvMsg[n].Cmd = "INV_None")

LEMMA InvN == ASSUME NEW n \in NODE PROVE FairSpec => InvLT(n)
<1>1. FairSpec => (IvInv(n) ~> IvAck(n)) BY LI1, TL!Zenon
<1>2. FairSpec => (IvAck(n) ~> IvNone(n)) BY LI2, TL!Zenon
<1>3. Inv => ((InvMsg[n].Cmd # "INV_None") => (IvInv(n) \/ IvAck(n)))
  BY InvExp, TL!SMTT("r10") DEF TypeOK, INV_CMD, IvInv, IvAck
<1>4. IvNone(n) <=> (InvMsg[n].Cmd = "INV_None") BY TL!Zenon DEF IvNone
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF InvLT

\* ---------------- Uni / Req ----------------
UniLT(n) == (UniMsg[n].Cmd # "UNI_None") ~> (UniMsg[n].Cmd = "UNI_None")
ReqLT(n) == (Proc[n].ProcCmd # "NODE_None") ~> (Proc[n].ProcCmd = "NODE_None")

LEMMA ReqN == ASSUME NEW n \in NODE PROVE FairSpec => ReqLT(n)
<1>1. FairSpec => ((UniMsg[n].Cmd # "UNI_None") ~> (UniMsg[n].Cmd = "UNI_None")) BY UniN, TL!Zenon
<1>2. Inv => ((Proc[n].ProcCmd = "NODE_None") <=> (UniMsg[n].Cmd = "UNI_None"))
  BY InvExp, TL!SMTT("r10") DEF InvProcUni
<1>3. Inv => ((Proc[n].ProcCmd # "NODE_None") <=> (UniMsg[n].Cmd # "UNI_None"))
  BY InvExp, TL!SMTT("r10") DEF InvProcUni
<1>. QED BY <1>1, <1>2, <1>3, FairInv, TL!PTL DEF ReqLT

\* ---------------- Rp / Wb / Nakc / ShWb ----------------
RpLT(n) == (RpMsg[n].Cmd = "RP_Replace") ~> (RpMsg[n].Cmd = "RP_None")

LEMMA RpN == ASSUME NEW n \in NODE PROVE FairSpec => RpLT(n)
<1>1. TypeOK' => ((RpMsg[n].Cmd = "RP_Replace")' \/ (RpMsg[n].Cmd = "RP_None")')
  BY TL!SMTT("r10") DEF TypeOK, RP_CMD
<1>2. TypeOK /\ (RpMsg[n].Cmd = "RP_Replace") /\ <<NI_Replace(n)>>_vars => (RpMsg[n].Cmd = "RP_None")'
  BY TL!SMTT("r10") DEF NI_Replace, TypeOK
<1>3. Inv /\ (RpMsg[n].Cmd = "RP_Replace") => ENABLED <<NI_Replace(n)>>_vars
  BY EnA_Replace, TL!Zenon
<1>4. Inv => TypeOK BY InvExp, TL!Zenon
<1>5. FairSpec => WF_vars(NI_Replace(n)) BY FairRp, TL!Isa
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, FairInv, TL!PTL DEF FairSpec, RpLT
\* END AGENT HELPERS

THEOREM TypeCorrect == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla
<1>1. Inv => TypeOK BY InvExp, TL!Zenon
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_TypeCorrect.tla

THEOREM ReqProgressCorrect == FairSpec => ReqProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla
<1>1. FairSpec => \A n \in NODE : ReqLT(n) BY ReqN, TL!Zenon
<1>. QED BY <1>1, TL!Zenon DEF ReqProgress, ReqLT
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ReqProgressCorrect.tla

THEOREM DirProgressCorrect == FairSpec => DirProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla
<1>. QED BY DirMain, TL!Zenon DEF DirProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_DirProgressCorrect.tla

THEOREM UniProgressCorrect == FairSpec => UniProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla
<1>1. ASSUME NEW n \in NODE PROVE FairSpec => UniLT(n) BY UniN, TL!Zenon DEF UniLT
<1>2. FairSpec => \A n \in NODE : UniLT(n) BY <1>1, TL!Zenon
<1>. QED BY <1>2, TL!Zenon DEF UniProgress, UniLT
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_UniProgressCorrect.tla

THEOREM InvProgressCorrect == FairSpec => InvProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla
<1>1. FairSpec => \A n \in NODE : InvLT(n) BY InvN, TL!Zenon
<1>. QED BY <1>1, TL!Zenon DEF InvProgress, InvLT
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_InvProgressCorrect.tla

THEOREM RpProgressCorrect == FairSpec => RpProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla
<1>1. FairSpec => \A n \in NODE : RpLT(n) BY RpN, TL!Zenon
<1>. QED BY <1>1, TL!Zenon DEF RpProgress, RpLT
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_RpProgressCorrect.tla

THEOREM WbProgressCorrect == FairSpec => WbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla
<1>1. TypeOK' => ((WbMsg.Cmd = "WB_Wb")' \/ (WbMsg.Cmd = "WB_None")')
  BY TL!SMTT("r10") DEF TypeOK, WB_CMD
<1>2. (WbMsg.Cmd = "WB_Wb") /\ <<NI_Wb>>_vars => (WbMsg.Cmd = "WB_None")'
  BY TL!SMTT("r10") DEF NI_Wb
<1>3. Inv /\ (WbMsg.Cmd = "WB_Wb") => ENABLED <<NI_Wb>>_vars BY EnA_Wb, TL!Zenon
<1>4. Inv => TypeOK BY TL!Zenon DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec, Fairness, WbProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_WbProgressCorrect.tla

THEOREM ShWbProgressCorrect == FairSpec => ShWbProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla
<1>1. (ShWbMsg.Cmd # "SHWB_None") /\ [Next]_vars => (ShWbMsg.Cmd # "SHWB_None")' \/ (ShWbMsg.Cmd = "SHWB_None")'
  BY TL!Zenon
<1>2. (ShWbMsg.Cmd # "SHWB_None") /\ <<HandleShWb>>_vars => (ShWbMsg.Cmd = "SHWB_None")'
  BY TL!SMTT("r10") DEF HandleShWb, NI_FAck, NI_ShWb
<1>3. Inv /\ (ShWbMsg.Cmd # "SHWB_None") => ENABLED <<HandleShWb>>_vars BY EnShWbH, TL!Zenon DEF DShWb
<1>. QED BY <1>1, <1>2, <1>3, FairInv, TL!PTL DEF FairSpec, Fairness, ShWbProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_ShWbProgressCorrect.tla

THEOREM NakcProgressCorrect == FairSpec => NakcProgress
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla
<1>1. TypeOK' => ((NakcMsg.Cmd = "NAKC_Nakc")' \/ (NakcMsg.Cmd = "NAKC_None")')
  BY TL!SMTT("r10") DEF TypeOK, NAKC_CMD
<1>2. (NakcMsg.Cmd = "NAKC_Nakc") /\ <<NI_Nak_Clear>>_vars => (NakcMsg.Cmd = "NAKC_None")'
  BY TL!SMTT("r10") DEF NI_Nak_Clear
<1>3. Inv /\ (NakcMsg.Cmd = "NAKC_Nakc") => ENABLED <<NI_Nak_Clear>>_vars BY EnA_NakClear, TL!Zenon
<1>4. Inv => TypeOK BY TL!Zenon DEF Inv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, FairInv, TL!PTL DEF FairSpec, Fairness, NakcProgress
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_NakcProgressCorrect.tla

THEOREM CacheDataCorrect == Spec => []CacheDataProp
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla
<1>1. Inv => CacheDataProp BY InvExp, TL!SMTT("r30") DEF InvData, IsE, IsS, CacheDataProp
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_CacheDataCorrect.tla

THEOREM MemDataCorrect == Spec => []MemDataProp
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla
<1>1. Inv => MemDataProp BY InvExp, TL!SMTT("r30") DEF InvData, MemDataProp
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_MemDataCorrect.tla

THEOREM Lemma_1_Correct == Spec => []Lemma_1
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla
<1>1. Inv => Lemma_1 BY InvExp, TL!SMTT("r30") DEF InvExcl, IsE, IsPutX, WbT, ShWbT, HomePut, Lemma_1
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_1_Correct.tla

THEOREM Lemma_2_Correct == Spec => []Lemma_2
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla
<1>1. Inv => Lemma_2 BY InvExp, TL!SMTT("r30") DEF InvFwd, FwdReq, Lemma_2
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_2_Correct.tla

THEOREM Lemma_3_Correct == Spec => []Lemma_3
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla
<1>1. Inv => Lemma_3 BY InvExp, TL!SMTT("r30") DEF InvFwd, FwdReq, Lemma_3
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_3_Correct.tla

THEOREM Lemma_4_Correct == Spec => []Lemma_4
\* BEGIN AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
<1>1. Inv => Lemma_4 BY InvExp, TL!SMTT("r30") DEF TypeOK, InvInvMsg, InvPending, InvColl, IsPutX, Lemma_4, INV_CMD
<1>. QED BY <1>1, SpecInv, TL!PTL
\* END AGENT PROOF tlaplus_examples_FlashProtocol/FlashWithMutex_Lemma_4_Correct.tla
====
