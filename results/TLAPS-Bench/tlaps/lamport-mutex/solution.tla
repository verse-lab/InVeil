---- MODULE LamportMutex_proofs ----
EXTENDS LamportMutex_proofsDefs

\* BEGIN AGENT HELPERS
LMsg == [type : {"req"}, clock : Nat] \union {AckMessage, RelMessage}

(***************************************************************************)
(* Inductive invariant.  For a channel s (a sequence of messages) we track *)
(* which message types it holds, that it holds at most one message of each *)
(* type (so at most three messages), and the order of those messages.     *)
(***************************************************************************)
HasType(s, ty) == \E i \in 1 .. Len(s) : s[i].type = ty
OneOfType(s, ty) == \A i, j \in 1 .. Len(s) : s[i].type = ty /\ s[j].type = ty => i = j
TypeBefore(s, t1, t2) == \E i, j \in 1 .. Len(s) : i < j /\ s[i].type = t1 /\ s[j].type = t2
ReqStamps(s, c) == \A i \in 1 .. Len(s) : s[i].type = "req" => s[i].clock = c

TypeInv ==
  /\ clock \in [Proc -> Nat]
  /\ req \in [Proc -> [Proc -> Nat]]
  /\ ack \in [Proc -> SUBSET Proc]
  /\ network \in [Proc -> [Proc -> Seq(LMsg)]]
  /\ crit \in SUBSET Proc

(***************************************************************************)
(* ChanInv(p, q) describes the FIFO channel network[p][q]: a request in it *)
(* carries p's current timestamp, a release always precedes a request, and *)
(* a request sent after acknowledging q's request has a larger timestamp   *)
(* than q's request.                                                       *)
(***************************************************************************)
ChanInv(p, q) ==
  /\ OneOfType(network[p][q], "req")
  /\ OneOfType(network[p][q], "ack")
  /\ OneOfType(network[p][q], "rel")
  /\ ReqStamps(network[p][q], req[p][p])
  /\ HasType(network[p][q], "req") => req[p][p] > 0
  /\ ~ TypeBefore(network[p][q], "req", "rel")
  /\ TypeBefore(network[p][q], "ack", "req") => req[p][p] > req[q][q]
  /\ (p \in ack[q] /\ HasType(network[p][q], "req")) => req[p][p] > req[q][q]

(***************************************************************************)
(* ProtoInv(p, q): once q has acknowledged p's current request (the ack is *)
(* in transit or recorded in ack[p], never both), q has received that      *)
(* request and p has no request or release in transit to q.               *)
(***************************************************************************)
ProtoInv(p, q) ==
  /\ ~ (HasType(network[q][p], "ack") /\ q \in ack[p])
  /\ (HasType(network[q][p], "ack") \/ q \in ack[p]) =>
        /\ req[p][p] > 0
        /\ ~ HasType(network[p][q], "req")
        /\ ~ HasType(network[p][q], "rel")
        /\ req[q][p] = req[p][p]

ClockPos == \A p \in Proc : clock[p] > 0
ClockAbove == \A p, q \in Proc : p # q => clock[p] > req[p][q]
SelfEmpty == \A p \in Proc : network[p][p] = << >>
AckSelf == \A p \in Proc : p \in ack[p] => req[p][p] > 0
CritOK == \A p \in crit : ack[p] = Proc /\ \A q \in Proc \ {p} : beats(p, q)
PairsOK == \A p, q \in Proc : p # q => ChanInv(p, q) /\ ProtoInv(p, q)

IndInv ==
  /\ TypeInv
  /\ ClockPos
  /\ ClockAbove
  /\ SelfEmpty
  /\ AckSelf
  /\ CritOK
  /\ PairsOK

-----------------------------------------------------------------------------
(* Constant-level facts about message sequences.                           *)

LEMMA MsgFacts ==
  /\ \A c \in Nat : ReqMessage(c) \in LMsg /\ ReqMessage(c).type = "req" /\ ReqMessage(c).clock = c
  /\ AckMessage \in LMsg /\ AckMessage.type = "ack"
  /\ RelMessage \in LMsg /\ RelMessage.type = "rel"
  /\ \A m \in LMsg : m.type \in {"req", "ack", "rel"}
  /\ \A m \in LMsg : m.type = "req" => m.clock \in Nat
BY SMTT("r30") DEF LMsg, ReqMessage, AckMessage, RelMessage

LEMMA EmptyFacts ==
  ASSUME NEW ty, NEW t1, NEW t2, NEW c
  PROVE /\ ~ HasType(<< >>, ty)
        /\ OneOfType(<< >>, ty)
        /\ ~ TypeBefore(<< >>, t1, t2)
        /\ ReqStamps(<< >>, c)
BY SMTT("r30") DEF HasType, OneOfType, TypeBefore, ReqStamps

LEMMA AppendBasics ==
  ASSUME NEW s \in Seq(LMsg), NEW m \in LMsg
  PROVE /\ Append(s, m) \in Seq(LMsg)
        /\ Len(s) \in Nat
        /\ Len(Append(s, m)) = Len(s) + 1
        /\ \A i \in 1 .. Len(s) : Append(s, m)[i] = s[i]
        /\ Append(s, m)[Len(s) + 1] = m
BY SMTT("r30"), AppendProperties, LenProperties

LEMMA HasAppend ==
  ASSUME NEW s \in Seq(LMsg), NEW m \in LMsg, NEW ty
  PROVE HasType(Append(s, m), ty) <=> (HasType(s, ty) \/ m.type = ty)
BY SMTT("r30"), AppendBasics DEF HasType

LEMMA OneAppend ==
  ASSUME NEW s \in Seq(LMsg), NEW m \in LMsg, NEW ty,
         OneOfType(s, ty), m.type = ty => ~ HasType(s, ty)
  PROVE OneOfType(Append(s, m), ty)
<1>1. /\ Len(s) \in Nat
      /\ Len(Append(s, m)) = Len(s) + 1
      /\ \A i \in 1 .. Len(s) : Append(s, m)[i] = s[i]
      /\ Append(s, m)[Len(s) + 1] = m
  BY SMTT("r30"), AppendBasics
<1>. SUFFICES ASSUME NEW i \in 1 .. Len(s) + 1, NEW j \in 1 .. Len(s) + 1,
                     Append(s, m)[i].type = ty, Append(s, m)[j].type = ty
              PROVE  i = j
  BY SMTT("r30"), <1>1 DEF OneOfType
<1>2. CASE i \in 1 .. Len(s) /\ j \in 1 .. Len(s)
  BY SMTT("r30"), <1>1, <1>2 DEF OneOfType
<1>3. CASE i = Len(s) + 1 /\ j \in 1 .. Len(s)
  BY SMTT("r30"), <1>1, <1>3 DEF HasType
<1>4. CASE i \in 1 .. Len(s) /\ j = Len(s) + 1
  BY SMTT("r30"), <1>1, <1>4 DEF HasType
<1>5. CASE i = Len(s) + 1 /\ j = Len(s) + 1
  BY SMTT("r30"), <1>5
<1>. QED BY SMTT("r30"), <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA BeforeAppend ==
  ASSUME NEW s \in Seq(LMsg), NEW m \in LMsg, NEW t1, NEW t2
  PROVE TypeBefore(Append(s, m), t1, t2) <=> (TypeBefore(s, t1, t2) \/ (m.type = t2 /\ HasType(s, t1)))
<1>1. /\ Len(s) \in Nat
      /\ Len(Append(s, m)) = Len(s) + 1
      /\ \A i \in 1 .. Len(s) : Append(s, m)[i] = s[i]
      /\ Append(s, m)[Len(s) + 1] = m
  BY SMTT("r30"), AppendBasics
<1>2. ASSUME TypeBefore(Append(s, m), t1, t2)
      PROVE  TypeBefore(s, t1, t2) \/ (m.type = t2 /\ HasType(s, t1))
  <2>1. PICK i \in 1 .. Len(s) + 1, j \in 1 .. Len(s) + 1 :
               i < j /\ Append(s, m)[i].type = t1 /\ Append(s, m)[j].type = t2
    BY SMTT("r30"), <1>1, <1>2 DEF TypeBefore
  <2>2. CASE j = Len(s) + 1
    BY SMTT("r30"), <1>1, <2>1, <2>2 DEF HasType
  <2>3. CASE j \in 1 .. Len(s)
    BY SMTT("r30"), <1>1, <2>1, <2>3 DEF TypeBefore
  <2>. QED BY SMTT("r30"), <1>1, <2>1, <2>2, <2>3
<1>3. ASSUME TypeBefore(s, t1, t2) \/ (m.type = t2 /\ HasType(s, t1))
      PROVE  TypeBefore(Append(s, m), t1, t2)
  <2>1. CASE TypeBefore(s, t1, t2)
    BY SMTT("r30"), <1>1, <2>1 DEF TypeBefore
  <2>2. CASE m.type = t2 /\ HasType(s, t1)
    <3>1. PICK i \in 1 .. Len(s) : s[i].type = t1
      BY SMTT("r30"), <2>2 DEF HasType
    <3>. QED BY SMTT("r30"), <1>1, <2>2, <3>1 DEF TypeBefore
  <2>. QED BY SMTT("r30"), <1>3, <2>1, <2>2
<1>. QED BY SMTT("r30"), <1>2, <1>3

LEMMA StampsAppend ==
  ASSUME NEW s \in Seq(LMsg), NEW m \in LMsg, NEW c,
         ReqStamps(s, c), m.type = "req" => m.clock = c
  PROVE ReqStamps(Append(s, m), c)
BY SMTT("r30"), AppendBasics DEF ReqStamps

LEMMA TailBasics ==
  ASSUME NEW s \in Seq(LMsg), s # << >>
  PROVE /\ Tail(s) \in Seq(LMsg)
        /\ Len(s) \in Nat \ {0}
        /\ Len(Tail(s)) = Len(s) - 1
        /\ \A i \in 1 .. Len(Tail(s)) : Tail(s)[i] = s[i+1]
        /\ Head(s) = s[1]
        /\ Head(s) \in LMsg
BY SMTT("r30"), HeadTailProperties, LenProperties, EmptySeq

LEMMA HasTail ==
  ASSUME NEW s \in Seq(LMsg), s # << >>, NEW ty
  PROVE /\ HasType(Tail(s), ty) => HasType(s, ty)
        /\ Head(s).type # ty => (HasType(Tail(s), ty) <=> HasType(s, ty))
        /\ (Head(s).type = ty /\ OneOfType(s, ty)) => ~ HasType(Tail(s), ty)
        /\ Head(s).type = ty => HasType(s, ty)
<1>1. /\ Len(s) \in Nat \ {0}
      /\ Len(Tail(s)) = Len(s) - 1
      /\ \A i \in 1 .. Len(Tail(s)) : Tail(s)[i] = s[i+1]
      /\ Head(s) = s[1]
  BY SMTT("r30"), TailBasics
<1>2. HasType(Tail(s), ty) => HasType(s, ty)
  <2>. SUFFICES ASSUME NEW i \in 1 .. Len(Tail(s)), Tail(s)[i].type = ty
                PROVE  HasType(s, ty)
    BY SMTT("r30") DEF HasType
  <2>. QED BY SMTT("r30"), <1>1 DEF HasType
<1>3. Head(s).type = ty => HasType(s, ty)
  BY SMTT("r30"), <1>1 DEF HasType
<1>4. Head(s).type # ty => (HasType(s, ty) => HasType(Tail(s), ty))
  <2>. SUFFICES ASSUME Head(s).type # ty, NEW i \in 1 .. Len(s), s[i].type = ty
                PROVE  HasType(Tail(s), ty)
    BY SMTT("r30") DEF HasType
  <2>1. i # 1 BY SMTT("r30"), <1>1
  <2>2. i - 1 \in 1 .. Len(Tail(s)) /\ Tail(s)[i-1] = s[i] BY SMTT("r30"), <1>1, <2>1
  <2>. QED BY SMTT("r30"), <2>2 DEF HasType
<1>5. (Head(s).type = ty /\ OneOfType(s, ty)) => ~ HasType(Tail(s), ty)
  <2>. SUFFICES ASSUME Head(s).type = ty, OneOfType(s, ty),
                       NEW i \in 1 .. Len(Tail(s)), Tail(s)[i].type = ty
                PROVE  FALSE
    BY SMTT("r30") DEF HasType
  <2>1. i + 1 \in 1 .. Len(s) /\ s[i+1].type = ty /\ 1 \in 1 .. Len(s) /\ s[1].type = ty
    BY SMTT("r30"), <1>1
  <2>. QED BY SMTT("r30"), <2>1, <1>1 DEF OneOfType
<1>. QED BY SMTT("r30"), <1>2, <1>3, <1>4, <1>5

LEMMA OneTail ==
  ASSUME NEW s \in Seq(LMsg), s # << >>, NEW ty, OneOfType(s, ty)
  PROVE OneOfType(Tail(s), ty)
BY SMTT("r30"), TailBasics DEF OneOfType

LEMMA StampsTail ==
  ASSUME NEW s \in Seq(LMsg), s # << >>, NEW c, ReqStamps(s, c)
  PROVE /\ ReqStamps(Tail(s), c)
        /\ Head(s).type = "req" => Head(s).clock = c
BY SMTT("r30"), TailBasics DEF ReqStamps

LEMMA BeforeTail ==
  ASSUME NEW s \in Seq(LMsg), s # << >>, NEW t1, NEW t2
  PROVE /\ TypeBefore(Tail(s), t1, t2) => TypeBefore(s, t1, t2)
        /\ (Head(s).type = t1 /\ HasType(Tail(s), t2)) => TypeBefore(s, t1, t2)
        /\ (Head(s).type = t1 /\ t1 # t2 /\ HasType(s, t2)) => TypeBefore(s, t1, t2)
<1>1. /\ Len(s) \in Nat \ {0}
      /\ Len(Tail(s)) = Len(s) - 1
      /\ \A i \in 1 .. Len(Tail(s)) : Tail(s)[i] = s[i+1]
      /\ Head(s) = s[1]
  BY SMTT("r30"), TailBasics
<1>2. TypeBefore(Tail(s), t1, t2) => TypeBefore(s, t1, t2)
  <2>. SUFFICES ASSUME NEW i \in 1 .. Len(Tail(s)), NEW j \in 1 .. Len(Tail(s)),
                       i < j, Tail(s)[i].type = t1, Tail(s)[j].type = t2
                PROVE  TypeBefore(s, t1, t2)
    BY SMTT("r30") DEF TypeBefore
  <2>1. i + 1 \in 1 .. Len(s) /\ j + 1 \in 1 .. Len(s) /\ i + 1 < j + 1
        /\ s[i+1].type = t1 /\ s[j+1].type = t2
    BY SMTT("r30"), <1>1
  <2>. QED BY SMTT("r30"), <2>1 DEF TypeBefore
<1>3. (Head(s).type = t1 /\ HasType(Tail(s), t2)) => TypeBefore(s, t1, t2)
  <2>. SUFFICES ASSUME Head(s).type = t1, NEW j \in 1 .. Len(Tail(s)), Tail(s)[j].type = t2
                PROVE  TypeBefore(s, t1, t2)
    BY SMTT("r30") DEF HasType
  <2>1. 1 \in 1 .. Len(s) /\ j + 1 \in 1 .. Len(s) /\ 1 < j + 1
        /\ s[1].type = t1 /\ s[j+1].type = t2
    BY SMTT("r30"), <1>1
  <2>. QED BY SMTT("r30"), <2>1 DEF TypeBefore
<1>4. (Head(s).type = t1 /\ t1 # t2 /\ HasType(s, t2)) => TypeBefore(s, t1, t2)
  <2>. SUFFICES ASSUME Head(s).type = t1, t1 # t2, NEW j \in 1 .. Len(s), s[j].type = t2
                PROVE  TypeBefore(s, t1, t2)
    BY SMTT("r30") DEF HasType
  <2>1. j # 1 BY SMTT("r30"), <1>1
  <2>2. 1 \in 1 .. Len(s) /\ 1 < j /\ s[1].type = t1
    BY SMTT("r30"), <1>1, <2>1
  <2>. QED BY SMTT("r30"), <2>2 DEF TypeBefore
<1>. QED BY SMTT("r30"), <1>2, <1>3, <1>4

LEMMA BeforeHas ==
  ASSUME NEW s \in Seq(LMsg), NEW t1, NEW t2, TypeBefore(s, t1, t2)
  PROVE HasType(s, t1) /\ HasType(s, t2)
BY SMTT("r30") DEF TypeBefore, HasType

LEMMA StampsNoReq ==
  ASSUME NEW s \in Seq(LMsg), NEW c, ~ HasType(s, "req")
  PROVE ReqStamps(s, c)
BY SMTT("r30") DEF ReqStamps, HasType

LEMMA LenAtMost3 ==
  ASSUME NEW s \in Seq(LMsg), OneOfType(s, "req"), OneOfType(s, "ack"), OneOfType(s, "rel")
  PROVE Len(s) <= 3
<1>1. Len(s) \in Nat BY SMTT("r30"), LenProperties
<1>2. \A i \in 1 .. Len(s) : s[i].type \in {"req", "ack", "rel"}
  BY SMTT("r30"), MsgFacts, ElementOfSeq
<1>. SUFFICES ASSUME Len(s) > 3 PROVE FALSE
  BY SMTT("r30"), <1>1
<1>3. /\ 1 \in 1 .. Len(s) /\ 2 \in 1 .. Len(s) /\ 3 \in 1 .. Len(s) /\ 4 \in 1 .. Len(s)
  BY SMTT("r30"), <1>1
<1>4. /\ s[1].type \in {"req", "ack", "rel"}
      /\ s[2].type \in {"req", "ack", "rel"}
      /\ s[3].type \in {"req", "ack", "rel"}
      /\ s[4].type \in {"req", "ack", "rel"}
  BY SMTT("r30"), <1>2, <1>3
<1>5. \A i, j \in {1, 2, 3, 4} : i # j => s[i].type # s[j].type
  BY SMTT("r30"), <1>3, <1>4 DEF OneOfType
<1>. QED BY SMTT("r30"), <1>4, <1>5
-----------------------------------------------------------------------------
(* Initiation.                                                             *)

LEMMA InitInv == Init => IndInv
<1>. SUFFICES ASSUME Init PROVE IndInv
  OBVIOUS
<1>1. /\ clock = [p \in Proc |-> 1]
      /\ req = [p \in Proc |-> [q \in Proc |-> 0]]
      /\ ack = [p \in Proc |-> {}]
      /\ network = [p \in Proc |-> [q \in Proc |-> << >>]]
      /\ crit = {}
  BY SMTT("r30") DEF Init
<1>2. TypeInv
  <2>1. << >> \in Seq(LMsg) BY SMTT("r30"), EmptySeq
  <2>. QED BY SMTT("r30"), <1>1, <2>1 DEF TypeInv
<1>3. ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK
  BY SMTT("r30"), <1>1 DEF ClockPos, ClockAbove, SelfEmpty, AckSelf, CritOK
<1>4. PairsOK
  <2>. SUFFICES ASSUME NEW p \in Proc, NEW q \in Proc, p # q
                PROVE  ChanInv(p, q) /\ ProtoInv(p, q)
    BY SMTT("r30") DEF PairsOK
  <2>1. /\ network[p][q] = << >> /\ network[q][p] = << >>
        /\ req[p][p] = 0 /\ req[q][q] = 0 /\ req[q][p] = 0
        /\ ack[p] = {} /\ ack[q] = {}
    BY SMTT("r30"), <1>1
  <2>2. /\ ~ HasType(<< >>, "req") /\ ~ HasType(<< >>, "ack") /\ ~ HasType(<< >>, "rel")
        /\ OneOfType(<< >>, "req") /\ OneOfType(<< >>, "ack") /\ OneOfType(<< >>, "rel")
        /\ ~ TypeBefore(<< >>, "req", "rel") /\ ~ TypeBefore(<< >>, "ack", "req")
        /\ ReqStamps(<< >>, 0)
    BY SMTT("r30"), EmptyFacts
  <2>. QED BY SMTT("r30"), <2>1, <2>2 DEF ChanInv, ProtoInv
<1>. QED BY SMTT("r30"), <1>2, <1>3, <1>4 DEF IndInv

-----------------------------------------------------------------------------
(* Consecution, one lemma per action.                                      *)

LEMMA StutterStep ==
  ASSUME IndInv, UNCHANGED vars
  PROVE  IndInv'
<1>1. /\ req' = req /\ network' = network /\ clock' = clock
      /\ ack' = ack /\ crit' = crit
  BY SMTT("r30") DEF vars
<1>. QED BY SMTT("r30"), <1>1 DEF IndInv, TypeInv, ClockPos, ClockAbove, SelfEmpty, AckSelf,
               CritOK, PairsOK, ChanInv, ProtoInv, beats

LEMMA RequestStep ==
  ASSUME IndInv, NEW p \in Proc, Request(p)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ req[p][p] = 0
      /\ req' = [req EXCEPT ![p][p] = clock[p]]
      /\ network' = [network EXCEPT ![p] = Broadcast(p, ReqMessage(clock[p]))]
      /\ ack' = [ack EXCEPT ![p] = {p}]
      /\ clock' = clock /\ crit' = crit
  BY SMTT("r30") DEF Request
<1>2. /\ clock[p] \in Nat /\ clock[p] > 0
      /\ ReqMessage(clock[p]) \in LMsg
      /\ ReqMessage(clock[p]).type = "req"
      /\ ReqMessage(clock[p]).clock = clock[p]
  BY SMTT("r30"), <1>0, MsgFacts DEF TypeInv, ClockPos
<1>3. \A x, y \in Proc :
         network'[x][y] = IF x = p /\ y # p
                          THEN Append(network[p][y], ReqMessage(clock[p]))
                          ELSE network[x][y]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv, Broadcast
<1>4. \A x, y \in Proc : req'[x][y] = IF x = p /\ y = p THEN clock[p] ELSE req[x][y]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
<1>5. \A x \in Proc : ack'[x] = IF x = p THEN {p} ELSE ack[x]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
<1>6. TypeInv'
  <2>1. ASSUME NEW y \in Proc
        PROVE  Append(network[p][y], ReqMessage(clock[p])) \in Seq(LMsg)
    <3>1. network[p][y] \in Seq(LMsg)
      BY SMTT("r30"), <1>0 DEF TypeInv
    <3>. QED BY SMTT("r30"), <3>1, <1>2, AppendBasics
  <2>2. Broadcast(p, ReqMessage(clock[p])) \in [Proc -> Seq(LMsg)]
    BY SMTT("r30"), <1>0, <2>1 DEF TypeInv, Broadcast
  <2>3. network' \in [Proc -> [Proc -> Seq(LMsg)]]
    BY SMTT("r30"), <1>0, <1>1, <2>2 DEF TypeInv
  <2>4. req' \in [Proc -> [Proc -> Nat]]
    BY SMTT("r30"), <1>0, <1>1, <1>2 DEF TypeInv
  <2>5. ack' \in [Proc -> SUBSET Proc]
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
  <2>. QED BY SMTT("r30"), <1>0, <1>1, <2>3, <2>4, <2>5 DEF TypeInv
<1>7. ClockPos'
  BY SMTT("r30"), <1>0, <1>1 DEF ClockPos
<1>8. ClockAbove'
  BY SMTT("r30"), <1>0, <1>1, <1>4 DEF ClockAbove
<1>9. SelfEmpty'
  BY SMTT("r30"), <1>0, <1>3 DEF SelfEmpty
<1>10. AckSelf'
  BY SMTT("r30"), <1>0, <1>2, <1>4, <1>5 DEF AckSelf
<1>11. p \notin crit
  BY SMTT("r30"), <1>0, <1>1 DEF CritOK, AckSelf
<1>12. CritOK'
  <2>. SUFFICES ASSUME NEW r \in crit'
                PROVE  ack'[r] = Proc /\ \A q \in Proc \ {r} : beats(r, q)'
    BY SMTT("r30") DEF CritOK
  <2>1. r \in crit /\ r # p /\ r \in Proc
    BY SMTT("r30"), <1>0, <1>1, <1>11 DEF TypeInv
  <2>2. ack'[r] = ack[r] /\ \A q \in Proc : req'[r][q] = req[r][q]
    BY SMTT("r30"), <1>4, <1>5, <2>1
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <1>0 DEF CritOK, beats
<1>13. PairsOK'
  <2>. SUFFICES ASSUME NEW x \in Proc, NEW y \in Proc, x # y
                PROVE  ChanInv(x, y)' /\ ProtoInv(x, y)'
    BY SMTT("r30") DEF PairsOK
  <2>0. /\ ChanInv(x, y) /\ ProtoInv(x, y) /\ ChanInv(y, x) /\ ProtoInv(y, x)
        /\ network[x][y] \in Seq(LMsg) /\ network[y][x] \in Seq(LMsg)
    BY SMTT("r30"), <1>0 DEF PairsOK, TypeInv
  <2>1. CASE x = p
    <3>1. /\ network'[x][y] = Append(network[x][y], ReqMessage(clock[p]))
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = clock[p] /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
          /\ ack'[x] = {p} /\ ack'[y] = ack[y]
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>1
    <3>2. /\ HasType(Append(network[x][y], ReqMessage(clock[p])), "req")
          /\ HasType(Append(network[x][y], ReqMessage(clock[p])), "ack") <=> HasType(network[x][y], "ack")
          /\ HasType(Append(network[x][y], ReqMessage(clock[p])), "rel") <=> HasType(network[x][y], "rel")
          /\ TypeBefore(Append(network[x][y], ReqMessage(clock[p])), "req", "rel")
               <=> TypeBefore(network[x][y], "req", "rel")
          /\ TypeBefore(Append(network[x][y], ReqMessage(clock[p])), "ack", "req")
               <=> (TypeBefore(network[x][y], "ack", "req") \/ HasType(network[x][y], "ack"))
      BY SMTT("r30"), <2>0, <1>2, HasAppend, BeforeAppend
    <3>3. ~ HasType(network[x][y], "req")
      BY SMTT("r30"), <2>0, <2>1, <1>1 DEF ChanInv
    <3>4. ~ TypeBefore(network[x][y], "ack", "req")
      BY SMTT("r30"), <3>3, <2>0, BeforeHas
    <3>5. /\ OneOfType(Append(network[x][y], ReqMessage(clock[p])), "req")
          /\ OneOfType(Append(network[x][y], ReqMessage(clock[p])), "ack")
          /\ OneOfType(Append(network[x][y], ReqMessage(clock[p])), "rel")
          /\ ReqStamps(Append(network[x][y], ReqMessage(clock[p])), clock[p])
      <4>1. ReqStamps(network[x][y], clock[p])
        BY SMTT("r30"), <3>3, <2>0, StampsNoReq
      <4>. QED BY SMTT("r30"), <2>0, <1>2, <3>3, <4>1, OneAppend, StampsAppend DEF ChanInv
    <3>6. (HasType(network[x][y], "ack") \/ x \in ack[y]) => req[x][y] = req[y][y]
      BY SMTT("r30"), <2>0 DEF ProtoInv
    <3>7. clock[p] > req[x][y]
      BY SMTT("r30"), <1>0, <2>1 DEF ClockAbove
    <3>8. ~ HasType(network[y][x], "ack")
      BY SMTT("r30"), <2>0, <2>1, <1>1 DEF ProtoInv
    <3>9. ChanInv(x, y)'
      BY SMTT("r30"), <2>0, <2>1, <3>1, <3>2, <3>4, <3>5, <3>6, <3>7, <1>2 DEF ChanInv
    <3>10. ProtoInv(x, y)'
      BY SMTT("r30"), <2>1, <3>1, <3>8 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>9, <3>10
  <2>2. CASE y = p
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = Append(network[y][x], ReqMessage(clock[p]))
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = clock[p] /\ req'[y][x] = req[y][x]
          /\ ack'[x] = ack[x] /\ ack'[y] = {p}
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>2
    <3>2. HasType(Append(network[y][x], ReqMessage(clock[p])), "ack") <=> HasType(network[y][x], "ack")
      BY SMTT("r30"), <2>0, <1>2, HasAppend
    <3>3. ~ HasType(network[x][y], "ack")
      BY SMTT("r30"), <2>0, <2>2, <1>1 DEF ProtoInv
    <3>4. ~ TypeBefore(network[x][y], "ack", "req")
      BY SMTT("r30"), <3>3, <2>0, BeforeHas
    <3>5. ChanInv(x, y)'
      BY SMTT("r30"), <2>0, <2>2, <3>1, <3>4 DEF ChanInv
    <3>6. ProtoInv(x, y)'
      BY SMTT("r30"), <2>0, <3>1, <3>2 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>5, <3>6
  <2>3. CASE x # p /\ y # p
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
          /\ ack'[x] = ack[x] /\ ack'[y] = ack[y]
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>3
    <3>. QED BY SMTT("r30"), <2>0, <3>1 DEF ChanInv, ProtoInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3
<1>. QED BY SMTT("r30"), <1>6, <1>7, <1>8, <1>9, <1>10, <1>12, <1>13 DEF IndInv

LEMMA EnterStep ==
  ASSUME IndInv, NEW p \in Proc, Enter(p)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ ack[p] = Proc
      /\ \A q \in Proc \ {p} : beats(p, q)
      /\ crit' = crit \union {p}
      /\ clock' = clock /\ req' = req /\ ack' = ack /\ network' = network
  BY SMTT("r30") DEF Enter
<1>2. TypeInv'
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
<1>3. ClockPos' /\ ClockAbove' /\ SelfEmpty' /\ AckSelf'
  BY SMTT("r30"), <1>0, <1>1 DEF ClockPos, ClockAbove, SelfEmpty, AckSelf
<1>4. PairsOK'
  BY SMTT("r30"), <1>0, <1>1 DEF PairsOK, ChanInv, ProtoInv
<1>5. CritOK'
  BY SMTT("r30"), <1>0, <1>1 DEF CritOK, beats
<1>. QED BY SMTT("r30"), <1>2, <1>3, <1>4, <1>5 DEF IndInv

LEMMA ExitStep ==
  ASSUME IndInv, NEW p \in Proc, Exit(p)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ p \in crit
      /\ crit' = crit \ {p}
      /\ network' = [network EXCEPT ![p] = Broadcast(p, RelMessage)]
      /\ req' = [req EXCEPT ![p][p] = 0]
      /\ ack' = [ack EXCEPT ![p] = {}]
      /\ clock' = clock
  BY SMTT("r30") DEF Exit
<1>2. RelMessage \in LMsg /\ RelMessage.type = "rel"
  BY SMTT("r30"), MsgFacts
<1>3. \A x, y \in Proc :
         network'[x][y] = IF x = p /\ y # p
                          THEN Append(network[p][y], RelMessage)
                          ELSE network[x][y]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv, Broadcast
<1>4. \A x, y \in Proc : req'[x][y] = IF x = p /\ y = p THEN 0 ELSE req[x][y]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
<1>5. \A x \in Proc : ack'[x] = IF x = p THEN {} ELSE ack[x]
  BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
<1>6. ack[p] = Proc /\ req[p][p] > 0
  BY SMTT("r30"), <1>0, <1>1 DEF CritOK, AckSelf
<1>7. TypeInv'
  <2>1. ASSUME NEW y \in Proc
        PROVE  Append(network[p][y], RelMessage) \in Seq(LMsg)
    <3>1. network[p][y] \in Seq(LMsg)
      BY SMTT("r30"), <1>0 DEF TypeInv
    <3>. QED BY SMTT("r30"), <3>1, <1>2, AppendBasics
  <2>2. Broadcast(p, RelMessage) \in [Proc -> Seq(LMsg)]
    BY SMTT("r30"), <1>0, <2>1 DEF TypeInv, Broadcast
  <2>3. network' \in [Proc -> [Proc -> Seq(LMsg)]]
    BY SMTT("r30"), <1>0, <1>1, <2>2 DEF TypeInv
  <2>4. req' \in [Proc -> [Proc -> Nat]]
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
  <2>5. ack' \in [Proc -> SUBSET Proc]
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
  <2>. QED BY SMTT("r30"), <1>0, <1>1, <2>3, <2>4, <2>5 DEF TypeInv
<1>8. ClockPos'
  BY SMTT("r30"), <1>0, <1>1 DEF ClockPos
<1>9. ClockAbove'
  BY SMTT("r30"), <1>0, <1>1, <1>4 DEF ClockAbove
<1>10. SelfEmpty'
  BY SMTT("r30"), <1>0, <1>3 DEF SelfEmpty
<1>11. AckSelf'
  BY SMTT("r30"), <1>0, <1>4, <1>5 DEF AckSelf
<1>12. CritOK'
  <2>. SUFFICES ASSUME NEW r \in crit'
                PROVE  ack'[r] = Proc /\ \A q \in Proc \ {r} : beats(r, q)'
    BY SMTT("r30") DEF CritOK
  <2>1. r \in crit /\ r # p /\ r \in Proc
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv
  <2>2. ack'[r] = ack[r] /\ \A q \in Proc : req'[r][q] = req[r][q]
    BY SMTT("r30"), <1>4, <1>5, <2>1
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <1>0 DEF CritOK, beats
<1>13. PairsOK'
  <2>. SUFFICES ASSUME NEW x \in Proc, NEW y \in Proc, x # y
                PROVE  ChanInv(x, y)' /\ ProtoInv(x, y)'
    BY SMTT("r30") DEF PairsOK
  <2>0. /\ ChanInv(x, y) /\ ProtoInv(x, y) /\ ChanInv(y, x) /\ ProtoInv(y, x)
        /\ network[x][y] \in Seq(LMsg) /\ network[y][x] \in Seq(LMsg)
    BY SMTT("r30"), <1>0 DEF PairsOK, TypeInv
  <2>1. CASE x = p
    <3>1. /\ network'[x][y] = Append(network[x][y], RelMessage)
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = 0 /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
          /\ ack'[x] = {} /\ ack'[y] = ack[y]
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>1
    <3>2. /\ ~ HasType(network[y][x], "ack")
          /\ ~ HasType(network[x][y], "req")
          /\ ~ HasType(network[x][y], "rel")
      BY SMTT("r30"), <2>0, <2>1, <1>6 DEF ProtoInv
    <3>3. /\ HasType(Append(network[x][y], RelMessage), "req") <=> HasType(network[x][y], "req")
          /\ HasType(Append(network[x][y], RelMessage), "rel")
          /\ TypeBefore(Append(network[x][y], RelMessage), "req", "rel")
               <=> (TypeBefore(network[x][y], "req", "rel") \/ HasType(network[x][y], "req"))
          /\ TypeBefore(Append(network[x][y], RelMessage), "ack", "req")
               <=> TypeBefore(network[x][y], "ack", "req")
      BY SMTT("r30"), <2>0, <1>2, HasAppend, BeforeAppend
    <3>4. ~ TypeBefore(network[x][y], "ack", "req")
      BY SMTT("r30"), <3>2, <2>0, BeforeHas
    <3>5. /\ OneOfType(Append(network[x][y], RelMessage), "req")
          /\ OneOfType(Append(network[x][y], RelMessage), "ack")
          /\ OneOfType(Append(network[x][y], RelMessage), "rel")
          /\ ReqStamps(Append(network[x][y], RelMessage), 0)
      <4>1. ReqStamps(network[x][y], 0)
        BY SMTT("r30"), <3>2, <2>0, StampsNoReq
      <4>. QED BY SMTT("r30"), <2>0, <1>2, <3>2, <4>1, OneAppend, StampsAppend DEF ChanInv
    <3>6. ChanInv(x, y)'
      BY SMTT("r30"), <2>0, <3>1, <3>2, <3>3, <3>4, <3>5 DEF ChanInv
    <3>7. ProtoInv(x, y)'
      BY SMTT("r30"), <3>1, <3>2 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>6, <3>7
  <2>2. CASE y = p
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = Append(network[y][x], RelMessage)
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = 0 /\ req'[y][x] = req[y][x]
          /\ ack'[x] = ack[x] /\ ack'[y] = {}
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>2
    <3>2. HasType(Append(network[y][x], RelMessage), "ack") <=> HasType(network[y][x], "ack")
      BY SMTT("r30"), <2>0, <1>2, HasAppend
    <3>3. TypeBefore(network[x][y], "ack", "req") => HasType(network[x][y], "req")
      BY SMTT("r30"), <2>0, BeforeHas
    <3>4. ChanInv(x, y)'
      BY SMTT("r30"), <2>0, <3>1, <3>3 DEF ChanInv
    <3>5. ProtoInv(x, y)'
      BY SMTT("r30"), <2>0, <3>1, <3>2 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>4, <3>5
  <2>3. CASE x # p /\ y # p
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
          /\ ack'[x] = ack[x] /\ ack'[y] = ack[y]
      BY SMTT("r30"), <1>3, <1>4, <1>5, <2>3
    <3>. QED BY SMTT("r30"), <2>0, <3>1 DEF ChanInv, ProtoInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3
<1>. QED BY SMTT("r30"), <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF IndInv

LEMMA RecvReqStep ==
  ASSUME IndInv, NEW p \in Proc, NEW q \in Proc \ {p}, ReceiveRequest(p, q)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ network[q][p] # << >>
      /\ Head(network[q][p]).type = "req"
      /\ ack' = ack /\ crit' = crit
  BY SMTT("r30") DEF ReceiveRequest
<1>2. /\ network[q][p] \in Seq(LMsg) /\ network[p][q] \in Seq(LMsg)
      /\ ChanInv(q, p) /\ ProtoInv(q, p) /\ ChanInv(p, q) /\ ProtoInv(p, q)
      /\ q \in Proc /\ q # p
  BY SMTT("r30"), <1>0 DEF TypeInv, PairsOK
<1>3. \A x, y \in Proc :
         network'[x][y] = IF x = q /\ y = p THEN Tail(network[q][p])
                          ELSE IF x = p /\ y = q THEN Append(network[p][q], AckMessage)
                          ELSE network[x][y]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRequest
<1>4. \A x, y \in Proc :
         req'[x][y] = IF x = p /\ y = q THEN Head(network[q][p]).clock ELSE req[x][y]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRequest
<1>5. \A x \in Proc :
         clock'[x] = IF x = p
                     THEN IF Head(network[q][p]).clock > clock[p]
                          THEN Head(network[q][p]).clock + 1
                          ELSE clock[p] + 1
                     ELSE clock[x]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRequest
<1>6. /\ HasType(network[q][p], "req")
      /\ Head(network[q][p]).clock = req[q][q]
      /\ req[q][q] > 0
      /\ req[q][q] \in Nat
      /\ ~ HasType(network[q][p], "rel")
      /\ ~ HasType(Tail(network[q][p]), "req")
      /\ ~ HasType(Tail(network[q][p]), "rel")
  <2>1. HasType(network[q][p], "req")
    BY SMTT("r30"), <1>1, <1>2, HasTail
  <2>2. Head(network[q][p]).clock = req[q][q]
    BY SMTT("r30"), <1>1, <1>2, StampsTail DEF ChanInv
  <2>3. req[q][q] > 0 /\ req[q][q] \in Nat
    BY SMTT("r30"), <2>1, <1>2, <1>0 DEF ChanInv, TypeInv
  <2>4. ~ HasType(network[q][p], "rel")
    BY SMTT("r30"), <1>1, <1>2, BeforeTail DEF ChanInv
  <2>5. ~ HasType(Tail(network[q][p]), "req") /\ ~ HasType(Tail(network[q][p]), "rel")
    BY SMTT("r30"), <1>1, <1>2, <2>4, HasTail DEF ChanInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3, <2>4, <2>5
<1>7. ~ HasType(network[p][q], "ack") /\ p \notin ack[q]
  BY SMTT("r30"), <1>2, <1>6 DEF ProtoInv
<1>8. /\ Tail(network[q][p]) \in Seq(LMsg)
      /\ AckMessage \in LMsg /\ AckMessage.type = "ack"
      /\ Append(network[p][q], AckMessage) \in Seq(LMsg)
  BY SMTT("r30"), <1>1, <1>2, TailBasics, AppendBasics, MsgFacts
<1>9. TypeInv'
  <2>1. network' \in [Proc -> [Proc -> Seq(LMsg)]]
    BY SMTT("r30"), <1>0, <1>2, <1>8 DEF TypeInv, ReceiveRequest
  <2>2. req' \in [Proc -> [Proc -> Nat]]
    BY SMTT("r30"), <1>0, <1>2, <1>6 DEF TypeInv, ReceiveRequest
  <2>3. clock' \in [Proc -> Nat]
    BY SMTT("r30"), <1>0, <1>2, <1>6 DEF TypeInv, ReceiveRequest
  <2>. QED BY SMTT("r30"), <1>0, <1>1, <2>1, <2>2, <2>3 DEF TypeInv
<1>10. ClockPos'
  BY SMTT("r30"), <1>0, <1>5, <1>6 DEF ClockPos, TypeInv
<1>11. ClockAbove'
  BY SMTT("r30"), <1>0, <1>4, <1>5, <1>6 DEF ClockAbove, TypeInv
<1>12. SelfEmpty'
  BY SMTT("r30"), <1>0, <1>3 DEF SelfEmpty
<1>13. AckSelf'
  BY SMTT("r30"), <1>0, <1>1, <1>4 DEF AckSelf
<1>14. CritOK'
  <2>. SUFFICES ASSUME NEW r \in crit'
                PROVE  ack'[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)'
    BY SMTT("r30") DEF CritOK
  <2>1. r \in crit /\ r \in Proc /\ ack[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv, CritOK
  <2>2. r = p => req[q][q] > req[p][p]
    BY SMTT("r30"), <2>1, <1>2, <1>6 DEF ChanInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <1>1, <1>4, <1>6 DEF beats
<1>15. PairsOK'
  <2>. SUFFICES ASSUME NEW x \in Proc, NEW y \in Proc, x # y
                PROVE  ChanInv(x, y)' /\ ProtoInv(x, y)'
    BY SMTT("r30") DEF PairsOK
  <2>0. /\ ChanInv(x, y) /\ ProtoInv(x, y) /\ ChanInv(y, x) /\ ProtoInv(y, x)
        /\ network[x][y] \in Seq(LMsg) /\ network[y][x] \in Seq(LMsg)
    BY SMTT("r30"), <1>0 DEF PairsOK, TypeInv
  <2>1. CASE x = p /\ y = q
    <3>1. /\ network'[p][q] = Append(network[p][q], AckMessage)
          /\ network'[q][p] = Tail(network[q][p])
          /\ req'[p][p] = req[p][p] /\ req'[q][q] = req[q][q] /\ req'[q][p] = req[q][p]
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. /\ HasType(Append(network[p][q], AckMessage), "req") <=> HasType(network[p][q], "req")
          /\ HasType(Append(network[p][q], AckMessage), "rel") <=> HasType(network[p][q], "rel")
          /\ TypeBefore(Append(network[p][q], AckMessage), "req", "rel")
               <=> TypeBefore(network[p][q], "req", "rel")
          /\ TypeBefore(Append(network[p][q], AckMessage), "ack", "req")
               <=> TypeBefore(network[p][q], "ack", "req")
      BY SMTT("r30"), <1>2, <1>8, HasAppend, BeforeAppend
    <3>3. ~ TypeBefore(network[p][q], "ack", "req")
      BY SMTT("r30"), <1>2, <1>7, BeforeHas
    <3>4. /\ OneOfType(Append(network[p][q], AckMessage), "req")
          /\ OneOfType(Append(network[p][q], AckMessage), "ack")
          /\ OneOfType(Append(network[p][q], AckMessage), "rel")
          /\ ReqStamps(Append(network[p][q], AckMessage), req[p][p])
      BY SMTT("r30"), <1>2, <1>7, <1>8, OneAppend, StampsAppend DEF ChanInv
    <3>5. HasType(Tail(network[q][p]), "ack") => HasType(network[q][p], "ack")
      BY SMTT("r30"), <1>1, <1>2, HasTail
    <3>6. ChanInv(x, y)'
      BY SMTT("r30"), <2>1, <1>1, <1>2, <1>7, <3>1, <3>2, <3>3, <3>4 DEF ChanInv
    <3>7. ProtoInv(x, y)'
      BY SMTT("r30"), <2>1, <1>1, <1>2, <3>1, <3>2, <3>5 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>6, <3>7
  <2>2. CASE x = q /\ y = p
    <3>1. /\ network'[p][q] = Append(network[p][q], AckMessage)
          /\ network'[q][p] = Tail(network[q][p])
          /\ req'[p][p] = req[p][p] /\ req'[q][q] = req[q][q]
          /\ req'[p][q] = Head(network[q][p]).clock
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. /\ OneOfType(Tail(network[q][p]), "req")
          /\ OneOfType(Tail(network[q][p]), "ack")
          /\ OneOfType(Tail(network[q][p]), "rel")
          /\ ReqStamps(Tail(network[q][p]), req[q][q])
      BY SMTT("r30"), <1>1, <1>2, OneTail, StampsTail DEF ChanInv
    <3>3. /\ ~ TypeBefore(Tail(network[q][p]), "req", "rel")
          /\ TypeBefore(Tail(network[q][p]), "ack", "req") => req[q][q] > req[p][p]
      BY SMTT("r30"), <1>1, <1>2, BeforeTail DEF ChanInv
    <3>4. ChanInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>6, <3>1, <3>2, <3>3 DEF ChanInv
    <3>5. ProtoInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>6, <1>7, <3>1 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>4, <3>5
  <2>3. CASE ~ (x = p /\ y = q) /\ ~ (x = q /\ y = p)
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
      BY SMTT("r30"), <1>3, <1>4, <1>2, <2>3
    <3>. QED BY SMTT("r30"), <2>0, <1>1, <3>1 DEF ChanInv, ProtoInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3
<1>. QED BY SMTT("r30"), <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15 DEF IndInv

LEMMA RecvAckStep ==
  ASSUME IndInv, NEW p \in Proc, NEW q \in Proc \ {p}, ReceiveAck(p, q)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ network[q][p] # << >>
      /\ Head(network[q][p]).type = "ack"
      /\ clock' = clock /\ req' = req /\ crit' = crit
  BY SMTT("r30") DEF ReceiveAck
<1>2. /\ network[q][p] \in Seq(LMsg) /\ network[p][q] \in Seq(LMsg)
      /\ ChanInv(q, p) /\ ProtoInv(q, p) /\ ChanInv(p, q) /\ ProtoInv(p, q)
      /\ q \in Proc /\ q # p
  BY SMTT("r30"), <1>0 DEF TypeInv, PairsOK
<1>3. \A x, y \in Proc :
         network'[x][y] = IF x = q /\ y = p THEN Tail(network[q][p]) ELSE network[x][y]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveAck
<1>4. \A x \in Proc : ack'[x] = IF x = p THEN ack[p] \union {q} ELSE ack[x]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveAck
<1>5. /\ HasType(network[q][p], "ack")
      /\ ~ HasType(Tail(network[q][p]), "ack")
  BY SMTT("r30"), <1>1, <1>2, HasTail DEF ChanInv
<1>6. /\ q \notin ack[p]
      /\ req[p][p] > 0
      /\ ~ HasType(network[p][q], "req")
      /\ ~ HasType(network[p][q], "rel")
      /\ req[q][p] = req[p][p]
  BY SMTT("r30"), <1>2, <1>5 DEF ProtoInv
<1>7. Tail(network[q][p]) \in Seq(LMsg)
  BY SMTT("r30"), <1>1, <1>2, TailBasics
<1>8. TypeInv'
  <2>1. network' \in [Proc -> [Proc -> Seq(LMsg)]]
    BY SMTT("r30"), <1>0, <1>2, <1>7 DEF TypeInv, ReceiveAck
  <2>2. ack' \in [Proc -> SUBSET Proc]
    BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveAck
  <2>. QED BY SMTT("r30"), <1>0, <1>1, <2>1, <2>2 DEF TypeInv
<1>9. ClockPos' /\ ClockAbove'
  BY SMTT("r30"), <1>0, <1>1 DEF ClockPos, ClockAbove
<1>10. SelfEmpty'
  BY SMTT("r30"), <1>0, <1>3 DEF SelfEmpty
<1>11. AckSelf'
  BY SMTT("r30"), <1>0, <1>1, <1>2, <1>4 DEF AckSelf
<1>12. CritOK'
  <2>. SUFFICES ASSUME NEW r \in crit'
                PROVE  ack'[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)'
    BY SMTT("r30") DEF CritOK
  <2>1. r \in crit /\ r \in Proc /\ ack[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv, CritOK
  <2>2. ack'[r] = Proc
    <3>1. CASE r = p
      <4>1. ack'[r] = ack[p] \union {q}
        BY SMTT("r30"), <1>4, <2>1, <3>1
      <4>2. ack[p] \union {q} = Proc
        BY SMTT("r30"), <2>1, <3>1, <1>2
      <4>. QED BY SMTT("r30"), <4>1, <4>2
    <3>2. CASE r # p
      BY SMTT("r30"), <1>4, <2>1, <3>2
    <3>. QED BY SMTT("r30"), <3>1, <3>2
  <2>3. \A y \in Proc \ {r} : beats(r, y)'
    BY SMTT("r30"), <2>1, <1>1 DEF beats
  <2>. QED BY SMTT("r30"), <2>2, <2>3
<1>13. PairsOK'
  <2>. SUFFICES ASSUME NEW x \in Proc, NEW y \in Proc, x # y
                PROVE  ChanInv(x, y)' /\ ProtoInv(x, y)'
    BY SMTT("r30") DEF PairsOK
  <2>0. /\ ChanInv(x, y) /\ ProtoInv(x, y) /\ ChanInv(y, x) /\ ProtoInv(y, x)
        /\ network[x][y] \in Seq(LMsg) /\ network[y][x] \in Seq(LMsg)
    BY SMTT("r30"), <1>0 DEF PairsOK, TypeInv
  <2>1. CASE x = p /\ y = q
    <3>1. /\ network'[p][q] = network[p][q]
          /\ network'[q][p] = Tail(network[q][p])
          /\ ack'[p] = ack[p] \union {q} /\ ack'[q] = ack[q]
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. ChanInv(x, y)'
      BY SMTT("r30"), <2>1, <2>0, <1>1, <3>1 DEF ChanInv
    <3>3. ProtoInv(x, y)'
      BY SMTT("r30"), <2>1, <1>1, <1>5, <1>6, <3>1 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>2, <3>3
  <2>2. CASE x = q /\ y = p
    <3>1. /\ network'[p][q] = network[p][q]
          /\ network'[q][p] = Tail(network[q][p])
          /\ ack'[p] = ack[p] \union {q} /\ ack'[q] = ack[q]
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. /\ OneOfType(Tail(network[q][p]), "req")
          /\ OneOfType(Tail(network[q][p]), "ack")
          /\ OneOfType(Tail(network[q][p]), "rel")
          /\ ReqStamps(Tail(network[q][p]), req[q][q])
      BY SMTT("r30"), <1>1, <1>2, OneTail, StampsTail DEF ChanInv
    <3>3. /\ ~ TypeBefore(Tail(network[q][p]), "req", "rel")
          /\ TypeBefore(Tail(network[q][p]), "ack", "req") => req[q][q] > req[p][p]
          /\ HasType(Tail(network[q][p]), "req") => req[q][q] > req[p][p]
      BY SMTT("r30"), <1>1, <1>2, BeforeTail DEF ChanInv
    <3>4. /\ HasType(Tail(network[q][p]), "req") => HasType(network[q][p], "req")
          /\ HasType(Tail(network[q][p]), "rel") => HasType(network[q][p], "rel")
      BY SMTT("r30"), <1>1, <1>2, HasTail
    <3>5. ChanInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>2, <3>1, <3>2, <3>3, <3>4 DEF ChanInv
    <3>6. ProtoInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>2, <3>1, <3>4 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>5, <3>6
  <2>3. CASE ~ (x = p /\ y = q) /\ ~ (x = q /\ y = p)
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = network[y][x]
          /\ (x \in ack'[y]) <=> (x \in ack[y])
          /\ (y \in ack'[x]) <=> (y \in ack[x])
      BY SMTT("r30"), <1>3, <1>4, <1>2, <2>3
    <3>. QED BY SMTT("r30"), <2>0, <1>1, <3>1 DEF ChanInv, ProtoInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3
<1>. QED BY SMTT("r30"), <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF IndInv

LEMMA RecvRelStep ==
  ASSUME IndInv, NEW p \in Proc, NEW q \in Proc \ {p}, ReceiveRelease(p, q)
  PROVE  IndInv'
<1>0. /\ TypeInv /\ ClockPos /\ ClockAbove /\ SelfEmpty /\ AckSelf /\ CritOK /\ PairsOK
  BY SMTT("r30") DEF IndInv
<1>1. /\ network[q][p] # << >>
      /\ Head(network[q][p]).type = "rel"
      /\ clock' = clock /\ ack' = ack /\ crit' = crit
  BY SMTT("r30") DEF ReceiveRelease
<1>2. /\ network[q][p] \in Seq(LMsg) /\ network[p][q] \in Seq(LMsg)
      /\ ChanInv(q, p) /\ ProtoInv(q, p) /\ ChanInv(p, q) /\ ProtoInv(p, q)
      /\ q \in Proc /\ q # p
  BY SMTT("r30"), <1>0 DEF TypeInv, PairsOK
<1>3. \A x, y \in Proc :
         network'[x][y] = IF x = q /\ y = p THEN Tail(network[q][p]) ELSE network[x][y]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRelease
<1>4. \A x, y \in Proc : req'[x][y] = IF x = p /\ y = q THEN 0 ELSE req[x][y]
  BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRelease
<1>5. HasType(network[q][p], "rel")
  BY SMTT("r30"), <1>1, <1>2, HasTail
<1>6. ~ HasType(network[p][q], "ack") /\ p \notin ack[q]
  BY SMTT("r30"), <1>2, <1>5 DEF ProtoInv
<1>7. Tail(network[q][p]) \in Seq(LMsg)
  BY SMTT("r30"), <1>1, <1>2, TailBasics
<1>8. TypeInv'
  <2>1. network' \in [Proc -> [Proc -> Seq(LMsg)]]
    BY SMTT("r30"), <1>0, <1>2, <1>7 DEF TypeInv, ReceiveRelease
  <2>2. req' \in [Proc -> [Proc -> Nat]]
    BY SMTT("r30"), <1>0, <1>2 DEF TypeInv, ReceiveRelease
  <2>. QED BY SMTT("r30"), <1>0, <1>1, <2>1, <2>2 DEF TypeInv
<1>9. ClockPos'
  BY SMTT("r30"), <1>0, <1>1 DEF ClockPos
<1>10. ClockAbove'
  BY SMTT("r30"), <1>0, <1>1, <1>4 DEF ClockAbove, ClockPos, TypeInv
<1>11. SelfEmpty'
  BY SMTT("r30"), <1>0, <1>3 DEF SelfEmpty
<1>12. AckSelf'
  BY SMTT("r30"), <1>0, <1>1, <1>4 DEF AckSelf
<1>13. CritOK'
  <2>. SUFFICES ASSUME NEW r \in crit'
                PROVE  ack'[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)'
    BY SMTT("r30") DEF CritOK
  <2>1. r \in crit /\ r \in Proc /\ ack[r] = Proc /\ \A y \in Proc \ {r} : beats(r, y)
    BY SMTT("r30"), <1>0, <1>1 DEF TypeInv, CritOK
  <2>. QED BY SMTT("r30"), <2>1, <1>1, <1>4 DEF beats
<1>14. PairsOK'
  <2>. SUFFICES ASSUME NEW x \in Proc, NEW y \in Proc, x # y
                PROVE  ChanInv(x, y)' /\ ProtoInv(x, y)'
    BY SMTT("r30") DEF PairsOK
  <2>0. /\ ChanInv(x, y) /\ ProtoInv(x, y) /\ ChanInv(y, x) /\ ProtoInv(y, x)
        /\ network[x][y] \in Seq(LMsg) /\ network[y][x] \in Seq(LMsg)
    BY SMTT("r30"), <1>0 DEF PairsOK, TypeInv
  <2>1. CASE x = p /\ y = q
    <3>1. /\ network'[p][q] = network[p][q]
          /\ network'[q][p] = Tail(network[q][p])
          /\ req'[p][p] = req[p][p] /\ req'[q][q] = req[q][q] /\ req'[q][p] = req[q][p]
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. HasType(Tail(network[q][p]), "ack") => HasType(network[q][p], "ack")
      BY SMTT("r30"), <1>1, <1>2, HasTail
    <3>3. ChanInv(x, y)'
      BY SMTT("r30"), <2>1, <2>0, <1>1, <3>1 DEF ChanInv
    <3>4. ProtoInv(x, y)'
      BY SMTT("r30"), <2>1, <2>0, <1>1, <3>1, <3>2 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>3, <3>4
  <2>2. CASE x = q /\ y = p
    <3>1. /\ network'[p][q] = network[p][q]
          /\ network'[q][p] = Tail(network[q][p])
          /\ req'[p][p] = req[p][p] /\ req'[q][q] = req[q][q] /\ req'[p][q] = 0
      BY SMTT("r30"), <1>3, <1>4, <1>2
    <3>2. /\ OneOfType(Tail(network[q][p]), "req")
          /\ OneOfType(Tail(network[q][p]), "ack")
          /\ OneOfType(Tail(network[q][p]), "rel")
          /\ ReqStamps(Tail(network[q][p]), req[q][q])
      BY SMTT("r30"), <1>1, <1>2, OneTail, StampsTail DEF ChanInv
    <3>3. /\ TypeBefore(Tail(network[q][p]), "req", "rel") => TypeBefore(network[q][p], "req", "rel")
          /\ TypeBefore(Tail(network[q][p]), "ack", "req") => TypeBefore(network[q][p], "ack", "req")
      BY SMTT("r30"), <1>1, <1>2, BeforeTail
    <3>4. HasType(Tail(network[q][p]), "req") => HasType(network[q][p], "req")
      BY SMTT("r30"), <1>1, <1>2, HasTail
    <3>5. ChanInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>2, <3>1, <3>2, <3>3, <3>4 DEF ChanInv
    <3>6. ProtoInv(x, y)'
      BY SMTT("r30"), <2>2, <1>1, <1>6, <3>1 DEF ProtoInv
    <3>. QED BY SMTT("r30"), <3>5, <3>6
  <2>3. CASE ~ (x = p /\ y = q) /\ ~ (x = q /\ y = p)
    <3>1. /\ network'[x][y] = network[x][y]
          /\ network'[y][x] = network[y][x]
          /\ req'[x][x] = req[x][x] /\ req'[y][y] = req[y][y] /\ req'[y][x] = req[y][x]
      BY SMTT("r30"), <1>3, <1>4, <1>2, <2>3
    <3>. QED BY SMTT("r30"), <2>0, <1>1, <3>1 DEF ChanInv, ProtoInv
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3
<1>. QED BY SMTT("r30"), <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF IndInv

-----------------------------------------------------------------------------
(* The invariant holds, and implies both properties.                       *)

THEOREM IndInvHolds == Spec => []IndInv
<1>1. Init => IndInv
  BY SMTT("r30"), InitInv
<1>2. IndInv /\ [Next]_vars => IndInv'
  <2>. SUFFICES ASSUME IndInv, [Next]_vars PROVE IndInv'
    OBVIOUS
  <2>1. CASE UNCHANGED vars
    BY SMTT("r30"), <2>1, StutterStep
  <2>2. CASE \E p \in Proc : Request(p) \/ Enter(p) \/ Exit(p)
    <3>1. PICK p \in Proc : Request(p) \/ Enter(p) \/ Exit(p)
      BY SMTT("r30"), <2>2
    <3>. QED BY SMTT("r30"), <3>1, RequestStep, EnterStep, ExitStep
  <2>3. CASE \E p \in Proc : \E q \in Proc \ {p} :
               ReceiveRequest(p,q) \/ ReceiveAck(p,q) \/ ReceiveRelease(p,q)
    <3>1. PICK p \in Proc : \E q \in Proc \ {p} :
               ReceiveRequest(p,q) \/ ReceiveAck(p,q) \/ ReceiveRelease(p,q)
      BY SMTT("r30"), <2>3
    <3>2. PICK q \in Proc \ {p} :
               ReceiveRequest(p,q) \/ ReceiveAck(p,q) \/ ReceiveRelease(p,q)
      BY SMTT("r30"), <3>1
    <3>. QED BY SMTT("r30"), <3>2, RecvReqStep, RecvAckStep, RecvRelStep
  <2>. QED BY SMTT("r30"), <2>1, <2>2, <2>3 DEF Next
<1>. QED BY <1>1, <1>2, PTL DEF Spec

LEMMA InvImpliesMutex == IndInv => Mutex
<1>. SUFFICES ASSUME IndInv, NEW p \in crit, NEW q \in crit, p # q PROVE FALSE
  BY SMTT("r30") DEF Mutex
<1>1. p \in Proc /\ q \in Proc
  BY SMTT("r30") DEF IndInv, TypeInv
<1>2. /\ ack[p] = Proc /\ beats(p, q)
      /\ ack[q] = Proc /\ beats(q, p)
  BY SMTT("r30"), <1>1 DEF IndInv, CritOK
<1>3. ProtoInv(p, q) /\ ProtoInv(q, p)
  BY SMTT("r30"), <1>1 DEF IndInv, PairsOK
<1>4. /\ req[q][p] = req[p][p] /\ req[p][p] > 0
      /\ req[p][q] = req[q][q] /\ req[q][q] > 0
  BY SMTT("r30"), <1>1, <1>2, <1>3 DEF ProtoInv
<1>5. /\ req[p][p] \in Nat /\ req[q][q] \in Nat
      /\ p \in Nat /\ q \in Nat
  BY SMTT("r30"), <1>1 DEF IndInv, TypeInv, Proc
<1>. QED BY SMTT("r30"), <1>2, <1>4, <1>5 DEF beats

LEMMA InvImpliesBounded == IndInv => BoundedNetwork
<1>. SUFFICES ASSUME IndInv, NEW p \in Proc, NEW q \in Proc
              PROVE  Len(network[p][q]) <= 3
  BY SMTT("r30") DEF BoundedNetwork
<1>1. network[p][q] \in Seq(LMsg)
  BY SMTT("r30") DEF IndInv, TypeInv
<1>2. CASE p = q
  <2>1. network[p][q] = << >>
    BY SMTT("r30"), <1>2 DEF IndInv, SelfEmpty
  <2>. QED BY SMTT("r30"), <2>1, EmptySeq
<1>3. CASE p # q
  <2>1. ChanInv(p, q)
    BY SMTT("r30"), <1>3 DEF IndInv, PairsOK
  <2>. QED BY SMTT("r30"), <1>1, <2>1, LenAtMost3 DEF ChanInv
<1>. QED BY SMTT("r30"), <1>2, <1>3
\* END AGENT HELPERS

THEOREM Safety == Spec => []Mutex
\* BEGIN AGENT PROOF tlaplus_examples_lamport_mutex/LamportMutex_proofs_Safety.tla
BY IndInvHolds, InvImpliesMutex, PTL
\* END AGENT PROOF tlaplus_examples_lamport_mutex/LamportMutex_proofs_Safety.tla

THEOREM BoundedNetworkInv == Spec => []BoundedNetwork
\* BEGIN AGENT PROOF tlaplus_examples_lamport_mutex/LamportMutex_proofs_BoundedNetworkInv.tla
BY IndInvHolds, InvImpliesBounded, PTL
\* END AGENT PROOF tlaplus_examples_lamport_mutex/LamportMutex_proofs_BoundedNetworkInv.tla
====
