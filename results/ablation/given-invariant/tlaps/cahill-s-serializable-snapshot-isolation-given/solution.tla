---- MODULE CahillSerializability ----
EXTENDS CahillSerializabilityDefs

CsBegE(t) == [op |-> "begin", txnid |-> t]

CsComE(t) == [op |-> "commit", txnid |-> t]

CsEv == [op : {"begin"}, txnid : TxnId] \cup [op : {"commit"}, txnid : TxnId]
        \cup [op : {"write"}, txnid : TxnId, key : Key]
        \cup [op : {"read"}, txnid : TxnId, key : Key, ver : TxnId]
        \cup [op : {"abort"}, txnid : TxnId, reason : STRING]

CsPos(h, e) == CHOOSE i \in 1..Len(h) : h[i] = e

CsInj(h) == \A i, j \in 1..Len(h) : h[i] = h[j] => i = j

CsBegFirst(h) == \A i \in 1..Len(h) : \E j \in 1..i : h[j] = CsBegE(h[i].txnid)

CsTermLast(h) == \A i, j \in 1..Len(h) :
                    h[i].op \in {"commit", "abort"} /\ h[j].txnid = h[i].txnid => j <= i

CsHist(h) == h \in Seq(CsEv) /\ CsInj(h) /\ CsBegFirst(h) /\ CsTermLast(h)

CsKW(h, t) == KeysThatTxnHasDoneOperationOn(h, t, "write")

CsKR(h, t) == KeysThatTxnHasDoneOperationOn(h, t, "read")

CsTypeOK(h, hx, wx, ic, oc, sr) ==
  /\ h \in Seq(CsEv)
  /\ hx \in [TxnId -> SUBSET Key]
  /\ wx \in [TxnId -> Key \cup {NoLock}]
  /\ ic \in [TxnId -> BOOLEAN]
  /\ oc \in [TxnId -> BOOLEAN]
  /\ sr \in [TxnId -> SUBSET Key]

CsLX(h, hx) == \A t \in TxnId : hx[t] = IF t \in ActiveTxns(h) THEN CsKW(h, t) ELSE {}

CsLW(h, wx) == \A t \in TxnId : wx[t] # NoLock => t \in ActiveTxns(h)

CsLS(h, sr) == \A t \in TxnId : sr[t] = IF t \in AbortedTxns(h) THEN {} ELSE CsKR(h, t)

CsLF(h, wx) == \A t \in TxnId, c \in CommittedTxns(h) :
                 wx[t] # NoLock /\ wx[t] \in CsKW(h, c) => CsPos(h, CsComE(c)) < CsPos(h, CsBegE(t))

CsF0(h) == \A t1, t2 \in TxnId, k \in Key :
             t1 # t2 /\ t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h)
             /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
             => \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
                \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))

CsF1(h, ic, oc) == \A r, w \in TxnId, k \in Key :
             r # w /\ r \notin AbortedTxns(h) /\ w \notin AbortedTxns(h)
             /\ k \in CsKR(h, r) /\ k \in CsKW(h, w)
             /\ (r \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(r)))
             /\ (w \in CommittedTxns(h) => CsPos(h, CsBegE(r)) < CsPos(h, CsComE(w)))
             => oc[r] /\ ic[w]

CsF2(h, ic, oc) == \A t \in CommittedTxns(h) : ~(ic[t] /\ oc[t])

CsDL(hx, wx) == \A S \in SUBSET TxnId : S # {} => \E t \in S : \A u \in S : wx[t] \notin hx[u]

CsInv(h, hx, wx, ic, oc, sr) ==
  /\ CsTypeOK(h, hx, wx, ic, oc, sr)
  /\ CsHist(h)
  /\ CsLX(h, hx)
  /\ CsLW(h, wx)
  /\ CsLS(h, sr)
  /\ CsLF(h, wx)
  /\ CsF0(h)
  /\ CsF1(h, ic, oc)
  /\ CsF2(h, ic, oc)
  /\ CsDL(hx, wx)

CsInvS == CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)

GivenInvariant == CsInvS

\* BEGIN AGENT HELPERS
LOCAL FST == INSTANCE FiniteSetTheorems
LOCAL TP == INSTANCE TLAPS
LOCAL SQT == INSTANCE SequenceTheorems

CsWrE(t, k) == [op |-> "write", txnid |-> t, key |-> k]
CsAbE(t, r) == [op |-> "abort", txnid |-> t, reason |-> r]
CsRdE(t, k, v) == [op |-> "read", txnid |-> t, key |-> k, ver |-> v]

LEMMA CsNoLock == NoLock \notin Key /\ NoLock \notin TxnId
<1> USE TP!SMTT("r30")
<1>1. \E x : x \notin (Key \union TxnId) BY TP!NoSetContainsEverything
<1>2. QED BY <1>1 DEF NoLock

LEMMA CsEvFacts == ASSUME NEW e \in CsEv PROVE
  /\ e.txnid \in TxnId
  /\ e.op \in {"begin", "commit", "write", "read", "abort"}
  /\ e.op = "begin" => e = CsBegE(e.txnid)
  /\ e.op = "commit" => e = CsComE(e.txnid)
  /\ e.op = "write" => e = CsWrE(e.txnid, e.key) /\ e.key \in Key
  /\ e.op = "read" => e = CsRdE(e.txnid, e.key, e.ver) /\ e.key \in Key /\ e.ver \in TxnId
  /\ e.op = "abort" => e = CsAbE(e.txnid, e.reason) /\ e.reason \in STRING
BY TP!SMTT("r10") DEF CsEv, CsBegE, CsComE, CsWrE, CsRdE, CsAbE

LEMMA CsEvMem ==
  /\ \A t \in TxnId : CsBegE(t) \in CsEv /\ CsComE(t) \in CsEv
  /\ \A t \in TxnId, k \in Key : CsWrE(t, k) \in CsEv
  /\ \A t \in TxnId, k \in Key, v \in TxnId : CsRdE(t, k, v) \in CsEv
  /\ \A t \in TxnId, r \in STRING : CsAbE(t, r) \in CsEv
BY TP!SMTT("r10") DEF CsEv, CsBegE, CsComE, CsWrE, CsRdE, CsAbE

LEMMA CsSets == ASSUME NEW h PROVE
  /\ \A t : t \in ActiveOrFinalizedTxns(h) <=> \E e \in Range(h) : e.txnid = t
  /\ \A t : t \in CommittedTxns(h) <=> \E e \in Range(h) : e.op = "commit" /\ e.txnid = t
  /\ \A t : t \in AbortedTxns(h) <=> \E e \in Range(h) : e.op = "abort" /\ e.txnid = t
  /\ \A t : t \in FinalizedTxns(h) <=> t \in CommittedTxns(h) \/ t \in AbortedTxns(h)
  /\ \A t : t \in ActiveTxns(h) <=> t \in ActiveOrFinalizedTxns(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
  /\ \A t, o, k : k \in KeysThatTxnHasDoneOperationOn(h, t, o) <=> \E e \in Range(h) : e.txnid = t /\ e.op = o /\ e.key = k
BY TP!SMTT("r10") DEF ActiveOrFinalizedTxns, CommittedTxns, AbortedTxns, FinalizedTxns, ActiveTxns, KeysThatTxnHasDoneOperationOn, SelectEvents

LEMMA CsRange == ASSUME NEW S, NEW h \in Seq(S) PROVE
  /\ Range(h) \subseteq S
  /\ \A x : x \in Range(h) <=> \E i \in 1..Len(h) : h[i] = x
BY TP!SMTT("r10") DEF Range

LEMMA CsSets2 == ASSUME NEW h \in Seq(CsEv) PROVE
  /\ \A t : t \in CommittedTxns(h) <=> CsComE(t) \in Range(h)
  /\ \A t, k : k \in CsKW(h, t) <=> CsWrE(t, k) \in Range(h)
  /\ \A t : t \in ActiveOrFinalizedTxns(h) => t \in TxnId
<1> USE TP!SMTT("r30")
<1>1. Range(h) \subseteq CsEv BY CsRange
<1>2. \A t : t \in CommittedTxns(h) <=> CsComE(t) \in Range(h)
  BY <1>1, CsSets, CsEvFacts DEF CsComE
<1>3. \A t, k : k \in CsKW(h, t) <=> CsWrE(t, k) \in Range(h)
  BY <1>1, CsSets, CsEvFacts DEF CsKW, CsWrE
<1>4. \A t : t \in ActiveOrFinalizedTxns(h) => t \in TxnId
  BY <1>1, CsSets, CsEvFacts
<1>5. QED BY <1>2, <1>3, <1>4

LEMMA CsPosLem == ASSUME NEW S, NEW h \in Seq(S), CsInj(h) PROVE
  /\ \A i \in 1..Len(h) : CsPos(h, h[i]) = i
  /\ \A x \in Range(h) : CsPos(h, x) \in 1..Len(h) /\ h[CsPos(h, x)] = x
<1> USE TP!SMTT("r30")
<1>1. \A i \in 1..Len(h) : CsPos(h, h[i]) = i
  <2> SUFFICES ASSUME NEW i \in 1..Len(h) PROVE CsPos(h, h[i]) = i OBVIOUS
  <2>1. CsPos(h, h[i]) \in 1..Len(h) /\ h[CsPos(h, h[i])] = h[i] BY DEF CsPos
  <2>2. QED BY <2>1 DEF CsInj
<1>2. QED BY <1>1, CsRange

LEMMA CsExtPos == ASSUME NEW h \in Seq(CsEv), NEW h2 \in Seq(CsEv), Len(h) <= Len(h2),
                         \A i \in 1..Len(h) : h2[i] = h[i], CsInj(h2)
  PROVE /\ CsInj(h)
        /\ Range(h) \subseteq Range(h2)
        /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
<1> USE TP!SMTT("r30")
<1>1. CsInj(h) BY TP!SMTT("r10") DEF CsInj
<1>2. Range(h) \subseteq Range(h2) BY CsRange, TP!SMTT("r10")
<1>3. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  <2> SUFFICES ASSUME NEW x \in Range(h) PROVE CsPos(h2, x) = CsPos(h, x) OBVIOUS
  <2>1. PICK i \in 1..Len(h) : h[i] = x BY CsRange
  <2>2. CsPos(h, x) = i BY <2>1, <1>1, CsPosLem
  <2>3. CsPos(h2, x) = i BY <2>1, CsPosLem, TP!SMTT("r10")
  <2>4. QED BY <2>2, <2>3
<1>4. QED BY <1>1, <1>2, <1>3

LEMMA CsHistFacts == ASSUME NEW h, CsHist(h) PROVE
  /\ \A i \in 1..Len(h) : CsBegE(h[i].txnid) \in Range(h) /\ CsPos(h, CsBegE(h[i].txnid)) <= i
  /\ \A i \in 1..Len(h) : h[i].txnid \in CommittedTxns(h) => i <= CsPos(h, CsComE(h[i].txnid))
  /\ \A t \in ActiveOrFinalizedTxns(h) : CsBegE(t) \in Range(h)
  /\ \A t : ~(t \in CommittedTxns(h) /\ t \in AbortedTxns(h))
  /\ \A t \in CommittedTxns(h) : CsPos(h, CsBegE(t)) < CsPos(h, CsComE(t))
<1> USE TP!SMTT("r30")
<1> USE DEF CsHist
<1>0. Range(h) \subseteq CsEv BY CsRange
<1>1. \A i \in 1..Len(h) : CsBegE(h[i].txnid) \in Range(h) /\ CsPos(h, CsBegE(h[i].txnid)) <= i
  <2> SUFFICES ASSUME NEW i \in 1..Len(h) PROVE CsBegE(h[i].txnid) \in Range(h) /\ CsPos(h, CsBegE(h[i].txnid)) <= i OBVIOUS
  <2>1. PICK j \in 1..i : h[j] = CsBegE(h[i].txnid) BY DEF CsBegFirst
  <2>2. CsPos(h, h[j]) = j BY CsPosLem
  <2>3. QED BY <2>1, <2>2, CsRange
<1>2. \A i \in 1..Len(h) : h[i].txnid \in CommittedTxns(h) => i <= CsPos(h, CsComE(h[i].txnid))
  <2> SUFFICES ASSUME NEW i \in 1..Len(h), h[i].txnid \in CommittedTxns(h) PROVE i <= CsPos(h, CsComE(h[i].txnid)) OBVIOUS
  <2>1. CsComE(h[i].txnid) \in Range(h) BY CsSets2
  <2>2. PICK j \in 1..Len(h) : h[j] = CsComE(h[i].txnid) BY <2>1, CsRange
  <2>3. CsPos(h, h[j]) = j BY CsPosLem
  <2>4. h[j].op \in {"commit", "abort"} /\ h[i].txnid = h[j].txnid BY <2>2 DEF CsComE
  <2>5. i <= j BY <2>4 DEF CsTermLast
  <2>6. QED BY <2>2, <2>3, <2>5
<1>3. \A t \in ActiveOrFinalizedTxns(h) : CsBegE(t) \in Range(h)
  <2> SUFFICES ASSUME NEW t \in ActiveOrFinalizedTxns(h) PROVE CsBegE(t) \in Range(h) OBVIOUS
  <2>1. PICK e \in Range(h) : e.txnid = t BY CsSets
  <2>2. PICK i \in 1..Len(h) : h[i] = e BY <2>1, CsRange
  <2>3. QED BY <1>1, <2>1, <2>2
<1>4. \A t : ~(t \in CommittedTxns(h) /\ t \in AbortedTxns(h))
  <2> SUFFICES ASSUME NEW t, t \in CommittedTxns(h), t \in AbortedTxns(h) PROVE FALSE OBVIOUS
  <2>1. PICK e1 \in Range(h) : e1.op = "commit" /\ e1.txnid = t BY CsSets
  <2>2. PICK e2 \in Range(h) : e2.op = "abort" /\ e2.txnid = t BY CsSets
  <2>3. PICK i \in 1..Len(h) : h[i] = e1 BY <2>1, CsRange
  <2>4. PICK j \in 1..Len(h) : h[j] = e2 BY <2>2, CsRange
  <2>5. i <= j /\ j <= i BY <2>1, <2>2, <2>3, <2>4 DEF CsTermLast
  <2>6. QED BY <2>5, <2>1, <2>2, <2>3, <2>4
<1>5. \A t \in CommittedTxns(h) : CsPos(h, CsBegE(t)) < CsPos(h, CsComE(t))
  <2> SUFFICES ASSUME NEW t \in CommittedTxns(h) PROVE CsPos(h, CsBegE(t)) < CsPos(h, CsComE(t)) OBVIOUS
  <2>1. CsComE(t) \in Range(h) BY CsSets2
  <2>2. PICK j \in 1..Len(h) : h[j] = CsComE(t) BY <2>1, CsRange
  <2>3. CsPos(h, CsBegE(t)) <= j BY <1>1, <2>2 DEF CsComE
  <2>4. CsPos(h, CsComE(t)) = j BY <2>2, CsPosLem
  <2>5. CsBegE(t) \in Range(h) BY <1>1, <2>2 DEF CsComE
  <2>6. h[CsPos(h, CsBegE(t))] = CsBegE(t) BY <2>5, CsPosLem
  <2>7. CsPos(h, CsBegE(t)) # j BY <2>2, <2>6 DEF CsBegE, CsComE
  <2>8. QED BY <2>3, <2>4, <2>7, <2>5, CsPosLem
<1>6. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA CsExtSets == ASSUME NEW h, NEW h2, NEW E, Range(h2) = Range(h) \cup E
  PROVE /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ \E e \in E : e.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ \E e \in E : e.op = "commit" /\ e.txnid = u)
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ \E e \in E : e.op = "abort" /\ e.txnid = u)
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ \E e \in E : e.txnid = u /\ e.op = o /\ e.key = k)
<1> USE TP!SMTT("r30")
<1>1. \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ \E e \in E : e.txnid = u)
  BY CsSets
<1>2. \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ \E e \in E : e.op = "commit" /\ e.txnid = u)
  BY CsSets
<1>3. \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ \E e \in E : e.op = "abort" /\ e.txnid = u)
  BY CsSets
<1>4. \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ \E e \in E : e.txnid = u /\ e.op = o /\ e.key = k)
  BY CsSets
<1>5. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA CsAppSets == ASSUME NEW h, NEW e, NEW h2, Range(h2) = Range(h) \cup {e}
  PROVE /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ e.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (e.op = "commit" /\ e.txnid = u))
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (e.op = "abort" /\ e.txnid = u))
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (e.txnid = u /\ e.op = o /\ e.key = k))
<1> USE TP!SMTT("r30")
<1>1. \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ e.txnid = u)
  BY CsSets
<1>2. \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (e.op = "commit" /\ e.txnid = u))
  BY CsSets
<1>3. \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (e.op = "abort" /\ e.txnid = u))
  BY CsSets
<1>4. \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (e.txnid = u /\ e.op = o /\ e.key = k))
  BY CsSets
<1>5. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA CsAppend == ASSUME NEW S, NEW h \in Seq(S), NEW e \in S
  PROVE /\ Append(h, e) \in Seq(S)
        /\ Len(Append(h, e)) = Len(h) + 1
        /\ \A i \in 1..Len(h) : Append(h, e)[i] = h[i]
        /\ Append(h, e)[Len(h) + 1] = e
        /\ Range(Append(h, e)) = Range(h) \cup {e}
BY TP!SMTT("r10") DEF Range

\* Facts about a history extended by appending a single event.
LEMMA CsAppHist == ASSUME NEW h, CsHist(h), NEW e \in CsEv, e \notin Range(h),
         e = CsBegE(e.txnid) \/ CsBegE(e.txnid) \in Range(h),
         e.txnid \notin CommittedTxns(h), e.txnid \notin AbortedTxns(h)
  PROVE /\ CsHist(Append(h, e))
        /\ \A x \in Range(h) : CsPos(Append(h, e), x) = CsPos(h, x)
        /\ CsPos(Append(h, e), e) = Len(h) + 1
<1> USE TP!SMTT("r30")
<1> DEFINE h2 == Append(h, e)
<1>0. h \in Seq(CsEv) /\ CsInj(h) /\ CsBegFirst(h) /\ CsTermLast(h) BY DEF CsHist
<1>1. /\ h2 \in Seq(CsEv)
      /\ Len(h2) = Len(h) + 1
      /\ \A i \in 1..Len(h) : h2[i] = h[i]
      /\ h2[Len(h) + 1] = e
      /\ Range(h2) = Range(h) \cup {e}
  BY <1>0, CsAppend
<1>2. CsInj(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2), h2[i] = h2[j] PROVE i = j
    BY DEF CsInj
  <2>1. CASE i <= Len(h) /\ j <= Len(h) BY <2>1, <1>0, <1>1 DEF CsInj
  <2>2. CASE i <= Len(h) /\ j = Len(h) + 1 BY <2>2, <1>0, <1>1, CsRange
  <2>3. CASE i = Len(h) + 1 /\ j <= Len(h) BY <2>3, <1>0, <1>1, CsRange
  <2>4. CASE i = Len(h) + 1 /\ j = Len(h) + 1 BY <2>4
  <2>5. QED BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>1
<1>3. CsBegFirst(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2) PROVE \E j \in 1..i : h2[j] = CsBegE(h2[i].txnid)
    BY DEF CsBegFirst
  <2>1. CASE i <= Len(h)
    <3>1. PICK j \in 1..i : h[j] = CsBegE(h[i].txnid) BY <2>1, <1>0, <1>1 DEF CsBegFirst
    <3>2. QED BY <3>1, <2>1, <1>0, <1>1
  <2>2. CASE i = Len(h) + 1
    <3>1. CASE e = CsBegE(e.txnid) BY <3>1, <2>2, <1>0, <1>1
    <3>2. CASE CsBegE(e.txnid) \in Range(h)
      <4>1. PICK j \in 1..Len(h) : h[j] = CsBegE(e.txnid) BY <3>2, <1>0, CsRange
      <4>2. QED BY <4>1, <2>2, <1>0, <1>1
    <3>3. QED BY <3>1, <3>2
  <2>3. QED BY <2>1, <2>2, <1>0, <1>1
<1>4. CsTermLast(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2),
                      h2[i].op \in {"commit", "abort"}, h2[j].txnid = h2[i].txnid
               PROVE j <= i
    BY DEF CsTermLast
  <2>1. CASE i <= Len(h) /\ j <= Len(h) BY <2>1, <1>0, <1>1 DEF CsTermLast
  <2>2. CASE i <= Len(h) /\ j = Len(h) + 1
    <3>1. h[i] \in Range(h) BY <2>2, <1>0, CsRange
    <3>2. h[i].op = "commit" \/ h[i].op = "abort" BY <2>2, <1>1
    <3>3. e.txnid = h[i].txnid BY <2>2, <1>1
    <3>4. e.txnid \in CommittedTxns(h) \/ e.txnid \in AbortedTxns(h) BY <3>1, <3>2, <3>3, CsSets
    <3>5. QED BY <3>4
  <2>3. CASE i = Len(h) + 1 BY <2>3, <1>0, <1>1
  <2>4. QED BY <2>1, <2>2, <2>3, <1>0, <1>1
<1>5. CsHist(h2) BY <1>1, <1>2, <1>3, <1>4 DEF CsHist
<1>6. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, CsExtPos
<1>7. CsPos(h2, e) = Len(h) + 1
  BY <1>0, <1>1, <1>2, CsPosLem
<1>8. QED BY <1>5, <1>6, <1>7

\* Unpacking the invariant.
LEMMA CsInvUnfold == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr)
  PROVE /\ h \in Seq(CsEv) /\ CsHist(h)
        /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
        /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
        /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
        /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
BY TP!SMTT("r30") DEF CsInv, CsTypeOK, CsHist

LEMMA CsInvFold == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr,
        CsHist(h),
        hx \in [TxnId -> SUBSET Key], wx \in [TxnId -> Key \cup {NoLock}],
        ic \in [TxnId -> BOOLEAN], oc \in [TxnId -> BOOLEAN], sr \in [TxnId -> SUBSET Key],
        CsLX(h, hx), CsLW(h, wx), CsLS(h, sr), CsLF(h, wx),
        CsF0(h), CsF1(h, ic, oc), CsF2(h, ic, oc), CsDL(hx, wx)
  PROVE CsInv(h, hx, wx, ic, oc, sr)
BY TP!SMTT("r30") DEF CsInv, CsTypeOK, CsHist

\* Generic abort step: an active transaction t aborts and releases everything.
LEMMA CsAbortStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW t \in ActiveTxns(h), NEW r \in STRING
  PROVE CsInv(Append(h, CsAbE(t, r)), [hx EXCEPT ![t] = {}], [wx EXCEPT ![t] = NoLock],
              [ic EXCEPT ![t] = FALSE], [oc EXCEPT ![t] = FALSE], [sr EXCEPT ![t] = {}])
<1> USE TP!SMTT("r30")
<1> DEFINE a == CsAbE(t, r)
           h2 == Append(h, a)
           hx2 == [hx EXCEPT ![t] = {}]
           wx2 == [wx EXCEPT ![t] = NoLock]
           ic2 == [ic EXCEPT ![t] = FALSE]
           oc2 == [oc EXCEPT ![t] = FALSE]
           sr2 == [sr EXCEPT ![t] = {}]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. t \in TxnId /\ t \in ActiveOrFinalizedTxns(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. a \in CsEv /\ a.txnid = t /\ a.op = "abort" BY <1>1, CsEvMem DEF CsAbE
<1>3. a \notin Range(h) BY <1>1, <1>2, CsSets
<1>4. CsBegE(t) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>5. /\ CsHist(h2)
      /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, <1>3, <1>4, CsAppHist
<1>6. Range(h2) = Range(h) \cup {a} BY <1>0, <1>2, CsAppend
<1>7. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
      /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u = t)
      /\ \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # t)
      /\ \A u : CsKW(h2, u) = CsKW(h, u)
      /\ \A u : CsKR(h2, u) = CsKR(h, u)
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ a.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (a.op = "commit" /\ a.txnid = u))
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (a.op = "abort" /\ a.txnid = u))
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (a.txnid = u /\ a.op = o /\ a.key = k))
    BY <1>6, CsAppSets
  <2>2. \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h) BY <2>1, <1>2
  <2>3. \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u = t) BY <2>1, <1>2
  <2>4. \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ u = t) BY <2>1, <1>2
  <2>5. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # t) BY <2>2, <2>3, <2>4, <1>1, CsSets
  <2>6. \A u : CsKW(h2, u) = CsKW(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKW
  <2>7. \A u : CsKR(h2, u) = CsKR(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKR(h2, u) = CsKR(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "read")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKR
  <2>8. QED BY <2>2, <2>3, <2>5, <2>6, <2>7
<1>8. \A u \in TxnId : u \in ActiveTxns(h) => CsBegE(u) \in Range(h)
  BY <1>0, CsHistFacts, CsSets
<1>9. NoLock \notin Key BY CsNoLock
<1>10. CsLX(h2, hx2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE hx2[u] = IF u \in ActiveTxns(h2) THEN CsKW(h2, u) ELSE {}
    BY DEF CsLX
  <2>1. CASE u = t BY <2>1, <1>7, <1>0
  <2>2. CASE u # t BY <2>2, <1>7, <1>0 DEF CsLX
  <2>3. QED BY <2>1, <2>2
<1>11. CsLW(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, wx2[u] # NoLock PROVE u \in ActiveTxns(h2)
    BY DEF CsLW
  <2>1. u # t BY <1>0
  <2>2. QED BY <2>1, <1>7, <1>0 DEF CsLW
<1>12. CsLS(h2, sr2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE sr2[u] = IF u \in AbortedTxns(h2) THEN {} ELSE CsKR(h2, u)
    BY DEF CsLS
  <2>1. CASE u = t BY <2>1, <1>7, <1>0
  <2>2. CASE u # t BY <2>2, <1>7, <1>0 DEF CsLS
  <2>3. QED BY <2>1, <2>2
<1>13. CsLF(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW c \in CommittedTxns(h2),
                      wx2[u] # NoLock, wx2[u] \in CsKW(h2, c)
               PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(u))
    BY DEF CsLF
  <2>1. u # t /\ wx2[u] = wx[u] BY <1>0
  <2>2. c \in CommittedTxns(h) BY <1>7
  <2>3. CsPos(h, CsComE(c)) < CsPos(h, CsBegE(u)) BY <2>1, <2>2, <1>7, <1>0 DEF CsLF
  <2>4. u \in ActiveTxns(h) BY <2>1, <1>0 DEF CsLW
  <2>5. CsComE(c) \in Range(h) /\ CsBegE(u) \in Range(h) BY <2>2, <2>4, <1>8, <1>0, CsSets2
  <2>6. QED BY <2>3, <2>5, <1>5
<1>14. CsF0(h2)
  <2> SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY DEF CsF0
  <2>1. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
    BY <1>7
  <2>2. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
        \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    BY <2>1, <1>0 DEF CsF0
  <2>3. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h)
    BY <2>1, <1>0, CsSets, CsHistFacts DEF CsKW
  <2>4. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) BY <1>0, CsSets2
  <2>5. QED BY <2>2, <2>3, <2>4, <1>5, <1>7
<1>15. CsF1(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW rr \in TxnId, NEW w \in TxnId, NEW k \in Key,
                      rr # w, rr \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                      k \in CsKR(h2, rr), k \in CsKW(h2, w),
                      rr \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(rr)),
                      w \in CommittedTxns(h2) => CsPos(h2, CsBegE(rr)) < CsPos(h2, CsComE(w))
               PROVE oc2[rr] /\ ic2[w]
    BY DEF CsF1
  <2>1. rr \notin AbortedTxns(h) /\ w \notin AbortedTxns(h) /\ k \in CsKR(h, rr) /\ k \in CsKW(h, w)
        /\ rr # t /\ w # t
    BY <1>7
  <2>2. CsBegE(rr) \in Range(h) /\ CsBegE(w) \in Range(h)
    BY <2>1, <1>0, CsSets, CsHistFacts DEF CsKW, CsKR
  <2>3. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) BY <1>0, CsSets2
  <2>4. /\ rr \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(rr))
        /\ w \in CommittedTxns(h) => CsPos(h, CsBegE(rr)) < CsPos(h, CsComE(w))
    BY <2>2, <2>3, <1>5, <1>7
  <2>5. oc[rr] /\ ic[w] BY <2>1, <2>4, <1>0 DEF CsF1
  <2>6. QED BY <2>5, <2>1, <1>0
<1>16. CsF2(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW u \in CommittedTxns(h2) PROVE ~(ic2[u] /\ oc2[u])
    BY DEF CsF2
  <2>1. u \in CommittedTxns(h) /\ u # t BY <1>7, <1>1
  <2>2. u \in TxnId BY <2>1, <1>0, CsSets, CsSets2
  <2>3. QED BY <2>1, <2>2, <1>0 DEF CsF2
<1>17. CsDL(hx2, wx2)
  <2> SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {} PROVE \E u \in S : \A v \in S : wx2[u] \notin hx2[v]
    BY DEF CsDL
  <2>1. PICK u \in S : \A v \in S : wx[u] \notin hx[v] BY <1>0 DEF CsDL
  <2>2. QED BY <2>1, <1>0, <1>9
<1>18. /\ hx2 \in [TxnId -> SUBSET Key] /\ wx2 \in [TxnId -> Key \cup {NoLock}]
       /\ ic2 \in [TxnId -> BOOLEAN] /\ oc2 \in [TxnId -> BOOLEAN] /\ sr2 \in [TxnId -> SUBSET Key]
  BY <1>0
<1>19. QED BY <1>5, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, CsInvFold

CsSelOK(s, ss, T(_)) ==
  \E m \in [1..Len(ss) -> 1..Len(s)] :
     /\ \A i, j \in 1..Len(ss) : i < j => m[i] < m[j]
     /\ \A i \in 1..Len(ss) : ss[i] = s[m[i]] /\ T(s[m[i]])
     /\ \A k \in 1..Len(s) : T(s[k]) => \E i \in 1..Len(ss) : m[i] = k

LEMMA CsSelGen == ASSUME NEW S, NEW T(_) PROVE \A s \in Seq(S) : CsSelOK(s, SelectSeq(s, T), T)
<1> USE TP!SMTT("r30")
<1> DEFINE P(s) == CsSelOK(s, SelectSeq(s, T), T)
<1>1. P(<< >>)
  <2>1. SelectSeq(<< >>, T) = << >> BY TP!SMTT("r10")
  <2>2. [i \in 1..0 |-> 1] \in [1..0 -> 1..0] OBVIOUS
  <2>3. QED BY <2>1, <2>2, TP!SMTT("r10") DEF CsSelOK
<1>2. ASSUME NEW s \in Seq(S), NEW e \in S, P(s) PROVE P(Append(s, e))
  <2> DEFINE ss == SelectSeq(s, T)
             s2 == Append(s, e)
             ss2 == SelectSeq(s2, T)
  <2>1. PICK m \in [1..Len(ss) -> 1..Len(s)] :
           /\ \A i, j \in 1..Len(ss) : i < j => m[i] < m[j]
           /\ \A i \in 1..Len(ss) : ss[i] = s[m[i]] /\ T(s[m[i]])
           /\ \A k \in 1..Len(s) : T(s[k]) => \E i \in 1..Len(ss) : m[i] = k
    BY <1>2 DEF CsSelOK
  <2>2. ss \in Seq(S) BY TP!SMTT("r10")
  <2>3. ss2 = IF T(e) THEN Append(ss, e) ELSE ss BY TP!SMTT("r10")
  <2>4. CASE T(e)
    <3> DEFINE m2 == [i \in 1..Len(ss) + 1 |-> IF i <= Len(ss) THEN m[i] ELSE Len(s) + 1]
    <3>1. ss2 = Append(ss, e) BY <2>3, <2>4
    <3>2. Len(ss2) = Len(ss) + 1 /\ Len(s2) = Len(s) + 1 BY <3>1, <2>2, TP!SMTT("r10")
    <3>3. m2 \in [1..Len(ss2) -> 1..Len(s2)] BY <3>2, <2>1, <2>2, TP!SMTT("r10")
    <3>4. \A i, j \in 1..Len(ss2) : i < j => m2[i] < m2[j] BY <3>2, <2>1, <2>2, TP!SMTT("r10")
    <3>5. \A i \in 1..Len(ss2) : ss2[i] = s2[m2[i]] /\ T(s2[m2[i]]) BY <3>1, <3>2, <2>1, <2>2, <2>4, TP!SMTT("r20")
    <3>6. \A k \in 1..Len(s2) : T(s2[k]) => \E i \in 1..Len(ss2) : m2[i] = k
      <4> SUFFICES ASSUME NEW k \in 1..Len(s2), T(s2[k]) PROVE \E i \in 1..Len(ss2) : m2[i] = k OBVIOUS
      <4>1. CASE k = Len(s) + 1 BY <4>1, <3>2, <2>2 
      <4>2. CASE k <= Len(s)
        <5>1. T(s[k]) BY <4>2, TP!SMTT("r10")
        <5>2. PICK i \in 1..Len(ss) : m[i] = k BY <5>1, <4>2, <2>1
        <5>3. m2[i] = k /\ i \in 1..Len(ss2) BY <5>2, <3>2, <2>2, TP!SMTT("r10")
        <5>4. QED BY <5>3
      <4>3. QED BY <4>1, <4>2, <3>2
    <3>7. QED BY <3>3, <3>4, <3>5, <3>6 DEF CsSelOK
  <2>5. CASE ~T(e)
    <3>1. ss2 = ss BY <2>3, <2>5
    <3>2. Len(s2) = Len(s) + 1 BY TP!SMTT("r10")
    <3>3. m \in [1..Len(ss2) -> 1..Len(s2)] BY <3>1, <3>2, <2>1, <2>2, TP!SMTT("r10")
    <3>4. \A i \in 1..Len(ss2) : ss2[i] = s2[m[i]] /\ T(s2[m[i]]) BY <3>1, <3>2, <2>1, <2>2, TP!SMTT("r10")
    <3>5. \A k \in 1..Len(s2) : T(s2[k]) => \E i \in 1..Len(ss2) : m[i] = k
      <4> SUFFICES ASSUME NEW k \in 1..Len(s2), T(s2[k]) PROVE \E i \in 1..Len(ss2) : m[i] = k OBVIOUS
      <4>1. k # Len(s) + 1 BY <2>5, TP!SMTT("r10")
      <4>2. k <= Len(s) /\ T(s[k]) BY <4>1, <3>2, TP!SMTT("r10")
      <4>3. QED BY <4>2, <3>1, <2>1
    <3>6. QED BY <3>1, <3>3, <3>4, <3>5, <2>1 DEF CsSelOK
  <2>6. QED BY <2>4, <2>5
<1> HIDE DEF P
<1>3. \A s \in Seq(S) : P(s) BY <1>1, <1>2, SQT!SequencesInductionAppend, TP!Isa
<1>4. QED BY <1>3 DEF P

LEMMA CsSelProps == ASSUME NEW S, NEW s \in Seq(S), NEW T(_), CsInj(s) PROVE
  /\ SelectSeq(s, T) \in Seq(S)
  /\ \A x : x \in Range(SelectSeq(s, T)) <=> x \in Range(s) /\ T(x)
  /\ CsInj(SelectSeq(s, T))
  /\ \A x, y \in Range(SelectSeq(s, T)) : CsPos(SelectSeq(s, T), x) < CsPos(SelectSeq(s, T), y) <=> CsPos(s, x) < CsPos(s, y)
<1> USE TP!SMTT("r30")
<1> DEFINE ss == SelectSeq(s, T)
<1>1. ss \in Seq(S) BY TP!SMTT("r10")
<1>1a. CsSelOK(s, SelectSeq(s, T), T) BY CsSelGen, TP!Isa
<1>2. PICK m \in [1..Len(ss) -> 1..Len(s)] :
           /\ \A i, j \in 1..Len(ss) : i < j => m[i] < m[j]
           /\ \A i \in 1..Len(ss) : ss[i] = s[m[i]] /\ T(s[m[i]])
           /\ \A k \in 1..Len(s) : T(s[k]) => \E i \in 1..Len(ss) : m[i] = k
  BY <1>1a DEF CsSelOK
<1>3. \A x : x \in Range(ss) <=> x \in Range(s) /\ T(x)
  BY <1>1, <1>2, TP!SMTT("r20") DEF Range
<1>4. \A i, j \in 1..Len(ss) : m[i] = m[j] => i = j
  <2> SUFFICES ASSUME NEW i \in 1..Len(ss), NEW j \in 1..Len(ss), m[i] = m[j] PROVE i = j OBVIOUS
  <2>1. CASE i < j BY <2>1, <1>2
  <2>2. CASE j < i BY <2>2, <1>2
  <2>3. QED BY <2>1, <2>2, <1>1
<1>5. CsInj(ss) BY <1>2, <1>4, TP!SMTT("r10") DEF CsInj
<1>6. \A i \in 1..Len(ss) : CsPos(ss, ss[i]) = i /\ CsPos(s, ss[i]) = m[i]
  <2> SUFFICES ASSUME NEW i \in 1..Len(ss) PROVE CsPos(ss, ss[i]) = i /\ CsPos(s, ss[i]) = m[i] OBVIOUS
  <2>1. CsPos(ss, ss[i]) \in 1..Len(ss) /\ ss[CsPos(ss, ss[i])] = ss[i] BY <1>1 DEF CsPos
  <2>2. CsPos(s, s[m[i]]) \in 1..Len(s) /\ s[CsPos(s, s[m[i]])] = s[m[i]] BY <1>2 DEF CsPos
  <2>3. QED BY <2>1, <2>2, <1>2, <1>5 DEF CsInj
<1>7. \A x, y \in Range(ss) : CsPos(ss, x) < CsPos(ss, y) <=> CsPos(s, x) < CsPos(s, y)
  <2> SUFFICES ASSUME NEW x \in Range(ss), NEW y \in Range(ss) PROVE CsPos(ss, x) < CsPos(ss, y) <=> CsPos(s, x) < CsPos(s, y) OBVIOUS
  <2>1. PICK i \in 1..Len(ss) : ss[i] = x BY <1>1 DEF Range
  <2>2. PICK j \in 1..Len(ss) : ss[j] = y BY <1>1 DEF Range
  <2>3. i < j <=> m[i] < m[j]
    <3>1. CASE i < j BY <3>1, <1>2
    <3>2. CASE j < i BY <3>2, <1>2
    <3>3. CASE i = j BY <3>3, <1>2
    <3>4. QED BY <3>1, <3>2, <3>3, <1>1
  <2>4. QED BY <2>1, <2>2, <2>3, <1>6
<1>8. QED BY <1>1, <1>3, <1>5, <1>7

\* Begin step
LEMMA CsBeginStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW t \in TxnId, t \notin ActiveOrFinalizedTxns(h)
  PROVE CsInv(Append(h, CsBegE(t)), hx, wx, ic, oc, sr)
<1> USE TP!SMTT("r30")
<1> DEFINE b == CsBegE(t)
           h2 == Append(h, b)
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. b \in CsEv /\ b.txnid = t /\ b.op = "begin" /\ b = CsBegE(b.txnid) BY CsEvMem DEF CsBegE
<1>2. t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h) /\ b \notin Range(h)
  BY <1>1, CsSets
<1>3. /\ CsHist(h2)
      /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, CsAppHist
<1>4. Range(h2) = Range(h) \cup {b} BY <1>0, <1>1, CsAppend
<1>5. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
      /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h)
      /\ \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) \/ u = t)
      /\ \A u : CsKW(h2, u) = CsKW(h, u)
      /\ \A u : CsKR(h2, u) = CsKR(h, u)
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ b.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (b.op = "commit" /\ b.txnid = u))
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (b.op = "abort" /\ b.txnid = u))
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (b.txnid = u /\ b.op = o /\ b.key = k))
    BY <1>4, CsAppSets
  <2>2. \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h) BY <2>1, <1>1
  <2>3. \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h) BY <2>1, <1>1
  <2>4. \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ u = t) BY <2>1, <1>1
  <2>5. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) \/ u = t) BY <2>2, <2>3, <2>4, <1>2, CsSets
  <2>6. \A u : CsKW(h2, u) = CsKW(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
      BY <2>1, <1>1
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKW
  <2>7. \A u : CsKR(h2, u) = CsKR(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKR(h2, u) = CsKR(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "read")
      BY <2>1, <1>1
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKR
  <2>8. QED BY <2>2, <2>3, <2>5, <2>6, <2>7
<1>6. CsKW(h, t) = {} /\ t \notin ActiveTxns(h)
  BY <1>0, CsSets DEF CsKW
<1>7. \A u \in ActiveOrFinalizedTxns(h) : CsBegE(u) \in Range(h)
  BY <1>0, CsHistFacts
<1>8. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) BY <1>0, CsSets2
<1>9. \A u, k : k \in CsKW(h, u) \/ k \in CsKR(h, u) => u \in ActiveOrFinalizedTxns(h)
  BY CsSets DEF CsKW, CsKR
<1>10. CsLX(h2, hx)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE hx[u] = IF u \in ActiveTxns(h2) THEN CsKW(h2, u) ELSE {}
    BY DEF CsLX
  <2>1. hx[u] = IF u \in ActiveTxns(h) THEN CsKW(h, u) ELSE {} BY <1>0 DEF CsLX
  <2>2. QED BY <2>1, <1>5, <1>6
<1>11. CsLW(h2, wx) BY <1>0, <1>5 DEF CsLW
<1>12. CsLS(h2, sr) BY <1>0, <1>5 DEF CsLS
<1>13. CsLF(h2, wx)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW c \in CommittedTxns(h2),
                      wx[u] # NoLock, wx[u] \in CsKW(h2, c)
               PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(u))
    BY DEF CsLF
  <2>1. c \in CommittedTxns(h) /\ wx[u] \in CsKW(h, c) BY <1>5
  <2>2. CsPos(h, CsComE(c)) < CsPos(h, CsBegE(u)) BY <2>1, <1>0 DEF CsLF
  <2>3. u \in ActiveTxns(h) BY <1>0 DEF CsLW
  <2>4. CsComE(c) \in Range(h) /\ CsBegE(u) \in Range(h) BY <2>1, <2>3, <1>7, <1>8, CsSets
  <2>5. QED BY <2>2, <2>4, <1>3
<1>14. CsF0(h2)
  <2> SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY DEF CsF0
  <2>1. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
    BY <1>5
  <2>2. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
        \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    BY <2>1, <1>0 DEF CsF0
  <2>3. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h) BY <2>1, <1>7, <1>9
  <2>4. QED BY <2>2, <2>3, <1>8, <1>3, <1>5
<1>15. CsF1(h2, ic, oc)
  <2> SUFFICES ASSUME NEW rr \in TxnId, NEW w \in TxnId, NEW k \in Key,
                      rr # w, rr \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                      k \in CsKR(h2, rr), k \in CsKW(h2, w),
                      rr \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(rr)),
                      w \in CommittedTxns(h2) => CsPos(h2, CsBegE(rr)) < CsPos(h2, CsComE(w))
               PROVE oc[rr] /\ ic[w]
    BY DEF CsF1
  <2>1. rr \notin AbortedTxns(h) /\ w \notin AbortedTxns(h) /\ k \in CsKR(h, rr) /\ k \in CsKW(h, w)
    BY <1>5
  <2>2. CsBegE(rr) \in Range(h) /\ CsBegE(w) \in Range(h) BY <2>1, <1>7, <1>9
  <2>3. /\ rr \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(rr))
        /\ w \in CommittedTxns(h) => CsPos(h, CsBegE(rr)) < CsPos(h, CsComE(w))
    BY <2>2, <1>8, <1>3, <1>5
  <2>4. QED BY <2>1, <2>3, <1>0 DEF CsF1
<1>16. CsF2(h2, ic, oc) BY <1>0, <1>5 DEF CsF2
<1>17. QED BY <1>0, <1>3, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, CsInvFold

\* Write step: active txn acquires the lock on an unlocked key and writes it.
LEMMA CsWriteStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW txn \in ActiveTxns(h), NEW key \in Key,
         \A u \in TxnId : key \notin hx[u],
         \A c \in CommittedTxns(h) : key \in CsKW(h, c) => CsPos(h, CsComE(c)) < CsPos(h, CsBegE(txn)),
         NEW CO,
         \A u \in TxnId \ {txn} : key \in sr[u] /\ (u \notin CommittedTxns(h) \/ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(u))) => u \in CO,
         NEW ic2 \in [TxnId -> BOOLEAN], NEW oc2 \in [TxnId -> BOOLEAN],
         \A u \in TxnId : ic[u] => ic2[u],
         \A u \in TxnId : oc[u] => oc2[u],
         \A u \in CommittedTxns(h) : ic2[u] = ic[u] /\ oc2[u] = oc[u],
         CO # {} => ic2[txn],
         \A u \in CO : oc2[u]
  PROVE CsInv(Append(h, CsWrE(txn, key)), [hx EXCEPT ![txn] = hx[txn] \cup {key}],
              [wx EXCEPT ![txn] = NoLock], ic2, oc2, sr)
<1> USE TP!SMTT("r30")
<1> DEFINE w == CsWrE(txn, key)
           h2 == Append(h, w)
           hx2 == [hx EXCEPT ![txn] = hx[txn] \cup {key}]
           wx2 == [wx EXCEPT ![txn] = NoLock]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. txn \in TxnId /\ txn \in ActiveOrFinalizedTxns(h) /\ txn \notin CommittedTxns(h) /\ txn \notin AbortedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. w \in CsEv /\ w.txnid = txn /\ w.op = "write" /\ w.key = key BY <1>1, CsEvMem DEF CsWrE
<1>3. hx[txn] = CsKW(h, txn) BY <1>0, <1>1 DEF CsLX
<1>4. w \notin Range(h) BY <1>3, <1>1, <1>0, CsSets2
<1>5. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>6. /\ CsHist(h2)
      /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, <1>4, <1>5, CsAppHist
<1>7. Range(h2) = Range(h) \cup {w} BY <1>0, <1>2, CsAppend
<1>8. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
      /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h)
      /\ \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(h)
      /\ \A u : u # txn => CsKW(h2, u) = CsKW(h, u)
      /\ CsKW(h2, txn) = CsKW(h, txn) \cup {key}
      /\ \A u : CsKR(h2, u) = CsKR(h, u)
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ w.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (w.op = "commit" /\ w.txnid = u))
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (w.op = "abort" /\ w.txnid = u))
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (w.txnid = u /\ w.op = o /\ w.key = k))
    BY <1>7, CsAppSets
  <2>2. \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h) BY <2>1, <1>2
  <2>3. \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h) BY <2>1, <1>2
  <2>4. \A u : u \in ActiveOrFinalizedTxns(h2) <=> u \in ActiveOrFinalizedTxns(h) BY <2>1, <1>2, <1>1
  <2>5. \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(h) BY <2>2, <2>3, <2>4, CsSets
  <2>6. \A u : u # txn => CsKW(h2, u) = CsKW(h, u)
    <3> SUFFICES ASSUME NEW u, u # txn PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKW
  <2>7. CsKW(h2, txn) = CsKW(h, txn) \cup {key}
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, txn, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, txn, "write") \/ k = key
      BY <2>1, <1>2
    <3>2. QED BY <3>1 DEF CsKW
  <2>8. \A u : CsKR(h2, u) = CsKR(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKR(h2, u) = CsKR(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "read")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKR
  <2>9. QED BY <2>2, <2>3, <2>5, <2>6, <2>7, <2>8
<1>9. \A u \in ActiveOrFinalizedTxns(h) : CsBegE(u) \in Range(h)
  BY <1>0, CsHistFacts
<1>10. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) BY <1>0, CsSets2
<1>11. \A u, k : k \in CsKW(h, u) \/ k \in CsKR(h, u) => u \in ActiveOrFinalizedTxns(h)
  BY CsSets DEF CsKW, CsKR
<1>12. NoLock \notin Key BY CsNoLock
<1>13. CsLX(h2, hx2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE hx2[u] = IF u \in ActiveTxns(h2) THEN CsKW(h2, u) ELSE {}
    BY DEF CsLX
  <2>1. CASE u = txn BY <2>1, <1>3, <1>8, <1>0
  <2>2. CASE u # txn BY <2>2, <1>8, <1>0 DEF CsLX
  <2>3. QED BY <2>1, <2>2
<1>14. CsLW(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, wx2[u] # NoLock PROVE u \in ActiveTxns(h2)
    BY DEF CsLW
  <2>1. u # txn BY <1>0
  <2>2. QED BY <2>1, <1>8, <1>0 DEF CsLW
<1>15. CsLS(h2, sr) BY <1>0, <1>8 DEF CsLS
<1>16. CsLF(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW c \in CommittedTxns(h2),
                      wx2[u] # NoLock, wx2[u] \in CsKW(h2, c)
               PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(u))
    BY DEF CsLF
  <2>1. u # txn /\ wx2[u] = wx[u] BY <1>0
  <2>2. c \in CommittedTxns(h) /\ c # txn BY <1>8, <1>1
  <2>3. wx[u] \in CsKW(h, c) BY <2>1, <2>2, <1>8
  <2>4. CsPos(h, CsComE(c)) < CsPos(h, CsBegE(u)) BY <2>1, <2>2, <2>3, <1>0 DEF CsLF
  <2>5. u \in ActiveTxns(h) BY <2>1, <1>0 DEF CsLW
  <2>6. CsComE(c) \in Range(h) /\ CsBegE(u) \in Range(h) BY <2>2, <2>5, <1>9, <1>10, CsSets
  <2>7. QED BY <2>4, <2>6, <1>6
<1>17. CsF0(h2)
  <2> SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY DEF CsF0
  <2>0. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) BY <1>8
  \* A non-aborted other writer of key must have committed before txn began.
  <2>a. ASSUME NEW u \in TxnId, u # txn, u \notin AbortedTxns(h), key \in CsKW(h, u)
        PROVE u \in CommittedTxns(h) /\ CsPos(h, CsComE(u)) < CsPos(h, CsBegE(txn))
    <3>1. u \in ActiveOrFinalizedTxns(h) BY <2>a, <1>11
    <3>2. CASE u \notin CommittedTxns(h)
      <4>1. u \in ActiveTxns(h) BY <3>1, <3>2, <2>a, CsSets
      <4>2. hx[u] = CsKW(h, u) BY <4>1, <1>0 DEF CsLX
      <4>3. QED BY <4>2, <2>a
    <3>3. QED BY <3>2, <2>a
  <2>1. CASE t1 = txn /\ k = key
    <3>1. key \in CsKW(h, t2) BY <2>1, <1>8
    <3>2. t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(txn)) BY <3>1, <2>a, <2>0, <2>1
    <3>3. CsComE(t2) \in Range(h) BY <3>2, <1>10
    <3>4. QED BY <3>2, <3>3, <1>5, <1>6, <1>8, <2>1
  <2>2. CASE t2 = txn /\ k = key
    <3>1. key \in CsKW(h, t1) BY <2>2, <1>8
    <3>2. t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(txn)) BY <3>1, <2>a, <2>0, <2>2
    <3>3. CsComE(t1) \in Range(h) BY <3>2, <1>10
    <3>4. QED BY <3>2, <3>3, <1>5, <1>6, <1>8, <2>2
  <2>3. CASE ~(t1 = txn /\ k = key) /\ ~(t2 = txn /\ k = key)
    <3>1. k \in CsKW(h, t1) /\ k \in CsKW(h, t2) BY <2>3, <1>8
    <3>2. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
          \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
      BY <3>1, <2>0, <1>0 DEF CsF0
    <3>3. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h) BY <3>1, <1>9, <1>11
    <3>4. QED BY <3>2, <3>3, <1>10, <1>6, <1>8
  <2>4. QED BY <2>1, <2>2, <2>3
<1>18. CsF1(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW rr \in TxnId, NEW w2 \in TxnId, NEW k \in Key,
                      rr # w2, rr \notin AbortedTxns(h2), w2 \notin AbortedTxns(h2),
                      k \in CsKR(h2, rr), k \in CsKW(h2, w2),
                      rr \in CommittedTxns(h2) => CsPos(h2, CsBegE(w2)) < CsPos(h2, CsComE(rr)),
                      w2 \in CommittedTxns(h2) => CsPos(h2, CsBegE(rr)) < CsPos(h2, CsComE(w2))
               PROVE oc2[rr] /\ ic2[w2]
    BY DEF CsF1
  <2>0. rr \notin AbortedTxns(h) /\ w2 \notin AbortedTxns(h) /\ k \in CsKR(h, rr) BY <1>8
  <2>1. CsBegE(rr) \in Range(h) BY <2>0, <1>9, <1>11
  <2>2. CASE w2 = txn /\ k = key
    <3>1. key \in sr[rr] BY <2>0, <2>2, <1>0 DEF CsLS
    <3>2. rr \notin CommittedTxns(h) \/ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(rr))
      BY <2>2, <1>5, <1>6, <1>8, <1>10
    <3>3. rr \in CO BY <3>1, <3>2, <2>2
    <3>4. QED BY <3>3, <2>2
  <2>3. CASE ~(w2 = txn /\ k = key)
    <3>1. k \in CsKW(h, w2) BY <2>3, <1>8
    <3>2. CsBegE(w2) \in Range(h) BY <3>1, <1>9, <1>11
    <3>3. /\ rr \in CommittedTxns(h) => CsPos(h, CsBegE(w2)) < CsPos(h, CsComE(rr))
          /\ w2 \in CommittedTxns(h) => CsPos(h, CsBegE(rr)) < CsPos(h, CsComE(w2))
      BY <2>1, <3>2, <1>10, <1>6, <1>8
    <3>4. oc[rr] /\ ic[w2] BY <2>0, <3>1, <3>3, <1>0 DEF CsF1
    <3>5. QED BY <3>4
  <2>4. QED BY <2>2, <2>3
<1>19. CsF2(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW u \in CommittedTxns(h2) PROVE ~(ic2[u] /\ oc2[u])
    BY DEF CsF2
  <2>1. u \in CommittedTxns(h) BY <1>8
  <2>2. QED BY <2>1, <1>0 DEF CsF2
<1>20. CsDL(hx2, wx2)
  <2> SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {} PROVE \E u \in S : \A v \in S : wx2[u] \notin hx2[v]
    BY DEF CsDL
  <2>1. CASE txn \in S BY <2>1, <1>0, <1>12
  <2>2. CASE txn \notin S
    <3>1. PICK u \in S : \A v \in S : wx[u] \notin hx[v] BY <1>0 DEF CsDL
    <3>2. QED BY <3>1, <2>2, <1>0
  <2>3. QED BY <2>1, <2>2
<1>21. /\ hx2 \in [TxnId -> SUBSET Key] /\ wx2 \in [TxnId -> Key \cup {NoLock}]
  BY <1>0
<1>22. QED BY <1>6, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>0, CsInvFold

\* ---------------------------------------------------------------------------
\* Action-level preservation lemmas.
\* ---------------------------------------------------------------------------
LEMMA CsIdxPos == \A h, x : x \in Range(h) => IndexOfOpInHistory(h, x) = CsPos(h, x)
BY TP!SMTT("r30") DEF IndexOfOpInHistory, CsPos

LEMMA CsBeginPres == ASSUME CsInvS, NEW txn \in TxnId, Begin(txn) PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1>1. CsInv(Append(history, CsBegE(txn)), holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
  BY CsBeginStep DEF Begin, CsInvS
<1>2. QED BY <1>1 DEF Begin, CsInvS, CsBegE

LEMMA CsInternalAbortPres == ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW r \in STRING,
                                   internalAbort(txn, r)
                            PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1>1. CsInv(Append(history, CsAbE(txn, r)), [holdingXLocks EXCEPT ![txn] = {}], [waitingForXLock EXCEPT ![txn] = NoLock],
            [inConflict EXCEPT ![txn] = FALSE], [outConflict EXCEPT ![txn] = FALSE], [holdingSIREADlocks EXCEPT ![txn] = {}])
  BY CsAbortStep DEF CsInvS
<1>2. QED BY <1>1 DEF internalAbort, CsInvS, CsAbE

LEMMA CsChooseToAbortPres == ASSUME CsInvS, NEW txn \in TxnId, ChooseToAbort(txn) PROVE CsInvS'
BY TP!SMTT("r30"), CsInternalAbortPres DEF ChooseToAbort, StartedAndCanDoPublicOperation

LEMMA CsAcquirePres == ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         \A u \in TxnId : key \notin holdingXLocks[u],
         \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn)),
         HelperWriteCanAcquireXLock(txn, key)
  PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE CO == findConcurrentSIREADlockOwners(txn, key)
           h == history
           hx == holdingXLocks
           wx == waitingForXLock
           ic == inConflict
           oc == outConflict
           sr == holdingSIREADlocks
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
  BY CsInvUnfold DEF CsInvS
<1>1. txn \in TxnId /\ txn \notin CommittedTxns(h) BY <1>0, CsSets, CsSets2
<1>2. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts, CsSets
<1>3. \A u \in TxnId \ {txn} : key \in sr[u] /\ (u \notin CommittedTxns(h) \/ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(u))) => u \in CO
  <2> SUFFICES ASSUME NEW u \in TxnId \ {txn}, key \in sr[u],
                      u \notin CommittedTxns(h) \/ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(u))
               PROVE u \in CO
    OBVIOUS
  <2>1. CASE u \notin CommittedTxns(h) BY <2>1 DEF findConcurrentSIREADlockOwners
  <2>2. CASE u \in CommittedTxns(h)
    <3>1. CsComE(u) \in Range(h) BY <2>2, <1>0, CsSets2
    <3>2. IndexOfOpInHistory(h, [op |-> "commit", txnid |-> u]) = CsPos(h, CsComE(u)) BY <3>1, CsIdxPos DEF CsComE
    <3>3. IndexOfOpInHistory(h, [op |-> "begin", txnid |-> txn]) = CsPos(h, CsBegE(txn)) BY <1>2, CsIdxPos DEF CsBegE
    <3>4. QED BY <3>2, <3>3, <2>2 DEF findConcurrentSIREADlockOwners
  <2>3. QED BY <2>1, <2>2
<1>4. CO \subseteq TxnId BY DEF findConcurrentSIREADlockOwners
<1>5. CASE CO # {} /\ \E o \in CO : o \in CommittedTxns(h) \/ ic[o]
  <2>1. internalAbort(txn, "in attempted write, to preserve serializability")
    BY <1>5 DEF HelperWriteCanAcquireXLock
  <2>2. QED BY <2>1, CsInternalAbortPres
<1>6. CASE CO # {} /\ ~\E o \in CO : o \in CommittedTxns(h) \/ ic[o]
  <2> DEFINE ic2 == [ic EXCEPT ![txn] = TRUE]
             oc2 == [t \in TxnId |-> IF t \in CO THEN TRUE ELSE oc[t]]
  <2>1. /\ history' = Append(h, [op |-> "write", txnid |-> txn, key |-> key])
        /\ holdingXLocks' = [hx EXCEPT ![txn] = @ \union {key}]
        /\ waitingForXLock' = [wx EXCEPT ![txn] = NoLock]
        /\ outConflict' = oc2
        /\ inConflict' = ic2
        /\ holdingSIREADlocks' = sr
    BY <1>6 DEF HelperWriteCanAcquireXLock, snapshotIsolationWriteAction
  <2>2. CsInv(Append(h, CsWrE(txn, key)), [hx EXCEPT ![txn] = hx[txn] \cup {key}],
              [wx EXCEPT ![txn] = NoLock], ic2, oc2, sr)
    <3>1. ic2 \in [TxnId -> BOOLEAN] /\ oc2 \in [TxnId -> BOOLEAN] BY <1>0
    <3>2. \A u \in TxnId : ic[u] => ic2[u] BY <1>0
    <3>3. \A u \in TxnId : oc[u] => oc2[u] BY <1>0
    <3>4. \A u \in CommittedTxns(h) : ic2[u] = ic[u] /\ oc2[u] = oc[u]
      BY <1>0, <1>1, <1>6, CsSets2, CsSets
    <3>5. CO # {} => ic2[txn] BY <1>0, <1>1
    <3>6. \A u \in CO : oc2[u] BY <1>4
    <3>7. QED BY TP!Zenon, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <1>3, CsWriteStep DEF CsInvS
  <2>3. QED BY <2>1, <2>2 DEF CsInvS, CsWrE
<1>7. CASE CO = {}
  <2>1. /\ history' = Append(h, [op |-> "write", txnid |-> txn, key |-> key])
        /\ holdingXLocks' = [hx EXCEPT ![txn] = @ \union {key}]
        /\ waitingForXLock' = [wx EXCEPT ![txn] = NoLock]
        /\ outConflict' = oc
        /\ inConflict' = ic
        /\ holdingSIREADlocks' = sr
    BY <1>7 DEF HelperWriteCanAcquireXLock, snapshotIsolationWriteAction
  <2>2. CsInv(Append(h, CsWrE(txn, key)), [hx EXCEPT ![txn] = hx[txn] \cup {key}],
              [wx EXCEPT ![txn] = NoLock], ic, oc, sr)
    BY TP!Zenon, <1>0, <1>3, <1>7, CsWriteStep DEF CsInvS
  <2>3. QED BY <2>1, <2>2 DEF CsInvS, CsWrE
<1>8. QED BY <1>5, <1>6, <1>7

LEMMA CsFinishBlockedWritePres == ASSUME CsInvS, NEW txn \in TxnId, FinishBlockedWrite(txn) PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE key == waitingForXLock[txn]
<1>0. /\ history \in Seq(CsEv) /\ CsHist(history)
      /\ holdingXLocks \in [TxnId -> SUBSET Key] /\ waitingForXLock \in [TxnId -> Key \cup {NoLock}]
      /\ CsLW(history, waitingForXLock) /\ CsLF(history, waitingForXLock)
  BY CsInvUnfold DEF CsInvS
<1>1. key # NoLock /\ key \notin KeysCurrentlyXLockedByAnyTxn /\ HelperWriteCanAcquireXLock(txn, key)
  BY DEF FinishBlockedWrite
<1>2. key \in Key BY <1>0, <1>1
<1>3. txn \in ActiveTxns(history) BY <1>0, <1>1 DEF CsLW
<1>4. \A u \in TxnId : key \notin holdingXLocks[u] BY <1>0, <1>1 DEF KeysCurrentlyXLockedByAnyTxn, Range
<1>5. \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn))
  BY <1>0, <1>1 DEF CsLF
<1>6. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, CsAcquirePres

LEMMA CsSelBasic == ASSUME NEW S, NEW s \in Seq(S), NEW T(_) PROVE
  /\ SelectSeq(s, T) \in Seq(S)
  /\ \A x : x \in Range(SelectSeq(s, T)) <=> x \in Range(s) /\ T(x)
<1> USE TP!SMTT("r30")
<1> DEFINE ss == SelectSeq(s, T)
<1>1. ss \in Seq(S) BY TP!SMTT("r10")
<1>1a. CsSelOK(s, SelectSeq(s, T), T) BY CsSelGen, TP!Isa
<1>2. PICK m \in [1..Len(ss) -> 1..Len(s)] :
           /\ \A i, j \in 1..Len(ss) : i < j => m[i] < m[j]
           /\ \A i \in 1..Len(ss) : ss[i] = s[m[i]] /\ T(s[m[i]])
           /\ \A k \in 1..Len(s) : T(s[k]) => \E i \in 1..Len(ss) : m[i] = k
  BY <1>1a DEF CsSelOK
<1>3. \A x : x \in Range(ss) <=> x \in Range(s) /\ T(x)
  BY <1>1, <1>2, TP!SMTT("r20") DEF Range
<1>4. QED BY <1>1, <1>3

\* Read step: active txn reads key, recording a version v.
LEMMA CsReadStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW txn \in ActiveTxns(h), NEW key \in Key, key \notin CsKR(h, txn), NEW v \in TxnId,
         NEW NW,
         \A w \in CommittedTxns(h) : key \in CsKW(h, w) /\ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(w)) => w \in NW,
         NEW ic2 \in [TxnId -> BOOLEAN], NEW oc2 \in [TxnId -> BOOLEAN],
         \A u \in TxnId : ic[u] => ic2[u],
         \A u \in TxnId : oc[u] => oc2[u],
         \A u \in CommittedTxns(h) : ~(ic2[u] /\ oc2[u]),
         \A u \in TxnId \ {txn} : key \in hx[u] => ic2[u],
         \A u \in NW \cap TxnId : ic2[u],
         (NW # {} \/ \E u \in TxnId \ {txn} : key \in hx[u]) => oc2[txn]
  PROVE CsInv(Append(h, CsRdE(txn, key, v)), hx, wx, ic2, oc2, [sr EXCEPT ![txn] = sr[txn] \cup {key}])
<1> USE TP!SMTT("r30")
<1> DEFINE rd == CsRdE(txn, key, v)
           h2 == Append(h, rd)
           sr2 == [sr EXCEPT ![txn] = sr[txn] \cup {key}]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. txn \in TxnId /\ txn \in ActiveOrFinalizedTxns(h) /\ txn \notin CommittedTxns(h) /\ txn \notin AbortedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. rd \in CsEv /\ rd.txnid = txn /\ rd.op = "read" /\ rd.key = key BY <1>1, CsEvMem DEF CsRdE
<1>3. rd \notin Range(h) BY <1>2, CsSets DEF CsKR
<1>4. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>5. /\ CsHist(h2)
      /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, <1>3, <1>4, CsAppHist
<1>6. Range(h2) = Range(h) \cup {rd} BY <1>0, <1>2, CsAppend
<1>7. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
      /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h)
      /\ \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(h)
      /\ \A u : CsKW(h2, u) = CsKW(h, u)
      /\ \A u : u # txn => CsKR(h2, u) = CsKR(h, u)
      /\ CsKR(h2, txn) = CsKR(h, txn) \cup {key}
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ rd.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (rd.op = "commit" /\ rd.txnid = u))
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (rd.op = "abort" /\ rd.txnid = u))
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (rd.txnid = u /\ rd.op = o /\ rd.key = k))
    BY <1>6, CsAppSets
  <2>2. \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h) BY <2>1, <1>2
  <2>3. \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h) BY <2>1, <1>2
  <2>4. \A u : u \in ActiveOrFinalizedTxns(h2) <=> u \in ActiveOrFinalizedTxns(h) BY <2>1, <1>2, <1>1
  <2>5. \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(h) BY <2>2, <2>3, <2>4, CsSets
  <2>6. \A u : CsKW(h2, u) = CsKW(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKW
  <2>7. \A u : u # txn => CsKR(h2, u) = CsKR(h, u)
    <3> SUFFICES ASSUME NEW u, u # txn PROVE CsKR(h2, u) = CsKR(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "read")
      BY <2>1, <1>2
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKR
  <2>8. CsKR(h2, txn) = CsKR(h, txn) \cup {key}
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, txn, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, txn, "read") \/ k = key
      BY <2>1, <1>2
    <3>2. QED BY <3>1 DEF CsKR
  <2>9. QED BY <2>2, <2>3, <2>5, <2>6, <2>7, <2>8
<1>8. \A u \in ActiveOrFinalizedTxns(h) : CsBegE(u) \in Range(h)
  BY <1>0, CsHistFacts
<1>9. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) BY <1>0, CsSets2
<1>10. \A u, k : k \in CsKW(h, u) \/ k \in CsKR(h, u) => u \in ActiveOrFinalizedTxns(h)
  BY CsSets DEF CsKW, CsKR
<1>11. CsLX(h2, hx) BY <1>0, <1>7 DEF CsLX
<1>12. CsLW(h2, wx) BY <1>0, <1>7 DEF CsLW
<1>13. CsLS(h2, sr2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE sr2[u] = IF u \in AbortedTxns(h2) THEN {} ELSE CsKR(h2, u)
    BY DEF CsLS
  <2>1. CASE u = txn BY <2>1, <1>0, <1>1, <1>7 DEF CsLS
  <2>2. CASE u # txn BY <2>2, <1>0, <1>7 DEF CsLS
  <2>3. QED BY <2>1, <2>2
<1>14. CsLF(h2, wx)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW c \in CommittedTxns(h2),
                      wx[u] # NoLock, wx[u] \in CsKW(h2, c)
               PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(u))
    BY DEF CsLF
  <2>1. c \in CommittedTxns(h) /\ wx[u] \in CsKW(h, c) BY <1>7
  <2>2. CsPos(h, CsComE(c)) < CsPos(h, CsBegE(u)) BY <2>1, <1>0 DEF CsLF
  <2>3. u \in ActiveTxns(h) BY <1>0 DEF CsLW
  <2>4. CsComE(c) \in Range(h) /\ CsBegE(u) \in Range(h) BY <2>1, <2>3, <1>8, <1>9, CsSets
  <2>5. QED BY <2>2, <2>4, <1>5
<1>15. CsF0(h2)
  <2> SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY DEF CsF0
  <2>1. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
    BY <1>7
  <2>2. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
        \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    BY <2>1, <1>0 DEF CsF0
  <2>3. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h) BY <2>1, <1>8, <1>10
  <2>4. QED BY <2>2, <2>3, <1>9, <1>5, <1>7
<1>16. CsF1(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW rr \in TxnId, NEW w \in TxnId, NEW k \in Key,
                      rr # w, rr \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                      k \in CsKR(h2, rr), k \in CsKW(h2, w),
                      rr \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(rr)),
                      w \in CommittedTxns(h2) => CsPos(h2, CsBegE(rr)) < CsPos(h2, CsComE(w))
               PROVE oc2[rr] /\ ic2[w]
    BY DEF CsF1
  <2>0. rr \notin AbortedTxns(h) /\ w \notin AbortedTxns(h) /\ k \in CsKW(h, w) BY <1>7
  <2>1. CsBegE(w) \in Range(h) BY <2>0, <1>8, <1>10
  <2>2. CASE rr = txn /\ k = key
    <3>1. w \in ActiveOrFinalizedTxns(h) BY <2>0, <1>10
    <3>2. CASE w \in CommittedTxns(h)
      <4>1. CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(w)) BY <3>2, <2>2, <1>4, <1>9, <1>5, <1>7
      <4>2. w \in NW BY <4>1, <3>2, <2>0, <2>2
      <4>3. QED BY <4>2, <2>2
    <3>3. CASE w \notin CommittedTxns(h)
      <4>1. w \in ActiveTxns(h) BY <3>1, <3>3, <2>0, CsSets
      <4>2. key \in hx[w] BY <4>1, <2>0, <2>2, <1>0 DEF CsLX
      <4>3. QED BY <4>2, <2>2
    <3>4. QED BY <3>2, <3>3
  <2>3. CASE ~(rr = txn /\ k = key)
    <3>1. k \in CsKR(h, rr) BY <2>3, <1>7
    <3>2. CsBegE(rr) \in Range(h) BY <3>1, <1>8, <1>10
    <3>3. /\ rr \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(rr))
          /\ w \in CommittedTxns(h) => CsPos(h, CsBegE(rr)) < CsPos(h, CsComE(w))
      BY <2>1, <3>2, <1>9, <1>5, <1>7
    <3>4. oc[rr] /\ ic[w] BY <2>0, <3>1, <3>3, <1>0 DEF CsF1
    <3>5. QED BY <3>4
  <2>4. QED BY <2>2, <2>3
<1>17. CsF2(h2, ic2, oc2) BY <1>7 DEF CsF2
<1>18. sr2 \in [TxnId -> SUBSET Key] BY <1>0
<1>19. QED BY <1>0, <1>5, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, CsInvFold

LEMMA CsSelW == ASSUME NEW h \in Seq(CsEv), CsInj(h), NEW key PROVE
  LET W == SelectSeq(h, LAMBDA e : e.op = "write" /\ e.key = key) IN
  /\ W \in Seq(CsEv)
  /\ \A x : x \in Range(W) <=> x \in Range(h) /\ x.op = "write" /\ x.key = key
  /\ CsInj(W)
  /\ \A x, y \in Range(W) : CsPos(W, x) < CsPos(W, y) <=> CsPos(h, x) < CsPos(h, y)
<1> USE TP!SMTT("r30")
<1> DEFINE T(e) == e.op = "write" /\ e.key = key
<1>1. /\ SelectSeq(h, T) \in Seq(CsEv)
      /\ \A x : x \in Range(SelectSeq(h, T)) <=> x \in Range(h) /\ T(x)
      /\ CsInj(SelectSeq(h, T))
      /\ \A x, y \in Range(SelectSeq(h, T)) : CsPos(SelectSeq(h, T), x) < CsPos(SelectSeq(h, T), y) <=> CsPos(h, x) < CsPos(h, y)
  BY TP!Isa, CsSelProps
<1>2. QED BY <1>1

LEMMA CsVersionFacts == ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         VersionThatWouldBeReadBy(txn, key) # {}
  PROVE /\ VersionThatWouldBeReadBy(txn, key) \subseteq TxnId
        /\ \A w \in CommittedTxns(history) :
              key \in CsKW(history, w) /\ CsPos(history, CsBegE(txn)) < CsPos(history, CsComE(w))
              => w \in VersionIDsOfKeyNewerThanReadByTxn(txn, key)
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           hx == holdingXLocks
           RV == VersionThatWouldBeReadBy(txn, key)
           NW == VersionIDsOfKeyNewerThanReadByTxn(txn, key)
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h) /\ CsInj(h)
      /\ hx \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsF0(h)
  BY CsInvUnfold DEF CsInvS, CsHist
<1>1. txn \in TxnId /\ txn \notin CommittedTxns(h) /\ txn \notin AbortedTxns(h) /\ txn \in ActiveOrFinalizedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>3. \A c \in CommittedTxns(h) : CsComE(c) \in Range(h) /\ c \in TxnId /\ c \notin AbortedTxns(h)
  BY <1>0, CsSets2, CsHistFacts, CsSets
<1>4. CsPos(h, CsBegE(txn)) \in 1..Len(h) BY <1>0, <1>2, CsPosLem
<1>5. CASE key \in hx[txn]
  <2>1. RV = {txn} BY <1>5 DEF VersionThatWouldBeReadBy, KeysCurrentlyXLockedByActiveTxn
  <2>2. ASSUME NEW w \in CommittedTxns(h), key \in CsKW(h, w), CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(w))
        PROVE FALSE
    <3>1. key \in CsKW(h, txn) BY <1>5, <1>0, <1>1 DEF CsLX
    <3>2. w # txn /\ w \notin AbortedTxns(h) /\ w \in TxnId BY <1>1, <1>3
    <3>3. w \in CommittedTxns(h) /\ CsPos(h, CsComE(w)) < CsPos(h, CsBegE(txn))
      BY <3>1, <3>2, <2>2, <1>1, <1>0 DEF CsF0
    <3>4. CsPos(h, CsComE(w)) \in 1..Len(h) BY <1>3, <1>0, CsPosLem
    <3>5. QED BY <3>3, <3>4, <1>4, <2>2
  <2>3. QED BY <2>1, <2>2, <1>1
<1>6. CASE key \notin hx[txn]
  <2> DEFINE sb == StartTime(h, txn)
             hB == SubSeq(h, 1, sb)
  <2>1. sb = CsPos(h, CsBegE(txn)) BY DEF StartTime, CsPos, CsBegE
  <2>2. sb \in 1..Len(h) /\ h[sb] = CsBegE(txn) BY <2>1, <1>2, <1>0, CsPosLem
  <2>3. hB \in Seq(CsEv) /\ Len(hB) = sb /\ \A i \in 1..sb : hB[i] = h[i]
    BY <2>2, <1>0, TP!SMTT("r10")
  <2>4. PICK V \in TxnId : RV = {V} /\ CsWrE(V, key) \in Range(hB) /\ V \in CommittedTxns(hB)
    <3> DEFINE TC(e) == e.op = "write" /\ e.key = key /\ e.txnid \in CommittedTxns(hB)
               cw == SelectSeq(hB, TC)
               ev == cw[Len(cw)]
    <3>1. RV = IF Len(cw) = 0 THEN {} ELSE {ev.txnid}
      BY TP!Isa, <1>6 DEF VersionThatWouldBeReadBy, KeysCurrentlyXLockedByActiveTxn,
                  LatestCommittedVersionOfKeyWhenTxnBegan, CommittedWriteHistoryOfKey
    <3>2. Len(cw) # 0 BY <3>1
    <3>3. cw \in Seq(CsEv) /\ \A x : x \in Range(cw) <=> x \in Range(hB) /\ TC(x)
      BY TP!Isa, <2>3, CsSelBasic
    <3>4. ev \in Range(cw) BY <3>2, <3>3, TP!SMTT("r10") DEF Range
    <3>5. ev \in Range(hB) /\ ev.op = "write" /\ ev.key = key /\ ev.txnid \in CommittedTxns(hB) BY <3>3, <3>4
    <3>6. ev \in CsEv BY <3>5, <2>3, CsRange
    <3>7. ev.txnid \in TxnId /\ ev = CsWrE(ev.txnid, key) BY <3>5, <3>6, CsEvFacts
    <3>8. QED BY <3>1, <3>2, <3>5, <3>7
  <2>11. RV \subseteq TxnId BY <2>4
  <2>12. PICK p \in 1..sb : h[p] = CsWrE(V, key) BY <2>4, <2>3, CsRange
  <2>13. PICK q \in 1..sb : h[q].op = "commit" /\ h[q].txnid = V
    <3>1. PICK e2 \in Range(hB) : e2.op = "commit" /\ e2.txnid = V BY <2>4, CsSets
    <3>2. PICK q \in 1..sb : hB[q] = e2 BY <3>1, <2>3, CsRange
    <3>3. QED BY <3>1, <3>2, <2>3
  <2>14. h[q] \in CsEv /\ h[q] = CsComE(V) BY <2>13, <2>2, <1>0, CsEvFacts, TP!SMTT("r10")
  <2>15. CsComE(V) \in Range(h) /\ V \in CommittedTxns(h) /\ CsPos(h, CsComE(V)) = q
    BY <2>14, <2>13, <2>2, <1>0, CsPosLem, CsSets2, CsRange
  <2>16. q < sb BY <2>13, <2>2, <2>14 DEF CsBegE, CsComE
  <2>18. p <= q
    <3>1. h[p].txnid \in CommittedTxns(h) BY <2>12, <2>15 DEF CsWrE
    <3>2. p \in 1..Len(h) BY <2>2, <2>12, <1>0
    <3>3. p <= CsPos(h, CsComE(h[p].txnid)) BY <3>1, <3>2, <1>0, CsHistFacts
    <3>4. QED BY <3>3, <2>12, <2>15 DEF CsWrE
  <2>19. CsPos(h, CsBegE(V)) < q BY <2>15, <1>0, CsHistFacts
  <2>20. ASSUME NEW w \in CommittedTxns(h), key \in CsKW(h, w), CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(w))
         PROVE w \in NW
    <3> DEFINE TW(e) == e.op = "write" /\ e.key = key
               W == SelectSeq(h, TW)
               idx == CHOOSE i \in 1..Len(W) : W[i] = [op |-> "write", txnid |-> (CHOOSE ver \in RV : TRUE), key |-> key]
               j == CsPos(W, CsWrE(w, key))
    <3>1. CsWrE(w, key) \in Range(h) BY <2>20, <1>0, CsSets2
    <3>2. PICK pw \in 1..Len(h) : h[pw] = CsWrE(w, key) BY <3>1, <1>0, CsRange
    <3>3. CsComE(w) \in Range(h) /\ w \in TxnId /\ w \notin AbortedTxns(h) BY <1>3
    <3>4. CsPos(h, CsComE(w)) \in 1..Len(h) BY <3>3, <1>0, CsPosLem
    <3>5. w # V BY <2>20, <2>15, <2>16, <2>1, <2>2, <2>13, <3>4, <1>0
    <3>6. V \notin AbortedTxns(h) BY <2>15, <1>3
    <3>7. key \in CsKW(h, V) BY <2>12, <2>2, <1>0, CsSets2, CsRange
    <3>8. \/ V \in CommittedTxns(h) /\ CsPos(h, CsComE(V)) < CsPos(h, CsBegE(w))
          \/ w \in CommittedTxns(h) /\ CsPos(h, CsComE(w)) < CsPos(h, CsBegE(V))
      BY <3>3, <3>5, <3>6, <3>7, <2>20, <1>0 DEF CsF0
    <3>9. CsBegE(V) \in Range(h) /\ CsBegE(w) \in Range(h) BY <2>15, <3>3, <1>0, CsHistFacts, CsSets
    <3>10. CsPos(h, CsBegE(V)) \in 1..Len(h) /\ CsPos(h, CsBegE(w)) \in 1..Len(h) BY <3>9, <1>0, CsPosLem
    <3>11. CsPos(h, CsComE(V)) < CsPos(h, CsBegE(w)) BY <2>20, <3>8, <3>10, <3>4, <2>15, <2>16, <2>19, <2>1, <2>2, <2>13, <1>0
    <3>12. CsPos(h, CsBegE(w)) <= pw
      <4>1. CsPos(h, CsBegE(h[pw].txnid)) <= pw BY <3>2, <1>0, CsHistFacts
      <4>2. QED BY <4>1, <3>2 DEF CsWrE
    <3>13. p < pw BY <3>11, <3>12, <2>18, <2>15, <3>10, <2>12, <2>13, <3>2, <2>2
    <3>14. /\ W \in Seq(CsEv)
           /\ \A x : x \in Range(W) <=> x \in Range(h) /\ TW(x)
           /\ CsInj(W)
           /\ \A x, y \in Range(W) : CsPos(W, x) < CsPos(W, y) <=> CsPos(h, x) < CsPos(h, y)
      BY TP!Isa, <1>0, CsSelW
    <3>15. CsWrE(V, key) \in Range(W) /\ CsWrE(w, key) \in Range(W)
      BY <3>14, <3>1, <2>12, <2>2, <1>0, CsRange DEF CsWrE
    <3>16. (CHOOSE ver \in RV : TRUE) = V BY <2>4
    <3>17. idx = CsPos(W, CsWrE(V, key)) BY TP!Zenon, <3>16 DEF CsPos, CsWrE
    <3>18. CsPos(h, CsWrE(V, key)) = p /\ CsPos(h, CsWrE(w, key)) = pw
      BY <2>12, <3>2, <2>2, <1>0, CsPosLem
    <3>19. idx < j BY <3>13, <3>14, <3>15, <3>17, <3>18
    <3>20. j \in 1..Len(W) /\ W[j] = CsWrE(w, key) /\ idx \in 1..Len(W)
      BY <3>14, <3>15, <3>17, CsPosLem
    <3>21. CsWrE(w, key) \in Range(SubSeq(W, idx + 1, Len(W)))
      <4>1. SubSeq(W, idx + 1, Len(W))[j - idx] = W[j] /\ j - idx \in 1..Len(SubSeq(W, idx + 1, Len(W)))
        BY <3>14, <3>19, <3>20, TP!SMTT("r20")
      <4>2. SubSeq(W, idx + 1, Len(W)) \in Seq(CsEv) BY <3>14, <3>20, TP!SMTT("r20")
      <4>3. QED BY <4>1, <4>2, <3>20, CsRange
    <3>22. NW = {x.txnid : x \in Range(SubSeq(W, idx + 1, Len(W)))}
      BY DEF VersionIDsOfKeyNewerThanReadByTxn
    <3>23. QED BY <3>21, <3>22 DEF CsWrE
  <2>21. QED BY <2>11, <2>20
<1>7. QED BY <1>5, <1>6

LEMMA CsReadPres == ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key, Read(txn, key) PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           hx == holdingXLocks
           wx == waitingForXLock
           ic == inConflict
           oc == outConflict
           sr == holdingSIREADlocks
           RV == VersionThatWouldBeReadBy(txn, key)
           NW == VersionIDsOfKeyNewerThanReadByTxn(txn, key)
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsF2(h, ic, oc)
  BY CsInvUnfold DEF CsInvS
<1>1. txn \in ActiveTxns(h) /\ key \notin CsKR(h, txn) /\ RV # {}
  BY DEF Read, StartedAndCanDoPublicOperation, CsKR
<1>2. /\ RV \subseteq TxnId
      /\ \A w \in CommittedTxns(h) : key \in CsKW(h, w) /\ CsPos(h, CsBegE(txn)) < CsPos(h, CsComE(w)) => w \in NW
  BY <1>1, CsVersionFacts
<1>3. txn \notin CommittedTxns(h) BY <1>1, CsSets
<1>4. CASE \E x \in NW : x \in CommittedTxns(h) /\ oc[x]
  <2>1. internalAbort(txn, "in attempted read, to preserve serializability") BY <1>4 DEF Read
  <2>2. QED BY <2>1, <1>1, CsInternalAbortPres
<1>5. CASE ~\E x \in NW : x \in CommittedTxns(h) /\ oc[x]
  <2> DEFINE v == CHOOSE ver \in RV : TRUE
             NIC == NW \cup {t \in (TxnId \ {txn}) : key \in hx[t]}
             ic2 == [t \in TxnId |-> IF t \in NIC THEN TRUE ELSE ic[t]]
             cond == \/ NW /= {}
                     \/ \E xo \in (TxnId \ {txn}) : key \in hx[xo]
             oc2 == IF cond THEN [oc EXCEPT ![txn] = TRUE] ELSE oc
  <2>1. /\ history' = Append(h, [op |-> "read", txnid |-> txn, key |-> key, ver |-> v])
        /\ holdingXLocks' = hx /\ waitingForXLock' = wx
        /\ holdingSIREADlocks' = [sr EXCEPT ![txn] = @ \union {key}]
        /\ inConflict' = ic2
        /\ outConflict' = oc2
    BY <1>5 DEF Read
  <2>2. v \in TxnId BY <1>1, <1>2
  <2>3. \A u \in CommittedTxns(h) : hx[u] = {} /\ u \in TxnId
    <3> SUFFICES ASSUME NEW u \in CommittedTxns(h) PROVE hx[u] = {} /\ u \in TxnId OBVIOUS
    <3>1. u \in TxnId /\ u \notin ActiveTxns(h) BY <1>0, CsSets, CsSets2
    <3>2. QED BY <3>1, <1>0 DEF CsLX
  <2>4. CsInv(Append(h, CsRdE(txn, key, v)), hx, wx, ic2, oc2, [sr EXCEPT ![txn] = sr[txn] \cup {key}])
    <3>1. ic2 \in [TxnId -> BOOLEAN] /\ oc2 \in [TxnId -> BOOLEAN] BY <1>0
    <3>2. \A u \in TxnId : ic[u] => ic2[u] BY <1>0
    <3>3. \A u \in TxnId : oc[u] => oc2[u] BY <1>0
    <3>4. \A u \in CommittedTxns(h) : ~(ic2[u] /\ oc2[u])
      <4> SUFFICES ASSUME NEW u \in CommittedTxns(h) PROVE ~(ic2[u] /\ oc2[u]) OBVIOUS
      <4>1. u \in TxnId /\ u # txn /\ hx[u] = {} BY <2>3, <1>3
      <4>2. oc2[u] = oc[u] BY <4>1, <1>0
      <4>3. ic2[u] => (ic[u] \/ u \in NW) BY <4>1, <1>0
      <4>4. ~(ic[u] /\ oc[u]) BY <1>0 DEF CsF2
      <4>5. u \in NW => ~oc[u] BY <1>5
      <4>6. QED BY <4>2, <4>3, <4>4, <4>5
    <3>5. \A u \in TxnId \ {txn} : key \in hx[u] => ic2[u] BY <1>0
    <3>6. \A u \in NW \cap TxnId : ic2[u] BY <1>0
    <3>7. (NW # {} \/ \E u \in TxnId \ {txn} : key \in hx[u]) => oc2[txn] BY <1>0, <1>1, CsSets2, CsSets
    <3>8. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <2>2, <1>1, <1>2, CsReadStep DEF CsInvS
  <2>5. QED BY <2>1, <2>4 DEF CsInvS, CsRdE
<1>6. QED BY <1>4, <1>5

LEMMA CsFCWFact == ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         WritersCommittedToKeySinceTxnBegan(txn, key) = {}
  PROVE \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn))
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           sb == StartTime(h, txn)
           hS == SubSeq(h, sb, Len(h))
<1>0. h \in Seq(CsEv) /\ CsHist(h) /\ CsInj(h) BY CsInvUnfold DEF CsInvS, CsHist
<1>1. txn \in ActiveOrFinalizedTxns(h) BY CsSets
<1>2. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>3. sb = CsPos(h, CsBegE(txn)) BY DEF StartTime, CsPos, CsBegE
<1>4. sb \in 1..Len(h) /\ h[sb] = CsBegE(txn) BY <1>0, <1>2, <1>3, CsPosLem
<1>5. hS \in Seq(CsEv) /\ Len(hS) = Len(h) - sb + 1 /\ \A i \in 1..(Len(h) - sb + 1) : hS[i] = h[sb + i - 1]
  BY <1>0, <1>4, TP!SMTT("r10")
<1>6. SUFFICES ASSUME NEW c \in CommittedTxns(h), key \in CsKW(h, c),
                      ~(CsPos(h, CsComE(c)) < CsPos(h, CsBegE(txn)))
               PROVE FALSE
  OBVIOUS
<1>7. CsComE(c) \in Range(h) BY <1>6, <1>0, CsSets2
<1>8. CsPos(h, CsComE(c)) \in 1..Len(h) /\ h[CsPos(h, CsComE(c))] = CsComE(c) BY <1>7, <1>0, CsPosLem
<1>9. CsPos(h, CsComE(c)) # sb BY <1>8, <1>4 DEF CsComE, CsBegE
<1>10. sb < CsPos(h, CsComE(c)) BY <1>6, <1>3, <1>4, <1>8, <1>9, <1>0
<1>11. CsComE(c) \in Range(hS)
  <2> DEFINE i == CsPos(h, CsComE(c)) - sb + 1
  <2>1. i \in 1..(Len(h) - sb + 1) BY <1>10, <1>8, <1>4, <1>0
  <2>2. hS[i] = CsComE(c) BY <2>1, <1>5, <1>8, <1>4, <1>0
  <2>3. QED BY <2>1, <2>2, <1>5, CsRange
<1>12. c \in CommittedTxns(hS) BY <1>11, CsSets DEF CsComE
<1>13. c \in WritersCommittedToKeySinceTxnBegan(txn, key)
  BY <1>12, <1>6 DEF WritersCommittedToKeySinceTxnBegan, CsKW
<1>14. QED BY <1>13

\* ---------------------------------------------------------------------------
\* Commit: the sequence of forced aborts.
\* ---------------------------------------------------------------------------
CsAbDef(g, R) == IF R = {} THEN << >>
                 ELSE <<[op |-> "abort", txnid |-> CHOOSE t \in R : TRUE, reason |-> "forced by First Committer Wins"]>>
                        \o g[R \ {CHOOSE t \in R : TRUE}]
CsAbFn(L) == CHOOSE g : g = [R \in SUBSET L |-> CsAbDef(g, R)]

LEMMA CsAbSeqProps == ASSUME NEW L, FST!IsFiniteSet(L), L \subseteq TxnId
  PROVE /\ CsAbFn(L)[L] \in Seq(CsEv)
        /\ Range(CsAbFn(L)[L]) = {CsAbE(t, "forced by First Committer Wins") : t \in L}
        /\ CsInj(CsAbFn(L)[L])
<1> USE TP!SMTT("r30")
<1> DEFINE S == SUBSET L
           R == FST!StrictSubsetOrdering(L)
           Def(g, X) == CsAbDef(g, X)
           f == CsAbFn(L)
           r == "forced by First Committer Wins"
<1>1. FST!IsWellFoundedOn(R, S)
  BY FST!FS_StrictSubsetOrderingWellFounded, FST!FS_FiniteSubsetsOfFinite
<1>2. FST!WFDefOn(R, S, Def)
  <2> SUFFICES ASSUME NEW g, NEW hh, NEW X \in S,
                      \A Y \in FST!SetLessThan(X, R, S) : g[Y] = hh[Y]
               PROVE Def(g, X) = Def(hh, X)
    BY DEF FST!WFDefOn
  <2>1. CASE X = {} BY <2>1 DEF CsAbDef
  <2>2. CASE X # {}
    <3> DEFINE t0 == CHOOSE t \in X : TRUE
    <3>1. t0 \in X BY <2>2
    <3>2. X \ {t0} \in FST!SetLessThan(X, R, S)
      BY <3>1 DEF FST!SetLessThan, FST!StrictSubsetOrdering
    <3>3. g[X \ {t0}] = hh[X \ {t0}] BY <3>2
    <3>4. QED BY <3>3, <2>2 DEF CsAbDef
  <2>3. QED BY <2>1, <2>2
<1>3. FST!OpDefinesFcn(f, S, Def) BY DEF FST!OpDefinesFcn, CsAbFn
<1>4. FST!WFInductiveDefines(f, S, Def) BY <1>1, <1>2, <1>3, FST!WFInductiveDef, TP!Zenon
<1>5. \A X \in S : f[X] = CsAbDef(f, X) BY <1>4 DEF FST!WFInductiveDefines
<1> DEFINE P(X) == /\ f[X] \in Seq(CsEv)
                   /\ Range(f[X]) = {CsAbE(t, r) : t \in X}
                   /\ CsInj(f[X])
<1>6. ASSUME NEW T \in SUBSET L, \A U \in (SUBSET T) \ {T} : P(U) PROVE P(T)
  <2>1. CASE T = {}
    <3>1. f[T] = << >> BY <2>1, <1>5 DEF CsAbDef
    <3>2. QED BY <3>1, <2>1 DEF Range, CsInj
  <2>2. CASE T # {}
    <3> DEFINE t0 == CHOOSE t \in T : TRUE
               U == T \ {t0}
               a0 == CsAbE(t0, r)
    <3>1. t0 \in T /\ t0 \in TxnId BY <2>2
    <3>2. U \in (SUBSET T) \ {T} BY <3>1
    <3>3. P(U) BY <3>2, <1>6
    <3>4. f[T] = <<a0>> \o f[U] BY <2>2, <1>5, TP!Zenon DEF CsAbDef, CsAbE
    <3>5. a0 \in CsEv BY <3>1, CsEvMem
    <3>6. a0 \notin Range(f[U]) BY <3>3 DEF CsAbE
    <3>7. <<a0>> \o f[U] \in Seq(CsEv) /\ Len(<<a0>> \o f[U]) = Len(f[U]) + 1
          /\ (<<a0>> \o f[U])[1] = a0
          /\ \A i \in 1..Len(f[U]) : (<<a0>> \o f[U])[i + 1] = f[U][i]
      BY <3>3, <3>5, TP!SMTT("r10")
    <3>8. Range(<<a0>> \o f[U]) = {a0} \cup Range(f[U])
      BY <3>3, <3>7, TP!SMTT("r20") DEF Range
    <3>9. Range(<<a0>> \o f[U]) = {CsAbE(t, r) : t \in T} BY <3>8, <3>3, <3>1
    <3>10. CsInj(<<a0>> \o f[U])
      <4> SUFFICES ASSUME NEW i \in 1..Len(<<a0>> \o f[U]), NEW j \in 1..Len(<<a0>> \o f[U]),
                          (<<a0>> \o f[U])[i] = (<<a0>> \o f[U])[j]
                   PROVE i = j
        BY DEF CsInj
      <4>1. CASE i = 1 /\ j = 1 BY <4>1
      <4>2. CASE i = 1 /\ j > 1
        <5>1. f[U][j - 1] \in Range(f[U]) BY <4>2, <3>7, <3>3, CsRange
        <5>2. QED BY <5>1, <4>2, <3>7, <3>6, <3>3
      <4>3. CASE i > 1 /\ j = 1
        <5>1. f[U][i - 1] \in Range(f[U]) BY <4>3, <3>7, <3>3, CsRange
        <5>2. QED BY <5>1, <4>3, <3>7, <3>6, <3>3
      <4>4. CASE i > 1 /\ j > 1
        <5>1. f[U][i - 1] = f[U][j - 1] BY <4>4, <3>7, <3>3
        <5>2. QED BY <5>1, <4>4, <3>7, <3>3 DEF CsInj
      <4>5. QED BY <4>1, <4>2, <4>3, <4>4, <3>7, <3>3
    <3>11. QED BY <3>4, <3>7, <3>9, <3>10
  <2>3. QED BY <2>1, <2>2
<1> HIDE DEF P
<1>7. P(L) BY <1>6, FST!FS_WFInduction, TP!IsaM("blast")
<1>8. QED BY <1>7 DEF P

\* Appending a block of aborts of distinct active transactions.
LEMMA CsConcatAbortsHist == ASSUME NEW h1, CsHist(h1), NEW A \in Seq(CsEv), CsInj(A),
         \A j \in 1..Len(A) : A[j].op = "abort" /\ A[j].txnid \in ActiveTxns(h1),
         \A i, j \in 1..Len(A) : A[i].txnid = A[j].txnid => i = j
  PROVE /\ CsHist(h1 \o A)
        /\ \A x \in Range(h1) : CsPos(h1 \o A, x) = CsPos(h1, x)
        /\ Range(h1 \o A) = Range(h1) \cup Range(A)
<1> USE TP!SMTT("r30")
<1> DEFINE h2 == h1 \o A
<1>0. h1 \in Seq(CsEv) /\ CsInj(h1) /\ CsBegFirst(h1) /\ CsTermLast(h1) BY DEF CsHist
<1>1. /\ h2 \in Seq(CsEv)
      /\ Len(h2) = Len(h1) + Len(A)
      /\ \A i \in 1..Len(h1) : h2[i] = h1[i]
      /\ \A i \in 1..Len(A) : h2[Len(h1) + i] = A[i]
  BY <1>0, TP!SMTT("r10")
<1>2. Range(h2) = Range(h1) \cup Range(A)
  BY <1>0, <1>1, TP!SMTT("r20") DEF Range
<1>3. \A j \in 1..Len(A) : A[j] \notin Range(h1)
  <2> SUFFICES ASSUME NEW j \in 1..Len(A), A[j] \in Range(h1) PROVE FALSE OBVIOUS
  <2>1. A[j].txnid \in AbortedTxns(h1) BY CsSets
  <2>2. QED BY <2>1, CsSets
<1>4. \A j \in 1..Len(A) : CsBegE(A[j].txnid) \in Range(h1) BY <1>0, CsHistFacts, CsSets DEF CsHist
<1>5. CsInj(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2), h2[i] = h2[j] PROVE i = j
    BY DEF CsInj
  <2>1. CASE i <= Len(h1) /\ j <= Len(h1) BY <2>1, <1>0, <1>1 DEF CsInj
  <2>2. CASE i <= Len(h1) /\ j > Len(h1)
    <3>1. h1[i] \in Range(h1) BY <2>2, <1>0, CsRange
    <3>2. QED BY <3>1, <2>2, <1>1, <1>3, <1>0
  <2>3. CASE i > Len(h1) /\ j <= Len(h1)
    <3>1. h1[j] \in Range(h1) BY <2>3, <1>0, CsRange
    <3>2. QED BY <3>1, <2>3, <1>1, <1>3, <1>0
  <2>4. CASE i > Len(h1) /\ j > Len(h1)
    <3>1. A[i - Len(h1)] = A[j - Len(h1)] BY <2>4, <1>1, <1>0
    <3>2. QED BY <3>1, <2>4, <1>1, <1>0 DEF CsInj
  <2>5. QED BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>1
<1>6. CsBegFirst(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2) PROVE \E j \in 1..i : h2[j] = CsBegE(h2[i].txnid)
    BY DEF CsBegFirst
  <2>1. CASE i <= Len(h1)
    <3>1. PICK j \in 1..i : h1[j] = CsBegE(h1[i].txnid) BY <2>1, <1>0, <1>1 DEF CsBegFirst
    <3>2. QED BY <3>1, <2>1, <1>0, <1>1
  <2>2. CASE i > Len(h1)
    <3>1. h2[i] = A[i - Len(h1)] /\ i - Len(h1) \in 1..Len(A) BY <2>2, <1>1, <1>0
    <3>2. PICK j \in 1..Len(h1) : h1[j] = CsBegE(A[i - Len(h1)].txnid) BY <3>1, <1>4, <1>0, CsRange
    <3>3. QED BY <3>1, <3>2, <2>2, <1>1, <1>0
  <2>3. QED BY <2>1, <2>2, <1>0, <1>1
<1>7. CsTermLast(h2)
  <2> SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2),
                      h2[i].op \in {"commit", "abort"}, h2[j].txnid = h2[i].txnid
               PROVE j <= i
    BY DEF CsTermLast
  <2>1. CASE i <= Len(h1) /\ j <= Len(h1) BY <2>1, <1>0, <1>1 DEF CsTermLast
  <2>2. CASE i <= Len(h1) /\ j > Len(h1)
    <3>1. h2[j] = A[j - Len(h1)] /\ j - Len(h1) \in 1..Len(A) BY <2>2, <1>1, <1>0
    <3>2. A[j - Len(h1)].txnid \in ActiveTxns(h1) BY <3>1
    <3>3. h1[i] \in Range(h1) /\ h1[i].txnid = A[j - Len(h1)].txnid /\ h1[i].op \in {"commit", "abort"}
      BY <3>1, <2>2, <1>1, <1>0, CsRange
    <3>4. QED BY <3>2, <3>3, CsSets
  <2>3. CASE i > Len(h1) /\ j <= Len(h1) BY <2>3, <1>0, <1>1
  <2>4. CASE i > Len(h1) /\ j > Len(h1)
    <3>1. h2[i] = A[i - Len(h1)] /\ h2[j] = A[j - Len(h1)]
          /\ i - Len(h1) \in 1..Len(A) /\ j - Len(h1) \in 1..Len(A)
      BY <2>4, <1>1, <1>0
    <3>2. i - Len(h1) = j - Len(h1) BY <3>1
    <3>3. QED BY <3>2, <2>4, <1>1, <1>0
  <2>5. QED BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>1
<1>8. CsHist(h2) BY <1>1, <1>5, <1>6, <1>7 DEF CsHist
<1>9. \A x \in Range(h1) : CsPos(h2, x) = CsPos(h1, x)
  BY <1>0, <1>1, <1>5, CsExtPos
<1>10. QED BY <1>2, <1>8, <1>9

LEMMA CsAOFFinite == ASSUME NEW h \in Seq(CsEv) PROVE FST!IsFiniteSet(ActiveOrFinalizedTxns(h))
<1> USE TP!SMTT("r30")
<1> DEFINE F(i) == h[i]
           G(e) == e.txnid
<1>1. FST!IsFiniteSet(1..Len(h)) BY FST!FS_Interval
<1>2. FST!IsFiniteSet({F(i) : i \in 1..Len(h)}) BY <1>1, FST!FS_Image, TP!Isa
<1>3. Range(h) = {F(i) : i \in 1..Len(h)} BY CsRange, TP!SMTT("r10")
<1>3a. FST!IsFiniteSet(Range(h)) BY <1>2, <1>3, TP!Zenon
<1>4. FST!IsFiniteSet({G(e) : e \in Range(h)}) BY <1>3a, FST!FS_Image, TP!Isa
<1>5. QED BY <1>4 DEF ActiveOrFinalizedTxns

\* Commit step (non-aborting branch).
LEMMA CsCommitStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW txn \in ActiveTxns(h), wx[txn] = NoLock, ~(ic[txn] /\ oc[txn]),
         NEW L, L = {b \in TxnId : wx[b] \in hx[txn]},
         NEW A \in Seq(CsEv), Range(A) = {CsAbE(t, "forced by First Committer Wins") : t \in L}, CsInj(A)
  PROVE CsInv(Append(h, CsComE(txn)) \o A,
              [t \in TxnId |-> IF t \in {txn} \cup L THEN {} ELSE hx[t]],
              [t \in TxnId |-> IF t \in L THEN NoLock ELSE wx[t]],
              [t \in TxnId |-> IF t \in L THEN FALSE ELSE ic[t]],
              [t \in TxnId |-> IF t \in L THEN FALSE ELSE oc[t]],
              [t \in TxnId |-> IF t \in L THEN {} ELSE sr[t]])
<1> USE TP!SMTT("r30")
<1> DEFINE c == CsComE(txn)
           h1 == Append(h, c)
           h2 == h1 \o A
           r == "forced by First Committer Wins"
           hx2 == [t \in TxnId |-> IF t \in {txn} \cup L THEN {} ELSE hx[t]]
           wx2 == [t \in TxnId |-> IF t \in L THEN NoLock ELSE wx[t]]
           ic2 == [t \in TxnId |-> IF t \in L THEN FALSE ELSE ic[t]]
           oc2 == [t \in TxnId |-> IF t \in L THEN FALSE ELSE oc[t]]
           sr2 == [t \in TxnId |-> IF t \in L THEN {} ELSE sr[t]]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. txn \in TxnId /\ txn \in ActiveOrFinalizedTxns(h) /\ txn \notin CommittedTxns(h) /\ txn \notin AbortedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. NoLock \notin Key BY CsNoLock
<1>3. L \subseteq ActiveTxns(h) /\ txn \notin L /\ L \subseteq TxnId
  BY <1>0, <1>1, <1>2 DEF CsLW
<1>4. c \in CsEv /\ c.txnid = txn /\ c.op = "commit" /\ c \notin Range(h)
  BY <1>1, <1>0, CsEvMem, CsSets2 DEF CsComE
<1>5. CsBegE(txn) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>6. /\ CsHist(h1)
      /\ \A x \in Range(h) : CsPos(h1, x) = CsPos(h, x)
      /\ CsPos(h1, c) = Len(h) + 1
  BY <1>0, <1>1, <1>4, <1>5, CsAppHist
<1>7. Range(h1) = Range(h) \cup {c} BY <1>0, <1>4, CsAppend
<1>8. \A u : u \in ActiveTxns(h1) <=> (u \in ActiveTxns(h) /\ u # txn)
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h1) <=> (u \in ActiveOrFinalizedTxns(h) \/ c.txnid = u)
        /\ \A u : u \in CommittedTxns(h1) <=> (u \in CommittedTxns(h) \/ (c.op = "commit" /\ c.txnid = u))
        /\ \A u : u \in AbortedTxns(h1) <=> (u \in AbortedTxns(h) \/ (c.op = "abort" /\ c.txnid = u))
    BY TP!Zenon, <1>7, CsAppSets
  <2>2. QED BY <2>1, <1>4, <1>1, CsSets
<1>9. \A j \in 1..Len(A) : A[j] \in Range(A) BY CsRange
<1>10. \A j \in 1..Len(A) : \E t \in L : A[j] = CsAbE(t, r) BY <1>9
<1>11. \A j \in 1..Len(A) : A[j].op = "abort" /\ A[j].txnid \in ActiveTxns(h1)
  BY <1>10, <1>8, <1>3 DEF CsAbE
<1>12. \A i, j \in 1..Len(A) : A[i].txnid = A[j].txnid => i = j
  <2> SUFFICES ASSUME NEW i \in 1..Len(A), NEW j \in 1..Len(A), A[i].txnid = A[j].txnid PROVE i = j
    OBVIOUS
  <2>1. A[i] = A[j] BY <1>10 DEF CsAbE
  <2>2. QED BY <2>1 DEF CsInj
<1>13. /\ CsHist(h2)
       /\ \A x \in Range(h1) : CsPos(h2, x) = CsPos(h1, x)
       /\ Range(h2) = Range(h1) \cup Range(A)
  BY <1>6, <1>11, <1>12, CsConcatAbortsHist
<1>14. /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
       /\ CsPos(h2, c) = Len(h) + 1
  BY <1>6, <1>7, <1>13
<1>15. Range(h2) = Range(h) \cup ({c} \cup Range(A)) BY <1>7, <1>13
<1>16. /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ u = txn)
       /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u \in L)
       /\ \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # txn /\ u \notin L)
       /\ \A u : CsKW(h2, u) = CsKW(h, u)
       /\ \A u : CsKR(h2, u) = CsKR(h, u)
  <2>1. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ \E e \in {c} \cup Range(A) : e.txnid = u)
        /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ \E e \in {c} \cup Range(A) : e.op = "commit" /\ e.txnid = u)
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ \E e \in {c} \cup Range(A) : e.op = "abort" /\ e.txnid = u)
        /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ \E e \in {c} \cup Range(A) : e.txnid = u /\ e.op = o /\ e.key = k)
    BY <1>15, CsExtSets
  <2>2. \A e \in Range(A) : e.op = "abort" /\ e.txnid \in L BY DEF CsAbE
  <2>3. \A t \in L : CsAbE(t, r) \in Range(A) /\ CsAbE(t, r).op = "abort" /\ CsAbE(t, r).txnid = t BY DEF CsAbE
  <2>4. \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ u = txn) BY <2>1, <2>2, <1>4
  <2>5. \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u \in L) BY <2>1, <2>2, <2>3, <1>4
  <2>6. \A u : u \in ActiveOrFinalizedTxns(h2) <=> u \in ActiveOrFinalizedTxns(h) BY <2>1, <2>2, <1>4, <1>1, <1>3, CsSets
  <2>7. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # txn /\ u \notin L)
    BY <2>4, <2>5, <2>6, CsSets
  <2>8. \A u : CsKW(h2, u) = CsKW(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
      BY <2>1, <2>2, <1>4
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKW
  <2>9. \A u : CsKR(h2, u) = CsKR(h, u)
    <3> SUFFICES ASSUME NEW u PROVE CsKR(h2, u) = CsKR(h, u) OBVIOUS
    <3>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "read") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "read")
      BY <2>1, <2>2, <1>4
    <3>2. QED BY TP!Zenon, <3>1 DEF CsKR
  <2>10. QED BY <2>4, <2>5, <2>7, <2>8, <2>9
<1>17. \A u \in ActiveOrFinalizedTxns(h) : CsBegE(u) \in Range(h)
  BY <1>0, CsHistFacts
<1>18. \A cc \in CommittedTxns(h) : CsComE(cc) \in Range(h) BY <1>0, CsSets2
<1>19. \A u, k : k \in CsKW(h, u) \/ k \in CsKR(h, u) => u \in ActiveOrFinalizedTxns(h)
  BY CsSets DEF CsKW, CsKR
<1>20. CsLX(h2, hx2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE hx2[u] = IF u \in ActiveTxns(h2) THEN CsKW(h2, u) ELSE {}
    BY DEF CsLX
  <2>1. hx[u] = IF u \in ActiveTxns(h) THEN CsKW(h, u) ELSE {} BY <1>0 DEF CsLX
  <2>2. QED BY <2>1, <1>16
<1>21. CsLW(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, wx2[u] # NoLock PROVE u \in ActiveTxns(h2)
    BY DEF CsLW
  <2>1. u \notin L /\ wx[u] # NoLock BY <1>0
  <2>2. u \in ActiveTxns(h) /\ u # txn BY <2>1, <1>0 DEF CsLW
  <2>3. QED BY <2>1, <2>2, <1>16
<1>22. CsLS(h2, sr2)
  <2> SUFFICES ASSUME NEW u \in TxnId PROVE sr2[u] = IF u \in AbortedTxns(h2) THEN {} ELSE CsKR(h2, u)
    BY DEF CsLS
  <2>1. sr[u] = IF u \in AbortedTxns(h) THEN {} ELSE CsKR(h, u) BY <1>0 DEF CsLS
  <2>2. QED BY <2>1, <1>16
<1>23. CsLF(h2, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW cc \in CommittedTxns(h2),
                      wx2[u] # NoLock, wx2[u] \in CsKW(h2, cc)
               PROVE CsPos(h2, CsComE(cc)) < CsPos(h2, CsBegE(u))
    BY DEF CsLF
  <2>1. u \notin L /\ wx2[u] = wx[u] /\ wx[u] # NoLock BY <1>0
  <2>2. wx[u] \in CsKW(h, cc) BY <2>1, <1>16
  <2>3. cc # txn
    <3>1. CsKW(h, txn) = hx[txn] BY <1>0, <1>1 DEF CsLX
    <3>2. QED BY <3>1, <2>1, <2>2, <1>0
  <2>4. cc \in CommittedTxns(h) BY <2>3, <1>16
  <2>5. CsPos(h, CsComE(cc)) < CsPos(h, CsBegE(u)) BY <2>1, <2>2, <2>4, <1>0 DEF CsLF
  <2>6. u \in ActiveTxns(h) BY <2>1, <1>0 DEF CsLW
  <2>7. CsComE(cc) \in Range(h) /\ CsBegE(u) \in Range(h) BY <2>4, <2>6, <1>17, <1>18, CsSets
  <2>8. QED BY <2>5, <2>7, <1>14
<1>24. CsF0(h2)
  <2> SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY DEF CsF0
  <2>1. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
    BY <1>16
  <2>2. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
        \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    BY <2>1, <1>0 DEF CsF0
  <2>3. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h) BY <2>1, <1>17, <1>19
  <2>4. QED BY <2>2, <2>3, <1>18, <1>14, <1>16
<1>25. CsF1(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW rr \in TxnId, NEW w \in TxnId, NEW k \in Key,
                      rr # w, rr \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                      k \in CsKR(h2, rr), k \in CsKW(h2, w),
                      rr \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(rr)),
                      w \in CommittedTxns(h2) => CsPos(h2, CsBegE(rr)) < CsPos(h2, CsComE(w))
               PROVE oc2[rr] /\ ic2[w]
    BY DEF CsF1
  <2>1. rr \notin AbortedTxns(h) /\ w \notin AbortedTxns(h) /\ k \in CsKR(h, rr) /\ k \in CsKW(h, w)
        /\ rr \notin L /\ w \notin L
    BY <1>16
  <2>2. CsBegE(rr) \in Range(h) /\ CsBegE(w) \in Range(h) BY <2>1, <1>17, <1>19
  <2>3. /\ rr \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(rr))
        /\ w \in CommittedTxns(h) => CsPos(h, CsBegE(rr)) < CsPos(h, CsComE(w))
    BY <2>2, <1>18, <1>14, <1>16
  <2>4. oc[rr] /\ ic[w] BY <2>1, <2>3, <1>0 DEF CsF1
  <2>5. QED BY <2>4, <2>1, <1>0
<1>26. CsF2(h2, ic2, oc2)
  <2> SUFFICES ASSUME NEW u \in CommittedTxns(h2) PROVE ~(ic2[u] /\ oc2[u])
    BY DEF CsF2
  <2>1. u \in CommittedTxns(h) \/ u = txn BY <1>16
  <2>2. u \in TxnId /\ u \notin L BY <2>1, <1>1, <1>3, <1>0, CsSets, CsSets2
  <2>3. QED BY <2>1, <2>2, <1>0 DEF CsF2
<1>27. CsDL(hx2, wx2)
  <2> SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {} PROVE \E u \in S : \A v \in S : wx2[u] \notin hx2[v]
    BY DEF CsDL
  <2>1. PICK u \in S : \A v \in S : wx[u] \notin hx[v] BY <1>0 DEF CsDL
  <2>2. QED BY <2>1, <1>0, <1>2
<1>28. /\ hx2 \in [TxnId -> SUBSET Key] /\ wx2 \in [TxnId -> Key \cup {NoLock}]
       /\ ic2 \in [TxnId -> BOOLEAN] /\ oc2 \in [TxnId -> BOOLEAN] /\ sr2 \in [TxnId -> SUBSET Key]
  BY <1>0
<1>29. QED BY <1>13, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, CsInvFold

LEMMA CsCommitPres == ASSUME CsInvS, NEW txn \in TxnId, Commit(txn) PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           hx == holdingXLocks
           wx == waitingForXLock
           ic == inConflict
           oc == outConflict
           sr == holdingSIREADlocks
           L == {blockedTxn \in TxnId : wx[blockedTxn] \in hx[txn]}
           A == CsAbFn(L)[L]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ CsLW(h, wx)
  BY CsInvUnfold DEF CsInvS
<1>1. txn \in ActiveTxns(h) /\ wx[txn] = NoLock BY DEF Commit, StartedAndCanDoPublicOperation
<1>2. CASE inConflict[txn] /\ outConflict[txn]
  <2>1. internalAbort(txn, "in attempted commit, to preserve serializability") BY <1>2 DEF Commit
  <2>2. QED BY <2>1, <1>1, CsInternalAbortPres
<1>3. CASE ~(inConflict[txn] /\ outConflict[txn])
  <2>1. /\ history' = Append(h, [op |-> "commit", txnid |-> txn]) \o A
        /\ holdingXLocks' = [t \in TxnId |-> IF t \in {txn} \union L THEN {} ELSE hx[t]]
        /\ waitingForXLock' = [t \in TxnId |-> IF t \in L THEN NoLock ELSE wx[t]]
        /\ inConflict' = [t \in TxnId |-> IF t \in L THEN FALSE ELSE ic[t]]
        /\ outConflict' = [t \in TxnId |-> IF t \in L THEN FALSE ELSE oc[t]]
        /\ holdingSIREADlocks' = [t \in TxnId |-> IF t \in L THEN {} ELSE sr[t]]
    BY <1>3, TP!Zenon DEF Commit, KeysCurrentlyXLockedByActiveTxn, CsAbFn, CsAbDef
  <2>2. L \subseteq ActiveTxns(h) /\ L \subseteq TxnId
    <3>1. NoLock \notin Key BY CsNoLock
    <3>2. QED BY <3>1, <1>0 DEF CsLW
  <2>3. FST!IsFiniteSet(L)
    <3>1. FST!IsFiniteSet(ActiveOrFinalizedTxns(h)) BY <1>0, CsAOFFinite
    <3>2. L \subseteq ActiveOrFinalizedTxns(h) BY <2>2, CsSets
    <3>3. QED BY <3>1, <3>2, FST!FS_Subset
  <2>4. /\ A \in Seq(CsEv)
        /\ Range(A) = {CsAbE(t, "forced by First Committer Wins") : t \in L}
        /\ CsInj(A)
    BY <2>2, <2>3, CsAbSeqProps
  <2>5. CsInv(Append(h, CsComE(txn)) \o A,
              [t \in TxnId |-> IF t \in {txn} \cup L THEN {} ELSE hx[t]],
              [t \in TxnId |-> IF t \in L THEN NoLock ELSE wx[t]],
              [t \in TxnId |-> IF t \in L THEN FALSE ELSE ic[t]],
              [t \in TxnId |-> IF t \in L THEN FALSE ELSE oc[t]],
              [t \in TxnId |-> IF t \in L THEN {} ELSE sr[t]])
    BY <2>4, <1>1, <1>3, CsCommitStep DEF CsInvS
  <2>6. QED BY <2>1, <2>5 DEF CsInvS, CsComE
<1>4. QED BY <1>2, <1>3

\* ---------------------------------------------------------------------------
\* Deadlock detection: the recursive path search.
\* ---------------------------------------------------------------------------
CsXH(AT, hx) == [k \in Key |-> LET holder == {t \in AT : k \in hx[t]}
                               IN IF holder /= {} THEN CHOOSE t \in holder : TRUE ELSE NoLock]
CsEdges(AT, hx, wx, txn, key) ==
  {waitEdge \in AT \X AT : \E k \in Key : /\ [wx EXCEPT ![txn] = key][waitEdge[1]] = k
                                          /\ CsXH(AT, hx)[k] = waitEdge[2]}
CsNP(AT) == {path \in Seq(AT) : Len(path) > 0}
CsOut(E, p) == {candidateEdge \in E : candidateEdge[1] = p[Len(p)]}
CsEPDef(E, txn, g, p) == IF CsOut(E, p) = {} THEN {}
                         ELSE IF (CHOOSE se \in CsOut(E, p) : TRUE)[2] = txn THEN {p}
                         ELSE g[Append(p, (CHOOSE se \in CsOut(E, p) : TRUE)[2])]
CsEP(AT, E, txn) == CHOOSE g : g = [p \in CsNP(AT) |-> CsEPDef(E, txn, g, p)]
CsClosed(S, w, hx) == \A t \in S : \E u \in S : w[t] \in hx[u]

LEMMA CsPathLemma == ASSUME NEW AT, NEW hx, NEW wx, NEW txn, NEW key,
         AT \subseteq TxnId, txn \in AT, key \in Key,
         hx \in [TxnId -> SUBSET Key], wx \in [TxnId -> Key \cup {NoLock}],
         CsDL(hx, wx),
         \A k \in Key, t1, t2 \in TxnId : k \in hx[t1] /\ k \in hx[t2] => t1 = t2,
         \A t \in TxnId : hx[t] # {} => t \in AT
  PROVE /\ CsEP(AT, CsEdges(AT, hx, wx, txn, key), txn)[<<txn>>] = {} =>
              \A S \in SUBSET TxnId : txn \in S => ~CsClosed(S, [wx EXCEPT ![txn] = key], hx)
        /\ \A cp \in CsEP(AT, CsEdges(AT, hx, wx, txn, key), txn)[<<txn>>] :
              /\ cp \in Seq(AT)
              /\ \A S \in SUBSET TxnId : txn \in S /\ CsClosed(S, [wx EXCEPT ![txn] = key], hx) => Range(cp) \subseteq S
<1> USE TP!SMTT("r30")
<1> DEFINE E == CsEdges(AT, hx, wx, txn, key)
           EP == CsEP(AT, E, txn)
           PW == [wx EXCEPT ![txn] = key]
           NP == CsNP(AT)
           XH == CsXH(AT, hx)
           R == {qp \in NP \X NP : /\ qp[1][Len(qp[1])] # txn
                                   /\ \/ qp[2][Len(qp[2])] = txn
                                      \/ wx[qp[2][Len(qp[2])]] \in hx[qp[1][Len(qp[1])]]}
           Def(g, p) == CsEPDef(E, txn, g, p)
<1>1. NoLock \notin TxnId /\ NoLock \notin Key BY CsNoLock
<1>2. \A k \in Key : \A u \in TxnId : k \in hx[u] => XH[k] = u
  <2> SUFFICES ASSUME NEW k \in Key, NEW u \in TxnId, k \in hx[u] PROVE XH[k] = u OBVIOUS
  <2>1. u \in AT BY DEF CsXH
  <2>2. {t \in AT : k \in hx[t]} = {u} BY <2>1
  <2>3. QED BY <2>2 DEF CsXH
<1>3. \A k \in Key : XH[k] \in AT => k \in hx[XH[k]]
  <2> SUFFICES ASSUME NEW k \in Key, XH[k] \in AT PROVE k \in hx[XH[k]] OBVIOUS
  <2>1. {t \in AT : k \in hx[t]} # {} BY <1>1 DEF CsXH
  <2>2. QED BY <2>1 DEF CsXH
<1>4. \A e \in E : (e[1] \in AT /\ e[2] \in AT /\ PW[e[1]] \in hx[e[2]]) /\ (e[1] # txn => wx[e[1]] \in hx[e[2]])
  <2> SUFFICES ASSUME NEW e \in E PROVE (e[1] \in AT /\ e[2] \in AT /\ PW[e[1]] \in hx[e[2]]) /\ (e[1] # txn => wx[e[1]] \in hx[e[2]])
    OBVIOUS
  <2>1. e[1] \in AT /\ e[2] \in AT BY DEF CsEdges
  <2>2. PICK k \in Key : PW[e[1]] = k /\ XH[k] = e[2] BY DEF CsEdges
  <2>3. k \in hx[e[2]] BY <2>1, <2>2, <1>3
  <2>4. QED BY <2>1, <2>2, <2>3
<1>5. \A f \in AT, u \in TxnId : PW[f] \in hx[u] => <<f, u>> \in E
  <2> SUFFICES ASSUME NEW f \in AT, NEW u \in TxnId, PW[f] \in hx[u] PROVE <<f, u>> \in E OBVIOUS
  <2>1. PW[f] \in Key /\ u \in AT BY DEF CsXH
  <2>2. XH[PW[f]] = u BY <2>1, <1>2
  <2>3. QED BY <2>1, <2>2 DEF CsEdges
<1>6. \A p \in NP : p \in Seq(AT) /\ Len(p) \in Nat /\ Len(p) > 0 /\ p[Len(p)] \in AT /\ p[Len(p)] \in Range(p)
  BY TP!SMTT("r10") DEF CsNP, Range
<1>7. FST!IsWellFoundedOn(R, NP)
  <2> SUFFICES ASSUME NEW T \in SUBSET NP, T # {} PROVE \E x \in T : \A y \in T : ~(<<y, x>> \in R)
    BY FST!MinWF
  <2> DEFINE SL == {t \in TxnId : \E y \in T : y[Len(y)] = t /\ t # txn}
  <2>1. CASE SL = {}
    <3>1. PICK x \in T : TRUE OBVIOUS
    <3>2. \A y \in T : ~(<<y, x>> \in R) BY <2>1, <1>6
    <3>3. QED BY <3>2
  <2>2. CASE SL # {}
    <3>1. PICK t0 \in SL : \A u \in SL : wx[t0] \notin hx[u] BY TP!Zenon, <2>2 DEF CsDL
    <3>2. PICK x \in T : x[Len(x)] = t0 /\ t0 # txn BY <3>1
    <3>3. \A y \in T : ~(<<y, x>> \in R) BY <3>1, <3>2, <1>6
    <3>4. QED BY <3>3
  <2>3. QED BY <2>1, <2>2
<1>8. FST!WFDefOn(R, NP, Def)
  <2> SUFFICES ASSUME NEW g, NEW hh, NEW p \in NP,
                      \A q \in FST!SetLessThan(p, R, NP) : g[q] = hh[q]
               PROVE Def(g, p) = Def(hh, p)
    BY DEF FST!WFDefOn
  <2>1. CASE CsOut(E, p) = {} BY <2>1 DEF CsEPDef
  <2>2. CASE CsOut(E, p) # {}
    <3> DEFINE edge == CHOOSE se \in CsOut(E, p) : TRUE
               n == edge[2]
               q == Append(p, n)
    <3>1. edge \in E /\ edge[1] = p[Len(p)] BY <2>2 DEF CsOut
    <3>2. CASE n = txn BY <3>2, <2>2 DEF CsEPDef
    <3>3. CASE n # txn
      <4>1. n \in AT BY <3>1, <1>4
      <4>2. q \in NP /\ q[Len(q)] = n BY <4>1, <1>6, TP!SMTT("r10") DEF CsNP
      <4>3. p[Len(p)] = txn \/ wx[p[Len(p)]] \in hx[n] BY <3>1, <1>4
      <4>4. <<q, p>> \in R BY <4>2, <4>3, <3>3
      <4>5. q \in FST!SetLessThan(p, R, NP) BY <4>2, <4>4 DEF FST!SetLessThan
      <4>6. g[q] = hh[q] BY <4>5
      <4>7. QED BY <4>6, <3>3, <2>2 DEF CsEPDef
    <3>4. QED BY <3>2, <3>3
  <2>3. QED BY <2>1, <2>2
<1>9. FST!OpDefinesFcn(EP, NP, Def) BY DEF FST!OpDefinesFcn, CsEP
<1>10. FST!WFInductiveDefines(EP, NP, Def)
  <2> HIDE DEF R, NP, Def, EP
  <2> QED BY <1>7, <1>8, <1>9, FST!WFInductiveDef, TP!Zenon
<1>11. \A p \in NP : EP[p] = CsEPDef(E, txn, EP, p) BY <1>10 DEF FST!WFInductiveDefines
<1> DEFINE P(p) == /\ EP[p] = {} => \A S \in SUBSET TxnId : p[Len(p)] \in S => ~CsClosed(S, PW, hx)
                   /\ \A cp \in EP[p] : /\ cp \in Seq(AT)
                                        /\ \A S \in SUBSET TxnId : Range(p) \subseteq S /\ CsClosed(S, PW, hx) => Range(cp) \subseteq S
<1>12. ASSUME NEW p \in NP, \A q \in FST!SetLessThan(p, R, NP) : P(q) PROVE P(p)
  <2> DEFINE f == p[Len(p)]
  <2>0. f \in AT /\ f \in Range(p) /\ p \in Seq(AT) BY <1>6
  \* In a closed set containing f, f's unique successor must lie.
  <2>1. ASSUME NEW S \in SUBSET TxnId, f \in S, CsClosed(S, PW, hx)
        PROVE /\ CsOut(E, p) # {}
              /\ \A e \in CsOut(E, p) : e[2] \in S
    <3>1. PICK u \in S : PW[f] \in hx[u] BY <2>1 DEF CsClosed
    <3>2. <<f, u>> \in E BY <3>1, <2>0, <1>5
    <3>3. CsOut(E, p) # {} BY <3>2 DEF CsOut
    <3>4. \A e \in CsOut(E, p) : e[2] = u
      <4> SUFFICES ASSUME NEW e \in CsOut(E, p) PROVE e[2] = u OBVIOUS
      <4>1. e \in E /\ e[1] = f BY DEF CsOut
      <4>2. PW[f] \in hx[e[2]] /\ e[2] \in AT BY <4>1, <1>4
      <4>3. PW[f] \in Key BY <3>1
      <4>4. QED BY <4>2, <4>3, <3>1, <1>2
    <3>5. QED BY <3>3, <3>4
  <2>2. CASE CsOut(E, p) = {}
    <3>1. EP[p] = {} BY <2>2, <1>11 DEF CsEPDef
    <3>2. QED BY <3>1, <2>1, <2>2
  <2>3. CASE CsOut(E, p) # {}
    <3> DEFINE edge == CHOOSE se \in CsOut(E, p) : TRUE
               n == edge[2]
               q == Append(p, n)
    <3>1. edge \in CsOut(E, p) /\ edge \in E /\ edge[1] = f BY <2>3 DEF CsOut
    <3>2. CASE n = txn
      <4>1. EP[p] = {p} BY TP!Zenon, <3>2, <2>3, <1>11 DEF CsEPDef
      <4>2. QED BY <4>1, <2>0
    <3>3. CASE n # txn
      <4>1. EP[p] = EP[q] BY TP!Zenon, <3>3, <2>3, <1>11 DEF CsEPDef
      <4>2. n \in AT BY <3>1, <1>4
      <4>3. q \in NP /\ q[Len(q)] = n /\ Range(q) = Range(p) \cup {n} /\ q \in Seq(AT)
        BY <4>2, <2>0, <1>6, TP!SMTT("r10") DEF CsNP, Range
      <4>4. <<q, p>> \in R BY <4>3, <3>1, <3>3, <1>4
      <4>5. P(q) BY <4>3, <4>4, <1>12 DEF FST!SetLessThan
      <4>6. EP[p] = {} => \A S \in SUBSET TxnId : f \in S => ~CsClosed(S, PW, hx)
        <5> SUFFICES ASSUME EP[p] = {}, NEW S \in SUBSET TxnId, f \in S, CsClosed(S, PW, hx) PROVE FALSE
          OBVIOUS
        <5>1. n \in S BY <2>1, <3>1
        <5>2. QED BY <5>1, <4>1, <4>3, <4>5
      <4>7. \A cp \in EP[p] : /\ cp \in Seq(AT)
                              /\ \A S \in SUBSET TxnId : Range(p) \subseteq S /\ CsClosed(S, PW, hx) => Range(cp) \subseteq S
        <5> SUFFICES ASSUME NEW cp \in EP[p] PROVE /\ cp \in Seq(AT)
                                                   /\ \A S \in SUBSET TxnId : Range(p) \subseteq S /\ CsClosed(S, PW, hx) => Range(cp) \subseteq S
          OBVIOUS
        <5>1. cp \in EP[q] BY <4>1
        <5>2. cp \in Seq(AT) BY <5>1, <4>5
        <5>3. ASSUME NEW S \in SUBSET TxnId, Range(p) \subseteq S, CsClosed(S, PW, hx) PROVE Range(cp) \subseteq S
          <6>1. n \in S BY <5>3, <2>1, <3>1, <2>0
          <6>2. Range(q) \subseteq S BY <6>1, <5>3, <4>3
          <6>3. QED BY <6>2, <5>3, <5>1, <4>5
        <5>4. QED BY <5>2, <5>3
      <4>8. QED BY <4>6, <4>7
    <3>4. QED BY <3>2, <3>3
  <2>4. QED BY <2>2, <2>3
<1> HIDE DEF P
<1>13. \A p \in NP : P(p)
  <2> DEFINE Bad == {p \in NP : ~P(p)}
  <2> HIDE DEF R, NP
  <2>1. SUFFICES ASSUME Bad # {} PROVE FALSE OBVIOUS
  <2>2. PICK x \in Bad : \A y \in Bad : ~(<<y, x>> \in R) BY TP!Zenon, <2>1, <1>7, FST!WFMin
  <2>3. \A y \in FST!SetLessThan(x, R, NP) : P(y) BY <2>2 DEF FST!SetLessThan
  <2>4. P(x) BY <2>2, <2>3, <1>12
  <2>5. QED BY <2>2, <2>4
<1>14. <<txn>> \in NP /\ <<txn>>[Len(<<txn>>)] = txn /\ Range(<<txn>>) = {txn}
  BY TP!SMTT("r10") DEF CsNP, Range
<1>15. P(<<txn>>) BY <1>13, <1>14
<1>16. QED BY <1>15, <1>14 DEF P

LEMMA CsDLClosed == \A hx, w : CsDL(hx, w) <=> \A S \in SUBSET TxnId : S # {} => ~CsClosed(S, w, hx)
BY TP!SMTT("r30") DEF CsDL, CsClosed

\* Wait step: an active transaction starts waiting for a key.
LEMMA CsWaitStep == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW txn \in ActiveTxns(h), NEW key \in Key,
         \A c \in CommittedTxns(h) : key \in CsKW(h, c) => CsPos(h, CsComE(c)) < CsPos(h, CsBegE(txn)),
         CsDL(hx, [wx EXCEPT ![txn] = key])
  PROVE CsInv(h, hx, [wx EXCEPT ![txn] = key], ic, oc, sr)
<1> USE TP!SMTT("r30")
<1> DEFINE wx2 == [wx EXCEPT ![txn] = key]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsLW(h, wx) /\ CsLS(h, sr) /\ CsLF(h, wx)
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc) /\ CsDL(hx, wx)
  BY CsInvUnfold
<1>1. txn \in TxnId BY <1>0, CsSets, CsSets2
<1>2. wx2 \in [TxnId -> Key \cup {NoLock}] BY <1>0, <1>1
<1>3. CsLW(h, wx2) BY <1>0, <1>1 DEF CsLW
<1>4. CsLF(h, wx2)
  <2> SUFFICES ASSUME NEW u \in TxnId, NEW c \in CommittedTxns(h),
                      wx2[u] # NoLock, wx2[u] \in CsKW(h, c)
               PROVE CsPos(h, CsComE(c)) < CsPos(h, CsBegE(u))
    BY DEF CsLF
  <2>1. CASE u = txn BY <2>1, <1>0, <1>1
  <2>2. CASE u # txn BY <2>2, <1>0 DEF CsLF
  <2>3. QED BY <2>1, <2>2
<1>5. QED BY <1>0, <1>2, <1>3, <1>4, CsInvFold

\* Facts about the history after one abort of an active transaction.
LEMMA CsAbortFacts == ASSUME NEW h, CsHist(h), NEW t \in ActiveTxns(h), NEW r \in STRING
  PROVE /\ \A u : u \in CommittedTxns(Append(h, CsAbE(t, r))) <=> u \in CommittedTxns(h)
        /\ \A u : u \in ActiveTxns(Append(h, CsAbE(t, r))) <=> (u \in ActiveTxns(h) /\ u # t)
        /\ \A u : CsKW(Append(h, CsAbE(t, r)), u) = CsKW(h, u)
        /\ \A x \in Range(h) : CsPos(Append(h, CsAbE(t, r)), x) = CsPos(h, x)
<1> USE TP!SMTT("r30")
<1> DEFINE a == CsAbE(t, r)
           h2 == Append(h, a)
<1>0. h \in Seq(CsEv) BY DEF CsHist
<1>1. t \in TxnId /\ t \in ActiveOrFinalizedTxns(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
  BY <1>0, CsSets, CsSets2
<1>2. a \in CsEv /\ a.txnid = t /\ a.op = "abort" BY <1>1, CsEvMem DEF CsAbE
<1>3. a \notin Range(h) BY <1>1, <1>2, CsSets
<1>4. CsBegE(t) \in Range(h) BY <1>0, <1>1, CsHistFacts
<1>5. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
  BY <1>0, <1>1, <1>2, <1>3, <1>4, CsAppHist
<1>6. Range(h2) = Range(h) \cup {a} BY <1>0, <1>2, CsAppend
<1>7. /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ a.txnid = u)
      /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ (a.op = "commit" /\ a.txnid = u))
      /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ (a.op = "abort" /\ a.txnid = u))
      /\ \A u, o, k : k \in KeysThatTxnHasDoneOperationOn(h2, u, o) <=> (k \in KeysThatTxnHasDoneOperationOn(h, u, o) \/ (a.txnid = u /\ a.op = o /\ a.key = k))
  BY <1>6, CsAppSets
<1>8. \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h) BY <1>7, <1>2
<1>9. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # t) BY <1>7, <1>2, <1>1, CsSets
<1>10. \A u : CsKW(h2, u) = CsKW(h, u)
  <2> SUFFICES ASSUME NEW u PROVE CsKW(h2, u) = CsKW(h, u) OBVIOUS
  <2>1. \A k : k \in KeysThatTxnHasDoneOperationOn(h2, u, "write") <=> k \in KeysThatTxnHasDoneOperationOn(h, u, "write")
    BY <1>7, <1>2
  <2>2. QED BY TP!Zenon, <2>1 DEF CsKW
<1>11. QED BY <1>5, <1>8, <1>9, <1>10

LEMMA CsConflictPres == ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         waitingForXLock[txn] = NoLock,
         \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn)),
         HelperWriteConflictsWithXLock(txn, key)
  PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           hx == holdingXLocks
           wx == waitingForXLock
           ic == inConflict
           oc == outConflict
           sr == holdingSIREADlocks
           AT == ActiveTxns(h)
           PTH == CsEP(AT, CsEdges(AT, hx, wx, txn, key), txn)[<<txn>>]
           PW == [wx EXCEPT ![txn] = key]
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h)
      /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN] /\ sr \in [TxnId -> SUBSET Key]
      /\ CsLX(h, hx) /\ CsF0(h) /\ CsDL(hx, wx)
  BY CsInvUnfold DEF CsInvS
<1>1. AT \subseteq TxnId /\ txn \in AT BY <1>0, CsSets, CsSets2
<1>2. \A t \in TxnId : hx[t] # {} => t \in AT BY <1>0 DEF CsLX
<1>3. \A k \in Key, t1, t2 \in TxnId : k \in hx[t1] /\ k \in hx[t2] => t1 = t2
  <2> SUFFICES ASSUME NEW k \in Key, NEW t1 \in TxnId, NEW t2 \in TxnId, k \in hx[t1], k \in hx[t2], t1 # t2
               PROVE FALSE
    OBVIOUS
  <2>1. t1 \in AT /\ t2 \in AT BY <1>2
  <2>2. k \in CsKW(h, t1) /\ k \in CsKW(h, t2) BY <2>1, <1>0 DEF CsLX
  <2>3. t1 \notin CommittedTxns(h) /\ t1 \notin AbortedTxns(h) /\ t2 \notin CommittedTxns(h) /\ t2 \notin AbortedTxns(h)
    BY <2>1, CsSets
  <2>4. QED BY <2>2, <2>3, <1>0 DEF CsF0
<1>4. /\ PTH = {} => \A S \in SUBSET TxnId : txn \in S => ~CsClosed(S, PW, hx)
      /\ \A cp \in PTH : /\ cp \in Seq(AT)
                         /\ \A S \in SUBSET TxnId : txn \in S /\ CsClosed(S, PW, hx) => Range(cp) \subseteq S
  BY <1>0, <1>1, <1>2, <1>3, CsPathLemma
<1>5. \A S \in SUBSET TxnId : S # {} /\ txn \notin S => ~CsClosed(S, PW, hx)
  <2> SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {}, txn \notin S, CsClosed(S, PW, hx) PROVE FALSE
    OBVIOUS
  <2>1. CsClosed(S, wx, hx) BY <1>0 DEF CsClosed
  <2>2. QED BY <2>1, <1>0, CsDLClosed
<1>6. CASE PTH = {}
  <2>1. waitingForXLock' = PW /\ UNCHANGED <<history, holdingXLocks, inConflict, outConflict, holdingSIREADlocks>>
    BY <1>6, TP!Zenon DEF HelperWriteConflictsWithXLock, CsEP, CsEPDef, CsOut, CsNP, CsEdges, CsXH,
                          KeysCurrentlyXLockedByActiveTxn
  <2>2. CsDL(hx, PW) BY <1>4, <1>5, <1>6, CsDLClosed
  <2>3. CsInv(h, hx, PW, ic, oc, sr) BY <2>2, CsWaitStep DEF CsInvS
  <2>4. QED BY <2>1, <2>3 DEF CsInvS
<1>7. CASE PTH # {}
  <2> DEFINE cp == CHOOSE anyPathSeq \in PTH : TRUE
  <2>1. cp \in PTH BY <1>7
  <2>2. cp \in Seq(AT) /\ \A S \in SUBSET TxnId : txn \in S /\ CsClosed(S, PW, hx) => Range(cp) \subseteq S
    BY <2>1, <1>4
  <2>3. \E ta \in Range(cp) :
           /\ history' = Append(h, [op |-> "abort", txnid |-> ta, reason |-> "forced by deadlock-prevention"])
           /\ IF ta = txn
                THEN /\ holdingXLocks' = [hx EXCEPT ![txn] = {}]
                     /\ waitingForXLock' = wx
                ELSE /\ holdingXLocks' = [hx EXCEPT ![ta] = {}]
                     /\ waitingForXLock' = [wx EXCEPT ![txn] = key, ![ta] = NoLock]
           /\ inConflict' = [ic EXCEPT ![ta] = FALSE]
           /\ outConflict' = [oc EXCEPT ![ta] = FALSE]
           /\ holdingSIREADlocks' = [sr EXCEPT ![ta] = {}]
    BY <1>7, TP!Zenon DEF HelperWriteConflictsWithXLock, CsEP, CsEPDef, CsOut, CsNP, CsEdges, CsXH,
                          KeysCurrentlyXLockedByActiveTxn
  <2>4. PICK ta \in Range(cp) :
           /\ history' = Append(h, [op |-> "abort", txnid |-> ta, reason |-> "forced by deadlock-prevention"])
           /\ IF ta = txn
                THEN /\ holdingXLocks' = [hx EXCEPT ![txn] = {}]
                     /\ waitingForXLock' = wx
                ELSE /\ holdingXLocks' = [hx EXCEPT ![ta] = {}]
                     /\ waitingForXLock' = [wx EXCEPT ![txn] = key, ![ta] = NoLock]
           /\ inConflict' = [ic EXCEPT ![ta] = FALSE]
           /\ outConflict' = [oc EXCEPT ![ta] = FALSE]
           /\ holdingSIREADlocks' = [sr EXCEPT ![ta] = {}]
    BY <2>3
  <2>5. ta \in AT /\ ta \in TxnId BY <2>2, <1>1, CsRange
  <2> DEFINE r == "forced by deadlock-prevention"
             h2 == Append(h, CsAbE(ta, r))
             hx2 == [hx EXCEPT ![ta] = {}]
             wxm == [wx EXCEPT ![ta] = NoLock]
             ic2 == [ic EXCEPT ![ta] = FALSE]
             oc2 == [oc EXCEPT ![ta] = FALSE]
             sr2 == [sr EXCEPT ![ta] = {}]
  <2>6. CsInv(h2, hx2, wxm, ic2, oc2, sr2) BY <2>5, CsAbortStep DEF CsInvS
  <2>7. CASE ta = txn
    <3>1. wxm = wx BY <2>7, <1>0
    <3>2. QED BY <3>1, <2>4, <2>6, <2>7 DEF CsInvS, CsAbE
  <2>8. CASE ta # txn
    <3>1. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
          /\ \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # ta)
          /\ \A u : CsKW(h2, u) = CsKW(h, u)
          /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
      BY <2>5, <1>0, CsAbortFacts
    <3>2. txn \in ActiveTxns(h2) BY <3>1, <2>8
    <3>3. \A c \in CommittedTxns(h2) : key \in CsKW(h2, c) => CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(txn))
      <4> SUFFICES ASSUME NEW c \in CommittedTxns(h2), key \in CsKW(h2, c)
                   PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(txn))
        OBVIOUS
      <4>1. c \in CommittedTxns(h) /\ key \in CsKW(h, c) BY <3>1
      <4>2. CsComE(c) \in Range(h) /\ CsBegE(txn) \in Range(h)
        BY <4>1, <1>0, <1>1, CsSets2, CsHistFacts, CsSets
      <4>3. QED BY <4>1, <4>2, <3>1
    <3>4. CsDL(hx2, [wxm EXCEPT ![txn] = key])
      <4> SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {}, CsClosed(S, [wxm EXCEPT ![txn] = key], hx2)
                   PROVE FALSE
        BY CsDLClosed
      <4>1. NoLock \notin Key BY CsNoLock
      <4>2. ta \notin S BY <4>1, <2>8, <1>0 DEF CsClosed
      <4>3. CsClosed(S, PW, hx) BY <4>2, <1>0 DEF CsClosed
      <4>4. CASE txn \notin S BY <4>4, <4>3, <1>5
      <4>5. CASE txn \in S
        <5>1. Range(cp) \subseteq S BY <4>5, <4>3, <2>2
        <5>2. QED BY <5>1, <4>2
      <4>6. QED BY <4>4, <4>5
    <3>5. CsInv(h2, hx2, [wxm EXCEPT ![txn] = key], ic2, oc2, sr2)
      BY <2>6, <3>2, <3>3, <3>4, CsWaitStep
    <3>6. [wxm EXCEPT ![txn] = key] = [wx EXCEPT ![txn] = key, ![ta] = NoLock] BY <2>8, <1>0
    <3>7. QED BY <3>5, <3>6, <2>4, <2>8 DEF CsInvS, CsAbE
  <2>9. QED BY <2>7, <2>8
<1>8. QED BY <1>6, <1>7

LEMMA CsStartWritePres == ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key, StartWriteMayBlock(txn, key) PROVE CsInvS'
<1> USE TP!SMTT("r30")
<1> DEFINE h == history
           hx == holdingXLocks
           wx == waitingForXLock
           ic == inConflict
           oc == outConflict
           sr == holdingSIREADlocks
<1>0. /\ hx \in [TxnId -> SUBSET Key] /\ wx \in [TxnId -> Key \cup {NoLock}]
  BY CsInvUnfold DEF CsInvS
<1>1. txn \in ActiveTxns(h) /\ wx[txn] = NoLock /\ key \notin hx[txn]
  BY DEF StartWriteMayBlock, StartedAndCanDoPublicOperation, KeysCurrentlyXLockedByActiveTxn
<1>2. CASE WritersCommittedToKeySinceTxnBegan(txn, key) /= {}
  <2>1. /\ history' = Append(h, [op |-> "abort", txnid |-> txn, reason |-> "forced by First Committer Wins"])
        /\ holdingXLocks' = [hx EXCEPT ![txn] = {}]
        /\ inConflict' = [ic EXCEPT ![txn] = FALSE]
        /\ outConflict' = [oc EXCEPT ![txn] = FALSE]
        /\ holdingSIREADlocks' = [sr EXCEPT ![txn] = {}]
        /\ waitingForXLock' = wx
    BY <1>2 DEF StartWriteMayBlock
  <2>2. CsInv(Append(h, CsAbE(txn, "forced by First Committer Wins")), [hx EXCEPT ![txn] = {}],
              [wx EXCEPT ![txn] = NoLock], [ic EXCEPT ![txn] = FALSE], [oc EXCEPT ![txn] = FALSE],
              [sr EXCEPT ![txn] = {}])
    BY <1>1, CsAbortStep DEF CsInvS
  <2>3. [wx EXCEPT ![txn] = NoLock] = wx BY <1>0, <1>1
  <2>4. QED BY <2>1, <2>2, <2>3 DEF CsInvS, CsAbE
<1>3. CASE WritersCommittedToKeySinceTxnBegan(txn, key) = {}
  <2>1. \A c \in CommittedTxns(h) : key \in CsKW(h, c) => CsPos(h, CsComE(c)) < CsPos(h, CsBegE(txn))
    BY <1>1, <1>3, CsFCWFact
  <2>2. CASE key \in KeysCurrentlyXLockedByAnyTxn
    <3>1. HelperWriteConflictsWithXLock(txn, key) BY <1>3, <2>2 DEF StartWriteMayBlock
    <3>2. QED BY <3>1, <2>1, <1>1, CsConflictPres
  <2>3. CASE key \notin KeysCurrentlyXLockedByAnyTxn
    <3>1. HelperWriteCanAcquireXLock(txn, key) BY <1>3, <2>3 DEF StartWriteMayBlock
    <3>2. \A u \in TxnId : key \notin hx[u] BY <2>3, <1>0 DEF KeysCurrentlyXLockedByAnyTxn, Range
    <3>3. QED BY <3>1, <3>2, <2>1, <1>1, CsAcquirePres
  <2>4. QED BY <2>2, <2>3
<1>4. QED BY <1>2, <1>3

LEMMA CsInitInv == Init => GivenInvariant
<1> USE TP!SMTT("r30")
<1> SUFFICES ASSUME Init PROVE CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
  BY DEF GivenInvariant, CsInvS
<1>1. Range(history) = {} BY DEF Init, Range
<1>2. /\ \A t : t \notin ActiveTxns(history)
      /\ \A t : t \notin CommittedTxns(history)
      /\ \A t : t \notin AbortedTxns(history)
      /\ \A t, o, k : k \notin KeysThatTxnHasDoneOperationOn(history, t, o)
  BY <1>1, CsSets
<1>3. NoLock \notin Key BY CsNoLock
<1>4. CsHist(history) BY DEF Init, CsHist, CsInj, CsBegFirst, CsTermLast
<1>5. QED BY TP!Zenon, <1>2, <1>3, <1>4, CsInvFold
   DEF Init, CsLX, CsLW, CsLS, CsLF, CsF0, CsF1, CsF2, CsDL, CsKW, CsKR

LEMMA CsNextInv == GivenInvariant /\ Next => GivenInvariant'
<1> USE TP!SMTT("r30")
<1> SUFFICES ASSUME CsInvS, Next PROVE CsInvS'
  BY DEF GivenInvariant
<1>1. CASE \E txn \in TxnId : Begin(txn) BY <1>1, CsBeginPres
<1>2. CASE \E txn \in TxnId : Commit(txn) BY <1>2, CsCommitPres
<1>3. CASE \E txn \in TxnId : ChooseToAbort(txn) BY <1>3, CsChooseToAbortPres
<1>4. CASE \E txn \in TxnId, key \in Key : Read(txn, key) BY <1>4, CsReadPres
<1>5. CASE \E txn \in TxnId, key \in Key : StartWriteMayBlock(txn, key) BY <1>5, CsStartWritePres
<1>6. CASE \E txn \in TxnId : FinishBlockedWrite(txn) BY <1>6, CsFinishBlockedWritePres
<1>7. CASE LegitimateTermination /\ UNCHANGED allvars BY <1>7 DEF CsInvS, allvars
<1>8. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

\* ---------------------------------------------------------------------------
\* Acyclicity of the multiversion serialization graph.
\* ---------------------------------------------------------------------------
CsNodes(E) == UNION {{edge[1], edge[2]} : edge \in E}
CsNbrs(E, n) == {link[2] : link \in {outgoing \in E : outgoing[1] = n}}
CsFCDef(E, g, n) ==
  [visitedSet \in SUBSET CsNodes(E) |->
     IF n \in visitedSet THEN {n}
     ELSE UNION {g[neighbor][visitedSet \union {n}] : neighbor \in CsNbrs(E, n)}]
CsFC(E) == CHOOSE g : g = [n \in CsNodes(E) |-> CsFCDef(E, g, n)]

LEMMA CsFindCycleUnfold == \A E : FindAllNodesInAnyCycle(E) = UNION {CsFC(E)[n][{}] : n \in {link[1] : link \in E}}
  BY TP!Zenon DEF FindAllNodesInAnyCycle, CsFC, CsFCDef, CsNodes, CsNbrs

LEMMA CsNoCycle == ASSUME NEW E, NEW mu,
         \A e \in E : mu[e[1]] \in Nat /\ mu[e[2]] \in Nat /\ mu[e[2]] < mu[e[1]]
  PROVE FindAllNodesInAnyCycle(E) = {}
<1> USE TP!SMTT("r30")
<1> DEFINE N == CsNodes(E)
           Def(g, n) == CsFCDef(E, g, n)
           f == CsFC(E)
           R == {pq \in N \X N : pq[1] \in CsNbrs(E, pq[2])}
<1>1. \A n \in N : mu[n] \in Nat BY DEF CsNodes
<1>2. \A n \in N : \A nb \in CsNbrs(E, n) : nb \in N /\ mu[nb] < mu[n]
  <2> SUFFICES ASSUME NEW n \in N, NEW nb \in CsNbrs(E, n) PROVE nb \in N /\ mu[nb] < mu[n]
    OBVIOUS
  <2>1. PICK link \in E : link[1] = n /\ link[2] = nb BY DEF CsNbrs
  <2>2. nb \in N BY <2>1 DEF CsNodes
  <2>3. QED BY <2>1, <2>2
<1>3. \A n \in N : FST!SetLessThan(n, R, N) = CsNbrs(E, n) BY <1>2 DEF FST!SetLessThan
<1>4. FST!IsWellFoundedOn(R, N)
  <2> SUFFICES ASSUME NEW T \in SUBSET N, T # {} PROVE \E x \in T : \A y \in T : ~(<<y, x>> \in R)
    BY FST!MinWF
  <2> DEFINE M == {mu[x] : x \in T}
  <2>1. M \subseteq Nat /\ M # {} BY <1>1
  <2>2. PICK m \in M : \A m2 \in M : ~(<<m2, m>> \in FST!OpToRel(<, Nat))
    BY <2>1, FST!NatLessThanWellFounded, FST!WFMin
  <2>3. PICK x \in T : mu[x] = m BY <2>2
  <2>4. \A y \in T : ~(<<y, x>> \in R)
    <3> SUFFICES ASSUME NEW y \in T, <<y, x>> \in R PROVE FALSE OBVIOUS
    <3>1. y \in CsNbrs(E, x) OBVIOUS
    <3>2. mu[y] < mu[x] BY <3>1, <1>2
    <3>3. mu[y] \in M /\ <<mu[y], m>> \in FST!OpToRel(<, Nat) BY <3>2, <2>3, <1>1 DEF FST!OpToRel
    <3>4. QED BY <3>3, <2>2
  <2>5. QED BY <2>3, <2>4
<1>5. FST!WFDefOn(R, N, Def)
  <2> SUFFICES ASSUME NEW g, NEW hh, NEW n \in N,
                      \A y \in FST!SetLessThan(n, R, N) : g[y] = hh[y]
               PROVE Def(g, n) = Def(hh, n)
    BY DEF FST!WFDefOn
  <2>1. \A nb \in CsNbrs(E, n) : g[nb] = hh[nb] BY <1>3
  <2>2. QED BY <2>1 DEF CsFCDef
<1>6. FST!OpDefinesFcn(f, N, Def) BY DEF FST!OpDefinesFcn, CsFC
<1>7. FST!WFInductiveDefines(f, N, Def)
  <2> HIDE DEF R, N, Def, f
  <2> QED BY <1>4, <1>5, <1>6, FST!WFInductiveDef, TP!Zenon
<1>8. \A n \in N : f[n] = CsFCDef(E, f, n) BY <1>7 DEF FST!WFInductiveDefines
<1> DEFINE P(n) == \A V \in SUBSET N : (\A v \in V : mu[v] > mu[n]) => f[n][V] = {}
<1>9. ASSUME NEW n \in N, \A y \in FST!SetLessThan(n, R, N) : P(y) PROVE P(n)
  <2> SUFFICES ASSUME NEW V \in SUBSET N, \A v \in V : mu[v] > mu[n] PROVE f[n][V] = {}
    BY DEF P
  <2>1. n \notin V BY <1>1
  <2>2. f[n][V] = UNION {f[nb][V \union {n}] : nb \in CsNbrs(E, n)} BY <2>1, <1>8 DEF CsFCDef
  <2>3. \A nb \in CsNbrs(E, n) : f[nb][V \union {n}] = {}
    <3> SUFFICES ASSUME NEW nb \in CsNbrs(E, n) PROVE f[nb][V \union {n}] = {} OBVIOUS
    <3>1. nb \in N /\ mu[nb] < mu[n] BY <1>2
    <3>2. nb \in FST!SetLessThan(n, R, N) BY <1>3
    <3>3. P(nb) BY <3>2, <1>9
    <3>4. V \union {n} \in SUBSET N /\ \A v \in V \union {n} : mu[v] > mu[nb] BY <3>1, <1>1
    <3>5. QED BY <3>3, <3>4
  <2>4. QED BY <2>2, <2>3
<1>10. \A n \in N : P(n)
  <2> DEFINE Bad == {n \in N : ~P(n)}
  <2> HIDE DEF P, R, N
  <2>1. SUFFICES ASSUME Bad # {} PROVE FALSE OBVIOUS
  <2>2. PICK x \in Bad : \A y \in Bad : ~(<<y, x>> \in R) BY TP!Zenon, <2>1, <1>4, FST!WFMin
  <2>3. \A y \in FST!SetLessThan(x, R, N) : P(y) BY <2>2 DEF FST!SetLessThan
  <2>4. P(x) BY <2>2, <2>3, <1>9
  <2>5. QED BY <2>2, <2>4
<1>11. \A link \in E : link[1] \in N BY DEF CsNodes
<1>12. \A n \in {link[1] : link \in E} : f[n][{}] = {} BY <1>10, <1>11
<1>13. QED BY <1>12, CsFindCycleUnfold

CsRank(h, oc, t) == IF oc[t] THEN CsPos(h, CsBegE(t)) ELSE CsPos(h, CsComE(t))

LEMMA CsSelCom == ASSUME NEW h \in Seq(CsEv), CsInj(h) PROVE
  LET ch == SelectSeq(h, LAMBDA ev : ev.txnid \in CommittedTxns(h)) IN
  /\ ch \in Seq(CsEv)
  /\ \A y : y \in Range(ch) <=> y \in Range(h) /\ y.txnid \in CommittedTxns(h)
  /\ CsInj(ch)
  /\ \A y, z \in Range(ch) : CsPos(ch, y) < CsPos(ch, z) <=> CsPos(h, y) < CsPos(h, z)
<1> USE TP!SMTT("r30")
<1> DEFINE T(ev) == ev.txnid \in CommittedTxns(h)
<1>1. /\ SelectSeq(h, T) \in Seq(CsEv)
      /\ \A y : y \in Range(SelectSeq(h, T)) <=> y \in Range(h) /\ T(y)
      /\ CsInj(SelectSeq(h, T))
      /\ \A y, z \in Range(SelectSeq(h, T)) : CsPos(SelectSeq(h, T), y) < CsPos(SelectSeq(h, T), z) <=> CsPos(h, y) < CsPos(h, z)
  BY TP!Isa, CsSelProps
<1>2. QED BY <1>1

LEMMA CsMVSGEdge == ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW ed \in CahillMVSG(h)
  PROVE /\ ed[1] \in CommittedTxns(h) /\ ed[2] \in CommittedTxns(h)
        /\ CsRank(h, oc, ed[1]) < CsRank(h, oc, ed[2])
<1> USE TP!SMTT("r30")
<1> DEFINE ch == SelectSeq(h, LAMBDA ev : ev.txnid \in CommittedTxns(h))
           T1 == ed[1]
           T2 == ed[2]
           b1 == CsPos(h, CsBegE(T1))
           c1 == CsPos(h, CsComE(T1))
           b2 == CsPos(h, CsBegE(T2))
           c2 == CsPos(h, CsComE(T2))
<1>0. /\ h \in Seq(CsEv) /\ CsHist(h) /\ CsInj(h)
      /\ ic \in [TxnId -> BOOLEAN] /\ oc \in [TxnId -> BOOLEAN]
      /\ CsF0(h) /\ CsF1(h, ic, oc) /\ CsF2(h, ic, oc)
  BY CsInvUnfold DEF CsHist
<1>1. /\ ch \in Seq(CsEv)
      /\ \A y : y \in Range(ch) <=> y \in Range(h) /\ y.txnid \in CommittedTxns(h)
      /\ CsInj(ch)
      /\ \A y, z \in Range(ch) : CsPos(ch, y) < CsPos(ch, z) <=> CsPos(h, y) < CsPos(h, z)
  BY TP!Zenon, <1>0, CsSelCom
<1>2. /\ ed \in CommittedTxns(h) \X CommittedTxns(h)
      /\ T1 # T2
      /\ \E x \in Key :
           \/ /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x])
                   < IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x])
           \/ /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x]) /= -1
              /\ x \in KeysThatTxnHasDoneOperationOn(ch, T2, "read")
              /\ IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T1])
                   < IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T2])
           \/ /\ x \in KeysThatTxnHasDoneOperationOn(h, T1, "read")
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T1])
                   < IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T2])
  BY DEF CahillMVSG
<1>3. /\ T1 \in CommittedTxns(h) /\ T2 \in CommittedTxns(h)
      /\ T1 \in TxnId /\ T2 \in TxnId
      /\ T1 \notin AbortedTxns(h) /\ T2 \notin AbortedTxns(h)
  BY <1>2, <1>0, CsSets, CsSets2, CsHistFacts
<1>4. /\ CsComE(T1) \in Range(h) /\ CsComE(T2) \in Range(h)
      /\ CsBegE(T1) \in Range(h) /\ CsBegE(T2) \in Range(h)
  BY <1>3, <1>0, CsSets2, CsHistFacts, CsSets
<1>5. /\ CsComE(T1) \in Range(ch) /\ CsComE(T2) \in Range(ch)
      /\ CsBegE(T1) \in Range(ch) /\ CsBegE(T2) \in Range(ch)
  BY <1>1, <1>3, <1>4 DEF CsComE, CsBegE
<1>6. /\ b1 \in 1..Len(h) /\ c1 \in 1..Len(h) /\ b2 \in 1..Len(h) /\ c2 \in 1..Len(h)
      /\ b1 < c1 /\ b2 < c2
      /\ c1 # b2 /\ c2 # b1
  <2>1. /\ b1 \in 1..Len(h) /\ c1 \in 1..Len(h) /\ b2 \in 1..Len(h) /\ c2 \in 1..Len(h)
        /\ h[b1] = CsBegE(T1) /\ h[c1] = CsComE(T1) /\ h[b2] = CsBegE(T2) /\ h[c2] = CsComE(T2)
    BY <1>4, <1>0, CsPosLem
  <2>2. b1 < c1 /\ b2 < c2 BY <1>3, <1>0, CsHistFacts
  <2>3. c1 # b2 /\ c2 # b1 BY <2>1 DEF CsComE, CsBegE
  <2>4. QED BY <2>1, <2>2, <2>3
<1>7. \A y \in Range(ch) : IndexOfOpInHistory(ch, y) = CsPos(ch, y) /\ CsPos(ch, y) \in 1..Len(ch)
  BY <1>1, CsIdxPos, CsPosLem
<1>8. \A y : IndexOfOpInHistory(ch, y) /= -1 => y \in Range(ch)
  BY DEF IndexOfOpInHistory
<1>9. /\ CsRank(h, oc, T1) \in 1..Len(h) /\ b1 <= CsRank(h, oc, T1) /\ CsRank(h, oc, T1) <= c1
      /\ CsRank(h, oc, T2) \in 1..Len(h) /\ b2 <= CsRank(h, oc, T2) /\ CsRank(h, oc, T2) <= c2
      /\ oc[T1] => CsRank(h, oc, T1) = b1
      /\ ~oc[T2] => CsRank(h, oc, T2) = c2
  BY <1>6, <1>3, <1>0 DEF CsRank
\* Core claim.
<1>10. c1 < b2 \/ (oc[T1] /\ ~oc[T2] /\ b1 < c2)
  <2>1. PICK x \in Key :
           \/ /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x])
                   < IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x])
           \/ /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T1, key |-> x]) /= -1
              /\ x \in KeysThatTxnHasDoneOperationOn(ch, T2, "read")
              /\ IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T1])
                   < IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T2])
           \/ /\ x \in KeysThatTxnHasDoneOperationOn(h, T1, "read")
              /\ IndexOfOpInHistory(ch, [op |-> "write", txnid |-> T2, key |-> x]) /= -1
              /\ IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T1])
                   < IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T2])
    BY <1>2
  <2> DEFINE w1 == CsWrE(T1, x)
             w2 == CsWrE(T2, x)
  <2>2. /\ [op |-> "write", txnid |-> T1, key |-> x] = w1
        /\ [op |-> "write", txnid |-> T2, key |-> x] = w2
        /\ [op |-> "commit", txnid |-> T1] = CsComE(T1)
        /\ [op |-> "commit", txnid |-> T2] = CsComE(T2)
        /\ [op |-> "begin", txnid |-> T1] = CsBegE(T1)
        /\ [op |-> "begin", txnid |-> T2] = CsBegE(T2)
    BY DEF CsWrE, CsComE, CsBegE
  <2>3. CASE /\ IndexOfOpInHistory(ch, w1) /= -1
             /\ IndexOfOpInHistory(ch, w2) /= -1
             /\ IndexOfOpInHistory(ch, w1) < IndexOfOpInHistory(ch, w2)
    <3>1. w1 \in Range(ch) /\ w2 \in Range(ch) BY <2>3, <1>8
    <3>2. CsPos(ch, w1) < CsPos(ch, w2) BY <3>1, <2>3, <1>7
    <3>3. CsPos(h, w1) < CsPos(h, w2) BY <3>1, <3>2, <1>1
    <3>4. w1 \in Range(h) /\ w2 \in Range(h) BY <3>1, <1>1
    <3>5. x \in CsKW(h, T1) /\ x \in CsKW(h, T2) BY <3>4, <1>0, CsSets2
    <3>6. (c1 < b2) \/ (c2 < b1) BY <3>5, <1>3, <1>2, <1>0 DEF CsF0
    <3>7. b1 <= CsPos(h, w1) /\ CsPos(h, w2) <= c2
      <4>1. CsPos(h, w1) \in 1..Len(h) /\ h[CsPos(h, w1)] = w1 BY <3>4, <1>0, CsPosLem
      <4>2. CsPos(h, w2) \in 1..Len(h) /\ h[CsPos(h, w2)] = w2 BY <3>4, <1>0, CsPosLem
      <4>3. CsPos(h, CsBegE(h[CsPos(h, w1)].txnid)) <= CsPos(h, w1) BY <4>1, <1>0, CsHistFacts
      <4>4. h[CsPos(h, w2)].txnid \in CommittedTxns(h) BY <4>2, <1>3 DEF CsWrE
      <4>5. CsPos(h, w2) <= CsPos(h, CsComE(h[CsPos(h, w2)].txnid)) BY <4>2, <4>4, <1>0, CsHistFacts
      <4>6. QED BY <4>1, <4>2, <4>3, <4>5 DEF CsWrE
    <3>8. QED BY <3>3, <3>6, <3>7, <1>6, <1>0, <3>4, CsPosLem
  <2>4. CASE /\ IndexOfOpInHistory(ch, CsComE(T1)) < IndexOfOpInHistory(ch, CsBegE(T2))
    <3>1. CsPos(ch, CsComE(T1)) < CsPos(ch, CsBegE(T2)) BY <2>4, <1>5, <1>7
    <3>2. c1 < b2 BY <3>1, <1>5, <1>1
    <3>3. QED BY <3>2
  <2>5. CASE /\ x \in KeysThatTxnHasDoneOperationOn(h, T1, "read")
             /\ IndexOfOpInHistory(ch, w2) /= -1
             /\ IndexOfOpInHistory(ch, CsBegE(T1)) < IndexOfOpInHistory(ch, CsComE(T2))
    <3>1. w2 \in Range(ch) BY <2>5, <1>8
    <3>2. w2 \in Range(h) BY <3>1, <1>1
    <3>3. x \in CsKW(h, T2) /\ x \in CsKR(h, T1) BY <3>2, <2>5, <1>0, CsSets2 DEF CsKR
    <3>4. CsPos(ch, CsBegE(T1)) < CsPos(ch, CsComE(T2)) BY <2>5, <1>5, <1>7
    <3>5. b1 < c2 BY <3>4, <1>5, <1>1
    <3>6. CASE b2 < c1
      <4>1. oc[T1] /\ ic[T2] BY <3>3, <3>5, <3>6, <1>3, <1>2, <1>0 DEF CsF1
      <4>2. ~oc[T2] BY <4>1, <1>3, <1>0 DEF CsF2
      <4>3. QED BY <4>1, <4>2, <3>5
    <3>7. CASE ~(b2 < c1)
      <4>1. c1 < b2 BY <3>7, <1>6
      <4>2. QED BY <4>1
    <3>8. QED BY <3>6, <3>7
  <2>6. QED BY <2>1, <2>2, <2>3, <2>4, <2>5
<1>11. QED BY <1>3, <1>6, <1>9, <1>10

LEMMA CsSerial == GivenInvariant => CahillSerializable(history)
<1> USE TP!SMTT("r30")
<1> SUFFICES ASSUME CsInvS PROVE CahillSerializable(history)
  BY DEF GivenInvariant
<1> DEFINE mu == [t \in TxnId |-> Len(history) - CsRank(history, outConflict, t)]
<1>0. history \in Seq(CsEv) /\ CsHist(history) /\ outConflict \in [TxnId -> BOOLEAN]
  BY CsInvUnfold DEF CsInvS
<1>1. \A ed \in CahillMVSG(history) : mu[ed[1]] \in Nat /\ mu[ed[2]] \in Nat /\ mu[ed[2]] < mu[ed[1]]
  <2> SUFFICES ASSUME NEW ed \in CahillMVSG(history)
               PROVE mu[ed[1]] \in Nat /\ mu[ed[2]] \in Nat /\ mu[ed[2]] < mu[ed[1]]
    OBVIOUS
  <2>1. /\ ed[1] \in CommittedTxns(history) /\ ed[2] \in CommittedTxns(history)
        /\ CsRank(history, outConflict, ed[1]) < CsRank(history, outConflict, ed[2])
    BY CsMVSGEdge DEF CsInvS
  <2>2. ed[1] \in TxnId /\ ed[2] \in TxnId BY <2>1, <1>0, CsSets, CsSets2
  <2>3. /\ CsRank(history, outConflict, ed[1]) \in 1..Len(history)
        /\ CsRank(history, outConflict, ed[2]) \in 1..Len(history)
    <3>1. /\ CsComE(ed[1]) \in Range(history) /\ CsBegE(ed[1]) \in Range(history)
          /\ CsComE(ed[2]) \in Range(history) /\ CsBegE(ed[2]) \in Range(history)
      BY <2>1, <1>0, CsSets2, CsHistFacts, CsSets
    <3>2. QED BY <3>1, <1>0, CsPosLem DEF CsRank, CsHist
  <2>4. QED BY <2>1, <2>2, <2>3, <1>0
<1>2. FindAllNodesInAnyCycle(CahillMVSG(history)) = {} BY TP!Zenon, <1>1, CsNoCycle
<1>3. QED BY <1>2 DEF CahillSerializable, IsCycle
\* END AGENT HELPERS

THEOREM CahillSerializableCorrect == /\ (Spec => []CahillSerializable(history))
    /\ (GivenInvariant => CahillSerializable(history))
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_allvars)
\* BEGIN AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
<1> USE TP!SMTT("r30")
<1>1. Init => GivenInvariant BY CsInitInv
<1>2. GivenInvariant /\ Next => GivenInvariant' BY CsNextInv
<1>3. GivenInvariant => CahillSerializable(history) BY CsSerial
<1>4. GivenInvariant /\ [Next]_allvars => GivenInvariant'
  <2> SUFFICES ASSUME GivenInvariant, [Next]_allvars PROVE GivenInvariant'
    OBVIOUS
  <2>1. CASE Next BY <2>1, <1>2
  <2>2. CASE UNCHANGED allvars BY <2>2 DEF GivenInvariant, CsInvS, allvars
  <2>3. QED BY <2>1, <2>2
<1>5. Spec => []GivenInvariant BY <1>1, <1>4, TP!PTL DEF Spec
<1>6. Spec => []CahillSerializable(history) BY <1>5, <1>3, TP!PTL
<1>7. [][GivenInvariant /\ Next => GivenInvariant']_allvars BY <1>2, TP!PTL
<1>8. QED BY <1>1, <1>3, <1>6, <1>7
\* END AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
====
