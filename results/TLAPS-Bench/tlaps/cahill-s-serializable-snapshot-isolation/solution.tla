---- MODULE CahillSerializability ----
EXTENDS CahillSerializabilityDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS
LOCAL FS == INSTANCE FiniteSetTheorems

LEMMA CsNatMin ==
  ASSUME NEW I \in SUBSET Nat, I # {}
  PROVE \E m \in I : \A j \in I : m <= j
  <1>1. FS!IsWellFoundedOn(FS!OpToRel(<, Nat), Nat)
    BY FS!NatLessThanWellFounded, TL!SMTT("r20")
  <1>2. PICK m \in I : \A j \in I : ~(<<j, m>> \in FS!OpToRel(<, Nat))
    BY <1>1, FS!WFMin, TL!SMTT("r20")
  <1>. QED BY <1>2, TL!SMTT("r20") DEF FS!OpToRel

CsBegE(t) == [op |-> "begin", txnid |-> t]
CsComE(t) == [op |-> "commit", txnid |-> t]
CsWrE(t, k) == [op |-> "write", txnid |-> t, key |-> k]
CsAbE(t, r) == [op |-> "abort", txnid |-> t, reason |-> r]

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

LEMMA CsNoLockFresh == NoLock \notin Key /\ NoLock \notin TxnId
  BY TL!NoSetContainsEverything, TL!SMTT("r20") DEF NoLock

LEMMA CsRangeEv == ASSUME NEW S, NEW h \in Seq(S) PROVE Range(h) \subseteq S /\ Range(h) = {h[i] : i \in 1..Len(h)}
  BY TL!SMTT("r20") DEF Range

LEMMA CsPosLemma ==
  ASSUME NEW h \in Seq(CsEv), CsInj(h), NEW i \in 1..Len(h)
  PROVE  CsPos(h, h[i]) = i
  BY TL!SMTT("r20") DEF CsPos, CsInj

LEMMA CsPosRange ==
  ASSUME NEW h \in Seq(CsEv), NEW e \in Range(h)
  PROVE  CsPos(h, e) \in 1..Len(h) /\ h[CsPos(h, e)] = e
  BY TL!SMTT("r20") DEF CsPos, Range

LEMMA CsIndexPos ==
  ASSUME NEW h, NEW e
  PROVE IndexOfOpInHistory(h, e) = IF e \in Range(h) THEN CsPos(h, e) ELSE -1
  BY TL!SMTT("r20") DEF IndexOfOpInHistory, CsPos

LEMMA CsStartPos ==
  ASSUME NEW h, NEW t
  PROVE StartTime(h, t) = CsPos(h, CsBegE(t))
  BY TL!SMTT("r20") DEF StartTime, CsPos, CsBegE

LEMMA CsComChar ==
  ASSUME NEW h \in Seq(CsEv), NEW t
  PROVE  t \in CommittedTxns(h) <=> CsComE(t) \in Range(h)
  <1>1. ASSUME t \in CommittedTxns(h) PROVE CsComE(t) \in Range(h)
    <2>1. PICK e \in Range(h) : e.op = "commit" /\ e.txnid = t
      BY <1>1, TL!SMTT("r20") DEF CommittedTxns, SelectEvents
    <2>2. e \in CsEv
      BY CsRangeEv, TL!SMTT("r20")
    <2>3. e = CsComE(t)
      BY <2>1, <2>2, TL!SMTT("r20") DEF CsEv, CsComE
    <2>. QED BY <2>1, <2>3, TL!SMTT("r20")
  <1>2. ASSUME CsComE(t) \in Range(h) PROVE t \in CommittedTxns(h)
    BY <1>2, TL!SMTT("r20") DEF CommittedTxns, SelectEvents, CsComE
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20")

LEMMA CsKWChar ==
  ASSUME NEW h \in Seq(CsEv), NEW t, NEW k
  PROVE  k \in CsKW(h, t) <=> CsWrE(t, k) \in Range(h)
  <1>1. ASSUME k \in CsKW(h, t) PROVE CsWrE(t, k) \in Range(h)
    <2>1. PICK e \in Range(h) : e.op = "write" /\ e.txnid = t /\ e.key = k
      BY <1>1, TL!SMTT("r20") DEF CsKW, KeysThatTxnHasDoneOperationOn, SelectEvents
    <2>2. e \in CsEv
      BY CsRangeEv, TL!SMTT("r20")
    <2>3. e = CsWrE(t, k)
      BY <2>1, <2>2, TL!SMTT("r20") DEF CsEv, CsWrE
    <2>. QED BY <2>1, <2>3, TL!SMTT("r20")
  <1>2. ASSUME CsWrE(t, k) \in Range(h) PROVE k \in CsKW(h, t)
    BY <1>2, TL!SMTT("r20") DEF CsKW, KeysThatTxnHasDoneOperationOn, SelectEvents, CsWrE
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20")

LEMMA CsKRChar ==
  ASSUME NEW h \in Seq(CsEv), NEW t, NEW k
  PROVE  k \in CsKR(h, t) <=> \E i \in 1..Len(h) : h[i].op = "read" /\ h[i].txnid = t /\ h[i].key = k
  BY TL!SMTT("r20") DEF CsKR, KeysThatTxnHasDoneOperationOn, SelectEvents, Range

LEMMA CsAboChar ==
  ASSUME NEW h \in Seq(CsEv), NEW t
  PROVE  t \in AbortedTxns(h) <=> \E i \in 1..Len(h) : h[i].op = "abort" /\ h[i].txnid = t
  BY TL!SMTT("r20") DEF AbortedTxns, SelectEvents, Range

LEMMA CsAOFChar ==
  ASSUME NEW h \in Seq(CsEv), CsBegFirst(h), NEW t
  PROVE  t \in ActiveOrFinalizedTxns(h) <=> CsBegE(t) \in Range(h)
  <1>1. ASSUME t \in ActiveOrFinalizedTxns(h) PROVE CsBegE(t) \in Range(h)
    <2>1. PICK i \in 1..Len(h) : h[i].txnid = t
      BY <1>1, TL!SMTT("r20") DEF ActiveOrFinalizedTxns, Range
    <2>2. PICK j \in 1..i : h[j] = CsBegE(t)
      BY <2>1, TL!SMTT("r20") DEF CsBegFirst
    <2>. QED BY <2>2, TL!SMTT("r20") DEF Range
  <1>2. ASSUME CsBegE(t) \in Range(h) PROVE t \in ActiveOrFinalizedTxns(h)
    BY <1>2, TL!SMTT("r20") DEF ActiveOrFinalizedTxns, CsBegE
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20")

LEMMA CsActChar ==
  ASSUME NEW h \in Seq(CsEv), CsBegFirst(h), NEW t
  PROVE  t \in ActiveTxns(h) <=> (CsBegE(t) \in Range(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h))
  BY CsAOFChar, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns

LEMMA CsComNotAbo ==
  ASSUME NEW h, CsHist(h), NEW t \in CommittedTxns(h)
  PROVE  t \notin AbortedTxns(h)
  <1>1. CsComE(t) \in Range(h)
    BY CsComChar, TL!SMTT("r20") DEF CsHist
  <1>2. PICK c \in 1..Len(h) : h[c] = CsComE(t)
    BY <1>1, TL!SMTT("r20") DEF Range, CsHist
  <1>. SUFFICES ASSUME t \in AbortedTxns(h) PROVE FALSE
    BY TL!SMTT("r20")
  <1>3. PICK a \in 1..Len(h) : h[a].op = "abort" /\ h[a].txnid = t
    BY CsAboChar, TL!SMTT("r20") DEF CsHist
  <1>4. a <= c /\ c <= a
    BY <1>2, <1>3, TL!SMTT("r20") DEF CsHist, CsTermLast, CsComE
  <1>. QED BY <1>2, <1>3, <1>4, TL!SMTT("r20") DEF CsComE, CsHist
CsSSEmb(s, ss, Test(_)) ==
   \E g \in [1..Len(ss) -> 1..Len(s)] :
      /\ \A i \in 1..Len(ss) : ss[i] = s[g[i]]
      /\ \A i, j \in 1..Len(ss) : i < j => g[i] < g[j]
      /\ \A k \in 1..Len(s) : Test(s[k]) => \E i \in 1..Len(ss) : g[i] = k
      /\ \A i \in 1..Len(ss) : Test(ss[i])

LEMMA CsSelectSeqEmb ==
  ASSUME NEW S, NEW Test(_), NEW s \in Seq(S)
  PROVE  CsSSEmb(s, SelectSeq(s, Test), Test)
<1>. DEFINE P(x) == CsSSEmb(x, SelectSeq(x, Test), Test)
<1>1. P(<<>>)
  <2>1. SelectSeq(<<>>, Test) = <<>>
    BY TL!SMTT("r20")
  <2>2. <<>> \in [1..0 -> 1..0]
    BY TL!SMTT("r20")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r20") DEF CsSSEmb
<1>2. ASSUME NEW x \in Seq(S), NEW e \in S, P(x) PROVE P(Append(x, e))
  <2>. DEFINE ss == SelectSeq(x, Test)
  <2>1. ss \in Seq(S) /\ Len(ss) <= Len(x)
    BY TL!SMTT("r20")
  <2>2. PICK g \in [1..Len(ss) -> 1..Len(x)] :
      /\ \A i \in 1..Len(ss) : ss[i] = x[g[i]]
      /\ \A i, j \in 1..Len(ss) : i < j => g[i] < g[j]
      /\ \A k \in 1..Len(x) : Test(x[k]) => \E i \in 1..Len(ss) : g[i] = k
      /\ \A i \in 1..Len(ss) : Test(ss[i])
    BY <1>2, TL!SMTT("r20") DEF CsSSEmb
  <2>3. CASE Test(e)
    <3>1. SelectSeq(Append(x, e), Test) = Append(ss, e)
      BY <2>3, TL!SMTT("r20")
    <3>. DEFINE g2 == [i \in 1..Len(ss)+1 |-> IF i <= Len(ss) THEN g[i] ELSE Len(x)+1]
    <3>2. Len(Append(ss, e)) = Len(ss) + 1 /\ Len(Append(x, e)) = Len(x) + 1
      BY <2>1, TL!SMTT("r20")
    <3>3. g2 \in [1..Len(Append(ss, e)) -> 1..Len(Append(x, e))]
      BY <2>1, <3>2, TL!SMTT("r20")
    <3>4. \A i \in 1..Len(Append(ss, e)) : Append(ss, e)[i] = Append(x, e)[g2[i]]
      BY <2>1, <2>2, <3>2, TL!SMTT("r20")
    <3>5. \A i, j \in 1..Len(Append(ss, e)) : i < j => g2[i] < g2[j]
      BY <2>1, <2>2, <3>2, TL!SMTT("r20")
    <3>6. \A k \in 1..Len(Append(x, e)) : Test(Append(x, e)[k]) => \E i \in 1..Len(Append(ss, e)) : g2[i] = k
      <4>. SUFFICES ASSUME NEW k \in 1..Len(Append(x, e)), Test(Append(x, e)[k])
                    PROVE \E i \in 1..Len(Append(ss, e)) : g2[i] = k
        BY TL!SMTT("r20")
      <4>1. CASE k = Len(x) + 1
        <5>1. Len(ss) + 1 \in 1..Len(Append(ss, e)) /\ g2[Len(ss) + 1] = k
          BY <2>1, <3>2, <4>1, TL!SMTT("r20")
        <5>. QED BY <5>1, TL!SMTT("r20")
      <4>2. CASE k # Len(x) + 1
        <5>1. k \in 1..Len(x) /\ Test(x[k])
          BY <4>2, <2>1, TL!SMTT("r20")
        <5>2. PICK i \in 1..Len(ss) : g[i] = k
          BY <5>1, <2>2, TL!SMTT("r20")
        <5>3. i \in 1..Len(Append(ss, e)) /\ g2[i] = k
          BY <5>2, <2>1, <3>2, TL!SMTT("r20")
        <5>. QED BY <5>3, TL!SMTT("r20")
      <4>. QED BY <4>1, <4>2, TL!SMTT("r20")
    <3>7. \A i \in 1..Len(Append(ss, e)) : Test(Append(ss, e)[i])
      BY <2>1, <2>2, <2>3, <3>2, TL!SMTT("r20")
    <3>. QED BY <3>1, <3>3, <3>4, <3>5, <3>6, <3>7, TL!SMTT("r20") DEF CsSSEmb
  <2>4. CASE ~Test(e)
    <3>1. SelectSeq(Append(x, e), Test) = ss
      BY <2>4, TL!SMTT("r20")
    <3>2. Len(Append(x, e)) = Len(x) + 1
      BY TL!SMTT("r20")
    <3>3. g \in [1..Len(ss) -> 1..Len(Append(x, e))]
      BY <3>2, <2>1, TL!SMTT("r20")
    <3>4. \A i \in 1..Len(ss) : ss[i] = Append(x, e)[g[i]]
      BY <2>2, <2>1, TL!SMTT("r20")
    <3>5. \A k \in 1..Len(Append(x, e)) : Test(Append(x, e)[k]) => \E i \in 1..Len(ss) : g[i] = k
      BY <2>2, <2>4, <3>2, TL!SMTT("r20")
    <3>. QED BY <3>1, <3>3, <3>4, <3>5, <2>2, TL!SMTT("r20") DEF CsSSEmb
  <2>. QED BY <2>3, <2>4, TL!SMTT("r20")
<1>3. \A x \in Seq(S) : P(x)
  <2>. SUFFICES ASSUME \E x \in Seq(S) : ~P(x) PROVE FALSE
    BY TL!SMTT("r20")
  <2>. DEFINE Bad == {y \in Seq(S) : ~P(y)}
              I == {Len(y) : y \in Bad}
  <2>1. I \in SUBSET Nat /\ I # {}
    BY TL!SMTT("r20")
  <2>2. PICK m \in I : \A j \in I : m <= j
    BY <2>1, CsNatMin, TL!SMTT("r20")
  <2>3. PICK x \in Bad : Len(x) = m
    BY <2>2, TL!SMTT("r20")
  <2>4. x # <<>>
    BY <2>3, <1>1, TL!SMTT("r20")
  <2>. DEFINE y == SubSeq(x, 1, Len(x) - 1)
              e == x[Len(x)]
  <2>5. y \in Seq(S) /\ e \in S /\ Len(y) = Len(x) - 1
    BY <2>3, <2>4, TL!SMTT("r20")
  <2>6. x = Append(y, e)
    BY <2>3, <2>4, <2>5, TL!SMTT("r20")
  <2>7. y \notin Bad
    BY <2>2, <2>3, <2>4, <2>5, TL!SMTT("r20")
  <2>. QED BY <2>3, <2>5, <2>6, <2>7, <1>2, TL!SMTT("r20")
<1>. QED BY <1>3, TL!SMTT("r20")

LEMMA CsRangeExt ==
  ASSUME NEW h, NEW h2, NEW X, Range(h2) = Range(h) \cup X
  PROVE /\ \A t : t \in CommittedTxns(h2) <=> (t \in CommittedTxns(h) \/ \E e \in X : e.op = "commit" /\ e.txnid = t)
        /\ \A t : t \in AbortedTxns(h2) <=> (t \in AbortedTxns(h) \/ \E e \in X : e.op = "abort" /\ e.txnid = t)
        /\ \A t : t \in ActiveOrFinalizedTxns(h2) <=> (t \in ActiveOrFinalizedTxns(h) \/ \E e \in X : e.txnid = t)
        /\ \A t, k : k \in CsKW(h2, t) <=> (k \in CsKW(h, t) \/ \E e \in X : e.op = "write" /\ e.txnid = t /\ e.key = k)
        /\ \A t, k : k \in CsKR(h2, t) <=> (k \in CsKR(h, t) \/ \E e \in X : e.op = "read" /\ e.txnid = t /\ e.key = k)
  <1>1. \A t : t \in CommittedTxns(h2) <=> (t \in CommittedTxns(h) \/ \E e \in X : e.op = "commit" /\ e.txnid = t)
    BY TL!SMTT("r20") DEF CommittedTxns, SelectEvents
  <1>2. \A t : t \in AbortedTxns(h2) <=> (t \in AbortedTxns(h) \/ \E e \in X : e.op = "abort" /\ e.txnid = t)
    BY TL!SMTT("r20") DEF AbortedTxns, SelectEvents
  <1>3. \A t : t \in ActiveOrFinalizedTxns(h2) <=> (t \in ActiveOrFinalizedTxns(h) \/ \E e \in X : e.txnid = t)
    BY TL!SMTT("r20") DEF ActiveOrFinalizedTxns
  <1>4. \A t, k : k \in CsKW(h2, t) <=> (k \in CsKW(h, t) \/ \E e \in X : e.op = "write" /\ e.txnid = t /\ e.key = k)
    BY TL!SMTT("r20") DEF CsKW, KeysThatTxnHasDoneOperationOn, SelectEvents
  <1>5. \A t, k : k \in CsKR(h2, t) <=> (k \in CsKR(h, t) \/ \E e \in X : e.op = "read" /\ e.txnid = t /\ e.key = k)
    BY TL!SMTT("r20") DEF CsKR, KeysThatTxnHasDoneOperationOn, SelectEvents
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, TL!SMTT("r20")

LEMMA CsAppendSeq ==
  ASSUME NEW S, NEW h \in Seq(S), NEW e \in S
  PROVE /\ Append(h, e) \in Seq(S)
        /\ Len(Append(h, e)) = Len(h) + 1
        /\ \A i \in 1..Len(h) : Append(h, e)[i] = h[i]
        /\ Append(h, e)[Len(h) + 1] = e
        /\ Range(Append(h, e)) = Range(h) \cup {e}
  BY TL!SMTT("r20") DEF Range

LEMMA CsAppendHist ==
  ASSUME NEW h, CsHist(h), NEW e \in CsEv, e \notin Range(h),
         e.txnid \notin CommittedTxns(h), e.txnid \notin AbortedTxns(h),
         e.op = "begin" \/ CsBegE(e.txnid) \in Range(h)
  PROVE /\ CsHist(Append(h, e))
        /\ \A x \in Range(h) : CsPos(Append(h, e), x) = CsPos(h, x)
        /\ CsPos(Append(h, e), e) = Len(h) + 1
  <1>. DEFINE h2 == Append(h, e)
  <1>0. h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. h2 \in Seq(CsEv) /\ Len(h2) = Len(h) + 1 /\ (\A i \in 1..Len(h) : h2[i] = h[i]) /\ h2[Len(h) + 1] = e
        /\ Range(h2) = Range(h) \cup {e}
    BY <1>0, CsAppendSeq, TL!SMTT("r20")
  <1>2. CsInj(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2), h2[i] = h2[j] PROVE i = j
      BY TL!SMTT("r20") DEF CsInj
    <2>1. CASE i \in 1..Len(h) /\ j \in 1..Len(h)
      BY <2>1, <1>1, <1>0, TL!SMTT("r20") DEF CsHist, CsInj
    <2>2. CASE i = Len(h) + 1 /\ j \in 1..Len(h)
      BY <2>2, <1>1, <1>0, TL!SMTT("r20") DEF Range
    <2>3. CASE j = Len(h) + 1 /\ i \in 1..Len(h)
      BY <2>3, <1>1, <1>0, TL!SMTT("r20") DEF Range
    <2>. QED BY <2>1, <2>2, <2>3, <1>1, <1>0, TL!SMTT("r20")
  <1>3. CsBegFirst(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2) PROVE \E j \in 1..i : h2[j] = CsBegE(h2[i].txnid)
      BY TL!SMTT("r20") DEF CsBegFirst
    <2>1. CASE i \in 1..Len(h)
      <3>1. PICK j \in 1..i : h[j] = CsBegE(h[i].txnid)
        BY <2>1, TL!SMTT("r20") DEF CsHist, CsBegFirst
      <3>2. j \in 1..Len(h) /\ h2[j] = h[j] /\ h2[i] = h[i]
        BY <3>1, <2>1, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <2>1, <1>0, TL!SMTT("r20")
    <2>2. CASE i = Len(h) + 1 /\ e.op = "begin"
      <3>1. e = CsBegE(e.txnid)
        BY <2>2, TL!SMTT("r20") DEF CsEv, CsBegE
      <3>2. h2[i] = e
        BY <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <2>2, <1>0, TL!SMTT("r20")
    <2>3. CASE i = Len(h) + 1 /\ CsBegE(e.txnid) \in Range(h)
      <3>1. PICK j \in 1..Len(h) : h[j] = CsBegE(e.txnid)
        BY <2>3, <1>0, TL!SMTT("r20") DEF Range
      <3>2. h2[j] = h[j] /\ h2[i] = e /\ j \in 1..i
        BY <3>1, <2>3, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <2>3, <1>0, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, <1>1, <1>0, TL!SMTT("r20")
  <1>4. CsTermLast(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2),
                        h2[i].op \in {"commit", "abort"}, h2[j].txnid = h2[i].txnid
                 PROVE j <= i
      BY TL!SMTT("r20") DEF CsTermLast
    <2>1. CASE i \in 1..Len(h) /\ j \in 1..Len(h)
      BY <2>1, <1>1, <1>0, TL!SMTT("r20") DEF CsHist, CsTermLast
    <2>2. CASE i \in 1..Len(h) /\ j = Len(h) + 1
      <3>1. h[i].op \in {"commit", "abort"} /\ h[i].txnid = e.txnid
        BY <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>2. CASE h[i].op = "commit"
        <4>0. h[i] \in CsEv
          BY <2>2, <1>0, TL!SMTT("r20")
        <4>1. h[i] = CsComE(e.txnid)
          BY <4>0, <3>1, <3>2, TL!SMTT("r20") DEF CsEv, CsComE
        <4>2. CsComE(e.txnid) \in Range(h)
          BY <4>1, <2>2, <1>0, TL!SMTT("r20") DEF Range
        <4>. QED BY <4>2, CsComChar, <1>0, TL!SMTT("r20")
      <3>3. CASE h[i].op = "abort"
        <4>1. e.txnid \in AbortedTxns(h)
          BY <3>1, <3>3, CsAboChar, <1>0, <2>2, TL!SMTT("r20")
        <4>. QED BY <4>1, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <3>3, TL!SMTT("r20")
    <2>3. CASE i = Len(h) + 1
      BY <2>3, <1>1, <1>0, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, <1>1, <1>0, TL!SMTT("r20")
  <1>5. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
    <2>. SUFFICES ASSUME NEW x \in Range(h) PROVE CsPos(h2, x) = CsPos(h, x)
      BY TL!SMTT("r20")
    <2>1. PICK i \in 1..Len(h) : h[i] = x
      BY <1>0, TL!SMTT("r20") DEF Range
    <2>2. CsPos(h, x) = i
      BY <2>1, <1>0, CsPosLemma, TL!SMTT("r20") DEF CsHist
    <2>3. i \in 1..Len(h2) /\ h2[i] = x
      BY <2>1, <1>1, <1>0, TL!SMTT("r20")
    <2>4. CsPos(h2, h2[i]) = i
      BY <2>3, <1>1, <1>2, CsPosLemma, TL!SMTT("r20")
    <2>. QED BY <2>2, <2>3, <2>4, TL!SMTT("r20")
  <1>6. CsPos(h2, e) = Len(h) + 1
    <2>1. Len(h) + 1 \in 1..Len(h2) /\ h2[Len(h) + 1] = e
      BY <1>1, <1>0, TL!SMTT("r20")
    <2>. QED BY <2>1, <1>1, <1>2, CsPosLemma, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, TL!SMTT("r20") DEF CsHist

LEMMA CsBegOrder ==
  ASSUME NEW h, CsHist(h), NEW i \in 1..Len(h)
  PROVE /\ CsBegE(h[i].txnid) \in Range(h)
        /\ CsPos(h, CsBegE(h[i].txnid)) <= i
        /\ h[i] # CsBegE(h[i].txnid) => CsPos(h, CsBegE(h[i].txnid)) < i
  <1>1. PICK j \in 1..i : h[j] = CsBegE(h[i].txnid)
    BY TL!SMTT("r20") DEF CsHist, CsBegFirst
  <1>2. CsPos(h, CsBegE(h[i].txnid)) = j
    BY <1>1, CsPosLemma, TL!SMTT("r20") DEF CsHist
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20") DEF Range, CsHist

LEMMA CsTermOrder ==
  ASSUME NEW h, CsHist(h), NEW i \in 1..Len(h), NEW j \in 1..Len(h),
         h[i].op \in {"commit", "abort"}, h[j].txnid = h[i].txnid, h[j] # h[i]
  PROVE j < i
  BY TL!SMTT("r20") DEF CsHist, CsTermLast

LEMMA CsComFacts ==
  ASSUME NEW h, CsHist(h), NEW t \in CommittedTxns(h)
  PROVE /\ CsComE(t) \in Range(h)
        /\ CsBegE(t) \in Range(h)
        /\ CsPos(h, CsBegE(t)) < CsPos(h, CsComE(t))
        /\ \A k \in CsKW(h, t) : /\ CsWrE(t, k) \in Range(h)
                                 /\ CsPos(h, CsBegE(t)) < CsPos(h, CsWrE(t, k))
                                 /\ CsPos(h, CsWrE(t, k)) < CsPos(h, CsComE(t))
  <1>0. h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. CsComE(t) \in Range(h)
    BY <1>0, CsComChar, TL!SMTT("r20")
  <1>2. PICK c \in 1..Len(h) : h[c] = CsComE(t)
    BY <1>1, <1>0, TL!SMTT("r20") DEF Range
  <1>3. CsPos(h, CsComE(t)) = c
    BY <1>2, <1>0, CsPosLemma, TL!SMTT("r20") DEF CsHist
  <1>4. CsBegE(t) \in Range(h) /\ CsPos(h, CsBegE(t)) < c
    BY <1>2, CsBegOrder, TL!SMTT("r20") DEF CsComE, CsBegE
  <1>5. ASSUME NEW k \in CsKW(h, t)
        PROVE /\ CsWrE(t, k) \in Range(h)
              /\ CsPos(h, CsBegE(t)) < CsPos(h, CsWrE(t, k))
              /\ CsPos(h, CsWrE(t, k)) < CsPos(h, CsComE(t))
    <2>1. CsWrE(t, k) \in Range(h)
      BY <1>0, CsKWChar, TL!SMTT("r20")
    <2>2. PICK w \in 1..Len(h) : h[w] = CsWrE(t, k)
      BY <2>1, <1>0, TL!SMTT("r20") DEF Range
    <2>3. CsPos(h, CsWrE(t, k)) = w
      BY <2>2, <1>0, CsPosLemma, TL!SMTT("r20") DEF CsHist
    <2>4. CsPos(h, CsBegE(t)) < w
      BY <2>2, CsBegOrder, TL!SMTT("r20") DEF CsWrE, CsBegE
    <2>5. w < c
      BY <2>2, <1>2, CsTermOrder, TL!SMTT("r20") DEF CsWrE, CsComE
    <2>. QED BY <2>1, <2>3, <2>4, <2>5, <1>3, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>3, <1>4, <1>5, TL!SMTT("r20")

LEMMA CsKeyBegun ==
  ASSUME NEW h, CsHist(h), NEW t, NEW k, k \in CsKW(h, t) \/ k \in CsKR(h, t)
  PROVE CsBegE(t) \in Range(h)
  <1>0. h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. PICK i \in 1..Len(h) : h[i].txnid = t
    BY <1>0, CsKWChar, CsKRChar, TL!SMTT("r20") DEF Range, CsWrE
  <1>. QED BY <1>1, CsBegOrder, TL!SMTT("r20")

LEMMA CsActFacts ==
  ASSUME NEW h, CsHist(h), NEW t \in ActiveTxns(h)
  PROVE /\ CsBegE(t) \in Range(h)
        /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
        /\ CsComE(t) \notin Range(h)
        /\ \A r : CsAbE(t, r) \notin Range(h)
  <1>0. h \in Seq(CsEv) /\ CsBegFirst(h)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. CsBegE(t) \in Range(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
    BY <1>0, CsActChar, TL!SMTT("r20")
  <1>2. CsComE(t) \notin Range(h)
    BY <1>0, <1>1, CsComChar, TL!SMTT("r20")
  <1>3. \A r : CsAbE(t, r) \notin Range(h)
    BY <1>0, <1>1, CsAboChar, TL!SMTT("r20") DEF Range, CsAbE
  <1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r20")
LEMMA CsTxnIds ==
  ASSUME NEW h \in Seq(CsEv)
  PROVE /\ CommittedTxns(h) \subseteq TxnId
        /\ AbortedTxns(h) \subseteq TxnId
        /\ ActiveOrFinalizedTxns(h) \subseteq TxnId
        /\ ActiveTxns(h) \subseteq TxnId
  <1>1. \A x \in Range(h) : x.txnid \in TxnId
    <2>. SUFFICES ASSUME NEW x \in Range(h) PROVE x.txnid \in TxnId
      BY TL!SMTT("r20")
    <2>1. x \in CsEv
      BY CsRangeEv, TL!SMTT("r20")
    <2>. QED BY <2>1, TL!SMTT("r20") DEF CsEv
  <1>. QED BY <1>1, TL!SMTT("r20") DEF CommittedTxns, AbortedTxns, ActiveOrFinalizedTxns, ActiveTxns, SelectEvents

LEMMA CsSSRange ==
  ASSUME NEW S, NEW Test(_), NEW s \in Seq(S)
  PROVE  /\ SelectSeq(s, Test) \in Seq(S)
         /\ \A e : e \in Range(SelectSeq(s, Test)) <=> (e \in Range(s) /\ Test(e))
  <1>. DEFINE ss == SelectSeq(s, Test)
  <1>1. ss \in Seq(S)
    BY TL!SMTT("r20")
  <1>2. PICK g \in [1..Len(ss) -> 1..Len(s)] :
      /\ \A i \in 1..Len(ss) : ss[i] = s[g[i]]
      /\ \A i, j \in 1..Len(ss) : i < j => g[i] < g[j]
      /\ \A k \in 1..Len(s) : Test(s[k]) => \E i \in 1..Len(ss) : g[i] = k
      /\ \A i \in 1..Len(ss) : Test(ss[i])
    BY CsSelectSeqEmb, TL!Isa DEF CsSSEmb
  <1>3. ASSUME NEW e PROVE e \in Range(ss) <=> (e \in Range(s) /\ Test(e))
    <2>1. ASSUME e \in Range(ss) PROVE e \in Range(s) /\ Test(e)
      <3>1. PICK i \in 1..Len(ss) : ss[i] = e
        BY <2>1, <1>1, TL!SMTT("r20") DEF Range
      <3>. QED BY <3>1, <1>2, TL!SMTT("r20") DEF Range
    <2>2. ASSUME e \in Range(s), Test(e) PROVE e \in Range(ss)
      <3>1. PICK k \in 1..Len(s) : s[k] = e
        BY <2>2, TL!SMTT("r20") DEF Range
      <3>2. PICK i \in 1..Len(ss) : g[i] = k
        BY <3>1, <2>2, <1>2, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <1>2, <1>1, TL!SMTT("r20") DEF Range
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>3, TL!SMTT("r20")

LEMMA CsSSOrder ==
  ASSUME NEW Test(_), NEW s \in Seq(CsEv), CsInj(s)
  PROVE  /\ SelectSeq(s, Test) \in Seq(CsEv)
         /\ CsInj(SelectSeq(s, Test))
         /\ \A e1, e2 \in Range(SelectSeq(s, Test)) :
               CsPos(SelectSeq(s, Test), e1) < CsPos(SelectSeq(s, Test), e2)
                 <=> CsPos(s, e1) < CsPos(s, e2)
  <1>. DEFINE ss == SelectSeq(s, Test)
  <1>1. ss \in Seq(CsEv)
    BY TL!SMTT("r20")
  <1>2. PICK g \in [1..Len(ss) -> 1..Len(s)] :
      /\ \A i \in 1..Len(ss) : ss[i] = s[g[i]]
      /\ \A i, j \in 1..Len(ss) : i < j => g[i] < g[j]
      /\ \A k \in 1..Len(s) : Test(s[k]) => \E i \in 1..Len(ss) : g[i] = k
      /\ \A i \in 1..Len(ss) : Test(ss[i])
    BY CsSelectSeqEmb, TL!Isa DEF CsSSEmb
  <1>3. \A i, j \in 1..Len(ss) : g[i] = g[j] => i = j
    <2>. SUFFICES ASSUME NEW i \in 1..Len(ss), NEW j \in 1..Len(ss), g[i] = g[j], i # j PROVE FALSE
      BY TL!SMTT("r20")
    <2>1. CASE i < j
      <3>1. g[i] < g[j]
        BY <2>1, <1>2, TL!SMTT("r20")
      <3>. QED BY <3>1, TL!SMTT("r20")
    <2>2. CASE j < i
      <3>1. g[j] < g[i]
        BY <2>2, <1>2, TL!SMTT("r20")
      <3>. QED BY <3>1, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>4. CsInj(ss)
    BY <1>2, <1>3, TL!SMTT("r20") DEF CsInj
  <1>5. \A i \in 1..Len(ss) : CsPos(s, ss[i]) = g[i]
    BY <1>2, CsPosLemma, TL!SMTT("r20")
  <1>6. ASSUME NEW e1 \in Range(ss), NEW e2 \in Range(ss)
        PROVE CsPos(ss, e1) < CsPos(ss, e2) <=> CsPos(s, e1) < CsPos(s, e2)
    <2>1. PICK i1 \in 1..Len(ss) : ss[i1] = e1
      BY <1>1, TL!SMTT("r20") DEF Range
    <2>2. PICK i2 \in 1..Len(ss) : ss[i2] = e2
      BY <1>1, TL!SMTT("r20") DEF Range
    <2>3. CsPos(ss, e1) = i1 /\ CsPos(ss, e2) = i2
      BY <2>1, <2>2, <1>1, <1>4, CsPosLemma, TL!SMTT("r20")
    <2>4. CsPos(s, e1) = g[i1] /\ CsPos(s, e2) = g[i2]
      BY <2>1, <2>2, <1>5, TL!SMTT("r20")
    <2>5. i1 < i2 <=> g[i1] < g[i2]
      <3>0. g[i1] \in 1..Len(s) /\ g[i2] \in 1..Len(s)
        BY <1>2, TL!SMTT("r20")
      <3>1. ASSUME i1 < i2 PROVE g[i1] < g[i2]
        BY <3>1, <1>2, TL!SMTT("r20")
      <3>2. ASSUME g[i1] < g[i2] PROVE i1 < i2
        <4>1. CASE i1 = i2
          BY <4>1, <3>2, <3>0, TL!SMTT("r20")
        <4>2. CASE i2 < i1
          <5>1. g[i2] < g[i1]
            BY <4>2, <1>2, TL!SMTT("r20")
          <5>. QED BY <5>1, <3>2, <3>0, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, TL!SMTT("r20")
    <2>. QED BY <2>3, <2>4, <2>5, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>4, <1>6, TL!SMTT("r20")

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

LEMMA CsF0Frame ==
  ASSUME NEW h, NEW h2, CsHist(h), CsHist(h2), CsF0(h),
         \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x),
         \A t \in CommittedTxns(h) : t \in CommittedTxns(h2),
         \A t \in AbortedTxns(h) : t \in AbortedTxns(h2),
         \A t, k : k \in CsKW(h2, t) => k \in CsKW(h, t)
  PROVE CsF0(h2)
  <1>. SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                      t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                      k \in CsKW(h2, t1), k \in CsKW(h2, t2)
               PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                     \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
    BY TL!SMTT("r20") DEF CsF0
  <1>1. t1 \notin AbortedTxns(h) /\ t2 \notin AbortedTxns(h) /\ k \in CsKW(h, t1) /\ k \in CsKW(h, t2)
    BY TL!SMTT("r20")
  <1>2. CsBegE(t1) \in Range(h) /\ CsBegE(t2) \in Range(h)
    BY <1>1, CsKeyBegun, TL!SMTT("r20")
  <1>3. \/ t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
        \/ t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    BY <1>1, TL!SMTT("r20") DEF CsF0
  <1>4. CASE t1 \in CommittedTxns(h) /\ CsPos(h, CsComE(t1)) < CsPos(h, CsBegE(t2))
    <2>1. CsComE(t1) \in Range(h)
      BY <1>4, CsComFacts, TL!SMTT("r20")
    <2>. QED BY <1>4, <2>1, <1>2, TL!SMTT("r20")
  <1>5. CASE t2 \in CommittedTxns(h) /\ CsPos(h, CsComE(t2)) < CsPos(h, CsBegE(t1))
    <2>1. CsComE(t2) \in Range(h)
      BY <1>5, CsComFacts, TL!SMTT("r20")
    <2>. QED BY <1>5, <2>1, <1>2, TL!SMTT("r20")
  <1>. QED BY <1>3, <1>4, <1>5, TL!SMTT("r20")

LEMMA CsF1Frame ==
  ASSUME NEW h, NEW h2, NEW ic, NEW oc, NEW ic2, NEW oc2,
         CsHist(h), CsHist(h2), CsF1(h, ic, oc),
         \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x),
         \A t \in CommittedTxns(h) : t \in CommittedTxns(h2),
         \A t \in AbortedTxns(h) : t \in AbortedTxns(h2),
         \A t, k : k \in CsKW(h2, t) => k \in CsKW(h, t),
         \A t, k : k \in CsKR(h2, t) => k \in CsKR(h, t),
         \A t \in TxnId : t \notin AbortedTxns(h2) => ((oc[t] => oc2[t]) /\ (ic[t] => ic2[t]))
  PROVE CsF1(h2, ic2, oc2)
  <1>. SUFFICES ASSUME NEW r \in TxnId, NEW w \in TxnId, NEW k \in Key,
                      r # w, r \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                      k \in CsKR(h2, r), k \in CsKW(h2, w),
                      r \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(r)),
                      w \in CommittedTxns(h2) => CsPos(h2, CsBegE(r)) < CsPos(h2, CsComE(w))
               PROVE oc2[r] /\ ic2[w]
    BY TL!SMTT("r20") DEF CsF1
  <1>1. r \notin AbortedTxns(h) /\ w \notin AbortedTxns(h) /\ k \in CsKR(h, r) /\ k \in CsKW(h, w)
    BY TL!SMTT("r20")
  <1>2. CsBegE(r) \in Range(h) /\ CsBegE(w) \in Range(h)
    BY <1>1, CsKeyBegun, TL!SMTT("r20")
  <1>3. r \in CommittedTxns(h) => CsPos(h, CsBegE(w)) < CsPos(h, CsComE(r))
    <2>. SUFFICES ASSUME r \in CommittedTxns(h) PROVE CsPos(h, CsBegE(w)) < CsPos(h, CsComE(r))
      BY TL!SMTT("r20")
    <2>1. CsComE(r) \in Range(h)
      BY CsComFacts, TL!SMTT("r20")
    <2>. QED BY <2>1, <1>2, TL!SMTT("r20")
  <1>4. w \in CommittedTxns(h) => CsPos(h, CsBegE(r)) < CsPos(h, CsComE(w))
    <2>. SUFFICES ASSUME w \in CommittedTxns(h) PROVE CsPos(h, CsBegE(r)) < CsPos(h, CsComE(w))
      BY TL!SMTT("r20")
    <2>1. CsComE(w) \in Range(h)
      BY CsComFacts, TL!SMTT("r20")
    <2>. QED BY <2>1, <1>2, TL!SMTT("r20")
  <1>5. oc[r] /\ ic[w]
    BY <1>1, <1>3, <1>4, TL!SMTT("r20") DEF CsF1
  <1>. QED BY <1>5, TL!SMTT("r20")

LEMMA CsLFFrame ==
  ASSUME NEW h, NEW h2, NEW wx, NEW wx2, CsHist(h), CsHist(h2), CsLF(h, wx), CsLW(h, wx),
         \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x),
         \A t \in CommittedTxns(h2) : t \in CommittedTxns(h),
         \A t, k : k \in CsKW(h2, t) => k \in CsKW(h, t),
         \A t \in TxnId : wx2[t] # NoLock => wx2[t] = wx[t]
  PROVE CsLF(h2, wx2)
  <1>. SUFFICES ASSUME NEW t \in TxnId, NEW c \in CommittedTxns(h2),
                      wx2[t] # NoLock, wx2[t] \in CsKW(h2, c)
               PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(t))
    BY TL!SMTT("r20") DEF CsLF
  <1>1. c \in CommittedTxns(h) /\ wx[t] # NoLock /\ wx[t] \in CsKW(h, c)
    BY TL!SMTT("r20")
  <1>2. CsPos(h, CsComE(c)) < CsPos(h, CsBegE(t))
    BY <1>1, TL!SMTT("r20") DEF CsLF
  <1>3. t \in ActiveTxns(h)
    BY <1>1, TL!SMTT("r20") DEF CsLW
  <1>4. CsBegE(t) \in Range(h) /\ CsComE(c) \in Range(h)
    BY <1>1, <1>3, CsActFacts, CsComFacts, TL!SMTT("r20")
  <1>. QED BY <1>2, <1>4, TL!SMTT("r20")

LEMMA CsDLFrame ==
  ASSUME NEW hx, NEW wx, NEW hx2, NEW wx2, CsDL(hx, wx),
         \A t, u \in TxnId : wx2[t] \in hx2[u] => wx[t] \in hx[u]
  PROVE CsDL(hx2, wx2)
  <1>. SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {} PROVE \E t \in S : \A u \in S : wx2[t] \notin hx2[u]
    BY TL!SMTT("r20") DEF CsDL
  <1>1. PICK t \in S : \A u \in S : wx[t] \notin hx[u]
    BY TL!SMTT("r20") DEF CsDL
  <1>. QED BY <1>1, TL!SMTT("r20")

LEMMA CsBeginStep ==
  ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW t \in TxnId, t \notin ActiveOrFinalizedTxns(h)
  PROVE CsInv(Append(h, CsBegE(t)), hx, wx, ic, oc, sr)
  <1>. DEFINE e == CsBegE(t)
              h2 == Append(h, e)
  <1>0. h \in Seq(CsEv) /\ CsHist(h)
    BY TL!SMTT("r20") DEF CsInv, CsHist
  <1>1. e \in CsEv
    BY TL!SMTT("r20") DEF CsEv, CsBegE
  <1>2. e \notin Range(h) /\ t \notin CommittedTxns(h) /\ t \notin AbortedTxns(h)
    BY <1>0, CsAOFChar, TL!SMTT("r20") DEF ActiveOrFinalizedTxns, CommittedTxns, AbortedTxns, SelectEvents, CsBegE, CsInv, CsHist
  <1>3. CsHist(h2) /\ (\A x \in Range(h) : CsPos(h2, x) = CsPos(h, x))
    BY <1>0, <1>1, <1>2, CsAppendHist, TL!SMTT("r20") DEF CsBegE
  <1>4. Range(h2) = Range(h) \cup {e}
    BY <1>0, <1>1, CsAppendSeq, TL!SMTT("r20")
  <1>5. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
        /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(h)
        /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ u = t)
        /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(h, u)
        /\ \A u, k : k \in CsKR(h2, u) <=> k \in CsKR(h, u)
    <2>1. /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(h) \/ \E x \in {e} : x.op = "commit" /\ x.txnid = u)
          /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ \E x \in {e} : x.op = "abort" /\ x.txnid = u)
          /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ \E x \in {e} : x.txnid = u)
          /\ \A u, k : k \in CsKW(h2, u) <=> (k \in CsKW(h, u) \/ \E x \in {e} : x.op = "write" /\ x.txnid = u /\ x.key = k)
          /\ \A u, k : k \in CsKR(h2, u) <=> (k \in CsKR(h, u) \/ \E x \in {e} : x.op = "read" /\ x.txnid = u /\ x.key = k)
      BY <1>4, CsRangeExt, TL!SMTT("r20")
    <2>. QED BY <2>1, TL!SMTT("r20") DEF CsBegE
  <1>6. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) \/ u = t)
    BY <1>5, <1>2, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
  <1>7. CsKW(h, t) = {} /\ CsKR(h, t) = {}
    <2>1. ASSUME NEW k, k \in CsKW(h, t) \/ k \in CsKR(h, t) PROVE FALSE
      <3>1. CsBegE(t) \in Range(h)
        BY <2>1, <1>0, CsKeyBegun, TL!SMTT("r20")
      <3>2. t \in ActiveOrFinalizedTxns(h)
        BY <3>1, <1>0, CsAOFChar, TL!SMTT("r20") DEF CsHist
      <3>. QED BY <3>2, TL!SMTT("r20")
    <2>. QED BY <2>1, TL!SMTT("r20")
  <1>8. t \notin ActiveTxns(h)
    BY TL!SMTT("r20") DEF ActiveTxns
  <1>a. CsTypeOK(h2, hx, wx, ic, oc, sr)
    BY <1>0, <1>1, CsAppendSeq, TL!SMTT("r20") DEF CsInv, CsTypeOK
  <1>b. CsLX(h2, hx)
    BY <1>5, <1>6, <1>7, <1>8, TL!ZenonT(30) DEF CsInv, CsLX
  <1>c. CsLW(h2, wx)
    BY <1>6, TL!SMTT("r20") DEF CsInv, CsLW
  <1>d. CsLS(h2, sr)
    BY <1>5, <1>7, TL!ZenonT(30) DEF CsInv, CsLS
  <1>e. CsLF(h2, wx)
    BY <1>0, <1>3, <1>5, CsLFFrame, TL!SMTT("r20") DEF CsInv
  <1>f. CsF0(h2)
    BY <1>0, <1>3, <1>5, CsF0Frame, TL!SMTT("r20") DEF CsInv
  <1>g. CsF1(h2, ic, oc)
    BY <1>0, <1>3, <1>5, CsF1Frame, TL!SMTT("r20") DEF CsInv
  <1>h. CsF2(h2, ic, oc)
    BY <1>5, TL!SMTT("r20") DEF CsInv, CsF2
  <1>i. CsDL(hx, wx)
    BY TL!SMTT("r20") DEF CsInv
  <1>. QED BY <1>3, <1>a, <1>b, <1>c, <1>d, <1>e, <1>f, <1>g, <1>h, <1>i, TL!SMTT("r20") DEF CsInv

LEMMA CsAbortStep ==
  ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW a \in ActiveTxns(h), NEW r \in STRING
  PROVE CsInv(Append(h, CsAbE(a, r)), [hx EXCEPT ![a] = {}], [wx EXCEPT ![a] = NoLock],
              [ic EXCEPT ![a] = FALSE], [oc EXCEPT ![a] = FALSE], [sr EXCEPT ![a] = {}])
  <1>. DEFINE e == CsAbE(a, r)
              h2 == Append(h, e)
              hx2 == [hx EXCEPT ![a] = {}]
              wx2 == [wx EXCEPT ![a] = NoLock]
              ic2 == [ic EXCEPT ![a] = FALSE]
              oc2 == [oc EXCEPT ![a] = FALSE]
              sr2 == [sr EXCEPT ![a] = {}]
  <1>0. h \in Seq(CsEv) /\ CsHist(h) /\ CsTypeOK(h, hx, wx, ic, oc, sr)
    BY TL!SMTT("r20") DEF CsInv, CsHist
  <1>1. CsBegE(a) \in Range(h) /\ a \notin CommittedTxns(h) /\ a \notin AbortedTxns(h)
        /\ e \notin Range(h)
    BY <1>0, CsActFacts, TL!SMTT("r20")
  <1>2. a \in TxnId
    <2>1. PICK x \in Range(h) : x = CsBegE(a)
      BY <1>1, TL!SMTT("r20")
    <2>2. x \in CsEv
      BY <1>0, CsRangeEv, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20") DEF CsEv, CsBegE
  <1>3. e \in CsEv
    BY <1>2, TL!SMTT("r20") DEF CsEv, CsAbE
  <1>4. CsHist(h2) /\ (\A x \in Range(h) : CsPos(h2, x) = CsPos(h, x))
    BY <1>0, <1>1, <1>3, CsAppendHist, TL!SMTT("r20") DEF CsAbE
  <1>5. Range(h2) = Range(h) \cup {e}
    BY <1>0, <1>3, CsAppendSeq, TL!SMTT("r20")
  <1>6. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u = a)
        /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ u = a)
        /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(h, u)
        /\ \A u, k : k \in CsKR(h2, u) <=> k \in CsKR(h, u)
    BY <1>5, CsRangeExt, TL!SMTT("r20") DEF CsAbE
  <1>7. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # a)
    BY <1>6, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
  <1>8. NoLock \notin Key
    BY CsNoLockFresh, TL!SMTT("r20")
  <1>a. CsTypeOK(h2, hx2, wx2, ic2, oc2, sr2)
    BY <1>0, <1>3, CsAppendSeq, TL!SMTT("r20") DEF CsTypeOK
  <1>b. CsLX(h2, hx2)
    BY <1>0, <1>6, <1>7, TL!ZenonT(30) DEF CsInv, CsLX, CsTypeOK
  <1>c. CsLW(h2, wx2)
    BY <1>0, <1>7, TL!SMTT("r20") DEF CsInv, CsLW, CsTypeOK
  <1>d. CsLS(h2, sr2)
    BY <1>0, <1>6, TL!ZenonT(30) DEF CsInv, CsLS, CsTypeOK
  <1>e. CsLF(h2, wx2)
    <2>1. \A t \in TxnId : wx2[t] # NoLock => wx2[t] = wx[t]
      BY <1>0, TL!SMTT("r20") DEF CsTypeOK
    <2>. QED BY <2>1, <1>0, <1>4, <1>6, CsLFFrame, TL!SMTT("r20") DEF CsInv
  <1>f. CsF0(h2)
    BY <1>0, <1>4, <1>6, CsF0Frame, TL!SMTT("r20") DEF CsInv
  <1>g. CsF1(h2, ic2, oc2)
    <2>1. \A t \in TxnId : t \notin AbortedTxns(h2) => ((oc[t] => oc2[t]) /\ (ic[t] => ic2[t]))
      BY <1>0, <1>6, TL!SMTT("r20") DEF CsTypeOK
    <2>. QED BY <2>1, <1>0, <1>4, <1>6, CsF1Frame, TL!SMTT("r20") DEF CsInv
  <1>h. CsF2(h2, ic2, oc2)
    <2>. SUFFICES ASSUME NEW t \in CommittedTxns(h2) PROVE ~(ic2[t] /\ oc2[t])
      BY TL!SMTT("r20") DEF CsF2
    <2>1. t \in CommittedTxns(h) /\ t # a
      BY <1>6, <1>1, TL!SMTT("r20")
    <2>2. t \in TxnId
      BY <2>1, <1>0, CsTxnIds, TL!SMTT("r20")
    <2>3. ic2[t] = ic[t] /\ oc2[t] = oc[t]
      BY <2>1, <2>2, <1>0, TL!SMTT("r20") DEF CsTypeOK
    <2>. QED BY <2>1, <2>3, TL!SMTT("r20") DEF CsInv, CsF2
  <1>i. CsDL(hx2, wx2)
    <2>1. \A t, u \in TxnId : wx2[t] \in hx2[u] => wx[t] \in hx[u]
      BY <1>0, <1>8, TL!SMTT("r20") DEF CsTypeOK
    <2>. QED BY <2>1, CsDLFrame, TL!SMTT("r20") DEF CsInv
  <1>. QED BY <1>4, <1>a, <1>b, <1>c, <1>d, <1>e, <1>f, <1>g, <1>h, <1>i, TL!SMTT("r20") DEF CsInv

CsWH(h, k) == SelectSeq(h, LAMBDA e : e.op = "write" /\ e.key = k)

LEMMA CsWHRange ==
  ASSUME NEW h \in Seq(CsEv), NEW k
  PROVE /\ CsWH(h, k) \in Seq(CsEv)
        /\ \A e : e \in Range(CsWH(h, k)) <=> (e \in Range(h) /\ e.op = "write" /\ e.key = k)
  BY CsSSRange, TL!Isa DEF CsWH

LEMMA CsCWHRange ==
  ASSUME NEW h \in Seq(CsEv), NEW k
  PROVE /\ CommittedWriteHistoryOfKey(h, k) \in Seq(CsEv)
        /\ \A e : e \in Range(CommittedWriteHistoryOfKey(h, k)) <=> (e \in Range(h) /\ e.op = "write" /\ e.key = k /\ e.txnid \in CommittedTxns(h))
  BY CsSSRange, TL!Isa DEF CommittedWriteHistoryOfKey

LEMMA CsWHOrder ==
  ASSUME NEW h \in Seq(CsEv), CsInj(h), NEW k
  PROVE  /\ CsInj(CsWH(h, k))
         /\ \A e1, e2 \in Range(CsWH(h, k)) :
               CsPos(CsWH(h, k), e1) < CsPos(CsWH(h, k), e2) <=> CsPos(h, e1) < CsPos(h, e2)
  BY CsSSOrder, TL!ZenonT(30) DEF CsWH

LEMMA CsVNDef ==
  ASSUME NEW txn, NEW key
  PROVE VersionIDsOfKeyNewerThanReadByTxn(txn, key) =
          {op.txnid : op \in Range(SubSeq(CsWH(history, key),
                                          CsPos(CsWH(history, key), CsWrE(CHOOSE ver \in VersionThatWouldBeReadBy(txn, key) : TRUE, key)) + 1,
                                          Len(CsWH(history, key))))}
  BY TL!SMTT("r20") DEF VersionIDsOfKeyNewerThanReadByTxn, CsWH, CsPos, CsWrE

LEMMA CsLatestLemma ==
  ASSUME CsHist(history), NEW txn \in ActiveTxns(history), NEW key \in Key,
         LatestCommittedVersionOfKeyWhenTxnBegan(txn, key) # {}
  PROVE \E tv \in CommittedTxns(history) :
           /\ LatestCommittedVersionOfKeyWhenTxnBegan(txn, key) = {tv}
           /\ tv \in TxnId
           /\ CsWrE(tv, key) \in Range(history)
           /\ CsPos(history, CsComE(tv)) < CsPos(history, CsBegE(txn))
  <1>. DEFINE st == CsPos(history, CsBegE(txn))
              hb == SubSeq(history, 1, st)
              cw == CommittedWriteHistoryOfKey(hb, key)
  <1>0. history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. CsBegE(txn) \in Range(history)
    BY CsActFacts, TL!SMTT("r20")
  <1>2. st \in 1..Len(history) /\ history[st] = CsBegE(txn)
    BY <1>0, <1>1, CsPosRange, TL!SMTT("r20")
  <1>3. hb \in Seq(CsEv) /\ Len(hb) = st /\ \A i \in 1..st : hb[i] = history[i]
    BY <1>0, <1>2, TL!SMTT("r20")
  <1>4. LatestCommittedVersionOfKeyWhenTxnBegan(txn, key) = IF Len(cw) = 0 THEN {} ELSE {cw[Len(cw)].txnid}
    BY CsStartPos, TL!SMTT("r20") DEF LatestCommittedVersionOfKeyWhenTxnBegan
  <1>5. Len(cw) # 0
    BY <1>4, TL!SMTT("r20")
  <1>6. cw \in Seq(CsEv) /\ \A e : e \in Range(cw) <=> (e \in Range(hb) /\ e.op = "write" /\ e.key = key /\ e.txnid \in CommittedTxns(hb))
    BY <1>3, CsCWHRange, TL!SMTT("r20")
  <1>7. cw[Len(cw)] \in Range(cw)
    BY <1>5, <1>6, TL!SMTT("r20") DEF Range
  <1>. DEFINE ev == cw[Len(cw)]
              tv == ev.txnid
  <1>8. ev \in Range(hb) /\ ev.op = "write" /\ ev.key = key /\ tv \in CommittedTxns(hb)
    BY <1>6, <1>7, TL!SMTT("r20")
  <1>9. ev \in CsEv
    BY <1>8, <1>3, CsRangeEv, TL!SMTT("r20")
  <1>10. ev = CsWrE(tv, key) /\ tv \in TxnId
    BY <1>8, <1>9, TL!SMTT("r20") DEF CsEv, CsWrE
  <1>11. CsWrE(tv, key) \in Range(history)
    <2>1. PICK i \in 1..st : hb[i] = ev
      BY <1>8, <1>3, TL!SMTT("r20") DEF Range
    <2>. QED BY <2>1, <1>3, <1>2, <1>10, <1>0, TL!SMTT("r20") DEF Range
  <1>12. CsComE(tv) \in Range(hb)
    BY <1>8, <1>3, CsComChar, TL!SMTT("r20")
  <1>13. PICK j \in 1..st : history[j] = CsComE(tv)
    BY <1>12, <1>3, TL!SMTT("r20") DEF Range
  <1>14. j \in 1..Len(history)
    BY <1>13, <1>2, <1>0, TL!SMTT("r20")
  <1>15. CsPos(history, CsComE(tv)) = j
    BY <1>13, <1>14, <1>0, CsPosLemma, TL!SMTT("r20") DEF CsHist
  <1>16. j # st
    BY <1>13, <1>2, TL!SMTT("r20") DEF CsComE, CsBegE
  <1>17. tv \in CommittedTxns(history)
    BY <1>13, <1>14, <1>0, CsComChar, TL!SMTT("r20") DEF Range
  <1>. QED BY <1>4, <1>5, <1>10, <1>11, <1>15, <1>16, <1>17, <1>13, <1>2, TL!SMTT("r20")

LEMMA CsNewerLemma ==
  ASSUME CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks),
         NEW txn \in ActiveTxns(history), NEW key \in Key,
         VersionThatWouldBeReadBy(txn, key) # {},
         NEW w \in CommittedTxns(history), key \in CsKW(history, w),
         CsPos(history, CsBegE(txn)) < CsPos(history, CsComE(w))
  PROVE w \in VersionIDsOfKeyNewerThanReadByTxn(txn, key)
  <1>0. history \in Seq(CsEv) /\ CsHist(history) /\ CsInj(history) /\ CsF0(history) /\ CsLX(history, holdingXLocks)
        /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
    BY TL!SMTT("r20") DEF CsInv, CsHist
  <1>a. txn \in TxnId /\ w \in TxnId
    BY <1>0, CsTxnIds, TL!SMTT("r20")
  <1>b. txn \notin CommittedTxns(history) /\ txn \notin AbortedTxns(history) /\ w \notin AbortedTxns(history)
    BY <1>0, CsActFacts, CsComNotAbo, TL!SMTT("r20")
  <1>c. CsPos(history, CsBegE(txn)) \in Nat /\ CsPos(history, CsComE(w)) \in Nat
    BY <1>0, CsActFacts, CsComFacts, CsPosRange, TL!SMTT("r20")
  <1>1. key \notin holdingXLocks[txn]
    <2>. SUFFICES ASSUME key \in holdingXLocks[txn] PROVE FALSE
      BY TL!SMTT("r20")
    <2>1. key \in CsKW(history, txn)
      BY <1>0, <1>a, TL!SMTT("r20") DEF CsLX
    <2>2. txn # w
      BY <1>b, TL!SMTT("r20")
    <2>3. w \in CommittedTxns(history) /\ CsPos(history, CsComE(w)) < CsPos(history, CsBegE(txn))
      BY <2>1, <2>2, <1>a, <1>b, <1>0, TL!SMTT("r20") DEF CsF0
    <2>. QED BY <2>3, <1>c, TL!SMTT("r20")
  <1>2. VersionThatWouldBeReadBy(txn, key) = LatestCommittedVersionOfKeyWhenTxnBegan(txn, key)
    BY <1>1, TL!SMTT("r20") DEF VersionThatWouldBeReadBy, KeysCurrentlyXLockedByActiveTxn
  <1>3. PICK tv \in CommittedTxns(history) :
           /\ LatestCommittedVersionOfKeyWhenTxnBegan(txn, key) = {tv}
           /\ tv \in TxnId
           /\ CsWrE(tv, key) \in Range(history)
           /\ CsPos(history, CsComE(tv)) < CsPos(history, CsBegE(txn))
    BY <1>0, <1>2, CsLatestLemma, TL!SMTT("r20")
  <1>4. (CHOOSE ver \in VersionThatWouldBeReadBy(txn, key) : TRUE) = tv
    BY <1>2, <1>3, TL!SMTT("r20")
  <1>5. tv # w
    BY <1>3, <1>c, TL!SMTT("r20")
  <1>6. key \in CsKW(history, tv) /\ tv \notin AbortedTxns(history)
    BY <1>3, <1>0, CsKWChar, CsComNotAbo, TL!SMTT("r20")
  <1>7. CsPos(history, CsComE(tv)) < CsPos(history, CsBegE(w))
    <2>1. \/ tv \in CommittedTxns(history) /\ CsPos(history, CsComE(tv)) < CsPos(history, CsBegE(w))
          \/ w \in CommittedTxns(history) /\ CsPos(history, CsComE(w)) < CsPos(history, CsBegE(tv))
      BY <1>5, <1>6, <1>b, <1>a, <1>3, <1>0, TL!SMTT("r20") DEF CsF0
    <2>2. CsPos(history, CsBegE(tv)) < CsPos(history, CsComE(tv))
      BY <1>0, <1>3, CsComFacts, TL!SMTT("r20")
    <2>3. CsPos(history, CsComE(w)) \in Nat /\ CsPos(history, CsBegE(tv)) \in Nat /\ CsPos(history, CsComE(tv)) \in Nat
          /\ CsPos(history, CsBegE(txn)) \in Nat
      BY <1>0, <1>3, CsComFacts, CsActFacts, CsPosRange, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, <1>3, TL!SMTT("r20")
  <1>8. CsPos(history, CsWrE(tv, key)) < CsPos(history, CsWrE(w, key))
    <2>1. CsPos(history, CsWrE(tv, key)) < CsPos(history, CsComE(tv))
      BY <1>0, <1>3, <1>6, CsComFacts, TL!SMTT("r20")
    <2>2. CsPos(history, CsBegE(w)) < CsPos(history, CsWrE(w, key))
      BY <1>0, CsComFacts, TL!SMTT("r20")
    <2>3. CsWrE(w, key) \in Range(history)
      BY <1>0, CsComFacts, TL!SMTT("r20")
    <2>4. CsPos(history, CsWrE(tv, key)) \in Nat /\ CsPos(history, CsComE(tv)) \in Nat
          /\ CsPos(history, CsBegE(w)) \in Nat /\ CsPos(history, CsWrE(w, key)) \in Nat
      BY <1>0, <1>3, <2>3, CsComFacts, CsPosRange, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>4, <1>7, TL!SMTT("r20")
  <1>. DEFINE wh == CsWH(history, key)
              idx == CsPos(wh, CsWrE(tv, key))
              iw == CsPos(wh, CsWrE(w, key))
  <1>9. wh \in Seq(CsEv) /\ CsInj(wh)
        /\ CsWrE(tv, key) \in Range(wh) /\ CsWrE(w, key) \in Range(wh)
    BY <1>0, <1>3, CsWHRange, CsWHOrder, CsComFacts, TL!SMTT("r20") DEF CsWrE
  <1>10. idx < iw
    BY <1>0, <1>9, <1>8, CsWHOrder, TL!SMTT("r20")
  <1>11. idx \in 1..Len(wh) /\ iw \in 1..Len(wh) /\ wh[iw] = CsWrE(w, key)
    BY <1>9, CsPosRange, TL!SMTT("r20")
  <1>12. VersionIDsOfKeyNewerThanReadByTxn(txn, key) = {op.txnid : op \in Range(SubSeq(wh, idx + 1, Len(wh)))}
    BY <1>4, CsVNDef, TL!ZenonT(30)
  <1>13. CsWrE(w, key) \in Range(SubSeq(wh, idx + 1, Len(wh)))
    <2>. DEFINE ns == SubSeq(wh, idx + 1, Len(wh))
    <2>1. ns \in Seq(CsEv) /\ Len(ns) = Len(wh) - idx /\ \A i \in 1..Len(ns) : ns[i] = wh[idx + i]
      BY <1>9, <1>11, TL!SMTT("r20")
    <2>2. iw - idx \in 1..Len(ns)
      BY <2>1, <1>10, <1>11, <1>9, TL!SMTT("r20")
    <2>3. ns[iw - idx] = wh[idx + (iw - idx)]
      BY <2>1, <2>2, TL!SMTT("r20")
    <2>4. idx + (iw - idx) = iw
      BY <1>11, <1>9, TL!SMTT("r20")
    <2>5. ns[iw - idx] = CsWrE(w, key)
      BY <2>3, <2>4, <1>11, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>5, TL!SMTT("r20") DEF Range
  <1>. QED BY <1>12, <1>13, TL!SMTT("r20") DEF CsWrE

CsInvS == CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)

LEMMA CsInternalAbortStep ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW r \in STRING, internalAbort(txn, r)
  PROVE CsInvS'
  <1>1. CsInv(Append(history, CsAbE(txn, r)), [holdingXLocks EXCEPT ![txn] = {}], [waitingForXLock EXCEPT ![txn] = NoLock],
              [inConflict EXCEPT ![txn] = FALSE], [outConflict EXCEPT ![txn] = FALSE], [holdingSIREADlocks EXCEPT ![txn] = {}])
    BY CsAbortStep, TL!SMTT("r20") DEF CsInvS
  <1>. QED BY <1>1, TL!SMTT("r20") DEF internalAbort, CsInvS, CsAbE

LEMMA CsReadStep ==
  ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key, Read(txn, key)
  PROVE CsInvS'
  <1>. DEFINE rv == VersionThatWouldBeReadBy(txn, key)
              vn == VersionIDsOfKeyNewerThanReadByTxn(txn, key)
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ history \in Seq(CsEv) /\ CsHist(history)
        /\ CsLX(history, holdingXLocks) /\ CsLW(history, waitingForXLock) /\ CsLS(history, holdingSIREADlocks)
        /\ CsLF(history, waitingForXLock) /\ CsF0(history) /\ CsF1(history, inConflict, outConflict)
        /\ CsF2(history, inConflict, outConflict) /\ CsDL(holdingXLocks, waitingForXLock)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. txn \in ActiveTxns(history) /\ waitingForXLock[txn] = NoLock /\ key \notin CsKR(history, txn) /\ rv # {}
    BY TL!SMTT("r20") DEF Read, StartedAndCanDoPublicOperation, CsKR
  <1>2. CASE \E x \in vn : x \in CommittedTxns(history) /\ outConflict[x]
    <2>1. internalAbort(txn, "in attempted read, to preserve serializability")
      BY <1>2, TL!SMTT("r20") DEF Read
    <2>2. "in attempted read, to preserve serializability" \in STRING
      BY TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <1>1, CsInternalAbortStep, TL!SMTT("r20")
  <1>3. CASE ~(\E x \in vn : x \in CommittedTxns(history) /\ outConflict[x])
    <2>. DEFINE ver == CHOOSE v \in rv : TRUE
                e == [op |-> "read", txnid |-> txn, key |-> key, ver |-> ver]
                h2 == Append(history, e)
                NI == vn \cup {t \in TxnId \ {txn} : key \in holdingXLocks[t]}
                OB == vn # {} \/ \E o \in TxnId \ {txn} : key \in holdingXLocks[o]
                sr2 == [holdingSIREADlocks EXCEPT ![txn] = @ \union {key}]
                ic2 == [t \in TxnId |-> IF t \in NI THEN TRUE ELSE inConflict[t]]
                oc2 == IF OB THEN [outConflict EXCEPT ![txn] = TRUE] ELSE outConflict
    <2>1. /\ history' = h2
          /\ holdingXLocks' = holdingXLocks /\ waitingForXLock' = waitingForXLock
          /\ holdingSIREADlocks' = sr2
          /\ inConflict' = ic2
          /\ outConflict' = oc2
      BY <1>3, TL!SMTT("r20") DEF Read
    <2>2. ver \in TxnId
      <3>1. CASE key \in holdingXLocks[txn]
        <4>1. rv = {txn}
          BY <3>1, TL!SMTT("r20") DEF VersionThatWouldBeReadBy, KeysCurrentlyXLockedByActiveTxn
        <4>. QED BY <4>1, TL!SMTT("r20")
      <3>2. CASE key \notin holdingXLocks[txn]
        <4>1. rv = LatestCommittedVersionOfKeyWhenTxnBegan(txn, key)
          BY <3>2, TL!SMTT("r20") DEF VersionThatWouldBeReadBy, KeysCurrentlyXLockedByActiveTxn
        <4>2. PICK tv \in CommittedTxns(history) : rv = {tv} /\ tv \in TxnId
          BY <4>1, <1>1, <1>0, CsLatestLemma, TL!SMTT("r20")
        <4>. QED BY <4>2, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, TL!SMTT("r20")
    <2>3. e \in CsEv
      BY <2>2, TL!SMTT("r20") DEF CsEv
    <2>4. e \notin Range(history)
      <3>. SUFFICES ASSUME e \in Range(history) PROVE FALSE
        BY TL!SMTT("r20")
      <3>1. PICK i \in 1..Len(history) : history[i] = e
        BY <1>0, TL!SMTT("r20") DEF Range
      <3>2. key \in CsKR(history, txn)
        BY <3>1, <1>0, CsKRChar, TL!SMTT("r20")
      <3>. QED BY <3>2, <1>1, TL!SMTT("r20")
    <2>5. CsHist(h2) /\ (\A x \in Range(history) : CsPos(h2, x) = CsPos(history, x))
      <3>1. txn \notin CommittedTxns(history) /\ txn \notin AbortedTxns(history) /\ CsBegE(txn) \in Range(history)
        BY <1>0, <1>1, CsActFacts, TL!SMTT("r20")
      <3>. QED BY <3>1, <2>3, <2>4, <1>0, CsAppendHist, TL!SMTT("r20")
    <2>6. Range(h2) = Range(history) \cup {e}
      BY <1>0, <2>3, CsAppendSeq, TL!SMTT("r20")
    <2>7. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(history)
          /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(history)
          /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(history) \/ u = txn)
          /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(history, u)
          /\ \A u, k : k \in CsKR(h2, u) <=> (k \in CsKR(history, u) \/ (u = txn /\ k = key))
      BY <2>6, CsRangeExt, TL!SMTT("r20")
    <2>8. \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(history)
      BY <2>7, <1>1, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
    <2>9. txn \notin CommittedTxns(history) /\ txn \notin AbortedTxns(history)
      BY <1>0, <1>1, CsActFacts, TL!SMTT("r20")
    <2>a. CsTypeOK(h2, holdingXLocks, waitingForXLock, ic2, oc2, sr2)
      BY <1>0, <2>3, CsAppendSeq, TL!ZenonT(30) DEF CsTypeOK
    <2>b. CsLX(h2, holdingXLocks)
      BY <1>0, <2>7, <2>8, TL!ZenonT(30) DEF CsLX
    <2>c. CsLW(h2, waitingForXLock)
      BY <1>0, <2>8, TL!SMTT("r20") DEF CsLW
    <2>d. CsLS(h2, sr2)
      BY <1>0, <2>7, <2>9, TL!ZenonT(30) DEF CsLS, CsTypeOK
    <2>e. CsLF(h2, waitingForXLock)
      BY <1>0, <2>5, <2>7, CsLFFrame, TL!SMTT("r20")
    <2>f. CsF0(h2)
      BY <1>0, <2>5, <2>7, CsF0Frame, TL!SMTT("r20")
    <2>g. CsF1(h2, ic2, oc2)
      <3>. SUFFICES ASSUME NEW r \in TxnId, NEW w \in TxnId, NEW k \in Key,
                          r # w, r \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                          k \in CsKR(h2, r), k \in CsKW(h2, w),
                          r \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(r)),
                          w \in CommittedTxns(h2) => CsPos(h2, CsBegE(r)) < CsPos(h2, CsComE(w))
                   PROVE oc2[r] /\ ic2[w]
        BY TL!SMTT("r20") DEF CsF1
      <3>1. (outConflict[r] => oc2[r]) /\ (inConflict[w] => ic2[w])
        BY <1>0, TL!SMTT("r20") DEF CsTypeOK
      <3>2. r \notin AbortedTxns(history) /\ w \notin AbortedTxns(history) /\ k \in CsKW(history, w)
        BY <2>7, TL!SMTT("r20")
      <3>3. CsBegE(w) \in Range(history)
        BY <3>2, <1>0, CsKeyBegun, TL!SMTT("r20")
      <3>4. CASE k \in CsKR(history, r)
        <4>1. CsBegE(r) \in Range(history)
          BY <3>4, <1>0, CsKeyBegun, TL!SMTT("r20")
        <4>2. r \in CommittedTxns(history) => CsPos(history, CsBegE(w)) < CsPos(history, CsComE(r))
          <5>. SUFFICES ASSUME r \in CommittedTxns(history) PROVE CsPos(history, CsBegE(w)) < CsPos(history, CsComE(r))
            BY TL!SMTT("r20")
          <5>1. CsComE(r) \in Range(history)
            BY <1>0, CsComFacts, TL!SMTT("r20")
          <5>. QED BY <5>1, <3>3, <2>5, <2>7, TL!SMTT("r20")
        <4>3. w \in CommittedTxns(history) => CsPos(history, CsBegE(r)) < CsPos(history, CsComE(w))
          <5>. SUFFICES ASSUME w \in CommittedTxns(history) PROVE CsPos(history, CsBegE(r)) < CsPos(history, CsComE(w))
            BY TL!SMTT("r20")
          <5>1. CsComE(w) \in Range(history)
            BY <1>0, CsComFacts, TL!SMTT("r20")
          <5>. QED BY <5>1, <4>1, <2>5, <2>7, TL!SMTT("r20")
        <4>4. outConflict[r] /\ inConflict[w]
          BY <3>4, <3>2, <4>2, <4>3, <1>0, TL!SMTT("r20") DEF CsF1
        <4>. QED BY <4>4, <3>1, TL!SMTT("r20")
      <3>5. CASE k \notin CsKR(history, r)
        <4>1. r = txn /\ k = key
          BY <3>5, <2>7, TL!SMTT("r20")
        <4>2. w \in ActiveOrFinalizedTxns(history)
          BY <3>3, <1>0, CsAOFChar, TL!SMTT("r20") DEF CsHist
        <4>3. w # txn
          BY <4>1, TL!SMTT("r20")
        <4>4. CASE w \in ActiveTxns(history)
          <5>1. key \in holdingXLocks[w]
            BY <4>4, <4>1, <3>2, <1>0, TL!SMTT("r20") DEF CsLX
          <5>2. w \in NI /\ OB
            BY <5>1, <4>3, TL!SMTT("r20")
          <5>. QED BY <5>2, <4>1, <1>0, TL!SMTT("r20") DEF CsTypeOK
        <4>5. CASE w \notin ActiveTxns(history)
          <5>1. w \in CommittedTxns(history)
            BY <4>5, <4>2, <3>2, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
          <5>2. CsPos(h2, CsBegE(txn)) < CsPos(h2, CsComE(w))
            BY <5>1, <4>1, <2>7, TL!SMTT("r20")
          <5>3. CsBegE(txn) \in Range(history) /\ CsComE(w) \in Range(history)
            BY <5>1, <1>0, <1>1, CsActFacts, CsComFacts, TL!SMTT("r20")
          <5>4. CsPos(history, CsBegE(txn)) < CsPos(history, CsComE(w))
            BY <5>2, <5>3, <2>5, TL!SMTT("r20")
          <5>5. w \in vn
            BY <5>1, <5>4, <1>1, <4>1, <3>2, CsNewerLemma, TL!SMTT("r20") DEF CsInvS
          <5>6. w \in NI /\ OB
            BY <5>5, TL!SMTT("r20")
          <5>. QED BY <5>6, <4>1, <1>0, TL!SMTT("r20") DEF CsTypeOK
        <4>. QED BY <4>4, <4>5, TL!SMTT("r20")
      <3>. QED BY <3>4, <3>5, TL!SMTT("r20")
    <2>h. CsF2(h2, ic2, oc2)
      <3>. SUFFICES ASSUME NEW t \in CommittedTxns(h2) PROVE ~(ic2[t] /\ oc2[t])
        BY TL!SMTT("r20") DEF CsF2
      <3>1. t \in CommittedTxns(history) /\ t \in TxnId /\ t # txn
        BY <2>7, <2>9, <1>0, CsTxnIds, TL!SMTT("r20")
      <3>2. oc2[t] = outConflict[t]
        BY <3>1, <1>0, TL!SMTT("r20") DEF CsTypeOK
      <3>3. CASE t \in NI
        <4>1. t \notin ActiveTxns(history)
          BY <3>1, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
        <4>2. key \notin holdingXLocks[t]
          BY <4>1, <3>1, <1>0, TL!SMTT("r20") DEF CsLX
        <4>3. t \in vn
          BY <3>3, <4>2, TL!SMTT("r20")
        <4>. QED BY <4>3, <3>1, <3>2, <1>3, TL!SMTT("r20")
      <3>4. CASE t \notin NI
        <4>1. ic2[t] = inConflict[t]
          BY <3>4, <3>1, TL!SMTT("r20")
        <4>. QED BY <4>1, <3>1, <3>2, <1>0, TL!SMTT("r20") DEF CsF2
      <3>. QED BY <3>3, <3>4, TL!SMTT("r20")
    <2>i. CsDL(holdingXLocks, waitingForXLock)
      BY <1>0, TL!SMTT("r20")
    <2>j. CsInv(h2, holdingXLocks, waitingForXLock, ic2, oc2, sr2)
      BY <2>5, <2>a, <2>b, <2>c, <2>d, <2>e, <2>f, <2>g, <2>h, <2>i, TL!SMTT("r20") DEF CsInv
    <2>. QED BY <2>1, <2>j, TL!SMTT("r20") DEF CsInvS
  <1>. QED BY <1>2, <1>3, TL!SMTT("r20")

LEMMA CsFCWLemma ==
  ASSUME CsHist(history), NEW txn \in ActiveTxns(history), NEW key,
         WritersCommittedToKeySinceTxnBegan(txn, key) = {}
  PROVE \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn))
  <1>. SUFFICES ASSUME NEW c \in CommittedTxns(history), key \in CsKW(history, c),
                      ~(CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn)))
               PROVE FALSE
    BY TL!SMTT("r20")
  <1>. DEFINE st == CsPos(history, CsBegE(txn))
              p == CsPos(history, CsComE(c))
              hs == SubSeq(history, st, Len(history))
  <1>0. history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. st \in 1..Len(history) /\ p \in 1..Len(history) /\ history[p] = CsComE(c)
    BY <1>0, CsActFacts, CsComFacts, CsPosRange, TL!SMTT("r20")
  <1>2. p \in st..Len(history)
    BY <1>1, TL!SMTT("r20")
  <1>3. hs \in Seq(CsEv) /\ Len(hs) = Len(history) - st + 1 /\ \A i \in 1..Len(hs) : hs[i] = history[st + i - 1]
    BY <1>0, <1>1, TL!SMTT("r20")
  <1>4. p - st + 1 \in 1..Len(hs) /\ hs[p - st + 1] = history[p]
    <2>1. p - st + 1 \in 1..Len(hs)
      BY <1>1, <1>2, <1>3, <1>0, TL!SMTT("r20")
    <2>2. hs[p - st + 1] = history[st + (p - st + 1) - 1]
      BY <2>1, <1>3, TL!SMTT("r20")
    <2>3. st + (p - st + 1) - 1 = p
      BY <1>1, <1>0, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r20")
  <1>5. CsComE(c) \in Range(hs)
    BY <1>4, <1>1, <1>3, TL!SMTT("r20") DEF Range
  <1>6. c \in CommittedTxns(hs)
    BY <1>5, <1>3, CsComChar, TL!SMTT("r20")
  <1>7. c \in WritersCommittedToKeySinceTxnBegan(txn, key)
    BY <1>6, CsStartPos, TL!SMTT("r20") DEF WritersCommittedToKeySinceTxnBegan, CsKW
  <1>. QED BY <1>7, TL!SMTT("r20")

LEMMA CsAcquireStep ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         key \notin KeysCurrentlyXLockedByAnyTxn,
         \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn)),
         HelperWriteCanAcquireXLock(txn, key)
  PROVE CsInvS'
  <1>. DEFINE OW == findConcurrentSIREADlockOwners(txn, key)
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ history \in Seq(CsEv) /\ CsHist(history)
        /\ CsLX(history, holdingXLocks) /\ CsLW(history, waitingForXLock) /\ CsLS(history, holdingSIREADlocks)
        /\ CsLF(history, waitingForXLock) /\ CsF0(history) /\ CsF1(history, inConflict, outConflict)
        /\ CsF2(history, inConflict, outConflict) /\ CsDL(holdingXLocks, waitingForXLock)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>a. txn \in TxnId /\ txn \notin CommittedTxns(history) /\ txn \notin AbortedTxns(history) /\ CsBegE(txn) \in Range(history)
    BY <1>0, CsTxnIds, CsActFacts, TL!SMTT("r20")
  <1>b. \A t \in TxnId : key \notin holdingXLocks[t]
    BY <1>0, TL!SMTT("r20") DEF KeysCurrentlyXLockedByAnyTxn, Range, CsTypeOK
  <1>1. CASE OW # {} /\ \E o \in OW : o \in CommittedTxns(history) \/ inConflict[o]
    <2>1. internalAbort(txn, "in attempted write, to preserve serializability")
      BY <1>1, TL!SMTT("r20") DEF HelperWriteCanAcquireXLock
    <2>2. "in attempted write, to preserve serializability" \in STRING
      BY TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, CsInternalAbortStep, TL!SMTT("r20")
  <1>2. CASE ~(OW # {} /\ \E o \in OW : o \in CommittedTxns(history) \/ inConflict[o])
    <2>. DEFINE e == [op |-> "write", txnid |-> txn, key |-> key]
                h2 == Append(history, e)
                hx2 == [holdingXLocks EXCEPT ![txn] = @ \union {key}]
                wx2 == [waitingForXLock EXCEPT ![txn] = NoLock]
                oc2 == [t \in TxnId |-> IF t \in OW THEN TRUE ELSE outConflict[t]]
                ic2 == IF OW # {} THEN [inConflict EXCEPT ![txn] = TRUE] ELSE inConflict
    <2>1. /\ history' = h2 /\ holdingXLocks' = hx2 /\ waitingForXLock' = wx2
          /\ outConflict' = oc2 /\ inConflict' = ic2 /\ holdingSIREADlocks' = holdingSIREADlocks
      <3>1. CASE OW # {}
        BY <3>1, <1>2, TL!SMTT("r20") DEF HelperWriteCanAcquireXLock, snapshotIsolationWriteAction
      <3>2. CASE OW = {}
        <4>1. oc2 = outConflict
          BY <3>2, <1>0, TL!SMTT("r20") DEF CsTypeOK
        <4>. QED BY <3>2, <4>1, TL!SMTT("r20") DEF HelperWriteCanAcquireXLock, snapshotIsolationWriteAction
      <3>. QED BY <3>1, <3>2, TL!SMTT("r20")
    <2>2. e = CsWrE(txn, key) /\ e \in CsEv
      BY <1>a, TL!SMTT("r20") DEF CsWrE, CsEv
    <2>3. e \notin Range(history)
      <3>1. key \notin CsKW(history, txn)
        BY <1>b, <1>a, <1>0, TL!SMTT("r20") DEF CsLX
      <3>. QED BY <3>1, <2>2, <1>0, CsKWChar, TL!SMTT("r20")
    <2>4. CsHist(h2) /\ (\A x \in Range(history) : CsPos(h2, x) = CsPos(history, x)) /\ CsPos(h2, e) = Len(history) + 1
      BY <1>a, <2>2, <2>3, <1>0, CsAppendHist, TL!SMTT("r20")
    <2>5. Range(h2) = Range(history) \cup {e}
      BY <1>0, <2>2, CsAppendSeq, TL!SMTT("r20")
    <2>6. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(history)
          /\ \A u : u \in AbortedTxns(h2) <=> u \in AbortedTxns(history)
          /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(history) \/ u = txn)
          /\ \A u, k : k \in CsKW(h2, u) <=> (k \in CsKW(history, u) \/ (u = txn /\ k = key))
          /\ \A u, k : k \in CsKR(h2, u) <=> k \in CsKR(history, u)
      BY <2>5, CsRangeExt, TL!SMTT("r20")
    <2>7. \A u : u \in ActiveTxns(h2) <=> u \in ActiveTxns(history)
      BY <2>6, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
    <2>8. NoLock \notin Key
      BY CsNoLockFresh, TL!SMTT("r20")
    <2>a. CsTypeOK(h2, hx2, wx2, ic2, oc2, holdingSIREADlocks)
      BY <1>0, <2>2, CsAppendSeq, TL!SMTT("r20") DEF CsTypeOK
    <2>b. CsLX(h2, hx2)
      BY <1>0, <2>6, <2>7, <1>a, TL!ZenonT(30) DEF CsLX, CsTypeOK
    <2>c. CsLW(h2, wx2)
      BY <1>0, <2>7, TL!SMTT("r20") DEF CsLW, CsTypeOK
    <2>d. CsLS(h2, holdingSIREADlocks)
      BY <1>0, <2>6, TL!ZenonT(30) DEF CsLS
    <2>e. CsLF(h2, wx2)
      <3>. SUFFICES ASSUME NEW t \in TxnId, NEW c \in CommittedTxns(h2),
                          wx2[t] # NoLock, wx2[t] \in CsKW(h2, c)
                   PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(t))
        BY TL!SMTT("r20") DEF CsLF
      <3>1. t # txn /\ wx2[t] = waitingForXLock[t] /\ c \in CommittedTxns(history) /\ c # txn
        BY <1>0, <2>6, <1>a, TL!SMTT("r20") DEF CsTypeOK
      <3>2. waitingForXLock[t] \in CsKW(history, c)
        BY <3>1, <2>6, TL!SMTT("r20")
      <3>3. CsPos(history, CsComE(c)) < CsPos(history, CsBegE(t))
        BY <3>1, <3>2, <1>0, TL!SMTT("r20") DEF CsLF
      <3>4. t \in ActiveTxns(history)
        BY <3>1, <1>0, TL!SMTT("r20") DEF CsLW
      <3>5. CsBegE(t) \in Range(history) /\ CsComE(c) \in Range(history)
        BY <3>1, <3>4, <1>0, CsActFacts, CsComFacts, TL!SMTT("r20")
      <3>. QED BY <3>3, <3>5, <2>4, TL!SMTT("r20")
    <2>f. CsF0(h2)
      <3>. SUFFICES ASSUME NEW t1 \in TxnId, NEW t2 \in TxnId, NEW k \in Key,
                          t1 # t2, t1 \notin AbortedTxns(h2), t2 \notin AbortedTxns(h2),
                          k \in CsKW(h2, t1), k \in CsKW(h2, t2)
                   PROVE \/ t1 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t1)) < CsPos(h2, CsBegE(t2))
                         \/ t2 \in CommittedTxns(h2) /\ CsPos(h2, CsComE(t2)) < CsPos(h2, CsBegE(t1))
        BY TL!SMTT("r20") DEF CsF0
      <3>1. t1 \notin AbortedTxns(history) /\ t2 \notin AbortedTxns(history)
        BY <2>6, TL!SMTT("r20")
      <3>2. ASSUME NEW u \in TxnId, NEW v \in TxnId, u # v, u = txn, k = key, v \notin AbortedTxns(history),
                   key \in CsKW(history, v)
            PROVE v \in CommittedTxns(history) /\ CsPos(history, CsComE(v)) < CsPos(history, CsBegE(u))
        <4>1. v \in ActiveOrFinalizedTxns(history)
          BY <3>2, <1>0, CsKeyBegun, CsAOFChar, TL!SMTT("r20") DEF CsHist
        <4>2. v \notin ActiveTxns(history)
          BY <3>2, <1>b, <1>0, TL!SMTT("r20") DEF CsLX
        <4>3. v \in CommittedTxns(history)
          BY <4>1, <4>2, <3>2, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
        <4>. QED BY <4>3, <3>2, TL!SMTT("r20")
      <3>3. CASE k \in CsKW(history, t1) /\ k \in CsKW(history, t2)
        <4>1. CsBegE(t1) \in Range(history) /\ CsBegE(t2) \in Range(history)
          BY <3>3, <1>0, CsKeyBegun, TL!SMTT("r20")
        <4>2. \/ t1 \in CommittedTxns(history) /\ CsPos(history, CsComE(t1)) < CsPos(history, CsBegE(t2))
              \/ t2 \in CommittedTxns(history) /\ CsPos(history, CsComE(t2)) < CsPos(history, CsBegE(t1))
          BY <3>3, <3>1, <1>0, TL!SMTT("r20") DEF CsF0
        <4>3. \A u \in CommittedTxns(history) : CsComE(u) \in Range(history)
          BY <1>0, CsComFacts, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, <4>3, <2>4, <2>6, TL!SMTT("r20")
      <3>4. CASE ~(k \in CsKW(history, t1)) 
        <4>1. t1 = txn /\ k = key /\ key \in CsKW(history, t2)
          BY <3>4, <2>6, TL!SMTT("r20")
        <4>2. t2 \in CommittedTxns(history) /\ CsPos(history, CsComE(t2)) < CsPos(history, CsBegE(t1))
          BY <4>1, <3>2, <3>1, TL!SMTT("r20")
        <4>3. CsComE(t2) \in Range(history)
          BY <4>2, <1>0, CsComFacts, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, <4>3, <1>a, <2>4, <2>6, TL!SMTT("r20")
      <3>5. CASE ~(k \in CsKW(history, t2))
        <4>1. t2 = txn /\ k = key /\ key \in CsKW(history, t1)
          BY <3>5, <2>6, TL!SMTT("r20")
        <4>2. t1 \in CommittedTxns(history) /\ CsPos(history, CsComE(t1)) < CsPos(history, CsBegE(t2))
          BY <4>1, <3>2, <3>1, TL!SMTT("r20")
        <4>3. CsComE(t1) \in Range(history)
          BY <4>2, <1>0, CsComFacts, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, <4>3, <1>a, <2>4, <2>6, TL!SMTT("r20")
      <3>. QED BY <3>3, <3>4, <3>5, TL!SMTT("r20")
    <2>g. CsF1(h2, ic2, oc2)
      <3>. SUFFICES ASSUME NEW r \in TxnId, NEW w \in TxnId, NEW k \in Key,
                          r # w, r \notin AbortedTxns(h2), w \notin AbortedTxns(h2),
                          k \in CsKR(h2, r), k \in CsKW(h2, w),
                          r \in CommittedTxns(h2) => CsPos(h2, CsBegE(w)) < CsPos(h2, CsComE(r)),
                          w \in CommittedTxns(h2) => CsPos(h2, CsBegE(r)) < CsPos(h2, CsComE(w))
                   PROVE oc2[r] /\ ic2[w]
        BY TL!SMTT("r20") DEF CsF1
      <3>1. (outConflict[r] => oc2[r]) /\ (inConflict[w] => ic2[w])
        BY <1>0, TL!SMTT("r20") DEF CsTypeOK
      <3>2. r \notin AbortedTxns(history) /\ w \notin AbortedTxns(history) /\ k \in CsKR(history, r)
        BY <2>6, TL!SMTT("r20")
      <3>3. CsBegE(r) \in Range(history)
        BY <3>2, <1>0, CsKeyBegun, TL!SMTT("r20")
      <3>4. CASE k \in CsKW(history, w)
        <4>1. CsBegE(w) \in Range(history)
          BY <3>4, <1>0, CsKeyBegun, TL!SMTT("r20")
        <4>2. r \in CommittedTxns(history) => CsPos(history, CsBegE(w)) < CsPos(history, CsComE(r))
          <5>. SUFFICES ASSUME r \in CommittedTxns(history) PROVE CsPos(history, CsBegE(w)) < CsPos(history, CsComE(r))
            BY TL!SMTT("r20")
          <5>1. CsComE(r) \in Range(history)
            BY <1>0, CsComFacts, TL!SMTT("r20")
          <5>. QED BY <5>1, <4>1, <2>4, <2>6, TL!SMTT("r20")
        <4>3. w \in CommittedTxns(history) => CsPos(history, CsBegE(r)) < CsPos(history, CsComE(w))
          <5>. SUFFICES ASSUME w \in CommittedTxns(history) PROVE CsPos(history, CsBegE(r)) < CsPos(history, CsComE(w))
            BY TL!SMTT("r20")
          <5>1. CsComE(w) \in Range(history)
            BY <1>0, CsComFacts, TL!SMTT("r20")
          <5>. QED BY <5>1, <3>3, <2>4, <2>6, TL!SMTT("r20")
        <4>4. outConflict[r] /\ inConflict[w]
          BY <3>4, <3>2, <4>2, <4>3, <1>0, TL!SMTT("r20") DEF CsF1
        <4>. QED BY <4>4, <3>1, TL!SMTT("r20")
      <3>5. CASE k \notin CsKW(history, w)
        <4>1. w = txn /\ k = key
          BY <3>5, <2>6, TL!SMTT("r20")
        <4>2. key \in holdingSIREADlocks[r]
          BY <3>2, <4>1, <1>0, TL!SMTT("r20") DEF CsLS
        <4>3. r \in CommittedTxns(history) => IndexOfOpInHistory(history, [op |-> "commit", txnid |-> r]) > IndexOfOpInHistory(history, [op |-> "begin", txnid |-> txn])
          <5>. SUFFICES ASSUME r \in CommittedTxns(history)
                        PROVE IndexOfOpInHistory(history, CsComE(r)) > IndexOfOpInHistory(history, CsBegE(txn))
            BY TL!SMTT("r20") DEF CsComE, CsBegE
          <5>1. CsComE(r) \in Range(history)
            BY <1>0, CsComFacts, TL!SMTT("r20")
          <5>2. CsPos(history, CsBegE(txn)) < CsPos(history, CsComE(r))
            BY <5>1, <1>a, <2>4, <2>6, <4>1, TL!SMTT("r20")
          <5>. QED BY <5>1, <5>2, <1>a, CsIndexPos, TL!SMTT("r20")
        <4>4. r \in OW
          BY <4>2, <4>3, <4>1, TL!SMTT("r20") DEF findConcurrentSIREADlockOwners
        <4>5. oc2[r] = TRUE /\ ic2[txn] = TRUE
          BY <4>4, <1>a, <1>0, TL!SMTT("r20") DEF CsTypeOK
        <4>. QED BY <4>5, <4>1, TL!SMTT("r20")
      <3>. QED BY <3>4, <3>5, TL!SMTT("r20")
    <2>h. CsF2(h2, ic2, oc2)
      <3>. SUFFICES ASSUME NEW t \in CommittedTxns(h2) PROVE ~(ic2[t] /\ oc2[t])
        BY TL!SMTT("r20") DEF CsF2
      <3>1. t \in CommittedTxns(history) /\ t \in TxnId /\ t # txn
        BY <2>6, <1>a, <1>0, CsTxnIds, TL!SMTT("r20")
      <3>2. t \notin OW
        BY <3>1, <1>2, TL!SMTT("r20")
      <3>3. ic2[t] = inConflict[t] /\ oc2[t] = outConflict[t]
        BY <3>1, <3>2, <1>0, TL!SMTT("r20") DEF CsTypeOK
      <3>. QED BY <3>1, <3>3, <1>0, TL!SMTT("r20") DEF CsF2
    <2>i. CsDL(hx2, wx2)
      <3>. SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {} PROVE \E t \in S : \A u \in S : wx2[t] \notin hx2[u]
        BY TL!SMTT("r20") DEF CsDL
      <3>1. CASE txn \in S
        <4>1. \A u \in S : wx2[txn] \notin hx2[u]
          BY <1>0, <1>a, <2>8, TL!SMTT("r20") DEF CsTypeOK
        <4>. QED BY <4>1, <3>1, TL!SMTT("r20")
      <3>2. CASE txn \notin S
        <4>1. PICK t \in S : \A u \in S : waitingForXLock[t] \notin holdingXLocks[u]
          BY <1>0, TL!SMTT("r20") DEF CsDL
        <4>2. \A u \in S : wx2[t] \notin hx2[u]
          BY <4>1, <3>2, <1>0, TL!SMTT("r20") DEF CsTypeOK
        <4>. QED BY <4>2, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, TL!SMTT("r20")
    <2>j. CsInv(h2, hx2, wx2, ic2, oc2, holdingSIREADlocks)
      BY <2>4, <2>a, <2>b, <2>c, <2>d, <2>e, <2>f, <2>g, <2>h, <2>i, TL!SMTT("r20") DEF CsInv
    <2>. QED BY <2>1, <2>j, TL!SMTT("r20") DEF CsInvS
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20")

LEMMA CsFinishStep ==
  ASSUME CsInvS, NEW txn \in TxnId, FinishBlockedWrite(txn)
  PROVE CsInvS'
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsHist(history) /\ CsLW(history, waitingForXLock) /\ CsLF(history, waitingForXLock)
    BY TL!SMTT("r20") DEF CsInvS, CsInv
  <1>. DEFINE key == waitingForXLock[txn]
  <1>1. key # NoLock /\ key \notin KeysCurrentlyXLockedByAnyTxn /\ HelperWriteCanAcquireXLock(txn, key)
    BY TL!SMTT("r20") DEF FinishBlockedWrite
  <1>2. txn \in ActiveTxns(history) /\ key \in Key
    BY <1>0, <1>1, TL!SMTT("r20") DEF CsLW, CsTypeOK
  <1>3. \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn))
    BY <1>0, <1>1, TL!SMTT("r20") DEF CsLF
  <1>. QED BY <1>1, <1>2, <1>3, CsAcquireStep, TL!SMTT("r20")

LEMMA CsFSBridge == \A S : /\ FS!IsFiniteSet(S) <=> IsFiniteSet(S)
                           /\ FS!Cardinality(S) = Cardinality(S)
  BY TL!ZenonT(30) DEF FS!IsFiniteSet, IsFiniteSet, FS!Cardinality, Cardinality

CsFCW == "forced by First Committer Wins"
CsABDef(g, R) == IF R = {} THEN <<>>
                 ELSE <<[op |-> "abort", txnid |-> CHOOSE t \in R : TRUE, reason |-> "forced by First Committer Wins"]>>
                      \o g[R \ {CHOOSE t \in R : TRUE}]
CsABFun(L) == CHOOSE g : g = [R \in SUBSET L |-> CsABDef(g, R)]
CsCardRel(L) == {pr \in (SUBSET L) \X (SUBSET L) : Cardinality(pr[1]) < Cardinality(pr[2])}

LEMMA CsCardRelWF ==
  ASSUME NEW L, IsFiniteSet(L)
  PROVE FS!IsWellFoundedOn(CsCardRel(L), SUBSET L)
  <1>1. \A s \in SUBSET L : Cardinality(s) \in Nat
    BY CsFSBridge, FS!FS_Subset, FS!FS_CardinalityType, TL!SMTT("r20")
  <1>2. \A T \in SUBSET (SUBSET L) : T # {} => \E x \in T : \A y \in T : ~(<<y, x>> \in CsCardRel(L))
    <2>. SUFFICES ASSUME NEW T \in SUBSET (SUBSET L), T # {}
                 PROVE \E x \in T : \A y \in T : ~(<<y, x>> \in CsCardRel(L))
      BY TL!SMTT("r20")
    <2>. DEFINE C == {Cardinality(x) : x \in T}
    <2>1. C \subseteq Nat /\ C # {}
      BY <1>1, TL!SMTT("r20")
    <2>2. FS!IsWellFoundedOn(FS!OpToRel(<, Nat), Nat)
      BY FS!NatLessThanWellFounded, TL!SMTT("r20")
    <2>3. PICK n \in C : \A m \in C : ~(<<m, n>> \in FS!OpToRel(<, Nat))
      BY <2>1, <2>2, FS!WFMin, TL!SMTT("r20")
    <2>4. \A m \in C : ~(m < n)
      BY <2>3, <2>1, TL!SMTT("r20") DEF FS!OpToRel
    <2>5. PICK x \in T : Cardinality(x) = n
      BY <2>3, TL!SMTT("r20")
    <2>. QED BY <2>4, <2>5, TL!SMTT("r20") DEF CsCardRel
  <1>. QED BY <1>2, FS!MinWF, TL!SMTT("r20")

LEMMA CsABFixpoint ==
  ASSUME NEW L, IsFiniteSet(L)
  PROVE CsABFun(L) = [R \in SUBSET L |-> CsABDef(CsABFun(L), R)]
  <1>1. FS!IsWellFoundedOn(CsCardRel(L), SUBSET L)
    BY CsCardRelWF, TL!SMTT("r20")
  <1>2. FS!WFDefOn(CsCardRel(L), SUBSET L, CsABDef)
    <2>. SUFFICES ASSUME NEW g, NEW h, NEW x \in SUBSET L,
                        \A y \in FS!SetLessThan(x, CsCardRel(L), SUBSET L) : g[y] = h[y]
                 PROVE CsABDef(g, x) = CsABDef(h, x)
      BY TL!SMTT("r20") DEF FS!WFDefOn
    <2>1. CASE x = {}
      BY <2>1, TL!SMTT("r20") DEF CsABDef
    <2>2. CASE x # {}
      <3>. DEFINE t0 == CHOOSE t \in x : TRUE
                  y0 == x \ {t0}
      <3>1. t0 \in x
        BY <2>2, TL!SMTT("r20")
      <3>2. IsFiniteSet(x) /\ Cardinality(x) \in Nat
        BY CsFSBridge, FS!FS_Subset, FS!FS_CardinalityType, TL!SMTT("r20")
      <3>3. IsFiniteSet(y0) /\ Cardinality(y0) = Cardinality(x) - 1
        BY <3>1, <3>2, CsFSBridge, FS!FS_RemoveElement, TL!SMTT("r20")
      <3>4. y0 \in SUBSET L /\ Cardinality(y0) \in Nat /\ Cardinality(y0) < Cardinality(x)
        BY <3>2, <3>3, CsFSBridge, FS!FS_CardinalityType, TL!SMTT("r20")
      <3>5. y0 \in FS!SetLessThan(x, CsCardRel(L), SUBSET L)
        BY <3>4, <3>2, TL!SMTT("r20") DEF FS!SetLessThan, CsCardRel
      <3>6. g[y0] = h[y0]
        BY <3>5, TL!SMTT("r20")
      <3>. QED BY <3>6, <2>2, TL!SMTT("r20") DEF CsABDef
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>3. FS!OpDefinesFcn(CsABFun(L), SUBSET L, CsABDef)
    BY TL!SMTT("r20") DEF FS!OpDefinesFcn, CsABFun
  <1>4. FS!WFInductiveDefines(CsABFun(L), SUBSET L, CsABDef)
    BY <1>1, <1>2, <1>3, FS!WFInductiveDef, TL!ZenonT(30)
  <1>. QED BY <1>4, TL!SMTT("r20") DEF FS!WFInductiveDefines

CsABProp(A, R) == /\ A \in Seq(CsEv)
                  /\ CsInj(A)
                  /\ \A i \in 1..Len(A) : A[i] = CsAbE(A[i].txnid, CsFCW) /\ A[i].txnid \in R
                  /\ \A t \in R : \E i \in 1..Len(A) : A[i] = CsAbE(t, CsFCW)

LEMMA CsABLemma ==
  ASSUME NEW L \in SUBSET TxnId, IsFiniteSet(L)
  PROVE CsABProp(CsABFun(L)[L], L)
  <1>. DEFINE f == CsABFun(L)
              P(R) == CsABProp(f[R], R)
  <1>1. f = [R \in SUBSET L |-> CsABDef(f, R)]
    BY CsABFixpoint, TL!SMTT("r20")
  <1>2. ASSUME NEW R \in SUBSET L, \A U \in FS!SetLessThan(R, CsCardRel(L), SUBSET L) : P(U)
        PROVE P(R)
    <2>1. CASE R = {}
      <3>1. f[R] = <<>>
        BY <2>1, <1>1, TL!SMTT("r20") DEF CsABDef
      <3>. QED BY <3>1, <2>1, TL!SMTT("r20") DEF CsABProp, CsInj
    <2>2. CASE R # {}
      <3>. DEFINE t0 == CHOOSE t \in R : TRUE
                  y0 == R \ {t0}
                  a0 == [op |-> "abort", txnid |-> t0, reason |-> "forced by First Committer Wins"]
      <3>1. t0 \in R /\ t0 \in TxnId
        BY <2>2, TL!SMTT("r20")
      <3>2. f[R] = <<a0>> \o f[y0]
        BY <2>2, <1>1, TL!ZenonT(30) DEF CsABDef
      <3>3. y0 \in FS!SetLessThan(R, CsCardRel(L), SUBSET L)
        <4>1. IsFiniteSet(R) /\ Cardinality(R) \in Nat
          BY CsFSBridge, FS!FS_Subset, FS!FS_CardinalityType, TL!SMTT("r20")
        <4>2. IsFiniteSet(y0) /\ Cardinality(y0) = Cardinality(R) - 1
          BY <3>1, <4>1, CsFSBridge, FS!FS_RemoveElement, TL!SMTT("r20")
        <4>3. y0 \in SUBSET L /\ Cardinality(y0) \in Nat /\ Cardinality(y0) < Cardinality(R)
          BY <4>1, <4>2, CsFSBridge, FS!FS_CardinalityType, TL!SMTT("r20")
        <4>. QED BY <4>3, TL!SMTT("r20") DEF FS!SetLessThan, CsCardRel
      <3>4. P(y0)
        BY <3>3, <1>2, TL!SMTT("r20")
      <3>5. a0 = CsAbE(t0, CsFCW) /\ a0 \in CsEv
        BY <3>1, TL!SMTT("r20") DEF CsAbE, CsFCW, CsEv
      <3>. DEFINE B == f[y0]
      <3>6. B \in Seq(CsEv) /\ CsInj(B)
            /\ \A i \in 1..Len(B) : B[i] = CsAbE(B[i].txnid, CsFCW) /\ B[i].txnid \in y0
        BY <3>4, TL!SMTT("r20") DEF CsABProp
      <3>6a. \A v \in y0 : \E i \in 1..Len(B) : B[i] = CsAbE(v, CsFCW)
        BY <3>4, TL!SMTT("r20") DEF CsABProp
      <3>7. f[R] \in Seq(CsEv) /\ Len(f[R]) = 1 + Len(B)
            /\ f[R][1] = a0 /\ \A i \in 2..Len(f[R]) : f[R][i] = B[i - 1]
        BY <3>2, <3>5, <3>6, TL!SMTT("r20")
      <3>8. CsInj(f[R])
        <4>. SUFFICES ASSUME NEW i \in 1..Len(f[R]), NEW j \in 1..Len(f[R]), f[R][i] = f[R][j], i # j
                     PROVE FALSE
          BY TL!SMTT("r20") DEF CsInj
        <4>1. CASE i = 1 /\ j # 1
          <5>1. f[R][j] = B[j - 1] /\ j - 1 \in 1..Len(B)
            BY <4>1, <3>7, <3>6, TL!SMTT("r20")
          <5>2. B[j - 1].txnid \in y0
            BY <5>1, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, <5>2, <4>1, <3>7, <3>5, TL!SMTT("r20") DEF CsAbE
        <4>2. CASE j = 1 /\ i # 1
          <5>1. f[R][i] = B[i - 1] /\ i - 1 \in 1..Len(B)
            BY <4>2, <3>7, <3>6, TL!SMTT("r20")
          <5>2. B[i - 1].txnid \in y0
            BY <5>1, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, <5>2, <4>2, <3>7, <3>5, TL!SMTT("r20") DEF CsAbE
        <4>3. CASE i # 1 /\ j # 1
          <5>1. f[R][i] = B[i - 1] /\ i - 1 \in 1..Len(B) /\ f[R][j] = B[j - 1] /\ j - 1 \in 1..Len(B)
            BY <4>3, <3>7, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, <3>6, <4>3, TL!SMTT("r20") DEF CsInj
        <4>. QED BY <4>1, <4>2, <4>3, TL!SMTT("r20")
      <3>9. \A i \in 1..Len(f[R]) : f[R][i] = CsAbE(f[R][i].txnid, CsFCW) /\ f[R][i].txnid \in R
        <4>. SUFFICES ASSUME NEW i \in 1..Len(f[R]) PROVE f[R][i] = CsAbE(f[R][i].txnid, CsFCW) /\ f[R][i].txnid \in R
          BY TL!SMTT("r20")
        <4>1. CASE i = 1
          BY <4>1, <3>7, <3>5, <3>1, TL!SMTT("r20") DEF CsAbE
        <4>2. CASE i # 1
          <5>1. f[R][i] = B[i - 1] /\ i - 1 \in 1..Len(B)
            BY <4>2, <3>7, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, <3>6, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, TL!SMTT("r20")
      <3>10. \A u \in R : \E i \in 1..Len(f[R]) : f[R][i] = CsAbE(u, CsFCW)
        <4>. SUFFICES ASSUME NEW u \in R PROVE \E i \in 1..Len(f[R]) : f[R][i] = CsAbE(u, CsFCW)
          BY TL!SMTT("r20")
        <4>1. CASE u = t0
          <5>1. 1 \in 1..Len(f[R]) /\ f[R][1] = CsAbE(u, CsFCW)
            BY <4>1, <3>7, <3>5, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, TL!SMTT("r20")
        <4>2. CASE u # t0
          <5>0. u \in y0
            BY <4>2, TL!SMTT("r20")
          <5>1. PICK i \in 1..Len(B) : B[i] = CsAbE(u, CsFCW)
            BY <5>0, <3>6a, TL!SMTT("r20")
          <5>2. i + 1 \in 1..Len(f[R]) /\ f[R][i + 1] = B[i]
            BY <5>1, <3>7, <3>6, TL!SMTT("r20")
          <5>. QED BY <5>1, <5>2, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, TL!SMTT("r20")
      <3>. QED BY <3>7, <3>8, <3>9, <3>10, TL!SMTT("r20") DEF CsABProp
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>3. \A R \in SUBSET L : P(R)
    <2>. SUFFICES ASSUME \E R \in SUBSET L : ~P(R) PROVE FALSE
      BY TL!SMTT("r20")
    <2>. DEFINE T == {R \in SUBSET L : ~P(R)}
    <2>1. T \subseteq SUBSET L /\ T # {}
      BY TL!SMTT("r20")
    <2>2. FS!IsWellFoundedOn(CsCardRel(L), SUBSET L)
      BY CsCardRelWF, TL!SMTT("r20")
    <2>3. PICK x \in T : \A y \in T : ~(<<y, x>> \in CsCardRel(L))
      BY <2>1, <2>2, FS!WFMin, TL!SMTT("r20")
    <2>4. \A y \in FS!SetLessThan(x, CsCardRel(L), SUBSET L) : P(y)
      BY <2>3, TL!SMTT("r20") DEF FS!SetLessThan
    <2>5. P(x)
      BY <2>4, <1>2, TL!SMTT("r20")
    <2>. QED BY <2>3, <2>5, TL!SMTT("r20")
  <1>. QED BY <1>3, TL!SMTT("r20")

LEMMA CsActFinite ==
  ASSUME NEW h \in Seq(CsEv)
  PROVE IsFiniteSet(ActiveTxns(h))
  <1>. DEFINE S == ActiveOrFinalizedTxns(h)
              sq == [i \in 1..Len(h) |-> h[i].txnid]
  <1>1. sq \in Seq(S)
    BY TL!SMTT("r20") DEF ActiveOrFinalizedTxns, Range
  <1>2. \A s \in S : \E n \in 1..Len(sq) : sq[n] = s
    <2>. SUFFICES ASSUME NEW s \in S PROVE \E n \in 1..Len(sq) : sq[n] = s
      BY TL!SMTT("r20")
    <2>1. PICK e \in Range(h) : e.txnid = s
      BY TL!SMTT("r20") DEF ActiveOrFinalizedTxns
    <2>2. PICK i \in 1..Len(h) : h[i] = e
      BY <2>1, TL!SMTT("r20") DEF Range
    <2>3. i \in 1..Len(sq) /\ sq[i] = s
      BY <2>1, <2>2, TL!SMTT("r20")
    <2>. QED BY <2>3, TL!SMTT("r20")
  <1>3. IsFiniteSet(S)
    BY <1>1, <1>2, TL!SMTT("r20") DEF IsFiniteSet
  <1>4. ActiveTxns(h) \subseteq S
    BY TL!SMTT("r20") DEF ActiveTxns
  <1>. QED BY <1>3, <1>4, CsFSBridge, FS!FS_Subset, TL!SMTT("r20")

LEMMA CsConcatAborts ==
  ASSUME NEW h, CsHist(h), NEW A \in Seq(CsEv), CsInj(A),
         \A i \in 1..Len(A) : A[i].op = "abort" /\ A[i].txnid \in ActiveTxns(h),
         \A i, j \in 1..Len(A) : A[i].txnid = A[j].txnid => i = j
  PROVE /\ CsHist(h \o A)
        /\ \A x \in Range(h) : CsPos(h \o A, x) = CsPos(h, x)
        /\ Range(h \o A) = Range(h) \cup Range(A)
  <1>. DEFINE h2 == h \o A
  <1>0. h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. /\ h2 \in Seq(CsEv) /\ Len(h2) = Len(h) + Len(A)
        /\ \A i \in 1..Len(h) : h2[i] = h[i]
        /\ \A i \in (Len(h) + 1)..(Len(h) + Len(A)) : h2[i] = A[i - Len(h)]
    BY <1>0, TL!SMTT("r20")
  <1>2. \A i \in 1..Len(A) : A[i] \notin Range(h)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(A), A[i] \in Range(h) PROVE FALSE
      BY TL!SMTT("r20")
    <2>1. A[i] \in CsEv /\ A[i].op = "abort" /\ A[i].txnid \in ActiveTxns(h)
      BY TL!SMTT("r20")
    <2>2. A[i] = CsAbE(A[i].txnid, A[i].reason)
      BY <2>1, TL!SMTT("r20") DEF CsEv, CsAbE
    <2>. QED BY <2>1, <2>2, CsActFacts, TL!SMTT("r20")
  <1>3. CsInj(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2), h2[i] = h2[j], i # j PROVE FALSE
      BY TL!SMTT("r20") DEF CsInj
    <2>1. CASE i \in 1..Len(h) /\ j \in 1..Len(h)
      BY <2>1, <1>1, TL!SMTT("r20") DEF CsHist, CsInj
    <2>2. CASE i \in 1..Len(h) /\ j \notin 1..Len(h)
      <3>1. j - Len(h) \in 1..Len(A) /\ h2[j] = A[j - Len(h)]
        BY <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <2>2, <1>1, <1>2, <1>0, TL!SMTT("r20") DEF Range
    <2>3. CASE i \notin 1..Len(h) /\ j \in 1..Len(h)
      <3>1. i - Len(h) \in 1..Len(A) /\ h2[i] = A[i - Len(h)]
        BY <2>3, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <2>3, <1>1, <1>2, <1>0, TL!SMTT("r20") DEF Range
    <2>4. CASE i \notin 1..Len(h) /\ j \notin 1..Len(h)
      <3>1. i - Len(h) \in 1..Len(A) /\ h2[i] = A[i - Len(h)] /\ j - Len(h) \in 1..Len(A) /\ h2[j] = A[j - Len(h)]
        BY <2>4, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <1>0, TL!SMTT("r20") DEF CsInj
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, TL!SMTT("r20")
  <1>4. CsBegFirst(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2) PROVE \E j \in 1..i : h2[j] = CsBegE(h2[i].txnid)
      BY TL!SMTT("r20") DEF CsBegFirst
    <2>1. CASE i \in 1..Len(h)
      <3>1. PICK j \in 1..i : h[j] = CsBegE(h[i].txnid)
        BY <2>1, TL!SMTT("r20") DEF CsHist, CsBegFirst
      <3>2. j \in 1..Len(h) /\ h2[j] = h[j] /\ h2[i] = h[i]
        BY <3>1, <2>1, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <1>0, TL!SMTT("r20")
    <2>2. CASE i \notin 1..Len(h)
      <3>1. i - Len(h) \in 1..Len(A) /\ h2[i] = A[i - Len(h)]
        BY <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>2. CsBegE(h2[i].txnid) \in Range(h)
        BY <3>1, CsActFacts, TL!SMTT("r20")
      <3>3. PICK j \in 1..Len(h) : h[j] = CsBegE(h2[i].txnid)
        BY <3>2, <1>0, TL!SMTT("r20") DEF Range
      <3>4. j \in 1..i /\ h2[j] = h[j]
        BY <3>3, <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>3, <3>4, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>5. CsTermLast(h2)
    <2>. SUFFICES ASSUME NEW i \in 1..Len(h2), NEW j \in 1..Len(h2),
                        h2[i].op \in {"commit", "abort"}, h2[j].txnid = h2[i].txnid
                 PROVE j <= i
      BY TL!SMTT("r20") DEF CsTermLast
    <2>1. CASE i \in 1..Len(h) /\ j \in 1..Len(h)
      BY <2>1, <1>1, <1>0, TL!SMTT("r20") DEF CsHist, CsTermLast
    <2>2. CASE i \in 1..Len(h) /\ j \notin 1..Len(h)
      <3>1. j - Len(h) \in 1..Len(A) /\ h2[j] = A[j - Len(h)]
        BY <2>2, <1>1, <1>0, TL!SMTT("r20")
      <3>2. h[i].txnid \in ActiveTxns(h) /\ h[i].op \in {"commit", "abort"}
        BY <3>1, <2>2, <1>1, TL!SMTT("r20")
      <3>3. h[i] \in CsEv
        BY <2>2, <1>0, TL!SMTT("r20")
      <3>4. CASE h[i].op = "commit"
        <4>1. h[i] = CsComE(h[i].txnid)
          BY <3>3, <3>4, TL!SMTT("r20") DEF CsEv, CsComE
        <4>. QED BY <4>1, <3>2, <2>2, <1>0, CsActFacts, TL!SMTT("r20") DEF Range
      <3>5. CASE h[i].op = "abort"
        <4>1. h[i] = CsAbE(h[i].txnid, h[i].reason)
          BY <3>3, <3>5, TL!SMTT("r20") DEF CsEv, CsAbE
        <4>. QED BY <4>1, <3>2, <2>2, <1>0, CsActFacts, TL!SMTT("r20") DEF Range
      <3>. QED BY <3>2, <3>4, <3>5, TL!SMTT("r20")
    <2>3. CASE i \notin 1..Len(h) /\ j \in 1..Len(h)
      BY <2>3, <1>0, TL!SMTT("r20")
    <2>4. CASE i \notin 1..Len(h) /\ j \notin 1..Len(h)
      <3>1. i - Len(h) \in 1..Len(A) /\ h2[i] = A[i - Len(h)] /\ j - Len(h) \in 1..Len(A) /\ h2[j] = A[j - Len(h)]
        BY <2>4, <1>1, <1>0, TL!SMTT("r20")
      <3>2. i - Len(h) = j - Len(h)
        BY <3>1, <2>4, TL!SMTT("r20")
      <3>. QED BY <3>2, <1>0, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, TL!SMTT("r20")
  <1>6. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
    <2>. SUFFICES ASSUME NEW x \in Range(h) PROVE CsPos(h2, x) = CsPos(h, x)
      BY TL!SMTT("r20")
    <2>1. PICK i \in 1..Len(h) : h[i] = x
      BY <1>0, TL!SMTT("r20") DEF Range
    <2>2. CsPos(h, x) = i
      BY <2>1, <1>0, CsPosLemma, TL!SMTT("r20") DEF CsHist
    <2>3. i \in 1..Len(h2) /\ h2[i] = x
      BY <2>1, <1>1, <1>0, TL!SMTT("r20")
    <2>4. CsPos(h2, h2[i]) = i
      BY <2>3, <1>1, <1>3, CsPosLemma, TL!SMTT("r20")
    <2>. QED BY <2>2, <2>3, <2>4, TL!SMTT("r20")
  <1>7. Range(h2) = Range(h) \cup Range(A)
    <2>1. \A x \in Range(h2) : x \in Range(h) \cup Range(A)
      <3>. SUFFICES ASSUME NEW x \in Range(h2) PROVE x \in Range(h) \cup Range(A)
        BY TL!SMTT("r20")
      <3>1. PICK i \in 1..Len(h2) : h2[i] = x
        BY <1>1, TL!SMTT("r20") DEF Range
      <3>2. CASE i \in 1..Len(h)
        BY <3>1, <3>2, <1>1, <1>0, TL!SMTT("r20") DEF Range
      <3>3. CASE i \notin 1..Len(h)
        <4>1. i - Len(h) \in 1..Len(A) /\ h2[i] = A[i - Len(h)]
          BY <3>3, <1>1, <1>0, TL!SMTT("r20")
        <4>. QED BY <4>1, <3>1, TL!SMTT("r20") DEF Range
      <3>. QED BY <3>2, <3>3, TL!SMTT("r20")
    <2>2. \A x \in Range(h) : x \in Range(h2)
      <3>. SUFFICES ASSUME NEW x \in Range(h) PROVE x \in Range(h2)
        BY TL!SMTT("r20")
      <3>1. PICK i \in 1..Len(h) : h[i] = x
        BY <1>0, TL!SMTT("r20") DEF Range
      <3>2. i \in 1..Len(h2) /\ h2[i] = x
        BY <3>1, <1>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>2, <1>1, TL!SMTT("r20") DEF Range
    <2>3. \A x \in Range(A) : x \in Range(h2)
      <3>. SUFFICES ASSUME NEW x \in Range(A) PROVE x \in Range(h2)
        BY TL!SMTT("r20")
      <3>1. PICK j \in 1..Len(A) : A[j] = x
        BY TL!SMTT("r20") DEF Range
      <3>2. Len(h) + j \in 1..Len(h2) /\ h2[Len(h) + j] = A[(Len(h) + j) - Len(h)]
        BY <3>1, <1>1, <1>0, TL!SMTT("r20")
      <3>3. (Len(h) + j) - Len(h) = j
        BY <3>1, <1>0, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <3>3, <1>1, TL!SMTT("r20") DEF Range
    <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>3, <1>4, <1>5, <1>6, <1>7, TL!SMTT("r20") DEF CsHist

CsXHeldBy == [k \in Key |->
                LET holder == {t \in ActiveTxns(history) : k \in KeysCurrentlyXLockedByActiveTxn(t)}
                IN  IF holder /= {} THEN CHOOSE t \in holder : TRUE
                                    ELSE NoLock]
CsPropWait(txn, key) == [waitingForXLock EXCEPT ![txn] = key]
CsNewEdges(txn, key) ==
   {waitEdge \in ActiveTxns(history) \X ActiveTxns(history) :
      \E k \in Key : /\ CsPropWait(txn, key)[waitEdge[1]] = k
                     /\ CsXHeldBy[k] = waitEdge[2]}
CsOutEdges(txn, key, from) == {candidateEdge \in CsNewEdges(txn, key) : candidateEdge[1] = from}
CsEPDef(txn, key, g, currPath) ==
   IF CsOutEdges(txn, key, currPath[Len(currPath)]) = {} THEN {}
   ELSE IF (CHOOSE selectedEdge \in CsOutEdges(txn, key, currPath[Len(currPath)]) : TRUE)[2] = txn
        THEN {currPath}
        ELSE g[Append(currPath, (CHOOSE selectedEdge \in CsOutEdges(txn, key, currPath[Len(currPath)]) : TRUE)[2])]
CsNEPaths == {path \in Seq(ActiveTxns(history)) : Len(path) > 0}
CsEPFun(txn, key) == CHOOSE g : g = [currPath \in CsNEPaths |-> CsEPDef(txn, key, g, currPath)]

CsNext(txn, key, p) == (CHOOSE selectedEdge \in CsOutEdges(txn, key, p[Len(p)]) : TRUE)[2]
CsSucc(txn, key, a, b) == a \in ActiveTxns(history) /\ b \in ActiveTxns(history)
                          /\ CsPropWait(txn, key)[a] \in holdingXLocks[b]
CsEPRel(txn, key) ==
   {pr \in CsNEPaths \X CsNEPaths :
       /\ CsOutEdges(txn, key, pr[2][Len(pr[2])]) # {}
       /\ CsNext(txn, key, pr[2]) # txn
       /\ pr[1] = Append(pr[2], CsNext(txn, key, pr[2]))}

LEMMA CsExcl ==
  ASSUME CsInvS, NEW a \in ActiveTxns(history), NEW b \in ActiveTxns(history), NEW k,
         k \in holdingXLocks[a], k \in holdingXLocks[b]
  PROVE a = b
  <1>0. history \in Seq(CsEv) /\ CsHist(history) /\ CsLX(history, holdingXLocks) /\ CsF0(history)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. a \in TxnId /\ b \in TxnId /\ k \in CsKW(history, a) /\ k \in CsKW(history, b)
        /\ a \notin CommittedTxns(history) /\ b \notin CommittedTxns(history)
        /\ a \notin AbortedTxns(history) /\ b \notin AbortedTxns(history)
    BY <1>0, CsTxnIds, CsActFacts, TL!SMTT("r20") DEF CsLX
  <1>2. k \in Key
    BY <1>1, <1>0, CsKWChar, CsRangeEv, TL!SMTT("r20") DEF CsEv, CsWrE
  <1>. QED BY <1>0, <1>1, <1>2, TL!SMTT("r20") DEF CsF0

LEMMA CsEdgeChar ==
  ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key
  PROVE /\ \A a, b : <<a, b>> \in CsNewEdges(txn, key) <=> CsSucc(txn, key, a, b)
        /\ \A a, b, c : CsSucc(txn, key, a, b) /\ CsSucc(txn, key, a, c) => b = c
        /\ \A p \in CsNEPaths :
              /\ CsOutEdges(txn, key, p[Len(p)]) = {} <=> ~\E b : CsSucc(txn, key, p[Len(p)], b)
              /\ CsOutEdges(txn, key, p[Len(p)]) # {} => CsSucc(txn, key, p[Len(p)], CsNext(txn, key, p))
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ history \in Seq(CsEv) /\ CsLX(history, holdingXLocks)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>a. NoLock \notin TxnId /\ NoLock \notin Key
    BY CsNoLockFresh, TL!SMTT("r20")
  <1>b. ActiveTxns(history) \subseteq TxnId
    BY <1>0, CsTxnIds, TL!SMTT("r20")
  <1>1. \A a, b : <<a, b>> \in CsNewEdges(txn, key) <=> CsSucc(txn, key, a, b)
    <2>. SUFFICES ASSUME NEW a, NEW b PROVE <<a, b>> \in CsNewEdges(txn, key) <=> CsSucc(txn, key, a, b)
      BY TL!SMTT("r20")
    <2>1. ASSUME <<a, b>> \in CsNewEdges(txn, key) PROVE CsSucc(txn, key, a, b)
      <3>1. a \in ActiveTxns(history) /\ b \in ActiveTxns(history)
            /\ \E k \in Key : CsPropWait(txn, key)[a] = k /\ CsXHeldBy[k] = b
        BY <2>1, TL!SMTT("r20") DEF CsNewEdges
      <3>2. PICK k \in Key : CsPropWait(txn, key)[a] = k /\ CsXHeldBy[k] = b
        BY <3>1, TL!SMTT("r20")
      <3>. DEFINE holder == {t \in ActiveTxns(history) : k \in KeysCurrentlyXLockedByActiveTxn(t)}
      <3>3. CsXHeldBy[k] = IF holder /= {} THEN CHOOSE t \in holder : TRUE ELSE NoLock
        BY TL!ZenonT(30) DEF CsXHeldBy
      <3>4. holder # {}
        BY <3>1, <3>2, <3>3, <1>a, <1>b, TL!SMTT("r20")
      <3>5. b \in holder
        BY <3>2, <3>3, <3>4, TL!SMTT("r20")
      <3>. QED BY <3>1, <3>2, <3>5, TL!SMTT("r20") DEF CsSucc, KeysCurrentlyXLockedByActiveTxn
    <2>2. ASSUME CsSucc(txn, key, a, b) PROVE <<a, b>> \in CsNewEdges(txn, key)
      <3>. DEFINE k == CsPropWait(txn, key)[a]
                  holder == {t \in ActiveTxns(history) : k \in KeysCurrentlyXLockedByActiveTxn(t)}
      <3>1. a \in ActiveTxns(history) /\ b \in ActiveTxns(history) /\ k \in holdingXLocks[b]
        BY <2>2, TL!SMTT("r20") DEF CsSucc
      <3>2. k \in Key
        BY <3>1, <1>0, <1>b, TL!SMTT("r20") DEF CsTypeOK
      <3>3. holder = {b}
        BY <3>1, CsExcl, TL!SMTT("r20") DEF KeysCurrentlyXLockedByActiveTxn
      <3>4. CsXHeldBy[k] = b
        BY <3>2, <3>3, TL!SMTT("r20") DEF CsXHeldBy
      <3>. QED BY <3>1, <3>2, <3>4, TL!SMTT("r20") DEF CsNewEdges
    <2>. QED BY <2>1, <2>2, TL!SMTT("r20")
  <1>2. \A a, b, c : CsSucc(txn, key, a, b) /\ CsSucc(txn, key, a, c) => b = c
    BY CsExcl, TL!SMTT("r20") DEF CsSucc
  <1>3. ASSUME NEW p \in CsNEPaths
        PROVE /\ CsOutEdges(txn, key, p[Len(p)]) = {} <=> ~\E b : CsSucc(txn, key, p[Len(p)], b)
              /\ CsOutEdges(txn, key, p[Len(p)]) # {} => CsSucc(txn, key, p[Len(p)], CsNext(txn, key, p))
    <2>. DEFINE a == p[Len(p)]
    <2>1. \A e : e \in CsOutEdges(txn, key, a) <=> (e \in CsNewEdges(txn, key) /\ e[1] = a)
      BY TL!SMTT("r20") DEF CsOutEdges
    <2>2. \A e \in CsNewEdges(txn, key) : e = <<e[1], e[2]>>
      BY TL!SMTT("r20") DEF CsNewEdges
    <2>3. CsOutEdges(txn, key, a) = {} <=> ~\E b : CsSucc(txn, key, a, b)
      BY <2>1, <2>2, <1>1, TL!SMTT("r20")
    <2>4. CsOutEdges(txn, key, a) # {} => CsSucc(txn, key, a, CsNext(txn, key, p))
      <3>. SUFFICES ASSUME CsOutEdges(txn, key, a) # {} PROVE CsSucc(txn, key, a, CsNext(txn, key, p))
        BY TL!SMTT("r20")
      <3>. DEFINE se == CHOOSE selectedEdge \in CsOutEdges(txn, key, a) : TRUE
      <3>1. se \in CsOutEdges(txn, key, a)
        BY TL!SMTT("r20")
      <3>2. se \in CsNewEdges(txn, key) /\ se[1] = a /\ se = <<se[1], se[2]>>
        BY <3>1, <2>1, <2>2, TL!SMTT("r20")
      <3>3. CsNext(txn, key, p) = se[2]
        BY TL!SMTT("r20") DEF CsNext
      <3>. QED BY <3>2, <3>3, <1>1, TL!SMTT("r20")
    <2>. QED BY <2>3, <2>4, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r20")

LEMMA CsEPWF ==
  ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key
  PROVE FS!IsWellFoundedOn(CsEPRel(txn, key), CsNEPaths)
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsDL(holdingXLocks, waitingForXLock)
    BY TL!SMTT("r20") DEF CsInvS, CsInv
  <1>1. \A T \in SUBSET CsNEPaths : T # {} => \E x \in T : \A y \in T : ~(<<y, x>> \in CsEPRel(txn, key))
    <2>. SUFFICES ASSUME NEW T \in SUBSET CsNEPaths, T # {},
                        \A x \in T : \E y \in T : <<y, x>> \in CsEPRel(txn, key)
                 PROVE FALSE
      BY TL!SMTT("r20")
    <2>. DEFINE S == {a \in TxnId \ {txn} : \E p \in T : p[Len(p)] = a}
    <2>1. ASSUME NEW p \in T
          PROVE /\ CsOutEdges(txn, key, p[Len(p)]) # {}
                /\ CsNext(txn, key, p) # txn
                /\ CsNext(txn, key, p) \in S
                /\ CsSucc(txn, key, p[Len(p)], CsNext(txn, key, p))
      <3>1. PICK y \in T : <<y, p>> \in CsEPRel(txn, key)
        BY <2>1, TL!SMTT("r20")
      <3>2. /\ CsOutEdges(txn, key, p[Len(p)]) # {}
            /\ CsNext(txn, key, p) # txn
            /\ y = Append(p, CsNext(txn, key, p))
        BY <3>1, TL!SMTT("r20") DEF CsEPRel
      <3>3. CsSucc(txn, key, p[Len(p)], CsNext(txn, key, p))
        BY <3>2, <2>1, CsEdgeChar, TL!SMTT("r20")
      <3>4. CsNext(txn, key, p) \in TxnId
        BY <3>3, <1>0, CsTxnIds, TL!SMTT("r20") DEF CsSucc, CsInvS, CsInv, CsTypeOK
      <3>5. y \in Seq(ActiveTxns(history)) /\ y[Len(y)] = CsNext(txn, key, p)
        BY <3>2, <3>1, TL!SMTT("r20") DEF CsNEPaths
      <3>. QED BY <3>2, <3>3, <3>4, <3>5, TL!SMTT("r20")
    <2>2. S # {}
      <3>1. PICK p \in T : TRUE
        BY TL!SMTT("r20")
      <3>. QED BY <3>1, <2>1, TL!ZenonT(30)
    <2>3. ASSUME NEW a \in S PROVE \E u \in S : waitingForXLock[a] \in holdingXLocks[u]
      <3>1. PICK p \in T : p[Len(p)] = a
        BY TL!SMTT("r20")
      <3>2. CsSucc(txn, key, a, CsNext(txn, key, p)) /\ CsNext(txn, key, p) \in S
        BY <3>1, <2>1, TL!SMTT("r20")
      <3>3. CsPropWait(txn, key)[a] = waitingForXLock[a]
        BY <1>0, TL!SMTT("r20") DEF CsPropWait, CsTypeOK
      <3>. QED BY <3>2, <3>3, TL!SMTT("r20") DEF CsSucc
    <2>. QED BY <2>2, <2>3, <1>0, TL!ZenonT(30) DEF CsDL
  <1>. QED BY <1>1, FS!MinWF, TL!SMTT("r20")

LEMMA CsEPFix ==
  ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key
  PROVE CsEPFun(txn, key) = [p \in CsNEPaths |-> CsEPDef(txn, key, CsEPFun(txn, key), p)]
  <1>. DEFINE D(g, p) == CsEPDef(txn, key, g, p)
  <1>1. FS!IsWellFoundedOn(CsEPRel(txn, key), CsNEPaths)
    BY CsEPWF, TL!SMTT("r20")
  <1>2. FS!WFDefOn(CsEPRel(txn, key), CsNEPaths, D)
    <2>. SUFFICES ASSUME NEW g, NEW h, NEW p \in CsNEPaths,
                        \A y \in FS!SetLessThan(p, CsEPRel(txn, key), CsNEPaths) : g[y] = h[y]
                 PROVE D(g, p) = D(h, p)
      BY TL!SMTT("r20") DEF FS!WFDefOn
    <2>1. CASE CsOutEdges(txn, key, p[Len(p)]) # {} /\ CsNext(txn, key, p) # txn
      <3>. DEFINE q == Append(p, CsNext(txn, key, p))
      <3>1. CsSucc(txn, key, p[Len(p)], CsNext(txn, key, p))
        BY <2>1, CsEdgeChar, TL!SMTT("r20")
      <3>2. q \in CsNEPaths
        BY <3>1, TL!SMTT("r20") DEF CsSucc, CsNEPaths
      <3>3. q \in FS!SetLessThan(p, CsEPRel(txn, key), CsNEPaths)
        BY <3>2, <2>1, TL!SMTT("r20") DEF FS!SetLessThan, CsEPRel
      <3>. QED BY <3>3, TL!SMTT("r20") DEF CsEPDef, CsNext
    <2>. QED BY <2>1, TL!SMTT("r20") DEF CsEPDef, CsNext
  <1>3. FS!OpDefinesFcn(CsEPFun(txn, key), CsNEPaths, D)
    BY TL!SMTT("r20") DEF FS!OpDefinesFcn, CsEPFun
  <1>4. FS!WFInductiveDefines(CsEPFun(txn, key), CsNEPaths, D)
    BY <1>1, <1>2, <1>3, FS!WFInductiveDef, TL!ZenonT(30)
  <1>. QED BY <1>4, TL!SMTT("r20") DEF FS!WFInductiveDefines

CsVPart(txn, key, p) == /\ p \in CsNEPaths
                        /\ p[1] = txn
                        /\ \A i \in 1..(Len(p) - 1) : CsSucc(txn, key, p[i], p[i+1])
CsVCyc(txn, key, p) == CsVPart(txn, key, p) /\ CsSucc(txn, key, p[Len(p)], txn)



LEMMA CsEP2 ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key
  PROVE \A q \in CsEPFun(txn, key)[<<txn>>] : CsVCyc(txn, key, q)
  <1>. DEFINE f == CsEPFun(txn, key)
              P(p) == CsVPart(txn, key, p) => \A q \in f[p] : CsVCyc(txn, key, q)
  <1>0. txn \in TxnId
    BY CsTxnIds, TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. f = [p \in CsNEPaths |-> CsEPDef(txn, key, f, p)]
    BY <1>0, CsEPFix, TL!SMTT("r20")
  <1>2. \A p \in CsNEPaths : P(p)
    <2>. SUFFICES ASSUME \E p \in CsNEPaths : ~P(p) PROVE FALSE
      BY TL!SMTT("r20")
    <2>. DEFINE T == {p \in CsNEPaths : ~P(p)}
    <2>1. PICK x \in T : \A y \in T : ~(<<y, x>> \in CsEPRel(txn, key))
      <3>1. FS!IsWellFoundedOn(CsEPRel(txn, key), CsNEPaths)
        BY <1>0, CsEPWF, TL!SMTT("r20")
      <3>. QED BY <3>1, FS!WFMin, TL!ZenonT(30)
    <2>2. CsVPart(txn, key, x) /\ \E q \in f[x] : ~CsVCyc(txn, key, q)
      BY <2>1, TL!SMTT("r20")
    <2>3. f[x] = CsEPDef(txn, key, f, x)
      BY <1>1, <2>1, TL!SMTT("r20")
    <2>4. CsOutEdges(txn, key, x[Len(x)]) # {}
      BY <2>2, <2>3, TL!SMTT("r20") DEF CsEPDef
    <2>5. CsSucc(txn, key, x[Len(x)], CsNext(txn, key, x))
      BY <2>4, <2>1, <1>0, CsEdgeChar, TL!SMTT("r20")
    <2>6. CASE CsNext(txn, key, x) = txn
      <3>1. f[x] = {x}
        BY <2>3, <2>4, <2>6, TL!SMTT("r20") DEF CsEPDef, CsNext
      <3>. QED BY <3>1, <2>2, <2>5, <2>6, TL!SMTT("r20") DEF CsVCyc
    <2>7. CASE CsNext(txn, key, x) # txn
      <3>. DEFINE y == Append(x, CsNext(txn, key, x))
      <3>1. f[x] = f[y]
        BY <2>3, <2>4, <2>7, TL!SMTT("r20") DEF CsEPDef, CsNext
      <3>2. x \in CsNEPaths /\ y \in CsNEPaths
        BY <2>1, <2>5, TL!SMTT("r20") DEF CsSucc, CsNEPaths
      <3>3. <<y, x>> \in CsEPRel(txn, key)
        BY <3>2, <2>4, <2>7, TL!SMTT("r20") DEF CsEPRel
      <3>4. P(y)
        BY <3>3, <3>2, <2>1, TL!SMTT("r20")
      <3>5. CsVPart(txn, key, y)
        <4>1. x \in Seq(ActiveTxns(history)) /\ Len(x) > 0 /\ x[1] = txn
              /\ \A i \in 1..(Len(x) - 1) : CsSucc(txn, key, x[i], x[i+1])
          BY <2>2, <3>2, TL!SMTT("r20") DEF CsVPart, CsNEPaths
        <4>2. Len(y) = Len(x) + 1 /\ y[1] = txn /\ \A i \in 1..Len(x) : y[i] = x[i]
              /\ y[Len(x) + 1] = CsNext(txn, key, x)
          BY <4>1, TL!SMTT("r20")
        <4>3. \A i \in 1..(Len(y) - 1) : CsSucc(txn, key, y[i], y[i+1])
          <5>. SUFFICES ASSUME NEW i \in 1..(Len(y) - 1) PROVE CsSucc(txn, key, y[i], y[i+1])
            BY TL!SMTT("r20")
          <5>1. CASE i < Len(x)
            BY <5>1, <4>1, <4>2, TL!SMTT("r20")
          <5>2. CASE i = Len(x)
            BY <5>2, <4>1, <4>2, <2>5, TL!SMTT("r20")
          <5>. QED BY <5>1, <5>2, <4>1, <4>2, TL!SMTT("r20")
        <4>. QED BY <4>2, <4>3, <3>2, TL!SMTT("r20") DEF CsVPart
      <3>. QED BY <3>1, <3>4, <3>5, <2>2, TL!SMTT("r20")
    <2>. QED BY <2>6, <2>7, TL!SMTT("r20")
  <1>3. <<txn>> \in CsNEPaths /\ CsVPart(txn, key, <<txn>>)
    BY TL!SMTT("r20") DEF CsNEPaths, CsVPart
  <1>. QED BY <1>2, <1>3, TL!SMTT("r20")

LEMMA CsEP1 ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         CsEPFun(txn, key)[<<txn>>] = {}
  PROVE CsDL(holdingXLocks, CsPropWait(txn, key))
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsDL(holdingXLocks, waitingForXLock) /\ CsLX(history, holdingXLocks)
        /\ txn \in TxnId
    BY CsTxnIds, TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>. SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {},
                      \A t \in S : \E u \in S : CsPropWait(txn, key)[t] \in holdingXLocks[u]
               PROVE FALSE
    BY TL!SMTT("r20") DEF CsDL
  <1>1. CASE txn \notin S
    <2>1. \A t \in S : \E u \in S : waitingForXLock[t] \in holdingXLocks[u]
      BY <1>1, <1>0, TL!SMTT("r20") DEF CsPropWait, CsTypeOK
    <2>. QED BY <2>1, <1>0, TL!SMTT("r20") DEF CsDL
  <1>2. CASE txn \in S
    <2>. DEFINE f == CsEPFun(txn, key)
                P(p) == p[Len(p)] \in S => f[p] # {}
    <2>1. f = [p \in CsNEPaths |-> CsEPDef(txn, key, f, p)]
      BY <1>0, CsEPFix, TL!SMTT("r20")
    <2>2. \A p \in CsNEPaths : P(p)
      <3>. SUFFICES ASSUME \E p \in CsNEPaths : ~P(p) PROVE FALSE
        BY TL!SMTT("r20")
      <3>. DEFINE T == {p \in CsNEPaths : ~P(p)}
      <3>1. PICK x \in T : \A y \in T : ~(<<y, x>> \in CsEPRel(txn, key))
        <4>1. FS!IsWellFoundedOn(CsEPRel(txn, key), CsNEPaths)
          BY <1>0, CsEPWF, TL!SMTT("r20")
        <4>. QED BY <4>1, FS!WFMin, TL!ZenonT(30)
      <3>2. x[Len(x)] \in S /\ f[x] = {} /\ x \in CsNEPaths
        BY <3>1, TL!SMTT("r20")
      <3>3. PICK u \in S : CsPropWait(txn, key)[x[Len(x)]] \in holdingXLocks[u]
        BY <3>2, TL!SMTT("r20")
      <3>4. x[Len(x)] \in ActiveTxns(history)
        BY <3>2, TL!SMTT("r20") DEF CsNEPaths
      <3>5. u \in ActiveTxns(history)
        BY <3>3, <1>0, TL!SMTT("r20") DEF CsLX
      <3>6. CsSucc(txn, key, x[Len(x)], u)
        BY <3>3, <3>4, <3>5, TL!SMTT("r20") DEF CsSucc
      <3>7. CsOutEdges(txn, key, x[Len(x)]) # {} /\ CsNext(txn, key, x) = u
        BY <3>6, <3>2, <1>0, CsEdgeChar, TL!SMTT("r20")
      <3>8. f[x] = CsEPDef(txn, key, f, x)
        BY <2>1, <3>2, TL!SMTT("r20")
      <3>9. CASE u = txn
        <4>1. f[x] = {x}
          BY <3>8, <3>7, <3>9, TL!SMTT("r20") DEF CsEPDef, CsNext
        <4>. QED BY <4>1, <3>2, TL!SMTT("r20")
      <3>10. CASE u # txn
        <4>. DEFINE y == Append(x, u)
        <4>1. f[x] = f[y]
          BY <3>8, <3>7, <3>10, TL!SMTT("r20") DEF CsEPDef, CsNext
        <4>2. y \in CsNEPaths /\ y[Len(y)] = u
          BY <3>2, <3>5, TL!SMTT("r20") DEF CsNEPaths
        <4>3. <<y, x>> \in CsEPRel(txn, key)
          BY <4>2, <3>2, <3>7, <3>10, TL!SMTT("r20") DEF CsEPRel
        <4>4. P(y)
          BY <4>3, <4>2, <3>1, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, <4>4, <3>2, TL!SMTT("r20")
      <3>. QED BY <3>9, <3>10, TL!SMTT("r20")
    <2>3. <<txn>> \in CsNEPaths
      BY TL!SMTT("r20") DEF CsNEPaths
    <2>. QED BY <2>2, <2>3, <1>2, TL!SMTT("r20")
  <1>. QED BY <1>1, <1>2, TL!SMTT("r20")

LEMMA CsWaitStep ==
  ASSUME NEW h, NEW hx, NEW wx, NEW ic, NEW oc, NEW sr, CsInv(h, hx, wx, ic, oc, sr),
         NEW txn \in ActiveTxns(h), NEW key \in Key,
         \A c \in CommittedTxns(h) : key \in CsKW(h, c) => CsPos(h, CsComE(c)) < CsPos(h, CsBegE(txn)),
         CsDL(hx, [wx EXCEPT ![txn] = key])
  PROVE CsInv(h, hx, [wx EXCEPT ![txn] = key], ic, oc, sr)
  <1>0. CsTypeOK(h, hx, wx, ic, oc, sr) /\ CsLW(h, wx) /\ CsLF(h, wx) /\ h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsInv, CsTypeOK
  <1>1. txn \in TxnId
    BY <1>0, CsTxnIds, TL!SMTT("r20")
  <1>2. CsTypeOK(h, hx, [wx EXCEPT ![txn] = key], ic, oc, sr)
    BY <1>0, TL!SMTT("r20") DEF CsTypeOK
  <1>3. CsLW(h, [wx EXCEPT ![txn] = key])
    BY <1>0, <1>1, TL!SMTT("r20") DEF CsLW, CsTypeOK
  <1>4. CsLF(h, [wx EXCEPT ![txn] = key])
    BY <1>0, <1>1, TL!SMTT("r20") DEF CsLF, CsTypeOK
  <1>. QED BY <1>2, <1>3, <1>4, TL!SMTT("r20") DEF CsInv

CsHWCAlt(txn, key) ==
        IF CsEPFun(txn, key)[<<txn>>] = {} THEN
            /\ waitingForXLock' = [waitingForXLock EXCEPT ![txn] = key]
            /\ UNCHANGED <<history, holdingXLocks, inConflict, outConflict, holdingSIREADlocks>>
        ELSE
            \E to_abort \in Range(CHOOSE anyPathSeq \in CsEPFun(txn, key)[<<txn>>] : TRUE) :
                /\ history' = Append(history, [op |-> "abort", txnid |-> to_abort, reason |-> "forced by deadlock-prevention"])
                /\ IF to_abort = txn THEN
                    /\ holdingXLocks' = [holdingXLocks EXCEPT ![txn] = {}]
                    /\ UNCHANGED <<waitingForXLock>>
                   ELSE
                    /\ holdingXLocks'   = [holdingXLocks EXCEPT ![to_abort] = {}]
                    /\ waitingForXLock' = [waitingForXLock EXCEPT ![txn]      = key,
                                                                  ![to_abort] = NoLock]
                /\ inConflict'         = [inConflict EXCEPT ![to_abort] = FALSE]
                /\ outConflict'        = [outConflict EXCEPT ![to_abort] = FALSE]
                /\ holdingSIREADlocks' = [holdingSIREADlocks EXCEPT ![to_abort] = {}]

LEMMA CsHWCUnfold ==
  ASSUME NEW txn, NEW key PROVE HelperWriteConflictsWithXLock(txn, key) <=> CsHWCAlt(txn, key)
  BY TL!ZenonT(30) DEF HelperWriteConflictsWithXLock, CsHWCAlt, CsEPFun, CsEPDef, CsNEPaths, CsOutEdges, CsNewEdges, CsPropWait, CsXHeldBy

LEMMA CsAbortFacts ==
  ASSUME NEW h, CsHist(h), NEW a \in ActiveTxns(h), NEW r \in STRING
  PROVE LET h2 == Append(h, CsAbE(a, r)) IN
        /\ \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
        /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
        /\ \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # a)
        /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(h, u)
  <1>. DEFINE e == CsAbE(a, r)
              h2 == Append(h, e)
  <1>0. h \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsHist
  <1>1. CsBegE(a) \in Range(h) /\ a \notin CommittedTxns(h) /\ a \notin AbortedTxns(h) /\ e \notin Range(h)
        /\ a \in TxnId
    BY <1>0, CsActFacts, CsTxnIds, TL!SMTT("r20")
  <1>2. e \in CsEv
    BY <1>1, TL!SMTT("r20") DEF CsEv, CsAbE
  <1>3. \A x \in Range(h) : CsPos(h2, x) = CsPos(h, x)
    BY <1>0, <1>1, <1>2, CsAppendHist, TL!SMTT("r20") DEF CsAbE
  <1>4. Range(h2) = Range(h) \cup {e}
    BY <1>0, <1>2, CsAppendSeq, TL!SMTT("r20")
  <1>5. /\ \A u : u \in CommittedTxns(h2) <=> u \in CommittedTxns(h)
        /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(h) \/ u = a)
        /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(h) \/ u = a)
        /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(h, u)
    BY <1>4, CsRangeExt, TL!SMTT("r20") DEF CsAbE
  <1>6. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(h) /\ u # a)
    BY <1>5, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
  <1>. QED BY <1>3, <1>5, <1>6, TL!SMTT("r20")

LEMMA CsDLBreak ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key,
         NEW q, CsVCyc(txn, key, q), NEW ta \in Range(q), ta # txn
  PROVE CsDL([holdingXLocks EXCEPT ![ta] = {}], [[waitingForXLock EXCEPT ![ta] = NoLock] EXCEPT ![txn] = key])
  <1>. DEFINE hx1 == [holdingXLocks EXCEPT ![ta] = {}]
              wx2 == [[waitingForXLock EXCEPT ![ta] = NoLock] EXCEPT ![txn] = key]
              PW == CsPropWait(txn, key)
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ history \in Seq(CsEv)
        /\ CsDL(holdingXLocks, waitingForXLock) /\ CsLX(history, holdingXLocks)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>a. q \in Seq(ActiveTxns(history)) /\ Len(q) > 0 /\ q[1] = txn
        /\ \A i \in 1..(Len(q) - 1) : CsSucc(txn, key, q[i], q[i+1])
    BY TL!SMTT("r20") DEF CsVCyc, CsVPart, CsNEPaths
  <1>b. ActiveTxns(history) \subseteq TxnId /\ txn \in TxnId /\ NoLock \notin Key
    BY <1>0, CsTxnIds, CsNoLockFresh, TL!SMTT("r20")
  <1>c. ta \in ActiveTxns(history) /\ ta \in TxnId
    BY <1>a, <1>b, TL!SMTT("r20") DEF Range
  <1>. SUFFICES ASSUME NEW S \in SUBSET TxnId, S # {},
                      \A t \in S : \E u \in S : wx2[t] \in hx1[u]
               PROVE FALSE
    BY TL!SMTT("r20") DEF CsDL
  <1>1. \A t, u \in TxnId : wx2[t] \in hx1[u] => t # ta /\ u # ta /\ PW[t] \in holdingXLocks[u]
    BY <1>0, <1>b, <1>c, TL!SMTT("r20") DEF CsTypeOK, CsPropWait
  <1>2. CASE txn \notin S
    <2>1. \A t \in S : \E u \in S : waitingForXLock[t] \in holdingXLocks[u]
      BY <1>1, <1>2, <1>0, TL!SMTT("r20") DEF CsPropWait, CsTypeOK
    <2>. QED BY <2>1, <1>0, TL!SMTT("r20") DEF CsDL
  <1>3. CASE txn \in S
    <2>1. \A i \in 1..Len(q) : q[i] \in S
      <3>. SUFFICES ASSUME \E i \in 1..Len(q) : q[i] \notin S PROVE FALSE
        BY TL!SMTT("r20")
      <3>. DEFINE I == {i \in 1..Len(q) : q[i] \notin S}
      <3>1. I \in SUBSET Nat /\ I # {}
        BY <1>a, TL!SMTT("r20")
      <3>2. PICK m \in I : \A j \in I : m <= j
        BY <3>1, CsNatMin, TL!SMTT("r20")
      <3>3. m # 1
        BY <3>2, <1>3, <1>a, TL!SMTT("r20")
      <3>4a. m - 1 \in 1..(Len(q) - 1)
        BY <3>2, <3>3, <1>a, TL!SMTT("r20")
      <3>4b. m - 1 \notin I
        BY <3>2, <3>4a, TL!SMTT("r20")
      <3>4. m - 1 \in 1..(Len(q) - 1) /\ q[m - 1] \in S
        BY <3>4a, <3>4b, <1>a, TL!SMTT("r20")
      <3>5. PICK u \in S : wx2[q[m - 1]] \in hx1[u]
        BY <3>4, TL!SMTT("r20")
      <3>6. q[m - 1] \in TxnId /\ q[m - 1] \in ActiveTxns(history)
        BY <3>4, <1>a, <1>b, TL!SMTT("r20")
      <3>7. PW[q[m - 1]] \in holdingXLocks[u] /\ u \in ActiveTxns(history)
        BY <3>5, <3>6, <1>1, <1>0, TL!SMTT("r20") DEF CsLX
      <3>8. CsSucc(txn, key, q[m - 1], u)
        BY <3>6, <3>7, TL!SMTT("r20") DEF CsSucc
      <3>9. CsSucc(txn, key, q[m - 1], q[m])
        BY <3>4, <1>a, TL!SMTT("r20")
      <3>10. u = q[m]
        BY <3>8, <3>9, <1>b, CsEdgeChar, TL!SMTT("r20")
      <3>. QED BY <3>10, <3>2, TL!SMTT("r20")
    <2>2. ta \in S
      BY <2>1, <1>a, TL!SMTT("r20") DEF Range
    <2>3. PICK u \in S : wx2[ta] \in hx1[u]
      BY <2>2, TL!SMTT("r20")
    <2>. QED BY <2>3, <1>1, <1>c, TL!SMTT("r20")
  <1>. QED BY <1>2, <1>3, TL!SMTT("r20")

LEMMA CsConflictStep ==
  ASSUME CsInvS, NEW txn \in ActiveTxns(history), NEW key \in Key, waitingForXLock[txn] = NoLock,
         \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn)),
         HelperWriteConflictsWithXLock(txn, key)
  PROVE CsInvS'
  <1>0. /\ CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsHist(history) /\ history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>a. txn \in TxnId
    BY <1>0, CsTxnIds, TL!SMTT("r20")
  <1>1. CsHWCAlt(txn, key)
    BY CsHWCUnfold, TL!SMTT("r20")
  <1>2. CASE CsEPFun(txn, key)[<<txn>>] = {}
    <2>1. waitingForXLock' = [waitingForXLock EXCEPT ![txn] = key]
          /\ UNCHANGED <<history, holdingXLocks, inConflict, outConflict, holdingSIREADlocks>>
      BY <1>1, <1>2, TL!SMTT("r20") DEF CsHWCAlt
    <2>2. CsDL(holdingXLocks, [waitingForXLock EXCEPT ![txn] = key])
      BY <1>2, CsEP1, TL!SMTT("r20") DEF CsPropWait
    <2>3. CsInv(history, holdingXLocks, [waitingForXLock EXCEPT ![txn] = key], inConflict, outConflict, holdingSIREADlocks)
      BY <2>2, <1>0, CsWaitStep, TL!SMTT("r20")
    <2>. QED BY <2>1, <2>3, TL!SMTT("r20") DEF CsInvS
  <1>3. CASE CsEPFun(txn, key)[<<txn>>] # {}
    <2>. DEFINE q == CHOOSE anyPathSeq \in CsEPFun(txn, key)[<<txn>>] : TRUE
                r == "forced by deadlock-prevention"
    <2>0. r \in STRING
      BY TL!SMTT("r20")
    <2>1. q \in CsEPFun(txn, key)[<<txn>>]
      BY <1>3, TL!SMTT("r20")
    <2>2. CsVCyc(txn, key, q)
      BY <2>1, CsEP2, TL!SMTT("r20")
    <2>3. PICK ta \in Range(q) :
                /\ history' = Append(history, CsAbE(ta, r))
                /\ IF ta = txn THEN
                    /\ holdingXLocks' = [holdingXLocks EXCEPT ![txn] = {}]
                    /\ UNCHANGED <<waitingForXLock>>
                   ELSE
                    /\ holdingXLocks'   = [holdingXLocks EXCEPT ![ta] = {}]
                    /\ waitingForXLock' = [waitingForXLock EXCEPT ![txn] = key, ![ta] = NoLock]
                /\ inConflict'         = [inConflict EXCEPT ![ta] = FALSE]
                /\ outConflict'        = [outConflict EXCEPT ![ta] = FALSE]
                /\ holdingSIREADlocks' = [holdingSIREADlocks EXCEPT ![ta] = {}]
      BY <1>1, <1>3, TL!SMTT("r20") DEF CsHWCAlt, CsAbE
    <2>4. ta \in ActiveTxns(history) /\ ta \in TxnId
      BY <2>2, <1>0, CsTxnIds, TL!SMTT("r20") DEF CsVCyc, CsVPart, CsNEPaths, Range
    <2>5. CsInv(Append(history, CsAbE(ta, r)), [holdingXLocks EXCEPT ![ta] = {}], [waitingForXLock EXCEPT ![ta] = NoLock],
                [inConflict EXCEPT ![ta] = FALSE], [outConflict EXCEPT ![ta] = FALSE], [holdingSIREADlocks EXCEPT ![ta] = {}])
      BY <2>4, <2>0, <1>0, CsAbortStep, TL!SMTT("r20")
    <2>6. CASE ta = txn
      <3>1. [waitingForXLock EXCEPT ![txn] = NoLock] = waitingForXLock
        BY <1>0, <1>a, TL!SMTT("r20") DEF CsTypeOK
      <3>. QED BY <2>3, <2>5, <2>6, <3>1, TL!SMTT("r20") DEF CsInvS
    <2>7. CASE ta # txn
      <3>. DEFINE h1 == Append(history, CsAbE(ta, r))
                  hx1 == [holdingXLocks EXCEPT ![ta] = {}]
                  wx1 == [waitingForXLock EXCEPT ![ta] = NoLock]
      <3>1. /\ \A x \in Range(history) : CsPos(h1, x) = CsPos(history, x)
            /\ \A u : u \in CommittedTxns(h1) <=> u \in CommittedTxns(history)
            /\ \A u : u \in ActiveTxns(h1) <=> (u \in ActiveTxns(history) /\ u # ta)
            /\ \A u, k : k \in CsKW(h1, u) <=> k \in CsKW(history, u)
        BY <2>4, <2>0, <1>0, CsAbortFacts, TL!SMTT("r20")
      <3>2. txn \in ActiveTxns(h1)
        BY <3>1, <2>7, TL!SMTT("r20")
      <3>3. \A c \in CommittedTxns(h1) : key \in CsKW(h1, c) => CsPos(h1, CsComE(c)) < CsPos(h1, CsBegE(txn))
        <4>. SUFFICES ASSUME NEW c \in CommittedTxns(h1), key \in CsKW(h1, c)
                     PROVE CsPos(h1, CsComE(c)) < CsPos(h1, CsBegE(txn))
          BY TL!SMTT("r20")
        <4>1. c \in CommittedTxns(history) /\ key \in CsKW(history, c)
          BY <3>1, TL!SMTT("r20")
        <4>2. CsComE(c) \in Range(history) /\ CsBegE(txn) \in Range(history)
          BY <4>1, <1>0, CsComFacts, CsActFacts, TL!SMTT("r20")
        <4>. QED BY <4>1, <4>2, <3>1, TL!SMTT("r20")
      <3>4. CsDL(hx1, [wx1 EXCEPT ![txn] = key])
        BY <2>2, <2>7, CsDLBreak, TL!SMTT("r20")
      <3>5. CsInv(h1, hx1, [wx1 EXCEPT ![txn] = key], [inConflict EXCEPT ![ta] = FALSE],
                  [outConflict EXCEPT ![ta] = FALSE], [holdingSIREADlocks EXCEPT ![ta] = {}])
        BY <2>5, <3>2, <3>3, <3>4, CsWaitStep, TL!SMTT("r20")
      <3>6. [waitingForXLock EXCEPT ![txn] = key, ![ta] = NoLock] = [wx1 EXCEPT ![txn] = key]
        BY <2>7, <1>0, <1>a, <2>4, TL!SMTT("r20") DEF CsTypeOK
      <3>. QED BY <2>3, <2>7, <3>5, <3>6, TL!SMTT("r20") DEF CsInvS
    <2>. QED BY <2>6, <2>7, TL!SMTT("r20")
  <1>. QED BY <1>2, <1>3, TL!SMTT("r20")

LEMMA CsStartWriteStep ==
  ASSUME CsInvS, NEW txn \in TxnId, NEW key \in Key, StartWriteMayBlock(txn, key)
  PROVE CsInvS'
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsHist(history) /\ history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. txn \in ActiveTxns(history) /\ waitingForXLock[txn] = NoLock /\ key \notin holdingXLocks[txn]
    BY TL!SMTT("r20") DEF StartWriteMayBlock, StartedAndCanDoPublicOperation, KeysCurrentlyXLockedByActiveTxn
  <1>2. CASE WritersCommittedToKeySinceTxnBegan(txn, key) # {}
    <2>. DEFINE r == "forced by First Committer Wins"
    <2>1. /\ history' = Append(history, CsAbE(txn, r))
          /\ holdingXLocks' = [holdingXLocks EXCEPT ![txn] = {}]
          /\ inConflict' = [inConflict EXCEPT ![txn] = FALSE]
          /\ outConflict' = [outConflict EXCEPT ![txn] = FALSE]
          /\ holdingSIREADlocks' = [holdingSIREADlocks EXCEPT ![txn] = {}]
          /\ waitingForXLock' = waitingForXLock
      BY <1>2, TL!SMTT("r20") DEF StartWriteMayBlock, CsAbE
    <2>2. [waitingForXLock EXCEPT ![txn] = NoLock] = waitingForXLock
      BY <1>0, <1>1, TL!SMTT("r20") DEF CsTypeOK
    <2>3. r \in STRING
      BY TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <2>3, <1>1, CsAbortStep, TL!SMTT("r20") DEF CsInvS
  <1>3. CASE WritersCommittedToKeySinceTxnBegan(txn, key) = {}
    <2>1. \A c \in CommittedTxns(history) : key \in CsKW(history, c) => CsPos(history, CsComE(c)) < CsPos(history, CsBegE(txn))
      BY <1>3, <1>1, <1>0, CsFCWLemma, TL!SMTT("r20")
    <2>2. CASE key \in KeysCurrentlyXLockedByAnyTxn
      <3>1. HelperWriteConflictsWithXLock(txn, key)
        BY <1>3, <2>2, TL!SMTT("r20") DEF StartWriteMayBlock
      <3>. QED BY <3>1, <2>1, <1>1, CsConflictStep, TL!SMTT("r20")
    <2>3. CASE key \notin KeysCurrentlyXLockedByAnyTxn
      <3>1. HelperWriteCanAcquireXLock(txn, key)
        BY <1>3, <2>3, TL!SMTT("r20") DEF StartWriteMayBlock
      <3>. QED BY <3>1, <2>1, <2>3, <1>1, CsAcquireStep, TL!SMTT("r20")
    <2>. QED BY <2>2, <2>3, TL!SMTT("r20")
  <1>. QED BY <1>2, <1>3, TL!SMTT("r20")

CsLosers(txn) == {blockedTxn \in TxnId : waitingForXLock[blockedTxn] \in holdingXLocks[txn]}

CsCommitAlt(txn) ==
    /\ StartedAndCanDoPublicOperation(txn)
    /\ IF inConflict[txn] /\ outConflict[txn] THEN internalAbort(txn, "in attempted commit, to preserve serializability")
       ELSE
         /\ history' = Append(history, [op |-> "commit", txnid |-> txn]) \o CsABFun(CsLosers(txn))[CsLosers(txn)]
         /\ holdingXLocks' = [t \in TxnId |-> IF t \in {txn} \union CsLosers(txn) THEN {} ELSE holdingXLocks[t]]
         /\ waitingForXLock' = [t \in TxnId |-> IF t \in CsLosers(txn) THEN NoLock ELSE waitingForXLock[t]]
         /\ inConflict' = [t \in TxnId |-> IF t \in CsLosers(txn) THEN FALSE ELSE inConflict[t]]
         /\ outConflict' = [t \in TxnId |-> IF t \in CsLosers(txn) THEN FALSE ELSE outConflict[t]]
         /\ holdingSIREADlocks' = [t \in TxnId |-> IF t \in CsLosers(txn) THEN {} ELSE holdingSIREADlocks[t]]

LEMMA CsCommitUnfold == ASSUME NEW txn PROVE Commit(txn) <=> CsCommitAlt(txn)
  BY TL!ZenonT(30) DEF Commit, CsCommitAlt, CsABFun, CsABDef, CsLosers, KeysCurrentlyXLockedByActiveTxn

LEMMA CsCommitStep ==
  ASSUME CsInvS, NEW txn \in TxnId, Commit(txn)
  PROVE CsInvS'
  <1>0. /\ CsInv(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsHist(history) /\ history \in Seq(CsEv)
        /\ CsLX(history, holdingXLocks) /\ CsLW(history, waitingForXLock) /\ CsLS(history, holdingSIREADlocks)
        /\ CsLF(history, waitingForXLock) /\ CsF0(history) /\ CsF1(history, inConflict, outConflict)
        /\ CsF2(history, inConflict, outConflict) /\ CsDL(holdingXLocks, waitingForXLock)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. CsCommitAlt(txn)
    BY CsCommitUnfold, TL!SMTT("r20")
  <1>2. txn \in ActiveTxns(history) /\ waitingForXLock[txn] = NoLock
    BY <1>1, TL!SMTT("r20") DEF CsCommitAlt, StartedAndCanDoPublicOperation
  <1>3. CASE inConflict[txn] /\ outConflict[txn]
    <2>1. internalAbort(txn, "in attempted commit, to preserve serializability")
      BY <1>1, <1>3, TL!SMTT("r20") DEF CsCommitAlt
    <2>2. "in attempted commit, to preserve serializability" \in STRING
      BY TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, <1>2, CsInternalAbortStep, TL!SMTT("r20")
  <1>4. CASE ~(inConflict[txn] /\ outConflict[txn])
    <2>. DEFINE L == CsLosers(txn)
                A == CsABFun(L)[L]
                h1 == Append(history, CsComE(txn))
                h2 == h1 \o A
                hx2 == [t \in TxnId |-> IF t \in {txn} \union L THEN {} ELSE holdingXLocks[t]]
                wx2 == [t \in TxnId |-> IF t \in L THEN NoLock ELSE waitingForXLock[t]]
                ic2 == [t \in TxnId |-> IF t \in L THEN FALSE ELSE inConflict[t]]
                oc2 == [t \in TxnId |-> IF t \in L THEN FALSE ELSE outConflict[t]]
                sr2 == [t \in TxnId |-> IF t \in L THEN {} ELSE holdingSIREADlocks[t]]
    <2>1. /\ history' = h2 /\ holdingXLocks' = hx2 /\ waitingForXLock' = wx2
          /\ inConflict' = ic2 /\ outConflict' = oc2 /\ holdingSIREADlocks' = sr2
      BY <1>1, <1>4, TL!SMTT("r20") DEF CsCommitAlt, CsComE
    <2>2. /\ txn \in TxnId /\ txn \notin CommittedTxns(history) /\ txn \notin AbortedTxns(history)
          /\ CsBegE(txn) \in Range(history) /\ CsComE(txn) \notin Range(history)
      BY <1>0, <1>2, CsActFacts, TL!SMTT("r20")
    <2>3. /\ L \subseteq ActiveTxns(history) /\ L \subseteq TxnId /\ txn \notin L /\ IsFiniteSet(L)
      <3>1. NoLock \notin Key
        BY CsNoLockFresh, TL!SMTT("r20")
      <3>2. L \subseteq ActiveTxns(history)
        BY <3>1, <1>0, TL!SMTT("r20") DEF CsLosers, CsLW, CsTypeOK
      <3>3. txn \notin L
        BY <1>2, <3>1, <1>0, TL!SMTT("r20") DEF CsLosers, CsTypeOK
      <3>4. IsFiniteSet(ActiveTxns(history))
        BY <1>0, CsActFinite, TL!SMTT("r20")
      <3>5. IsFiniteSet(L)
        BY <3>2, <3>4, CsFSBridge, FS!FS_Subset, TL!SMTT("r20")
      <3>. QED BY <3>2, <3>3, <3>5, TL!SMTT("r20") DEF CsLosers
    <2>4. CsABProp(A, L)
      BY <2>3, CsABLemma, TL!SMTT("r20")
    <2>5. /\ A \in Seq(CsEv) /\ CsInj(A)
          /\ \A i \in 1..Len(A) : A[i] = CsAbE(A[i].txnid, CsFCW) /\ A[i].txnid \in L
          /\ \A t \in L : \E i \in 1..Len(A) : A[i] = CsAbE(t, CsFCW)
      BY <2>4, TL!SMTT("r20") DEF CsABProp
    <2>6. CsComE(txn) \in CsEv
      BY <2>2, TL!SMTT("r20") DEF CsComE, CsEv
    <2>7. CsHist(h1) /\ (\A x \in Range(history) : CsPos(h1, x) = CsPos(history, x))
          /\ Range(h1) = Range(history) \cup {CsComE(txn)}
      BY <2>2, <2>6, <1>0, CsAppendHist, CsAppendSeq, TL!SMTT("r20") DEF CsComE
    <2>8. \A u : u \in ActiveTxns(h1) <=> (u \in ActiveTxns(history) /\ u # txn)
      <3>1. /\ \A u : u \in CommittedTxns(h1) <=> (u \in CommittedTxns(history) \/ u = txn)
            /\ \A u : u \in AbortedTxns(h1) <=> u \in AbortedTxns(history)
            /\ \A u : u \in ActiveOrFinalizedTxns(h1) <=> (u \in ActiveOrFinalizedTxns(history) \/ u = txn)
        BY <2>7, CsRangeExt, TL!SMTT("r20") DEF CsComE
      <3>. QED BY <3>1, <1>2, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
    <2>9. /\ \A i \in 1..Len(A) : A[i].op = "abort" /\ A[i].txnid \in ActiveTxns(h1)
          /\ \A i, j \in 1..Len(A) : A[i].txnid = A[j].txnid => i = j
      <3>1. \A i \in 1..Len(A) : A[i].op = "abort" /\ A[i].txnid \in ActiveTxns(h1)
        BY <2>5, <2>3, <2>8, TL!SMTT("r20") DEF CsAbE
      <3>2. \A i, j \in 1..Len(A) : A[i].txnid = A[j].txnid => i = j
        BY <2>5, TL!SMTT("r20") DEF CsInj
      <3>. QED BY <3>1, <3>2, TL!SMTT("r20")
    <2>10. CsHist(h2) /\ (\A x \in Range(h1) : CsPos(h2, x) = CsPos(h1, x)) /\ Range(h2) = Range(h1) \cup Range(A)
      BY <2>5, <2>7, <2>9, CsConcatAborts, TL!SMTT("r20")
    <2>11. \A x \in Range(history) : CsPos(h2, x) = CsPos(history, x)
      BY <2>7, <2>10, TL!SMTT("r20")
    <2>12. Range(h2) = Range(history) \cup ({CsComE(txn)} \cup Range(A))
      BY <2>7, <2>10, TL!SMTT("r20")
    <2>13. \A e \in Range(A) : e.op = "abort" /\ e.txnid \in L
      BY <2>5, TL!SMTT("r20") DEF Range, CsAbE
    <2>14. \A t \in L : \E e \in Range(A) : e.op = "abort" /\ e.txnid = t
      BY <2>5, TL!SMTT("r20") DEF Range, CsAbE
    <2>15. /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(history) \/ u = txn)
           /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(history) \/ u \in L)
           /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(history) \/ u = txn \/ u \in L)
           /\ \A u, k : k \in CsKW(h2, u) <=> k \in CsKW(history, u)
           /\ \A u, k : k \in CsKR(h2, u) <=> k \in CsKR(history, u)
      <3>1. /\ \A u : u \in CommittedTxns(h2) <=> (u \in CommittedTxns(history) \/ \E e \in {CsComE(txn)} \cup Range(A) : e.op = "commit" /\ e.txnid = u)
            /\ \A u : u \in AbortedTxns(h2) <=> (u \in AbortedTxns(history) \/ \E e \in {CsComE(txn)} \cup Range(A) : e.op = "abort" /\ e.txnid = u)
            /\ \A u : u \in ActiveOrFinalizedTxns(h2) <=> (u \in ActiveOrFinalizedTxns(history) \/ \E e \in {CsComE(txn)} \cup Range(A) : e.txnid = u)
            /\ \A u, k : k \in CsKW(h2, u) <=> (k \in CsKW(history, u) \/ \E e \in {CsComE(txn)} \cup Range(A) : e.op = "write" /\ e.txnid = u /\ e.key = k)
            /\ \A u, k : k \in CsKR(h2, u) <=> (k \in CsKR(history, u) \/ \E e \in {CsComE(txn)} \cup Range(A) : e.op = "read" /\ e.txnid = u /\ e.key = k)
        BY <2>12, CsRangeExt, TL!SMTT("r20")
      <3>. QED BY <3>1, <2>13, <2>14, TL!SMTT("r20") DEF CsComE
    <2>16. \A u : u \in ActiveTxns(h2) <=> (u \in ActiveTxns(history) /\ u # txn /\ u \notin L)
      BY <2>15, <2>3, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
    <2>a. CsTypeOK(h2, hx2, wx2, ic2, oc2, sr2)
      BY <2>10, <1>0, TL!SMTT("r20") DEF CsTypeOK, CsHist
    <2>b. CsLX(h2, hx2)
      BY <2>15, <2>16, <1>0, TL!ZenonT(30) DEF CsLX
    <2>c. CsLW(h2, wx2)
      BY <2>16, <1>0, <1>2, TL!SMTT("r20") DEF CsLW
    <2>d. CsLS(h2, sr2)
      BY <2>15, <1>0, TL!ZenonT(30) DEF CsLS
    <2>e. CsLF(h2, wx2)
      <3>. SUFFICES ASSUME NEW t \in TxnId, NEW c \in CommittedTxns(h2),
                          wx2[t] # NoLock, wx2[t] \in CsKW(h2, c)
                   PROVE CsPos(h2, CsComE(c)) < CsPos(h2, CsBegE(t))
        BY TL!SMTT("r20") DEF CsLF
      <3>1. t \notin L /\ wx2[t] = waitingForXLock[t] /\ waitingForXLock[t] # NoLock
            /\ waitingForXLock[t] \in CsKW(history, c)
        BY <2>15, TL!SMTT("r20")
      <3>2. c # txn
        <4>. SUFFICES ASSUME c = txn PROVE FALSE
          BY TL!SMTT("r20")
        <4>1. waitingForXLock[t] \in holdingXLocks[txn]
          BY <3>1, <1>2, <1>0, <2>2, TL!SMTT("r20") DEF CsLX
        <4>. QED BY <4>1, <3>1, TL!SMTT("r20") DEF CsLosers
      <3>3. c \in CommittedTxns(history)
        BY <3>2, <2>15, TL!SMTT("r20")
      <3>4. CsPos(history, CsComE(c)) < CsPos(history, CsBegE(t))
        BY <3>1, <3>3, <1>0, TL!SMTT("r20") DEF CsLF
      <3>5. t \in ActiveTxns(history)
        BY <3>1, <1>0, TL!SMTT("r20") DEF CsLW
      <3>6. CsComE(c) \in Range(history) /\ CsBegE(t) \in Range(history)
        BY <3>3, <3>5, <1>0, CsComFacts, CsActFacts, TL!SMTT("r20")
      <3>. QED BY <3>4, <3>6, <2>11, TL!SMTT("r20")
    <2>f. CsF0(h2)
      BY <2>10, <2>11, <2>15, <1>0, CsF0Frame, TL!SMTT("r20")
    <2>g. CsF1(h2, ic2, oc2)
      <3>1. \A t \in TxnId : t \notin AbortedTxns(h2) => ((outConflict[t] => oc2[t]) /\ (inConflict[t] => ic2[t]))
        BY <2>15, TL!SMTT("r20")
      <3>. QED BY <3>1, <2>10, <2>11, <2>15, <1>0, CsF1Frame, TL!SMTT("r20")
    <2>h. CsF2(h2, ic2, oc2)
      <3>. SUFFICES ASSUME NEW t \in CommittedTxns(h2) PROVE ~(ic2[t] /\ oc2[t])
        BY TL!SMTT("r20") DEF CsF2
      <3>1. t \in TxnId
        BY <2>10, CsTxnIds, TL!SMTT("r20") DEF CsHist
      <3>2. CASE t = txn
        BY <3>2, <2>3, <1>4, <2>2, TL!SMTT("r20")
      <3>3. CASE t # txn
        <4>1. t \in CommittedTxns(history)
          BY <3>3, <2>15, TL!SMTT("r20")
        <4>2. t \notin L
          BY <4>1, <2>3, TL!SMTT("r20") DEF ActiveTxns, FinalizedTxns
        <4>. QED BY <4>1, <4>2, <3>1, <1>0, TL!SMTT("r20") DEF CsF2
      <3>. QED BY <3>2, <3>3, TL!SMTT("r20")
    <2>i. CsDL(hx2, wx2)
      <3>1. \A t, u \in TxnId : wx2[t] \in hx2[u] => waitingForXLock[t] \in holdingXLocks[u]
        BY CsNoLockFresh, <1>0, TL!SMTT("r20") DEF CsTypeOK
      <3>. QED BY <3>1, <1>0, CsDLFrame, TL!SMTT("r20")
    <2>j. CsInv(h2, hx2, wx2, ic2, oc2, sr2)
      BY <2>10, <2>a, <2>b, <2>c, <2>d, <2>e, <2>f, <2>g, <2>h, <2>i, TL!SMTT("r20") DEF CsInv
    <2>. QED BY <2>1, <2>j, TL!SMTT("r20") DEF CsInvS
  <1>. QED BY <1>3, <1>4, TL!SMTT("r20")

LEMMA CsInitInv == Init => CsInvS
  <1>. SUFFICES ASSUME Init PROVE CsInvS
    BY TL!SMTT("r20")
  <1>1. Range(history) = {} /\ history = <<>>
    BY TL!SMTT("r20") DEF Init, Range
  <1>2. /\ CommittedTxns(history) = {} /\ AbortedTxns(history) = {} /\ ActiveTxns(history) = {}
        /\ \A t : CsKW(history, t) = {} /\ CsKR(history, t) = {}
    BY <1>1, TL!SMTT("r20") DEF CommittedTxns, AbortedTxns, ActiveTxns, ActiveOrFinalizedTxns, SelectEvents, CsKW, CsKR, KeysThatTxnHasDoneOperationOn
  <1>3. NoLock \notin Key
    BY CsNoLockFresh, TL!SMTT("r20")
  <1>4. CsHist(history)
    BY <1>1, TL!SMTT("r20") DEF CsHist, CsInj, CsBegFirst, CsTermLast
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r20") DEF Init, CsInvS, CsInv, CsTypeOK, CsLX, CsLW, CsLS, CsLF, CsF0, CsF1, CsF2, CsDL

LEMMA CsNextInv == CsInvS /\ [Next]_allvars => CsInvS'
  <1>. SUFFICES ASSUME CsInvS, [Next]_allvars PROVE CsInvS'
    BY TL!SMTT("r20")
  <1>0. CsHist(history) /\ history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsHist
  <1>1. CASE UNCHANGED allvars
    BY <1>1, TL!SMTT("r20") DEF allvars, CsInvS
  <1>2. ASSUME NEW txn \in TxnId, Begin(txn) PROVE CsInvS'
    <2>1. txn \notin ActiveOrFinalizedTxns(history) /\ history' = Append(history, CsBegE(txn))
          /\ UNCHANGED <<holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks>>
      BY <1>2, TL!SMTT("r20") DEF Begin, CsBegE
    <2>. QED BY <2>1, CsBeginStep, TL!SMTT("r20") DEF CsInvS
  <1>3. ASSUME NEW txn \in TxnId, Commit(txn) PROVE CsInvS'
    BY <1>3, CsCommitStep, TL!SMTT("r20")
  <1>4. ASSUME NEW txn \in TxnId, ChooseToAbort(txn) PROVE CsInvS'
    <2>1. txn \in ActiveTxns(history) /\ internalAbort(txn, "voluntary")
      BY <1>4, TL!SMTT("r20") DEF ChooseToAbort, StartedAndCanDoPublicOperation
    <2>2. "voluntary" \in STRING
      BY TL!SMTT("r20")
    <2>. QED BY <2>1, <2>2, CsInternalAbortStep, TL!SMTT("r20")
  <1>5. ASSUME NEW txn \in TxnId, NEW key \in Key, Read(txn, key) PROVE CsInvS'
    BY <1>5, CsReadStep, TL!SMTT("r20")
  <1>6. ASSUME NEW txn \in TxnId, NEW key \in Key, StartWriteMayBlock(txn, key) PROVE CsInvS'
    BY <1>6, CsStartWriteStep, TL!SMTT("r20")
  <1>7. ASSUME NEW txn \in TxnId, FinishBlockedWrite(txn) PROVE CsInvS'
    BY <1>7, CsFinishStep, TL!SMTT("r20")
  <1>8. CASE LegitimateTermination /\ UNCHANGED allvars
    BY <1>8, TL!SMTT("r20") DEF allvars, CsInvS
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, TL!SMTT("r20") DEF Next

CsCH(h) == SelectSeq(h, LAMBDA e : e.txnid \in CommittedTxns(h))
CsRank(t) == IF outConflict[t] THEN CsPos(history, CsBegE(t)) ELSE CsPos(history, CsComE(t))

CsFCNodes(edges) == UNION {{edge[1], edge[2]} : edge \in edges}
CsFCNbrs(edges, node) == {link[2] : link \in {outgoing \in edges : outgoing[1] = node}}
CsFCDef(edges, g, node) ==
   [visitedSet \in SUBSET CsFCNodes(edges) |->
            IF node \in visitedSet THEN
                {node}
            ELSE
                UNION {g[neighbor][visitedSet \union {node}] : neighbor \in CsFCNbrs(edges, node)}]
CsFCFun(edges) == CHOOSE g : g = [node \in CsFCNodes(edges) |-> CsFCDef(edges, g, node)]

LEMMA CsFindAllUnfold ==
  ASSUME NEW E
  PROVE FindAllNodesInAnyCycle(E) = UNION {CsFCFun(E)[node][{}] : node \in {link[1] : link \in E}}
  BY TL!ZenonT(30) DEF FindAllNodesInAnyCycle, CsFCFun, CsFCDef, CsFCNodes, CsFCNbrs

LEMMA CsCHFacts ==
  ASSUME NEW h \in Seq(CsEv), CsInj(h)
  PROVE /\ CsCH(h) \in Seq(CsEv) /\ CsInj(CsCH(h))
        /\ \A x : x \in Range(CsCH(h)) <=> (x \in Range(h) /\ x.txnid \in CommittedTxns(h))
        /\ \A e1, e2 \in Range(CsCH(h)) : CsPos(CsCH(h), e1) < CsPos(CsCH(h), e2) <=> CsPos(h, e1) < CsPos(h, e2)
  BY CsSSRange, CsSSOrder, TL!Isa DEF CsCH

LEMMA CsMVSGUnfold ==
  ASSUME NEW e \in CahillMVSG(history)
  PROVE /\ e \in CommittedTxns(history) \X CommittedTxns(history)
        /\ e[1] # e[2]
        /\ \E x \in Key :
                \/ /\ IndexOfOpInHistory(CsCH(history), CsWrE(e[1], x)) # -1
                   /\ IndexOfOpInHistory(CsCH(history), CsWrE(e[2], x)) # -1
                   /\ IndexOfOpInHistory(CsCH(history), CsWrE(e[1], x)) < IndexOfOpInHistory(CsCH(history), CsWrE(e[2], x))
                \/ /\ IndexOfOpInHistory(CsCH(history), CsWrE(e[1], x)) # -1
                   /\ IndexOfOpInHistory(CsCH(history), CsComE(e[1])) < IndexOfOpInHistory(CsCH(history), CsBegE(e[2]))
                \/ /\ x \in CsKR(history, e[1])
                   /\ IndexOfOpInHistory(CsCH(history), CsWrE(e[2], x)) # -1
                   /\ IndexOfOpInHistory(CsCH(history), CsBegE(e[1])) < IndexOfOpInHistory(CsCH(history), CsComE(e[2]))
  BY TL!SMTT("r20") DEF CahillMVSG, CsCH, CsWrE, CsComE, CsBegE, CsKR

LEMMA CsEdgeRank ==
  ASSUME CsInvS, NEW e \in CahillMVSG(history)
  PROVE /\ e = <<e[1], e[2]>>
        /\ e[1] \in CommittedTxns(history) /\ e[2] \in CommittedTxns(history)
        /\ CsRank(e[1]) \in 1..Len(history) /\ CsRank(e[2]) \in 1..Len(history)
        /\ CsRank(e[1]) < CsRank(e[2])
  <1>. DEFINE T1 == e[1]
              T2 == e[2]
              ch == CsCH(history)
              P(x) == CsPos(history, x)
  <1>0. /\ CsTypeOK(history, holdingXLocks, waitingForXLock, inConflict, outConflict, holdingSIREADlocks)
        /\ CsHist(history) /\ history \in Seq(CsEv) /\ CsInj(history)
        /\ CsF0(history) /\ CsF1(history, inConflict, outConflict) /\ CsF2(history, inConflict, outConflict)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK, CsHist
  <1>1. e \in CommittedTxns(history) \X CommittedTxns(history) /\ T1 # T2
    BY CsMVSGUnfold, TL!SMTT("r20")
  <1>2. /\ ch \in Seq(CsEv) /\ CsInj(ch)
        /\ \A x : x \in Range(ch) <=> (x \in Range(history) /\ x.txnid \in CommittedTxns(history))
        /\ \A e1, e2 \in Range(ch) : CsPos(ch, e1) < CsPos(ch, e2) <=> P(e1) < P(e2)
    BY <1>0, CsCHFacts, TL!SMTT("r20")
  <1>3. /\ T1 \in TxnId /\ T2 \in TxnId
        /\ T1 \notin AbortedTxns(history) /\ T2 \notin AbortedTxns(history)
        /\ CsBegE(T1) \in Range(history) /\ CsComE(T1) \in Range(history)
        /\ CsBegE(T2) \in Range(history) /\ CsComE(T2) \in Range(history)
        /\ P(CsBegE(T1)) < P(CsComE(T1)) /\ P(CsBegE(T2)) < P(CsComE(T2))
        /\ P(CsBegE(T1)) \in 1..Len(history) /\ P(CsComE(T1)) \in 1..Len(history)
        /\ P(CsBegE(T2)) \in 1..Len(history) /\ P(CsComE(T2)) \in 1..Len(history)
    BY <1>0, <1>1, CsTxnIds, CsComNotAbo, CsComFacts, CsPosRange, TL!SMTT("r20")
  <1>4. /\ CsBegE(T1) \in Range(ch) /\ CsComE(T1) \in Range(ch)
        /\ CsBegE(T2) \in Range(ch) /\ CsComE(T2) \in Range(ch)
    BY <1>1, <1>2, <1>3, TL!SMTT("r20") DEF CsBegE, CsComE
  <1>5. \A x : IndexOfOpInHistory(ch, x) = IF x \in Range(ch) THEN CsPos(ch, x) ELSE -1
    BY CsIndexPos, TL!SMTT("r20")
  <1>6. CsRank(T1) \in 1..Len(history) /\ CsRank(T2) \in 1..Len(history)
        /\ P(CsBegE(T1)) <= CsRank(T1) /\ CsRank(T1) <= P(CsComE(T1))
        /\ P(CsBegE(T2)) <= CsRank(T2) /\ CsRank(T2) <= P(CsComE(T2))
    BY <1>3, TL!SMTT("r20") DEF CsRank
  <1>7. P(CsComE(T1)) < P(CsBegE(T2)) => CsRank(T1) < CsRank(T2)
    BY <1>6, <1>3, TL!SMTT("r20")
  <1>8. \A x \in Key : IndexOfOpInHistory(ch, CsWrE(T1, x)) # -1 => x \in CsKW(history, T1) /\ CsWrE(T1, x) \in Range(ch)
    BY <1>5, <1>2, <1>0, CsKWChar, TL!SMTT("r20")
  <1>9. \A x \in Key : IndexOfOpInHistory(ch, CsWrE(T2, x)) # -1 => x \in CsKW(history, T2) /\ CsWrE(T2, x) \in Range(ch)
    BY <1>5, <1>2, <1>0, CsKWChar, TL!SMTT("r20")
  <1>10. PICK x \in Key :
                \/ /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) # -1
                   /\ IndexOfOpInHistory(ch, CsWrE(T2, x)) # -1
                   /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) < IndexOfOpInHistory(ch, CsWrE(T2, x))
                \/ /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) # -1
                   /\ IndexOfOpInHistory(ch, CsComE(T1)) < IndexOfOpInHistory(ch, CsBegE(T2))
                \/ /\ x \in CsKR(history, T1)
                   /\ IndexOfOpInHistory(ch, CsWrE(T2, x)) # -1
                   /\ IndexOfOpInHistory(ch, CsBegE(T1)) < IndexOfOpInHistory(ch, CsComE(T2))
    BY CsMVSGUnfold, TL!SMTT("r20")
  <1>s. SUFFICES CsRank(T1) < CsRank(T2)
    BY <1>1, <1>6, TL!SMTT("r20")
  <1>11. CASE /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) # -1
              /\ IndexOfOpInHistory(ch, CsWrE(T2, x)) # -1
              /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) < IndexOfOpInHistory(ch, CsWrE(T2, x))
    <2>1. x \in CsKW(history, T1) /\ CsWrE(T1, x) \in Range(ch) /\ x \in CsKW(history, T2) /\ CsWrE(T2, x) \in Range(ch)
      BY <1>11, <1>8, <1>9, TL!SMTT("r20")
    <2>2. P(CsWrE(T1, x)) < P(CsWrE(T2, x))
      BY <2>1, <1>11, <1>5, <1>2, TL!SMTT("r20")
    <2>3. /\ P(CsBegE(T1)) < P(CsWrE(T1, x)) /\ P(CsWrE(T1, x)) < P(CsComE(T1))
          /\ P(CsBegE(T2)) < P(CsWrE(T2, x)) /\ P(CsWrE(T2, x)) < P(CsComE(T2))
          /\ P(CsWrE(T1, x)) \in 1..Len(history) /\ P(CsWrE(T2, x)) \in 1..Len(history)
      BY <2>1, <1>0, <1>1, CsComFacts, CsPosRange, TL!SMTT("r20")
    <2>4. \/ P(CsComE(T1)) < P(CsBegE(T2))
          \/ P(CsComE(T2)) < P(CsBegE(T1))
      BY <2>1, <1>1, <1>3, <1>0, TL!SMTT("r20") DEF CsF0
    <2>5. P(CsComE(T1)) < P(CsBegE(T2))
      BY <2>2, <2>3, <2>4, <1>3, TL!SMTT("r20")
    <2>. QED BY <2>5, <1>7, TL!SMTT("r20")
  <1>12. CASE /\ IndexOfOpInHistory(ch, CsWrE(T1, x)) # -1
              /\ IndexOfOpInHistory(ch, CsComE(T1)) < IndexOfOpInHistory(ch, CsBegE(T2))
    <2>1. CsPos(ch, CsComE(T1)) < CsPos(ch, CsBegE(T2))
      BY <1>12, <1>5, <1>4, TL!SMTT("r20")
    <2>2. P(CsComE(T1)) < P(CsBegE(T2))
      BY <2>1, <1>4, <1>2, TL!SMTT("r20")
    <2>. QED BY <2>2, <1>7, TL!SMTT("r20")
  <1>13. CASE /\ x \in CsKR(history, T1)
              /\ IndexOfOpInHistory(ch, CsWrE(T2, x)) # -1
              /\ IndexOfOpInHistory(ch, CsBegE(T1)) < IndexOfOpInHistory(ch, CsComE(T2))
    <2>1. x \in CsKW(history, T2)
      BY <1>13, <1>9, TL!SMTT("r20")
    <2>2. P(CsBegE(T1)) < P(CsComE(T2))
      <3>1. CsPos(ch, CsBegE(T1)) < CsPos(ch, CsComE(T2))
        BY <1>13, <1>5, <1>4, TL!SMTT("r20")
      <3>. QED BY <3>1, <1>4, <1>2, TL!SMTT("r20")
    <2>3. CASE P(CsComE(T1)) < P(CsBegE(T2))
      BY <2>3, <1>7, TL!SMTT("r20")
    <2>4. CASE ~(P(CsComE(T1)) < P(CsBegE(T2)))
      <3>1. P(CsBegE(T2)) < P(CsComE(T1))
        <4>1. CsComE(T1) # CsBegE(T2)
          BY TL!SMTT("r20") DEF CsComE, CsBegE
        <4>2. P(CsComE(T1)) # P(CsBegE(T2))
          BY <4>1, <1>3, <1>0, CsPosRange, TL!SMTT("r20")
        <4>. QED BY <4>2, <2>4, <1>3, TL!SMTT("r20")
      <3>2. outConflict[T1] /\ inConflict[T2]
        BY <3>1, <2>2, <2>1, <1>13, <1>1, <1>3, <1>0, TL!SMTT("r20") DEF CsF1
      <3>3. ~outConflict[T2]
        BY <3>2, <1>1, <1>0, TL!SMTT("r20") DEF CsF2
      <3>4. CsRank(T1) = P(CsBegE(T1)) /\ CsRank(T2) = P(CsComE(T2))
        BY <3>2, <3>3, TL!SMTT("r20") DEF CsRank
      <3>. QED BY <3>4, <2>2, TL!SMTT("r20")
    <2>. QED BY <2>3, <2>4, TL!SMTT("r20")
  <1>. QED BY <1>10, <1>11, <1>12, <1>13, TL!SMTT("r20")

LEMMA CsAcyclic ==
  ASSUME NEW E, NEW rk, NEW N \in Nat,
         \A e \in E : /\ e = <<e[1], e[2]>>
                      /\ rk[e[1]] \in 0..N /\ rk[e[2]] \in 0..N
                      /\ rk[e[1]] < rk[e[2]]
  PROVE FindAllNodesInAnyCycle(E) = {}
  <1>. DEFINE nodes == CsFCNodes(E)
              f == CsFCFun(E)
              Rel == {pr \in nodes \X nodes : <<pr[2], pr[1]>> \in E}
              D(g, node) == CsFCDef(E, g, node)
  <1>1. \A n \in nodes : rk[n] \in 0..N
    BY TL!SMTT("r20") DEF CsFCNodes
  <1>2. FS!IsWellFoundedOn(Rel, nodes)
    <2>1. \A T \in SUBSET nodes : T # {} => \E x \in T : \A y \in T : ~(<<y, x>> \in Rel)
      <3>. SUFFICES ASSUME NEW T \in SUBSET nodes, T # {}
                   PROVE \E x \in T : \A y \in T : ~(<<y, x>> \in Rel)
        BY TL!SMTT("r20")
      <3>. DEFINE I == {N - rk[t] : t \in T}
      <3>1. I \in SUBSET Nat /\ I # {}
        BY <1>1, TL!SMTT("r20")
      <3>2. PICK m \in I : \A j \in I : m <= j
        BY <3>1, CsNatMin, TL!SMTT("r20")
      <3>3. PICK x \in T : N - rk[x] = m
        BY <3>2, TL!SMTT("r20")
      <3>4. \A y \in T : rk[y] <= rk[x]
        BY <3>2, <3>3, <1>1, TL!SMTT("r20")
      <3>5. \A y \in T : ~(<<y, x>> \in Rel)
        BY <3>4, <1>1, TL!SMTT("r20")
      <3>. QED BY <3>5, TL!SMTT("r20")
    <2>. QED BY <2>1, FS!MinWF, TL!SMTT("r20")
  <1>3. FS!WFDefOn(Rel, nodes, D)
    <2>. SUFFICES ASSUME NEW g, NEW h, NEW node \in nodes,
                        \A y \in FS!SetLessThan(node, Rel, nodes) : g[y] = h[y]
                 PROVE D(g, node) = D(h, node)
      BY TL!SMTT("r20") DEF FS!WFDefOn
    <2>1. \A nb \in CsFCNbrs(E, node) : nb \in FS!SetLessThan(node, Rel, nodes)
      BY TL!SMTT("r20") DEF CsFCNbrs, CsFCNodes, FS!SetLessThan
    <2>2. \A nb \in CsFCNbrs(E, node) : g[nb] = h[nb]
      BY <2>1, TL!SMTT("r20")
    <2>. QED BY <2>2, TL!SMTT("r20") DEF CsFCDef
  <1>4. FS!OpDefinesFcn(f, nodes, D)
    BY TL!SMTT("r20") DEF FS!OpDefinesFcn, CsFCFun
  <1>5. f = [node \in nodes |-> D(f, node)]
    <2>1. FS!WFInductiveDefines(f, nodes, D)
      BY <1>2, <1>3, <1>4, FS!WFInductiveDef, TL!ZenonT(30)
    <2>. QED BY <2>1, TL!SMTT("r20") DEF FS!WFInductiveDefines
  <1>6. \A n \in nodes : \A V \in SUBSET nodes : (\A v \in V : rk[v] < rk[n]) => f[n][V] = {}
    <2>. DEFINE Q(n) == \A V \in SUBSET nodes : (\A v \in V : rk[v] < rk[n]) => f[n][V] = {}
    <2>. SUFFICES ASSUME \E n \in nodes : ~Q(n) PROVE FALSE
      BY TL!SMTT("r20")
    <2>. DEFINE T == {n \in nodes : ~Q(n)}
    <2>1. PICK x \in T : \A y \in T : ~(<<y, x>> \in Rel)
      BY <1>2, FS!WFMin, TL!ZenonT(30)
    <2>2. PICK V \in SUBSET nodes : (\A v \in V : rk[v] < rk[x]) /\ f[x][V] # {}
      BY <2>1, TL!SMTT("r20")
    <2>3. x \notin V
      BY <2>2, <1>1, TL!SMTT("r20")
    <2>4. f[x][V] = UNION {f[nb][V \union {x}] : nb \in CsFCNbrs(E, x)}
      BY <1>5, <2>1, <2>2, <2>3, TL!SMTT("r20") DEF CsFCDef
    <2>5. ASSUME NEW nb \in CsFCNbrs(E, x) PROVE f[nb][V \union {x}] = {}
      <3>1. <<x, nb>> \in E /\ nb \in nodes
        BY TL!SMTT("r20") DEF CsFCNbrs, CsFCNodes
      <3>2. rk[x] < rk[nb]
        BY <3>1, TL!SMTT("r20")
      <3>3. nb \notin T
        BY <3>1, <2>1, TL!SMTT("r20")
      <3>4. Q(nb)
        BY <3>3, <3>1, TL!SMTT("r20")
      <3>5a. x \in nodes
        BY <2>1, TL!SMTT("r20")
      <3>5b. V \union {x} \in SUBSET nodes
        BY <2>2, <3>5a, TL!SMTT("r20")
      <3>5c. \A v \in V \union {x} : rk[v] < rk[nb]
        BY <2>2, <3>2, <3>5a, <3>5b, <3>1, <1>1, TL!SMTT("r20")
      <3>5. V \union {x} \in SUBSET nodes /\ \A v \in V \union {x} : rk[v] < rk[nb]
        BY <3>5b, <3>5c, TL!SMTT("r20")
      <3>. QED BY <3>4, <3>5, TL!SMTT("r20")
    <2>. QED BY <2>2, <2>4, <2>5, TL!SMTT("r20")
  <1>7. \A n \in {link[1] : link \in E} : f[n][{}] = {}
    BY <1>6, TL!SMTT("r20") DEF CsFCNodes
  <1>. QED BY <1>7, CsFindAllUnfold, TL!SMTT("r20")

LEMMA CsSafe == CsInvS => CahillSerializable(history)
  <1>. SUFFICES ASSUME CsInvS PROVE CahillSerializable(history)
    BY TL!SMTT("r20")
  <1>. DEFINE E == CahillMVSG(history)
              rk == [t \in CommittedTxns(history) |-> CsRank(t)]
  <1>0. history \in Seq(CsEv)
    BY TL!SMTT("r20") DEF CsInvS, CsInv, CsTypeOK
  <1>1. \A e \in E : /\ e = <<e[1], e[2]>>
                     /\ rk[e[1]] \in 0..Len(history) /\ rk[e[2]] \in 0..Len(history)
                     /\ rk[e[1]] < rk[e[2]]
    BY <1>0, CsEdgeRank, TL!SMTT("r20")
  <1>2. FindAllNodesInAnyCycle(E) = {}
    BY <1>0, <1>1, CsAcyclic, TL!Isa
  <1>. QED BY <1>2, TL!SMTT("r20") DEF CahillSerializable, IsCycle
\* END AGENT HELPERS

THEOREM CahillSerializableCorrect == Spec => []CahillSerializable(history)
\* BEGIN AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
<1>1. Init => CsInvS
  BY CsInitInv, TL!SMTT("r20")
<1>2. CsInvS /\ [Next]_allvars => CsInvS'
  BY CsNextInv, TL!SMTT("r20")
<1>3. CsInvS => CahillSerializable(history)
  BY CsSafe, TL!SMTT("r20")
<1>. QED BY <1>1, <1>2, <1>3, TL!PTL DEF Spec
\* END AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
====
