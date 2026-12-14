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
\* END AGENT HELPERS

THEOREM CahillSerializableCorrect == /\ (Spec => []CahillSerializable(history))
    /\ (GivenInvariant => CahillSerializable(history))
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_allvars)
\* BEGIN AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
PROOF OMITTED
\* END AGENT PROOF CahillSSI/CahillSerializability_CahillSerializableCorrect.tla
====
