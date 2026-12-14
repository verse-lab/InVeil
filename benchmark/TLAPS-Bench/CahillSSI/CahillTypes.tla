---- MODULE CahillTypes ----
EXTENDS CahillSSIModel

CahillStateTypes ==
    /\ holdingXLocks \in [TxnId -> SUBSET Key]
    /\ waitingForXLock \in [TxnId -> Key \cup {NoLock}]
    /\ inConflict \in [TxnId -> BOOLEAN]
    /\ outConflict \in [TxnId -> BOOLEAN]
    /\ holdingSIREADlocks \in [TxnId -> SUBSET Key]

\* The original DFS reports a repeated vertex exactly when there is a
\* positive-length path from a vertex back to itself.
CahillHasPath(edges, a, b) ==
    \E p \in Seq(TxnId):
        /\ Len(p) >= 2
        /\ p[1] = a
        /\ p[Len(p)] = b
        /\ \A i \in 1..(Len(p) - 1): <<p[i], p[i+1]>> \in edges


\* Index the same retained entries by rank to avoid a primed operator
\* argument to SelectSeq in the TLAPS SMT encoder.
CahillCommitted(h) ==
    {h[i].txnid : i \in {j \in DOMAIN h: h[j].op = "commit"}}
CahillCommittedIndices(h) ==
    {i \in DOMAIN h: h[i].txnid \in CahillCommitted(h)}
CahillCommittedHistory(h) ==
    LET kept == CahillCommittedIndices(h)
    IN [p \in 1..Cardinality(kept) |->
        h[CHOOSE i \in kept: Cardinality({j \in kept: j <= i}) = p]]
CahillReadKeys(h, t) ==
    {h[i].key : i \in {j \in DOMAIN h: h[j].txnid = t /\ h[j].op = "read"}}

CahillPathEdges(h) ==

    LET ct == CahillCommitted(h)
        ch == CahillCommittedHistory(h)
    IN

        {transactionPair \in ct \X ct :
                LET T1 == transactionPair[1] T2 == transactionPair[2] IN

               T1 /= T2
            /\ \E x \in Key :
                LET iT1w == IndexOfOpInHistory(ch, [op |-> "write",  txnid |-> T1, key |-> x])
                    iT2w == IndexOfOpInHistory(ch, [op |-> "write",  txnid |-> T2, key |-> x])
                IN

                        /\ iT1w /= -1
                        /\ iT2w /= -1
                        /\ iT1w < iT2w

                    \/

                        LET iT1c == IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T1])
                            iT2b == IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T2])
                        IN
                            /\ iT1w /= -1
                            /\ x \in CahillReadKeys(ch, T2)
                            /\ iT1c < iT2b
                    \/

                        LET iT1b == IndexOfOpInHistory(ch, [op |-> "begin", txnid |-> T1])
                            iT2c == IndexOfOpInHistory(ch, [op |-> "commit", txnid |-> T2])
                        IN
                            /\ x \in CahillReadKeys(h, T1)
                            /\ iT2w /= -1
                            /\ iT1b < iT2c
        }

CahillPathSerializable(h) ==
    ~ \E t \in TxnId: CahillHasPath(CahillPathEdges(h), t, t)

====
