---- MODULE KeyValueStore_proof ----
EXTENDS KeyValueStore_proofDefs

\* BEGIN AGENT HELPERS
LEMMA KVSInitInv == Init => Inv
  BY DEF Init, Inv, TypeInvariant, TxLifecycle, Store

LEMMA KVSOpenTxInv ==
  ASSUME Inv, NEW t \in TxId, OpenTx(t)
  PROVE Inv'
<1> USE DEF Inv, TypeInvariant, TxLifecycle, Store, OpenTx
<1>1. TypeInvariant'
  OBVIOUS
<1>2. ASSUME NEW u \in tx', NEW j \in Key,
             store'[j] /= snapshotStore'[u][j], j \notin written'[u]
      PROVE j \in missed'[u]
  <2>1. CASE u = t
    BY <1>2, <2>1
  <2>2. CASE u /= t
    BY <1>2, <2>2
  <2> QED BY <2>1, <2>2
<1>3. ASSUME NEW u \in TxId \ tx'
      PROVE /\ \A j \in Key : snapshotStore'[u][j] = NoVal
            /\ written'[u] = {}
            /\ missed'[u] = {}
  BY <1>3
<1>4. QED BY <1>1, <1>2, <1>3

LEMMA KVSWriteInv ==
  ASSUME Inv, NEW t \in tx, NEW k \in Key, NEW w \in Val \cup {NoVal},
         snapshotStore' = [snapshotStore EXCEPT ![t][k] = w],
         written' = [written EXCEPT ![t] = @ \cup {k}],
         tx' = tx, missed' = missed, store' = store
  PROVE Inv'
<1> USE DEF Inv, TypeInvariant, TxLifecycle, Store
<1>1. t \in TxId
  OBVIOUS
<1>2. snapshotStore' \in [TxId -> Store]
  BY <1>1
<1>3. written' \in [TxId -> SUBSET Key]
  BY <1>1
<1>4. TypeInvariant'
  BY <1>2, <1>3
<1>5. ASSUME NEW u \in tx', NEW j \in Key,
             store'[j] /= snapshotStore'[u][j], j \notin written'[u]
      PROVE j \in missed'[u]
  <2>1. CASE u = t
    <3>1. j /= k
      BY <1>1, <1>5, <2>1
    <3>2. snapshotStore'[u][j] = snapshotStore[u][j]
      BY <1>1, <2>1, <3>1
    <3>3. written'[u] = written[u] \cup {k}
      BY <1>1, <2>1
    <3> QED BY <1>5, <3>2, <3>3
  <2>2. CASE u /= t
    <3>1. snapshotStore'[u] = snapshotStore[u]
      BY <1>1, <2>2
    <3>2. written'[u] = written[u]
      BY <1>1, <2>2
    <3> QED BY <1>5, <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>6. ASSUME NEW u \in TxId \ tx'
      PROVE /\ \A j \in Key : snapshotStore'[u][j] = NoVal
            /\ written'[u] = {}
            /\ missed'[u] = {}
  <2>1. u /= t
    OBVIOUS
  <2>2. snapshotStore'[u] = snapshotStore[u]
    BY <1>1, <2>1
  <2>3. written'[u] = written[u]
    BY <1>1, <2>1
  <2> QED BY <2>2, <2>3
<1>7. QED BY <1>4, <1>5, <1>6

LEMMA KVSRollbackTxInv ==
  ASSUME Inv, NEW t \in tx, RollbackTx(t)
  PROVE Inv'
<1> USE DEF Inv, TypeInvariant, TxLifecycle, Store, RollbackTx
<1>1. t \in TxId
  OBVIOUS
<1>2. TypeInvariant'
  BY <1>1
<1>3. ASSUME NEW u \in tx', NEW j \in Key,
             store'[j] /= snapshotStore'[u][j], j \notin written'[u]
      PROVE j \in missed'[u]
  <2>1. u \in tx /\ u /= t
    OBVIOUS
  <2> QED BY <1>1, <1>3, <2>1
<1>4. ASSUME NEW u \in TxId \ tx'
      PROVE /\ \A j \in Key : snapshotStore'[u][j] = NoVal
            /\ written'[u] = {}
            /\ missed'[u] = {}
  <2>1. CASE u = t
    BY <1>1, <2>1
  <2>2. CASE u /= t
    BY <1>1, <2>2
  <2> QED BY <2>1, <2>2
<1>5. QED BY <1>2, <1>3, <1>4

LEMMA KVSCloseTxInv ==
  ASSUME Inv, NEW t \in tx, CloseTx(t)
  PROVE Inv'
<1> USE DEF Inv, TypeInvariant, TxLifecycle, Store, CloseTx
<1>1. t \in TxId
  OBVIOUS
<1>2. store' \in [Key -> Val \cup {NoVal}]
  BY <1>1
<1>3. tx' \subseteq TxId
  OBVIOUS
<1>4. snapshotStore' \in [TxId -> [Key -> Val \cup {NoVal}]]
  BY <1>1
<1>5. written' \in [TxId -> SUBSET Key]
  BY <1>1
<1>6. missed' \in [TxId -> SUBSET Key]
  BY <1>1
<1>7. TypeInvariant'
  BY <1>2, <1>3, <1>4, <1>5, <1>6
<1>8. ASSUME NEW u \in tx', NEW j \in Key,
             store'[j] /= snapshotStore'[u][j], j \notin written'[u]
      PROVE j \in missed'[u]
  <2>1. u \in tx /\ u /= t
    OBVIOUS
  <2>2. missed'[u] = missed[u] \cup written[t]
    BY <2>1
  <2>3. CASE j \in written[t]
    BY <2>2, <2>3
  <2>4. CASE j \notin written[t]
    <3>1. store'[j] = store[j]
      BY <2>4
    <3>2. snapshotStore'[u] = snapshotStore[u]
      BY <1>1, <2>1
    <3>3. written'[u] = written[u]
      BY <1>1, <2>1
    <3>4. j \in missed[u]
      BY <1>8, <2>1, <3>1, <3>2, <3>3
    <3> QED BY <2>2, <3>4
  <2> QED BY <2>3, <2>4
<1>9. ASSUME NEW u \in TxId \ tx'
      PROVE /\ \A j \in Key : snapshotStore'[u][j] = NoVal
            /\ written'[u] = {}
            /\ missed'[u] = {}
  <2>1. CASE u = t
    BY <1>1, <2>1
  <2>2. CASE u /= t
    BY <1>1, <2>2
  <2> QED BY <2>1, <2>2
<1>10. QED BY <1>7, <1>8, <1>9

LEMMA KVSNextInv ==
  ASSUME Inv, [Next]_<<store, tx, snapshotStore, written, missed>>
  PROVE Inv'
<1>1. ASSUME NEW t \in TxId, OpenTx(t)
      PROVE Inv'
  BY <1>1, KVSOpenTxInv
<1>2. ASSUME NEW t \in tx, NEW k \in Key, NEW v \in Val, Add(t, k, v)
      PROVE Inv'
  <2>1. /\ snapshotStore' = [snapshotStore EXCEPT ![t][k] = v]
        /\ written' = [written EXCEPT ![t] = @ \cup {k}]
        /\ tx' = tx /\ missed' = missed /\ store' = store
    BY <1>2 DEF Add
  <2>2. v \in Val \cup {NoVal}
    OBVIOUS
  <2> QED BY <2>1, <2>2, KVSWriteInv
<1>3. ASSUME NEW t \in tx, NEW k \in Key, NEW v \in Val, Update(t, k, v)
      PROVE Inv'
  <2>1. /\ snapshotStore' = [snapshotStore EXCEPT ![t][k] = v]
        /\ written' = [written EXCEPT ![t] = @ \cup {k}]
        /\ tx' = tx /\ missed' = missed /\ store' = store
    BY <1>3 DEF Update
  <2>2. v \in Val \cup {NoVal}
    OBVIOUS
  <2> QED BY <2>1, <2>2, KVSWriteInv
<1>4. ASSUME NEW t \in tx, NEW k \in Key, Remove(t, k)
      PROVE Inv'
  <2>1. /\ snapshotStore' = [snapshotStore EXCEPT ![t][k] = NoVal]
        /\ written' = [written EXCEPT ![t] = @ \cup {k}]
        /\ tx' = tx /\ missed' = missed /\ store' = store
    BY <1>4 DEF Remove
  <2>2. NoVal \in Val \cup {NoVal}
    OBVIOUS
  <2> QED BY <2>1, <2>2, KVSWriteInv
<1>5. ASSUME NEW t \in tx, RollbackTx(t)
      PROVE Inv'
  BY <1>5, KVSRollbackTxInv
<1>6. ASSUME NEW t \in tx, CloseTx(t)
      PROVE Inv'
  BY <1>6, KVSCloseTxInv
<1>7. CASE UNCHANGED <<store, tx, snapshotStore, written, missed>>
  BY <1>7 DEF Inv, TypeInvariant, TxLifecycle, Store
<1>8. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next
\* END AGENT HELPERS

THEOREM TypeAndLifecycle == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_KeyValueStore/KeyValueStore_proof_TypeAndLifecycle.tla
<1>1. Init => Inv
  BY KVSInitInv
<1>2. Inv /\ [Next]_<<store, tx, snapshotStore, written, missed>> => Inv'
  BY KVSNextInv
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_KeyValueStore/KeyValueStore_proof_TypeAndLifecycle.tla
====
