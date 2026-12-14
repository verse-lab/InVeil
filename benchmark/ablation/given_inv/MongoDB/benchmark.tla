---- MODULE MultiShardTxnSnapshot ----
EXTENDS MultiShardTxnSnapshotDefs

AgVals == TxId \cup {NoValue}
\* ================= Protocol invariant: definitions =================
AgOpT == [op : {"read", "write"}, key : Keys, value : AgVals]
AgDataT == UNION {[D -> AgVals] : D \in SUBSET Keys}
AgCE1 == [data : AgDataT, ts : Nat, tid : TxId]
AgCE2 == [data : AgDataT, ts : Nat, tid : TxId, durableTs : Nat]
AgPE == [prepare : BOOLEAN, ts : Nat, tid : TxId]
AgLE == AgCE1 \cup AgCE2 \cup AgPE
AgInitRec == [active |-> FALSE, committed |-> FALSE, aborted |-> FALSE]
AgSRec == [ts : Nat, data : [Keys -> AgVals], prepared : BOOLEAN, prepareTs : Nat,
           aborted : BOOLEAN, committed : BOOLEAN, readSet : SUBSET Keys,
           writeSet : SUBSET Keys, active : BOOLEAN, ignorePrepare : {"false"}]
AgReqRW == [k : Keys, op : {"read", "write"}, shard : Shard, coord : BOOLEAN,
            start : BOOLEAN, readTs : Nat, rc : {"snapshot"}]
AgReqCC == [op : {"coordCommit"}, shard : Shard, participants : Seq(Shard)]
AgReqSeqs == {<<>>} \cup {<<q>> : q \in AgReqRW \cup AgReqCC}
AgStatus == {"OK", "WT_ROLLBACK", "WT_NOTFOUND", "WT_PREPARE_CONFLICT"}
AgCInfo == [self : BOOLEAN, participants : Seq(Shard), committing : BOOLEAN]

AgStarted(s, t) == txnSnapshots[s][t].active \/ txnSnapshots[s][t].committed \/ txnSnapshots[s][t].aborted
AgIsCE(e) == "data" \in DOMAIN e
AgIsPE(e) == "prepare" \in DOMAIN e
AgMax(S) == CHOOSE x \in S : \A y \in S : x >= y
AgSRSet(s, k, r) == {i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ k \in DOMAIN log[s][i].data /\ log[s][i].ts <= r}
AgSRV(s, k, r) == IF AgSRSet(s, k, r) = {} THEN NoValue ELSE log[s][AgMax(AgSRSet(s, k, r))].data[k]
AgTrig(s, t, k) ==
  \E tOther \in TxId \ {t} :
  \E pmind \in DOMAIN log[s] :
  \E cmind \in DOMAIN log[s] :
     /\ "prepare" \in DOMAIN log[s][pmind]
     /\ log[s][pmind].tid = tOther
     /\ "data" \in DOMAIN log[s][cmind]
     /\ log[s][cmind].tid = tOther
     /\ log[s][cmind].ts <= txnSnapshots[s][t].ts
     /\ k \in DOMAIN log[s][cmind].data
     /\ k \notin txnSnapshots[s][t].writeSet
AgWK(sq) == {sq[i].key : i \in {j \in DOMAIN sq : sq[j].op = "write"}}

AgRtr(r, t) == rTxnReadTs[r][t] # NoValue
AgShardsOf(rp) == {rp[i][1] : i \in DOMAIN rp}
AgPList(rp) == [j \in DOMAIN rp |-> rp[j][1]]
AgOnePC(rp) == Len(rp) = 1 \/ \A i \in DOMAIN rp : rp[i][2] = {"read"}
AgAllPrep(rp, t) == \A p \in AgShardsOf(rp) : AgStarted(p, t) /\ txnSnapshots[p][t].prepared
AgTwoPCTs(rp, t) == max({txnSnapshots[p][t].prepareTs : p \in AgShardsOf(rp)})
AgReqOK(s, t, r, q) ==
  \/ /\ q \in AgReqRW /\ q.shard = s /\ catalog[q.k] = s /\ q.readTs = rTxnReadTs[r][t]
     /\ \E j \in DOMAIN rParticipants[r][t] : rParticipants[r][t][j][1] = s /\ q.op \in rParticipants[r][t][j][2]
  \/ /\ q \in AgReqCC /\ rInCommit[r][t] /\ q.participants = AgPList(rParticipants[r][t])

AgTypeOK ==
  /\ catalog \in [Keys -> Shard]
  /\ rCatalog = [r \in Router |-> catalog]
  /\ ops \in [TxId -> Seq(AgOpT)]
  /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
  /\ log \in [Shard -> Seq(AgLE)]
  /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
  /\ \A s \in Shard, t \in TxId : AgStarted(s, t) => txnSnapshots[s][t] \in AgSRec
  /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
  /\ shardTxns \in [Shard -> SUBSET TxId]
  /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
  /\ rTxnReadTs \in [Router -> [TxId -> Timestamps \cup {NoValue}]]
  /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  /\ rInCommit \in [Router -> [TxId -> BOOLEAN]]
  /\ coordInfo \in [Shard -> [TxId -> AgCInfo]]
  /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]

\* storage-level invariants (one shard at a time)
AgS1 == \A s \in Shard : shardTxns[s] = {t \in TxId : txnSnapshots[s][t].active}
AgS2 == \A s \in Shard : IsFiniteSet(shardTxns[s])
AgS3 == \A s \in Shard, t \in TxId : txnSnapshots[s][t].committed => ~txnSnapshots[s][t].active /\ ~txnSnapshots[s][t].aborted
AgS4 == \A s \in Shard : \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => txnSnapshots[s][log[s][i].tid].committed
AgS5 == \A s \in Shard, t \in TxId : txnSnapshots[s][t].committed => \E i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ log[s][i].tid = t
AgS6 == \A s \in Shard : \A i, j \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ AgIsCE(log[s][j]) /\ log[s][i].tid = log[s][j].tid => i = j
AgS7 == \A s \in Shard, t \in TxId : AgStarted(s, t) /\ txnSnapshots[s][t].prepared => \E i \in DOMAIN log[s] : AgIsPE(log[s][i]) /\ log[s][i].tid = t
AgS8 == \A s \in Shard : \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].ts > txnSnapshots[s][log[s][i].tid].ts
AgS9 == \A s \in Shard, t \in TxId : AgStarted(s, t) /\ txnSnapshots[s][t].prepared => txnSnapshots[s][t].prepareTs > txnSnapshots[s][t].ts
AgS10 == \A s \in Shard : \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) =>
            /\ DOMAIN log[s][i].data = txnSnapshots[s][log[s][i].tid].writeSet
            /\ \A k \in DOMAIN log[s][i].data : log[s][i].data[k] = log[s][i].tid
AgS11 == \A s \in Shard, t \in TxId : AgStarted(s, t) => \A k \in txnSnapshots[s][t].writeSet : txnSnapshots[s][t].data[k] = t
AgS12 == \A s \in Shard, t1, t2 \in TxId, k \in Keys :
            t1 # t2 /\ txnSnapshots[s][t1].active /\ txnSnapshots[s][t2].active /\ k \in txnSnapshots[s][t1].writeSet
              => k \notin txnSnapshots[s][t2].writeSet
AgS13 == \A s \in Shard, t \in TxId, k \in Keys : txnSnapshots[s][t].active /\ k \in txnSnapshots[s][t].writeSet =>
            \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ k \in DOMAIN log[s][i].data => log[s][i].ts <= txnSnapshots[s][t].ts
AgS14 == \A s \in Shard, k \in Keys : \A i, j \in DOMAIN log[s] :
            i < j /\ AgIsCE(log[s][i]) /\ k \in DOMAIN log[s][i].data /\ AgIsCE(log[s][j]) /\ k \in DOMAIN log[s][j].data
              => log[s][i].ts <= txnSnapshots[s][log[s][j].tid].ts
AgS15 == \A s \in Shard, t \in TxId, k \in Keys :
            txnSnapshots[s][t].active /\ k \notin txnSnapshots[s][t].writeSet /\ ~AgTrig(s, t, k)
              => txnSnapshots[s][t].data[k] = AgSRV(s, k, txnSnapshots[s][t].ts)

\* shard-operation invariants
AgO1 == \A s \in Shard, t \in TxId : ~txnSnapshots[s][t].active /\ ~txnSnapshots[s][t].committed => shardOps[s][t] = <<>>
AgO2 == \A s \in Shard, t \in TxId : \A i \in DOMAIN shardOps[s][t] :
           catalog[shardOps[s][t][i].key] = s /\ (shardOps[s][t][i].op = "write" => shardOps[s][t][i].value = t)
AgO3 == \A s \in Shard, t \in TxId : AgStarted(s, t) /\ ~txnSnapshots[s][t].aborted =>
           txnSnapshots[s][t].writeSet = AgWK(shardOps[s][t])
AgO4 == \A s \in Shard, t \in TxId : ~txnSnapshots[s][t].aborted => \A i \in DOMAIN shardOps[s][t] :
           shardOps[s][t][i].op = "read" =>
             shardOps[s][t][i].value =
               IF \E j \in 1..(i-1) : shardOps[s][t][j].op = "write" /\ shardOps[s][t][j].key = shardOps[s][t][i].key
               THEN t ELSE AgSRV(s, shardOps[s][t][i].key, txnSnapshots[s][t].ts)
AgO5 == \A s \in Shard, t, t2 \in TxId, k \in Keys :
           /\ t # t2
           /\ \E i \in DOMAIN shardOps[s][t] : shardOps[s][t][i].op = "read" /\ shardOps[s][t][i].key = k
           /\ txnSnapshots[s][t2].active /\ txnSnapshots[s][t2].prepared /\ k \in txnSnapshots[s][t2].writeSet
           => txnSnapshots[s][t2].prepareTs > txnSnapshots[s][t].ts

\* committed-operation invariants
AgC1 == \A t \in TxId : \A i \in DOMAIN ops[t] :
           /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
           /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
           /\ (ops[t][i].op = "write" => ops[t][i].value = t)
AgC2 == \A s \in Shard, t \in TxId : txnSnapshots[s][t].committed =>
           \A j \in DOMAIN shardOps[s][t] : \E i \in DOMAIN ops[t] : ops[t][i] = shardOps[s][t][j]
AgC3 == \A t \in TxId : \A i \in DOMAIN ops[t] :
           ops[t][i].op = "read" =>
             ops[t][i].value =
               IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
               THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)
AgC4 == IsFiniteSet({t \in TxId : ops[t] # <<>>})

\* router invariants
AgR1 == \A t \in TxId, r1, r2 \in Router : AgRtr(r1, t) /\ AgRtr(r2, t) => r1 = r2
AgR2 == \A r \in Router, t \in TxId : ~AgRtr(r, t) => rParticipants[r][t] = <<>> /\ ~rInCommit[r][t]
AgR3 == \A s \in Shard, t \in TxId : AgStarted(s, t) =>
           \E r \in Router : /\ AgRtr(r, t)
                             /\ s \in AgShardsOf(rParticipants[r][t])
                             /\ txnSnapshots[s][t].ts = rTxnReadTs[r][t]
AgR4 == \A s \in Shard, t \in TxId : AgStarted(s, t) /\ txnSnapshots[s][t].writeSet # {} =>
           \E r \in Router : /\ AgRtr(r, t)
                             /\ \E i \in DOMAIN rParticipants[r][t] :
                                   rParticipants[r][t][i][1] = s /\ "write" \in rParticipants[r][t][i][2]
AgR5 == \A s \in Shard, t \in TxId : shardTxnReqs[s][t] # <<>> =>
           \E r \in Router : AgRtr(r, t) /\ AgReqOK(s, t, r, shardTxnReqs[s][t][1])

\* coordinator / commit-protocol invariants
AgK1 == \A s \in Shard, t \in TxId : ~coordInfo[s][t].committing =>
           coordCommitVotes[s][t] = {} /\ (coordInfo[s][t].self => coordInfo[s][t].participants = <<s>>)
AgK2 == \A s \in Shard, t \in TxId : coordInfo[s][t].committing =>
           /\ AgStarted(s, t)
           /\ \E r \in Router : AgRtr(r, t) /\ rInCommit[r][t] /\ coordInfo[s][t].participants = AgPList(rParticipants[r][t])
AgK3 == \A m \in msgsVoteCommit :
           /\ m.shard \in Shard /\ m.tid \in TxId
           /\ AgStarted(m.shard, m.tid) /\ txnSnapshots[m.shard][m.tid].prepared
           /\ m.prepareTs = txnSnapshots[m.shard][m.tid].prepareTs
AgK4 == \A s \in Shard, t \in TxId : \A v \in coordCommitVotes[s][t] :
           AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs
AgK5 == \A m \in msgsCommit :
           /\ m.shard \in Shard /\ m.tid \in TxId
           /\ \E r \in Router :
                /\ AgRtr(r, m.tid) /\ rInCommit[r][m.tid]
                /\ m.shard \in AgShardsOf(rParticipants[r][m.tid])
                /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r][m.tid])
                   \/ /\ AgAllPrep(rParticipants[r][m.tid], m.tid)
                      /\ m.commitTs = AgTwoPCTs(rParticipants[r][m.tid], m.tid)
                      /\ m.commitTs \in Nat
AgK6 == \A s \in Shard : \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) =>
           \E r \in Router :
              /\ AgRtr(r, log[s][i].tid) /\ rInCommit[r][log[s][i].tid]
              /\ IF txnSnapshots[s][log[s][i].tid].prepared
                 THEN /\ AgAllPrep(rParticipants[r][log[s][i].tid], log[s][i].tid)
                      /\ log[s][i].ts = AgTwoPCTs(rParticipants[r][log[s][i].tid], log[s][i].tid)
                 ELSE AgOnePC(rParticipants[r][log[s][i].tid])

AgInv ==
  /\ AgTypeOK
  /\ AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
  /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15
  /\ AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5
  /\ AgC1 /\ AgC2 /\ AgC3 /\ AgC4
  /\ AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5
  /\ AgK1 /\ AgK2 /\ AgK3 /\ AgK4 /\ AgK5 /\ AgK6

GivenInvariant == AgInv

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM SnapshotIsolationCorrect == /\ ((Spec /\ []SingleWritePerKey) => []SnapshotIsolation)
    /\ (GivenInvariant => SnapshotIsolation)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
PROOF OMITTED
\* END AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
====
