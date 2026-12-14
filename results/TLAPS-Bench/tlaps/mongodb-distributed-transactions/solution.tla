---- MODULE MultiShardTxnSnapshot ----
EXTENDS MultiShardTxnSnapshotDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS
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

AgMsgOK(m) ==
  /\ m.shard \in Shard /\ m.tid \in TxId
  /\ \E r \in Router :
       /\ AgRtr(r, m.tid) /\ rInCommit[r][m.tid]
       /\ m.shard \in AgShardsOf(rParticipants[r][m.tid])
       /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r][m.tid])
          \/ /\ AgAllPrep(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs = AgTwoPCTs(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs \in Nat

\* stability of prepared state: every action keeps started+prepared entries started+prepared with the same prepareTs
AgPrepStable(t) ==
  \A p \in Shard : AgStarted(p, t) /\ txnSnapshots[p][t].prepared =>
      /\ AgStarted(p, t)' /\ txnSnapshots'[p][t].prepared
      /\ txnSnapshots'[p][t].prepareTs = txnSnapshots[p][t].prepareTs

AgCEOKi(s, i) ==
  AgIsCE(log[s][i]) =>
    \E r \in Router :
       /\ AgRtr(r, log[s][i].tid) /\ rInCommit[r][log[s][i].tid]
       /\ IF txnSnapshots[s][log[s][i].tid].prepared
          THEN /\ AgAllPrep(rParticipants[r][log[s][i].tid], log[s][i].tid)
               /\ log[s][i].ts = AgTwoPCTs(rParticipants[r][log[s][i].tid], log[s][i].tid)
          ELSE AgOnePC(rParticipants[r][log[s][i].tid])

LEMMA AgNatInd ==
  ASSUME NEW P(_), P(0), \A n \in Nat : P(n) => P(n+1)
  PROVE  \A n \in Nat : P(n)
BY TL!IsaM("(intro natInduct, auto)")

LEMMA AgFinEmpty == IsFiniteSet({})
<1>1. <<>> \in Seq({}) OBVIOUS
<1>. QED BY <1>1 DEF IsFiniteSet

LEMMA AgFinAdd ==
  ASSUME NEW S, IsFiniteSet(S), NEW x
  PROVE  IsFiniteSet(S \cup {x})
<1>1. PICK sq \in Seq(S) : \A e \in S : \E n \in 1..Len(sq) : sq[n] = e
  BY DEF IsFiniteSet
<1>2. sq \in [1..Len(sq) -> S \cup {x}]
  OBVIOUS
<1>3. sq \in Seq(S \cup {x})
  BY <1>2
<1>4. Append(sq, x) \in Seq(S \cup {x})
  BY <1>3
<1>5. \A e \in S \cup {x} : \E n \in 1..Len(Append(sq, x)) : Append(sq, x)[n] = e
  <2>. SUFFICES ASSUME NEW e \in S \cup {x} PROVE \E n \in 1..Len(Append(sq, x)) : Append(sq, x)[n] = e
    OBVIOUS
  <2>1. CASE e = x
    <3>1. Len(Append(sq, x)) = Len(sq) + 1 /\ Append(sq, x)[Len(sq) + 1] = x BY <1>3
    <3>. QED BY <3>1, <2>1
  <2>2. CASE e # x
    <3>1. PICK n \in 1..Len(sq) : sq[n] = e BY <2>2, <1>1
    <3>2. n \in 1..Len(Append(sq, x)) /\ Append(sq, x)[n] = sq[n] BY <3>1, <1>3
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5 DEF IsFiniteSet

LEMMA AgFinSub ==
  ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S
  PROVE  IsFiniteSet(T)
<1>1. PICK sq \in Seq(S) : \A e \in S : \E n \in 1..Len(sq) : sq[n] = e
  BY DEF IsFiniteSet
<1>2. CASE T = {}
  BY <1>2, AgFinEmpty
<1>3. CASE T # {}
  <2>1. PICK t0 \in T : TRUE BY <1>3
  <2>. DEFINE sq2 == [i \in 1..Len(sq) |-> IF sq[i] \in T THEN sq[i] ELSE t0]
  <2>2. sq2 \in [1..Len(sq) -> T]
    BY <2>1
  <2>3. sq2 \in Seq(T) /\ Len(sq2) = Len(sq)
    BY <2>2
  <2>4. \A e \in T : \E n \in 1..Len(sq2) : sq2[n] = e
    <3>. SUFFICES ASSUME NEW e \in T PROVE \E n \in 1..Len(sq2) : sq2[n] = e
      OBVIOUS
    <3>1. PICK n \in 1..Len(sq) : sq[n] = e BY <1>1
    <3>. QED BY <3>1, <2>3
  <2>. QED BY <2>3, <2>4 DEF IsFiniteSet
<1>. QED BY <1>2, <1>3

LEMMA AgFinImage ==
  ASSUME NEW S, IsFiniteSet(S), NEW Op(_)
  PROVE  IsFiniteSet({Op(x) : x \in S})
<1>1. PICK sq \in Seq(S) : \A e \in S : \E n \in 1..Len(sq) : sq[n] = e
  BY DEF IsFiniteSet
<1>. DEFINE sq2 == [i \in 1..Len(sq) |-> Op(sq[i])]
<1>2. sq2 \in [1..Len(sq) -> {Op(x) : x \in S}]
  OBVIOUS
<1>3. sq2 \in Seq({Op(x) : x \in S}) /\ Len(sq2) = Len(sq)
  BY <1>2
<1>4. \A e \in {Op(x) : x \in S} : \E n \in 1..Len(sq2) : sq2[n] = e
  <2>. SUFFICES ASSUME NEW y \in S PROVE \E n \in 1..Len(sq2) : sq2[n] = Op(y)
    OBVIOUS
  <2>1. PICK n \in 1..Len(sq) : sq[n] = y BY <1>1
  <2>. QED BY <2>1, <1>3
<1>. QED BY <1>3, <1>4 DEF IsFiniteSet

LEMMA AgFinInterval ==
  ASSUME NEW n \in Nat
  PROVE  IsFiniteSet(1..n)
<1>. DEFINE sq == [i \in 1..n |-> i]
<1>1. sq \in Seq(1..n) /\ Len(sq) = n
  OBVIOUS
<1>2. \A e \in 1..n : \E m \in 1..Len(sq) : sq[m] = e
  BY <1>1
<1>. QED BY <1>1, <1>2 DEF IsFiniteSet

LEMMA AgFinUnion ==
  ASSUME NEW S, IsFiniteSet(S), NEW T, IsFiniteSet(T)
  PROVE  IsFiniteSet(S \cup T)
<1>1. PICK sq \in Seq(S) : \A e \in S : \E n \in 1..Len(sq) : sq[n] = e
  BY DEF IsFiniteSet
<1>2. PICK tq \in Seq(T) : \A e \in T : \E n \in 1..Len(tq) : tq[n] = e
  BY DEF IsFiniteSet
<1>3. sq \in Seq(S \cup T) /\ tq \in Seq(S \cup T)
  <2>1. sq \in [1..Len(sq) -> S \cup T] /\ tq \in [1..Len(tq) -> S \cup T] OBVIOUS
  <2>. QED BY <2>1
<1>4. sq \o tq \in Seq(S \cup T)
  BY <1>3
<1>5. \A e \in S \cup T : \E n \in 1..Len(sq \o tq) : (sq \o tq)[n] = e
  <2>. SUFFICES ASSUME NEW e \in S \cup T PROVE \E n \in 1..Len(sq \o tq) : (sq \o tq)[n] = e
    OBVIOUS
  <2>1. CASE e \in S
    <3>1. PICK n \in 1..Len(sq) : sq[n] = e BY <2>1, <1>1
    <3>2. n \in 1..Len(sq \o tq) /\ (sq \o tq)[n] = sq[n] BY <3>1, <1>3
    <3>. QED BY <3>1, <3>2
  <2>2. CASE e \in T
    <3>1. PICK n \in 1..Len(tq) : tq[n] = e BY <2>2, <1>2
    <3>2. Len(sq) + n \in 1..Len(sq \o tq) /\ (sq \o tq)[Len(sq) + n] = tq[n] BY <3>1, <1>3
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>4, <1>5 DEF IsFiniteSet

LEMMA AgFinMax ==
  ASSUME NEW T, IsFiniteSet(T), T # {}, NEW f, \A x \in T : f[x] \in Nat
  PROVE  \E x \in T : \A y \in T : f[y] <= f[x]
<1>1. PICK sq \in Seq(T) : \A e \in T : \E n \in 1..Len(sq) : sq[n] = e
  BY DEF IsFiniteSet
<1>. DEFINE P(m) == m \in 1..Len(sq) => \E i \in 1..m : \A j \in 1..m : f[sq[j]] <= f[sq[i]]
<1>2. P(0) OBVIOUS
<1>3. ASSUME NEW m \in Nat, P(m) PROVE P(m+1)
  <2>. SUFFICES ASSUME m+1 \in 1..Len(sq) PROVE \E i \in 1..(m+1) : \A j \in 1..(m+1) : f[sq[j]] <= f[sq[i]]
    OBVIOUS
  <2>0. \A j \in 1..Len(sq) : f[sq[j]] \in Nat BY <1>1
  <2>1. CASE m = 0
    BY <2>1, <2>0
  <2>2. CASE m # 0
    <3>1. PICK i \in 1..m : \A j \in 1..m : f[sq[j]] <= f[sq[i]] BY <2>2, <1>3
    <3>2. CASE f[sq[m+1]] <= f[sq[i]]
      BY <3>1, <3>2, <2>0
    <3>3. CASE ~(f[sq[m+1]] <= f[sq[i]])
      <4>1. \A j \in 1..(m+1) : f[sq[j]] <= f[sq[m+1]] BY <3>1, <3>3, <2>0
      <4>. QED BY <4>1
    <3>. QED BY <3>2, <3>3
  <2>. QED BY <2>1, <2>2
<1>4. \A m \in Nat : P(m)
  <2>. HIDE DEF P
  <2>. QED BY TL!Isa, <1>2, <1>3, AgNatInd
<1>5. Len(sq) \in 1..Len(sq)
  <2>1. PICK e \in T : TRUE OBVIOUS
  <2>2. \E n \in 1..Len(sq) : sq[n] = e BY <1>1
  <2>. QED BY <2>2
<1>6. PICK i \in 1..Len(sq) : \A j \in 1..Len(sq) : f[sq[j]] <= f[sq[i]]
  BY <1>4, <1>5
<1>. QED BY <1>6, <1>1

LEMMA AgSingleSeq == \A q : Head(<<q>>) = q /\ Tail(<<q>>) = <<>> /\ Len(<<q>>) = 1 /\ <<q>>[1] = q
  OBVIOUS

\* ================= arithmetic helper lemmas =================
LEMMA AgMaxProp ==
  ASSUME NEW S \in SUBSET Nat, IsFiniteSet(S), S # {}
  PROVE  AgMax(S) \in S /\ \A y \in S : AgMax(S) >= y
<1>1. \E x \in S : \A y \in S : [z \in S |-> z][y] <= [z \in S |-> z][x]
  BY AgFinMax
<1>2. \E x \in S : \A y \in S : x >= y
  BY <1>1
<1>. QED BY <1>2 DEF AgMax

LEMMA AgUMaxProp ==
  ASSUME NEW S \in SUBSET Nat, IsFiniteSet(S), S # {}
  PROVE  max(S) \in S /\ \A y \in S : max(S) >= y
<1>1. \E x \in S : \A y \in S : [z \in S |-> z][y] <= [z \in S |-> z][x]
  BY AgFinMax
<1>2. \E x \in S : ~\E j \in S : j > x
  BY <1>1
<1>3. max(S) \in S /\ ~\E j \in S : j > max(S)
  BY <1>2 DEF max
<1>. QED BY <1>3

LEMMA AgStorageMaxEq == \A s, S : Storage(s)!Max(S) = AgMax(S)
  BY TL!Zenon DEF Storage!Max, AgMax

LEMMA AgSRVEq == \A s, k, r : Storage(s)!SnapshotRead(s, k, r).value = AgSRV(s, k, r)
<1>. SUFFICES ASSUME NEW s, NEW k, NEW r PROVE Storage(s)!SnapshotRead(s, k, r).value = AgSRV(s, k, r)
  OBVIOUS
<1>1. {i \in DOMAIN log[s] : /\ "data" \in DOMAIN log[s][i]
                             /\ \E kk \in DOMAIN log[s][i].data : kk = k
                             /\ log[s][i].ts <= r} = AgSRSet(s, k, r)
  BY DEF AgSRSet, AgIsCE
<1>. QED BY TL!Zenon, <1>1, AgStorageMaxEq DEF Storage!SnapshotRead, Storage!NotFoundReadResult, AgSRV

\* ================= initial states =================
LEMMA AgInitInv == Init => AgInv
<1>. SUFFICES ASSUME Init PROVE AgInv
  OBVIOUS
<1>1. txnSnapshots = [s \in Shard |-> [t \in TxId |-> AgInitRec]]
  BY DEF Init, Storage!Init_mtxnSnapshots, AgInitRec
<1>2. log = [s \in Shard |-> <<>>]
  BY DEF Init, Storage!Init_mlog
<1>3. \A s \in Shard, t \in TxId : ~AgStarted(s, t) /\ ~txnSnapshots[s][t].active /\ ~txnSnapshots[s][t].committed
  BY <1>1 DEF AgStarted, AgInitRec
<1>3a. \A s \in Shard : DOMAIN log[s] = {}
  BY <1>2
<1>4. AgTypeOK
  <2>1. txnStatus \in [Shard -> [TxId -> AgStatus]]
    BY DEF Init, Storage!STATUS_OK, AgStatus
  <2>2. coordInfo \in [Shard -> [TxId -> AgCInfo]]
    BY DEF Init, AgCInfo
  <2>3. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
    BY DEF Init, AgReqSeqs
  <2>4. rTxnReadTs \in [Router -> [TxId -> Timestamps \cup {NoValue}]]
    BY DEF Init
  <2>5. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>1
  <2>6. log \in [Shard -> Seq(AgLE)]
    BY <1>2
  <2>7. ops \in [TxId -> Seq(AgOpT)] /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
    BY DEF Init
  <2>8. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
    BY DEF Init
  <2>9. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
    BY DEF Init
  <2>10. shardTxns \in [Shard -> SUBSET TxId] /\ rInCommit \in [Router -> [TxId -> BOOLEAN]]
    BY DEF Init
  <2>11. catalog \in [Keys -> Shard] /\ rCatalog = [r \in Router |-> catalog]
    BY DEF Init
  <2>. QED BY <1>3, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11 DEF AgTypeOK
<1>5. AgS1
  BY <1>3 DEF Init, AgS1
<1>6. AgS2
  BY AgFinEmpty DEF Init, AgS2
<1>7. AgS3 /\ AgS5 /\ AgS7 /\ AgS9 /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS15
  BY <1>3 DEF AgS3, AgS5, AgS7, AgS9, AgS11, AgS12, AgS13, AgS15
<1>8. AgS4 /\ AgS6 /\ AgS8 /\ AgS10 /\ AgS14
  BY <1>3a DEF AgS4, AgS6, AgS8, AgS10, AgS14
<1>9. AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5
  <2>1. \A s \in Shard, t \in TxId : shardOps[s][t] = <<>>
    BY DEF Init
  <2>. QED BY <2>1, <1>3 DEF AgO1, AgO2, AgO3, AgO4, AgO5
<1>10. AgC1 /\ AgC2 /\ AgC3 /\ AgC4
  <2>1. \A t \in TxId : ops[t] = <<>>
    BY DEF Init
  <2>2. {t \in TxId : ops[t] # <<>>} = {}
    BY <2>1
  <2>3. AgC4
    BY <2>2, AgFinEmpty DEF AgC4
  <2>. QED BY <2>1, <2>3, <1>3 DEF AgC1, AgC2, AgC3
<1>11. AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5
  <2>1. \A r \in Router, t \in TxId : ~AgRtr(r, t)
    BY DEF Init, AgRtr
  <2>2. AgR2
    BY DEF Init, AgR2
  <2>3. AgR5
    BY DEF Init, AgR5
  <2>. QED BY <2>1, <2>2, <2>3, <1>3 DEF AgR1, AgR3, AgR4
<1>12. AgK1 /\ AgK2 /\ AgK3 /\ AgK4 /\ AgK5 /\ AgK6
  <2>1. AgK1 /\ AgK2 /\ AgK4
    BY DEF Init, AgK1, AgK2, AgK4
  <2>2. AgK3 /\ AgK5
    BY DEF Init, AgK3, AgK5
  <2>3. AgK6
    BY <1>3a DEF AgK6
  <2>. QED BY <2>1, <2>2, <2>3
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF AgInv

\* ---- from S4 ----

LEMMA AgFrameS ==
  ASSUME AgInv, UNCHANGED <<txnSnapshots, log, shardTxns>>
  PROVE  (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
          /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
<1>1. (AgS1 /\ AgS2 /\ AgS3)'
  BY DEF AgInv, AgS1, AgS2, AgS3
<1>2. (AgS4 /\ AgS5 /\ AgS6 /\ AgS7)'
  BY DEF AgInv, AgS4, AgS5, AgS6, AgS7, AgStarted, AgIsCE, AgIsPE
<1>3. (AgS8 /\ AgS9 /\ AgS10 /\ AgS11)'
  BY DEF AgInv, AgS8, AgS9, AgS10, AgS11, AgStarted, AgIsCE
<1>4. (AgS12 /\ AgS13 /\ AgS14)'
  BY DEF AgInv, AgS12, AgS13, AgS14, AgIsCE
<1>5. AgS15'
  BY DEF AgInv, AgS15, AgTrig, AgSRV, AgSRSet, AgIsCE
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA AgFrameO ==
  ASSUME AgInv, UNCHANGED <<txnSnapshots, log, shardOps, catalog>>
  PROVE  (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
<1>1. (AgO1 /\ AgO2 /\ AgO3)'
  BY DEF AgInv, AgO1, AgO2, AgO3, AgStarted, AgWK
<1>2. AgO4'
  BY DEF AgInv, AgO4, AgSRV, AgSRSet, AgIsCE
<1>3. AgO5'
  BY DEF AgInv, AgO5
<1>. QED BY <1>1, <1>2, <1>3

LEMMA AgFrameC ==
  ASSUME AgInv, UNCHANGED <<txnSnapshots, log, shardOps, ops, catalog>>
  PROVE  (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
<1>1. (AgC1 /\ AgC2 /\ AgC4)'
  BY TL!Isa DEF AgInv, AgC1, AgC2, AgC4
<1>2. AgC3'
  BY DEF AgInv, AgC3, AgSRV, AgSRSet, AgIsCE
<1>. QED BY <1>1, <1>2

LEMMA AgFrameK134 ==
  ASSUME AgInv, UNCHANGED <<txnSnapshots, coordInfo, coordCommitVotes, msgsVoteCommit>>
  PROVE  (AgK1 /\ AgK3 /\ AgK4)'
  BY DEF AgInv, AgK1, AgK3, AgK4, AgStarted

\* ---- from S1 ----

LEMMA AgStepRouterStart ==
  ASSUME AgInv, NEW r \in Router, NEW tid \in TxId, NEW ts \in Timestamps,
         RouterTxnStart(r, tid, ts)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>0. /\ \A o \in Router : rTxnReadTs[o][tid] = NoValue
      /\ rTxnReadTs' = [rTxnReadTs EXCEPT ![r][tid] = ts]
      /\ UNCHANGED << rCatalog, shardTxns, rParticipants, shardTxnReqs, rtxn, aborted, log, commitIndex,
                      txnSnapshots, ops, coordInfo, coordCommitVotes, catalog, shardPreparedTxns, rInCommit,
                      shardOps, msgsPrepare, msgsVoteCommit, msgsAbort, msgsCommit, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF RouterTxnStart, varsNetwork
<1>1. rTxnReadTs \in [Router -> [TxId -> Timestamps \cup {NoValue}]]
  BY DEF AgInv, AgTypeOK
<1>2. \A r2 \in Router, t2 \in TxId : (r2 # r \/ t2 # tid) => rTxnReadTs'[r2][t2] = rTxnReadTs[r2][t2]
  BY <1>0, <1>1
<1>3. \A r2 \in Router : ~AgRtr(r2, tid)
  BY <1>0 DEF AgRtr
<1>4. \A t2 \in TxId, r2 \in Router : t2 # tid => (AgRtr(r2, t2)' <=> AgRtr(r2, t2))
  BY <1>2 DEF AgRtr
<1>5. \A s \in Shard : ~AgStarted(s, tid) /\ shardTxnReqs[s][tid] = <<>> /\ ~coordInfo[s][tid].committing
  BY <1>3 DEF AgInv, AgR3, AgR5, AgK2
<1>6. \A m \in msgsCommit : m.tid # tid
  BY <1>3 DEF AgInv, AgK5
<1>7. \A s \in Shard : \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  BY <1>3 DEF AgInv, AgK6
<1>8. \A r2 \in Router : rParticipants[r2][tid] = <<>> /\ ~rInCommit[r2][tid]
  BY <1>3 DEF AgInv, AgR2
<1>9. AgTypeOK'
  <2>1. rTxnReadTs' \in [Router -> [TxId -> Timestamps \cup {NoValue}]]
    BY <1>0, <1>1
  <2>. QED BY <2>1, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>10. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10)'
  BY <1>0, AgFrameS
<1>11. (AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>12. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>13. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>14. AgR1'
  <2>. SUFFICES ASSUME NEW t2 \in TxId, NEW r1 \in Router, NEW r2 \in Router,
                      AgRtr(r1, t2)', AgRtr(r2, t2)'
               PROVE r1 = r2
    BY DEF AgR1
  <2>1. CASE t2 = tid
    BY <2>1, <1>0, <1>1, <1>3 DEF AgRtr
  <2>2. CASE t2 # tid
    BY <2>2, <1>4 DEF AgInv, AgR1
  <2>. QED BY <2>1, <2>2
<1>15. AgR2'
  <2>. SUFFICES ASSUME NEW r2 \in Router, NEW t2 \in TxId, ~AgRtr(r2, t2)'
               PROVE rParticipants[r2][t2] = <<>> /\ ~rInCommit[r2][t2]
    BY <1>0 DEF AgR2
  <2>1. CASE t2 = tid
    BY <2>1, <1>8
  <2>2. CASE t2 # tid
    BY <2>2, <1>4 DEF AgInv, AgR2
  <2>. QED BY <2>1, <2>2
<1>16. AgR3'
  <2>. SUFFICES ASSUME NEW s \in Shard, NEW t2 \in TxId, AgStarted(s, t2)
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)'
                                        /\ s \in AgShardsOf(rParticipants[r2][t2])
                                        /\ txnSnapshots[s][t2].ts = rTxnReadTs'[r2][t2]
    BY <1>0 DEF AgR3, AgStarted
  <2>1. t2 # tid BY <1>5
  <2>2. PICK r2 \in Router : /\ AgRtr(r2, t2)
                             /\ s \in AgShardsOf(rParticipants[r2][t2])
                             /\ txnSnapshots[s][t2].ts = rTxnReadTs[r2][t2]
    BY DEF AgInv, AgR3
  <2>. QED BY <2>1, <2>2, <1>2, <1>4
<1>17. AgR4'
  <2>. SUFFICES ASSUME NEW s \in Shard, NEW t2 \in TxId, AgStarted(s, t2), txnSnapshots[s][t2].writeSet # {}
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)'
                                        /\ \E i \in DOMAIN rParticipants[r2][t2] :
                                             rParticipants[r2][t2][i][1] = s /\ "write" \in rParticipants[r2][t2][i][2]
    BY <1>0 DEF AgR4, AgStarted
  <2>1. t2 # tid BY <1>5
  <2>. QED BY <2>1, <1>4 DEF AgInv, AgR4
<1>18. AgR5'
  <2>. SUFFICES ASSUME NEW s \in Shard, NEW t2 \in TxId, shardTxnReqs[s][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2)' /\ AgReqOK(s, t2, r2, shardTxnReqs[s][t2][1])'
    BY <1>0 DEF AgR5
  <2>1. t2 # tid BY <1>5
  <2>2. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s, t2, r2, shardTxnReqs[s][t2][1])
    BY DEF AgInv, AgR5
  <2>3. AgReqOK(s, t2, r2, shardTxnReqs[s][t2][1])'
    BY <2>1, <2>2, <1>0, <1>2 DEF AgReqOK, AgPList
  <2>. QED BY <2>1, <2>2, <2>3, <1>4
<1>19. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>20. AgK2'
  <2>. SUFFICES ASSUME NEW s \in Shard, NEW t2 \in TxId, coordInfo[s][t2].committing
               PROVE /\ AgStarted(s, t2)
                     /\ \E r2 \in Router : AgRtr(r2, t2)' /\ rInCommit[r2][t2] /\ coordInfo[s][t2].participants = AgPList(rParticipants[r2][t2])
    BY <1>0 DEF AgK2, AgStarted, AgPList
  <2>1. t2 # tid BY <1>5
  <2>. QED BY <2>1, <1>4 DEF AgInv, AgK2
<1>21. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit
               PROVE /\ m.shard \in Shard /\ m.tid \in TxId
                     /\ \E r2 \in Router :
                          /\ AgRtr(r2, m.tid)' /\ rInCommit[r2][m.tid]
                          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
                                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)'
                                /\ m.commitTs \in Nat
    BY <1>0 DEF AgK5
  <2>1. m.tid # tid BY <1>6
  <2>2. \A r2 \in Router : /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
                            /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <1>0 DEF AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf
  <2>3. PICK r2 \in Router :
           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                 /\ m.commitTs \in Nat
    BY DEF AgInv, AgK5
  <2>4. m.shard \in Shard /\ m.tid \in TxId
    BY DEF AgInv, AgK5
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>4
<1>22. AgK6'
  <2>. SUFFICES ASSUME NEW s \in Shard, NEW i \in DOMAIN log[s], AgIsCE(log[s][i])
               PROVE \E r2 \in Router :
                       /\ AgRtr(r2, log[s][i].tid)' /\ rInCommit[r2][log[s][i].tid]
                       /\ IF txnSnapshots[s][log[s][i].tid].prepared
                          THEN /\ AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)'
                               /\ log[s][i].ts = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)'
                          ELSE AgOnePC(rParticipants[r2][log[s][i].tid])
    BY <1>0 DEF AgK6
  <2>1. log[s][i].tid # tid /\ log[s][i].tid \in TxId
    <3>1. log[s][i] \in AgLE BY DEF AgInv, AgTypeOK
    <3>. QED BY <1>7, <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>2. \A r2 \in Router :
           /\ AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)' = AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)
           /\ AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)' = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)
    BY <1>0 DEF AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf
  <2>3. PICK r2 \in Router :
           /\ AgRtr(r2, log[s][i].tid) /\ rInCommit[r2][log[s][i].tid]
           /\ IF txnSnapshots[s][log[s][i].tid].prepared
              THEN /\ AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)
                   /\ log[s][i].ts = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)
              ELSE AgOnePC(rParticipants[r2][log[s][i].tid])
    BY DEF AgInv, AgK6
  <2>. QED BY <2>1, <2>2, <2>3, <1>4, <1>0
<1>. QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22 DEF AgInv

\* ---- from S2 ----

LEMMA AgUPLemma ==
  ASSUME NEW r, NEW tid, NEW s \in Shard, NEW op \in {"read", "write"},
         rParticipants[r][tid] \in Seq(Shard \X SUBSET {"read", "write"})
  PROVE  LET OP == rParticipants[r][tid]
             NP == UpdateParticipants(r, tid, s, op)
         IN  /\ NP \in Seq(Shard \X SUBSET {"read", "write"})
             /\ \A i \in DOMAIN OP : i \in DOMAIN NP /\ NP[i][1] = OP[i][1] /\ OP[i][2] \subseteq NP[i][2]
             /\ \E j \in DOMAIN NP : NP[j][1] = s /\ op \in NP[j][2]
             /\ AgShardsOf(NP) = AgShardsOf(OP) \cup {s}
             /\ NP # <<>>
<1>. DEFINE OP == rParticipants[r][tid]
            NP == UpdateParticipants(r, tid, s, op)
<1>1. CASE \E el \in Range(OP) : el[1] = s
  <2>1. NP = [ind \in DOMAIN OP |-> IF OP[ind][1] = s THEN <<s, OP[ind][2] \cup {op}>> ELSE OP[ind]]
    BY <1>1 DEF UpdateParticipants
  <2>2. PICK j0 \in DOMAIN OP : OP[j0][1] = s
    BY <1>1 DEF Range
  <2>3. NP \in Seq(Shard \X SUBSET {"read", "write"})
    <3>1. \A ind \in DOMAIN OP : NP[ind] \in Shard \X SUBSET {"read", "write"}
      BY <2>1
    <3>2. DOMAIN NP = 1..Len(OP)
      BY <2>1
    <3>3. Len(OP) \in Nat OBVIOUS
    <3>4. NP \in [1..Len(OP) -> Shard \X SUBSET {"read", "write"}] BY <3>1, <3>2, <2>1
    <3>. QED BY <3>3, <3>4
  <2>4. \A i \in DOMAIN OP : i \in DOMAIN NP /\ NP[i][1] = OP[i][1] /\ OP[i][2] \subseteq NP[i][2]
    BY <2>1
  <2>5. \E j \in DOMAIN NP : NP[j][1] = s /\ op \in NP[j][2]
    BY <2>1, <2>2
  <2>6. AgShardsOf(NP) = AgShardsOf(OP) \cup {s}
    BY <2>1, <2>2 DEF AgShardsOf
  <2>7. NP # <<>>
    BY <2>1, <2>2
  <2>. QED BY <2>3, <2>4, <2>5, <2>6, <2>7
<1>2. CASE ~\E el \in Range(OP) : el[1] = s
  <2>1. NP = Append(OP, <<s, {op}>>)
    BY <1>2 DEF UpdateParticipants
  <2>2. <<s, {op}>> \in Shard \X SUBSET {"read", "write"}
    OBVIOUS
  <2>3. NP \in Seq(Shard \X SUBSET {"read", "write"})
    BY <2>1, <2>2
  <2>4. \A i \in DOMAIN OP : i \in DOMAIN NP /\ NP[i][1] = OP[i][1] /\ OP[i][2] \subseteq NP[i][2]
    BY <2>1, <2>2
  <2>5. \E j \in DOMAIN NP : NP[j][1] = s /\ op \in NP[j][2]
    <3>1. Len(OP) + 1 \in DOMAIN NP /\ NP[Len(OP) + 1] = <<s, {op}>>
      BY <2>1, <2>2
    <3>. QED BY <3>1
  <2>6. AgShardsOf(NP) = AgShardsOf(OP) \cup {s}
    <3>1. DOMAIN NP = DOMAIN OP \cup {Len(OP) + 1}
      BY <2>1, <2>2
    <3>2. \A i \in DOMAIN OP : NP[i] = OP[i]
      BY <2>1, <2>2
    <3>3. NP[Len(OP) + 1] = <<s, {op}>>
      BY <2>1, <2>2
    <3>. QED BY <3>1, <3>2, <3>3 DEF AgShardsOf
  <2>7. NP # <<>>
    BY <2>1, <2>2
  <2>. QED BY <2>3, <2>4, <2>5, <2>6, <2>7
<1>. QED BY <1>1, <1>2

LEMMA AgStepRouterOp ==
  ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys, NEW op \in Ops,
         RouterTxnOp(r, s, tid, k, op)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>. DEFINE NP == UpdateParticipants(r, tid, s, op)
            q == CreateEntry(k, op, s, rtxn[r][tid] = 0, ~\E el \in Range(rParticipants[r][tid]) : el[1] = s, rTxnReadTs[r][tid])
<1>0. /\ op \in {"read", "write"}
      /\ rInCommit[r][tid] = FALSE
      /\ rTxnReadTs[r][tid] # NoValue
      /\ rCatalog[r][k] = s
      /\ shardTxnReqs[s][tid] = <<>>
      /\ rParticipants' = [rParticipants EXCEPT ![r][tid] = NP]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Append(shardTxnReqs[s][tid], q)]
      /\ UNCHANGED << rCatalog, shardTxns, rTxnReadTs, aborted, log, commitIndex, txnSnapshots, ops, coordInfo,
                      coordCommitVotes, catalog, shardPreparedTxns, rInCommit, shardOps, msgsPrepare, msgsVoteCommit,
                      msgsAbort, msgsCommit, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF RouterTxnOp, varsNetwork
<1>1. /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ rTxnReadTs \in [Router -> [TxId -> Timestamps \cup {NoValue}]]
      /\ catalog \in [Keys -> Shard]
      /\ rCatalog = [r2 \in Router |-> catalog]
  BY DEF AgInv, AgTypeOK
<1>2. LET OP == rParticipants[r][tid] IN
      /\ NP \in Seq(Shard \X SUBSET {"read", "write"})
      /\ \A i \in DOMAIN OP : i \in DOMAIN NP /\ NP[i][1] = OP[i][1] /\ OP[i][2] \subseteq NP[i][2]
      /\ \E j \in DOMAIN NP : NP[j][1] = s /\ op \in NP[j][2]
      /\ AgShardsOf(NP) = AgShardsOf(OP) \cup {s}
      /\ NP # <<>>
  BY <1>0, <1>1, AgUPLemma
<1>3. q \in AgReqRW /\ q.shard = s /\ catalog[q.k] = s /\ q.readTs = rTxnReadTs[r][tid] /\ q.op = op
  <2>1. rTxnReadTs[r][tid] \in Nat
    BY <1>0, <1>1
  <2>. QED BY <2>1, <1>0, <1>1 DEF CreateEntry, AgReqRW
<1>4. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<q>>]
  BY TL!Isa, <1>0
<1>5. AgRtr(r, tid)
  BY <1>0 DEF AgRtr
<1>6. \A r2 \in Router : AgRtr(r2, tid) => r2 = r
  BY <1>5 DEF AgInv, AgR1
<1>7. \A r2 \in Router : rInCommit[r2][tid] /\ AgRtr(r2, tid) => FALSE
  BY <1>6, <1>0
<1>8. /\ \A s2 \in Shard : ~coordInfo[s2][tid].committing
      /\ \A m \in msgsCommit : m.tid # tid
      /\ \A s2 \in Shard : \A i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) => log[s2][i].tid # tid
  BY <1>7 DEF AgInv, AgK2, AgK5, AgK6
<1>9. \A r2 \in Router, t2 \in TxId : (r2 # r \/ t2 # tid) => rParticipants'[r2][t2] = rParticipants[r2][t2]
  BY <1>0, <1>1
<1>10. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
  BY <1>0, <1>1
<1>11. AgTypeOK'
  <2>1. rParticipants' \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
    BY <1>0, <1>1, <1>2
  <2>2. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY <1>4, <1>1, <1>3 DEF AgReqSeqs
  <2>. QED BY <2>1, <2>2, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>12. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10)'
  BY <1>0, AgFrameS
<1>13. (AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>14. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>15. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>16. (AgR1 /\ AgR2)'
  <2>1. AgR1'
    BY <1>0 DEF AgInv, AgR1, AgRtr
  <2>2. AgR2'
    <3>. SUFFICES ASSUME NEW r2 \in Router, NEW t2 \in TxId, ~AgRtr(r2, t2)
                 PROVE rParticipants'[r2][t2] = <<>> /\ ~rInCommit[r2][t2]
      BY <1>0 DEF AgR2, AgRtr
    <3>1. r2 # r \/ t2 # tid BY <1>5
    <3>. QED BY <3>1, <1>9 DEF AgInv, AgR2
  <2>. QED BY <2>1, <2>2
<1>17. AgR3'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)
                                        /\ s2 \in AgShardsOf(rParticipants'[r2][t2])
                                        /\ txnSnapshots[s2][t2].ts = rTxnReadTs[r2][t2]
    BY <1>0 DEF AgR3, AgStarted, AgRtr
  <2>1. PICK r2 \in Router : /\ AgRtr(r2, t2)
                             /\ s2 \in AgShardsOf(rParticipants[r2][t2])
                             /\ txnSnapshots[s2][t2].ts = rTxnReadTs[r2][t2]
    BY DEF AgInv, AgR3
  <2>2. s2 \in AgShardsOf(rParticipants'[r2][t2])
    <3>1. CASE r2 = r /\ t2 = tid
      <4>1. rParticipants'[r2][t2] = NP BY <3>1, <1>0, <1>1
      <4>. QED BY <4>1, <3>1, <2>1, <1>2
    <3>2. CASE ~(r2 = r /\ t2 = tid)
      BY <3>2, <1>9, <2>1
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2
<1>18. AgR4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2), txnSnapshots[s2][t2].writeSet # {}
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)
                                        /\ \E i \in DOMAIN rParticipants'[r2][t2] :
                                             rParticipants'[r2][t2][i][1] = s2 /\ "write" \in rParticipants'[r2][t2][i][2]
    BY <1>0 DEF AgR4, AgStarted, AgRtr
  <2>1. PICK r2 \in Router : /\ AgRtr(r2, t2)
                             /\ \E i \in DOMAIN rParticipants[r2][t2] :
                                  rParticipants[r2][t2][i][1] = s2 /\ "write" \in rParticipants[r2][t2][i][2]
    BY DEF AgInv, AgR4
  <2>2. PICK i \in DOMAIN rParticipants[r2][t2] :
           rParticipants[r2][t2][i][1] = s2 /\ "write" \in rParticipants[r2][t2][i][2]
    BY <2>1
  <2>3. CASE r2 = r /\ t2 = tid
    <3>1. rParticipants'[r2][t2] = NP BY <2>3, <1>0, <1>1
    <3>. QED BY <3>1, <2>3, <2>1, <2>2, <1>2
  <2>4. CASE ~(r2 = r /\ t2 = tid)
    BY <2>4, <1>9, <2>1, <2>2
  <2>. QED BY <2>3, <2>4
<1>19. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>0 DEF AgR5, AgRtr
  <2>1. CASE s2 = s /\ t2 = tid
    <3>0. PICK qq : qq = q
      OBVIOUS
    <3>1. shardTxnReqs'[s2][t2][1] = qq BY <2>1, <1>4, <1>1, <3>0
    <3>2. rParticipants'[r][tid] = NP BY <1>0, <1>1
    <3>3. \E j \in DOMAIN rParticipants'[r][tid] : rParticipants'[r][tid][j][1] = s /\ qq.op \in rParticipants'[r][tid][j][2]
      BY <3>2, <1>2, <1>3, <3>0
    <3>4. qq \in AgReqRW /\ qq.shard = s /\ catalog'[qq.k] = s /\ qq.readTs = rTxnReadTs'[r][tid]
      BY <1>3, <1>0, <3>0
    <3>5. AgReqOK(s2, t2, r, shardTxnReqs[s2][t2][1])'
      BY <3>1, <3>3, <3>4, <2>1 DEF AgReqOK
    <3>. QED BY <3>5, <1>5, <2>1
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <2>2, <1>10
    <3>2. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
      BY <3>1 DEF AgInv, AgR5
    <3>0. PICK q2 : q2 = shardTxnReqs[s2][t2][1]
      OBVIOUS
    <3>9. shardTxnReqs'[s2][t2][1] = q2 BY <3>0, <3>1
    <3>3. CASE r2 = r /\ t2 = tid
      <4>1. ~(q2 \in AgReqCC /\ rInCommit[r2][t2] /\ q2.participants = AgPList(rParticipants[r2][t2]))
        BY <3>3, <1>0
      <4>2. /\ q2 \in AgReqRW /\ q2.shard = s2 /\ catalog[q2.k] = s2 /\ q2.readTs = rTxnReadTs[r2][t2]
            /\ \E j \in DOMAIN rParticipants[r2][t2] : rParticipants[r2][t2][j][1] = s2 /\ q2.op \in rParticipants[r2][t2][j][2]
        BY <3>2, <4>1, <3>0 DEF AgReqOK
      <4>3. rParticipants'[r2][t2] = NP BY <3>3, <1>0, <1>1
      <4>4. \E j \in DOMAIN rParticipants'[r2][t2] : rParticipants'[r2][t2][j][1] = s2 /\ q2.op \in rParticipants'[r2][t2][j][2]
        BY <4>2, <4>3, <1>2, <3>3
      <4>5. AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
        BY <4>2, <4>4, <3>9, <1>0 DEF AgReqOK
      <4>. QED BY <4>5, <3>2
    <3>4. CASE ~(r2 = r /\ t2 = tid)
      <4>1. rParticipants'[r2][t2] = rParticipants[r2][t2] BY <3>4, <1>9
      <4>2. AgReqOK(s2, t2, r2, q2)
        BY <3>2, <3>0
      <4>3. AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
        BY <4>1, <4>2, <3>9, <1>0 DEF AgReqOK, AgPList
      <4>. QED BY <4>3, <3>2
    <3>. QED BY <3>3, <3>4
  <2>. QED BY <2>1, <2>2
<1>20. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>21. AgK2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, coordInfo[s2][t2].committing
               PROVE /\ AgStarted(s2, t2)
                     /\ \E r2 \in Router : AgRtr(r2, t2) /\ rInCommit[r2][t2] /\ coordInfo[s2][t2].participants = AgPList(rParticipants'[r2][t2])
    BY <1>0 DEF AgK2, AgStarted, AgRtr
  <2>1. t2 # tid BY <1>8
  <2>2. PICK r2 \in Router : AgRtr(r2, t2) /\ rInCommit[r2][t2] /\ coordInfo[s2][t2].participants = AgPList(rParticipants[r2][t2])
    BY DEF AgInv, AgK2
  <2>. QED BY <2>1, <2>2, <1>9 DEF AgInv, AgK2
<1>22. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit
               PROVE /\ m.shard \in Shard /\ m.tid \in TxId
                     /\ \E r2 \in Router :
                          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                          /\ m.shard \in AgShardsOf(rParticipants'[r2][m.tid])
                          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants'[r2][m.tid])
                             \/ /\ AgAllPrep(rParticipants'[r2][m.tid], m.tid)
                                /\ m.commitTs = AgTwoPCTs(rParticipants'[r2][m.tid], m.tid)
                                /\ m.commitTs \in Nat
    BY <1>0 DEF AgK5, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted
  <2>1. m.tid # tid BY <1>8
  <2>2. m.tid \in TxId BY DEF AgInv, AgK5
  <2>3. \A r2 \in Router : rParticipants'[r2][m.tid] = rParticipants[r2][m.tid]
    BY <2>1, <2>2, <1>9
  <2>. QED BY <2>3 DEF AgInv, AgK5
<1>23. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
               PROVE \E r2 \in Router :
                       /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                       /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                          THEN /\ AgAllPrep(rParticipants'[r2][log[s2][i].tid], log[s2][i].tid)
                               /\ log[s2][i].ts = AgTwoPCTs(rParticipants'[r2][log[s2][i].tid], log[s2][i].tid)
                          ELSE AgOnePC(rParticipants'[r2][log[s2][i].tid])
    BY <1>0 DEF AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted
  <2>1. log[s2][i].tid # tid BY <1>8
  <2>2. log[s2][i].tid \in TxId
    <3>1. log[s2][i] \in AgLE BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>3. \A r2 \in Router : rParticipants'[r2][log[s2][i].tid] = rParticipants[r2][log[s2][i].tid]
    BY <2>1, <2>2, <1>9
  <2>. QED BY <2>3 DEF AgInv, AgK6
<1>. QED BY <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23 DEF AgInv

\* ---- from S3 ----

\* rInCommit only grows: generic consequences
LEMMA AgRInCommitGrow ==
  ASSUME AgInv, NEW r \in Router, NEW tid \in TxId,
         rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE],
         AgRtr(r, tid),
         UNCHANGED << rTxnReadTs, rParticipants, txnSnapshots, log, coordInfo, catalog >>
  PROVE  /\ \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
         /\ rInCommit' \in [Router -> [TxId -> BOOLEAN]]
         /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgK2' /\ AgK6'
<1>1. rInCommit \in [Router -> [TxId -> BOOLEAN]]
  BY DEF AgInv, AgTypeOK
<1>2. \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
  BY <1>1
<1>3. rInCommit' \in [Router -> [TxId -> BOOLEAN]]
  BY <1>1
<1>4. AgR1' /\ AgR3' /\ AgR4'
  BY DEF AgInv, AgR1, AgR3, AgR4, AgRtr, AgStarted, AgShardsOf
<1>5. AgR2'
  <2>. SUFFICES ASSUME NEW r2 \in Router, NEW t2 \in TxId, ~AgRtr(r2, t2)
               PROVE rParticipants[r2][t2] = <<>> /\ ~rInCommit'[r2][t2]
    BY DEF AgR2, AgRtr
  <2>1. r2 # r \/ t2 # tid OBVIOUS
  <2>2. rInCommit'[r2][t2] = rInCommit[r2][t2] BY <2>1, <1>1
  <2>. QED BY <2>2 DEF AgInv, AgR2
<1>6. AgK2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, coordInfo[s2][t2].committing
               PROVE /\ AgStarted(s2, t2)
                     /\ \E r2 \in Router : AgRtr(r2, t2) /\ rInCommit'[r2][t2] /\ coordInfo[s2][t2].participants = AgPList(rParticipants[r2][t2])
    BY DEF AgK2, AgStarted, AgRtr, AgPList
  <2>. QED BY <1>2 DEF AgInv, AgK2
<1>7. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
               PROVE \E r2 \in Router :
                       /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit'[r2][log[s2][i].tid]
                       /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                          THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                               /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                          ELSE AgOnePC(rParticipants[r2][log[s2][i].tid])
    BY TL!Isa DEF AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf, AgOnePC
  <2>1. log[s2][i].tid \in TxId
    <3>1. log[s2][i] \in AgLE BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>. QED BY <2>1, <1>2 DEF AgInv, AgK6
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7

LEMMA AgStepRouterCoordCommit ==
  ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, NEW op \in Ops,
         RouterTxnCoordinateCommit(r, s, tid, op)
  PROVE  AgInv'
<1>. DEFINE CCE == CreateCoordCommitEntry(op, s, [i \in DOMAIN rParticipants[r][tid] |-> rParticipants[r][tid][i][1]])
<1>0. /\ op = "coordCommit"
      /\ shardTxnReqs[s][tid] = <<>>
      /\ Len(rParticipants[r][tid]) > 1
      /\ ~rInCommit[r][tid]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Append(shardTxnReqs[s][tid], CCE)]
      /\ rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE]
      /\ UNCHANGED << rCatalog, shardTxns, rtxn, aborted, log, commitIndex, txnSnapshots, ops, rParticipants,
                      coordInfo, coordCommitVotes, catalog, rTxnReadTs, shardPreparedTxns, shardOps,
                      msgsPrepare, msgsVoteCommit, msgsAbort, msgsCommit, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF RouterTxnCoordinateCommit, varsNetwork
<1>1. /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
  BY DEF AgInv, AgTypeOK
<1>2. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>0, <1>1
  <2>. QED BY <2>1 DEF AgInv, AgR2
<1>3. PICK qq : qq = CCE
  OBVIOUS
<1>4. /\ qq \in AgReqCC
      /\ qq.participants = AgPList(rParticipants[r][tid])
  <2>1. AgPList(rParticipants[r][tid]) \in Seq(Shard)
    <3>1. \A i \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][i][1] \in Shard
      BY <1>1
    <3>2. AgPList(rParticipants[r][tid]) \in [1..Len(rParticipants[r][tid]) -> Shard] BY <3>1, <1>1 DEF AgPList
    <3>. QED BY <3>2, <1>1
  <2>. QED BY <2>1, <1>3, <1>0 DEF CreateCoordCommitEntry, AgReqCC, AgPList
<1>5. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<qq>>]
  BY TL!Isa, <1>0, <1>3
<1>6. /\ \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
      /\ rInCommit' \in [Router -> [TxId -> BOOLEAN]]
      /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgK2' /\ AgK6'
  BY <1>0, <1>2, AgRInCommitGrow
<1>7. AgTypeOK'
  <2>1. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY <1>5, <1>1, <1>4 DEF AgReqSeqs
  <2>. QED BY <2>1, <1>6, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>8. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10)'
  BY <1>0, AgFrameS
<1>9. (AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>10. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>11. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>12. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>0 DEF AgR5, AgRtr
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. shardTxnReqs'[s2][t2][1] = qq BY <2>1, <1>5, <1>1
    <3>2. rInCommit'[r][tid] BY <1>0, <1>6
    <3>3. AgReqOK(s2, t2, r, shardTxnReqs[s2][t2][1])'
      BY <3>1, <3>2, <1>4, <2>1, <1>0 DEF AgReqOK, AgPList
    <3>. QED BY <3>3, <1>2, <2>1
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <2>2, <1>0, <1>1
    <3>2. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
      BY <3>1 DEF AgInv, AgR5
    <3>3. AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
      BY <3>1, <3>2, <1>6, <1>0 DEF AgReqOK, AgPList
    <3>. QED BY <3>2, <3>3
  <2>. QED BY <2>1, <2>2
<1>13. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>14. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit
               PROVE /\ m.shard \in Shard /\ m.tid \in TxId
                     /\ \E r2 \in Router :
                          /\ AgRtr(r2, m.tid) /\ rInCommit'[r2][m.tid]
                          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                /\ m.commitTs \in Nat
    BY TL!Isa, <1>0 DEF AgK5, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf, AgOnePC
  <2>. QED BY <1>6 DEF AgInv, AgK5
<1>. QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF AgInv

\* ---- from S5a ----

LEMMA AgK5Eq == AgK5 <=> \A m \in msgsCommit : AgMsgOK(m)
  BY DEF AgK5, AgMsgOK

LEMMA AgK5EqP == AgK5' <=> \A m \in msgsCommit' : AgMsgOK(m)'
  BY DEF AgK5, AgMsgOK

LEMMA AgMsgOKPres ==
  ASSUME NEW m, AgMsgOK(m),
         UNCHANGED << rTxnReadTs, rParticipants, txnSnapshots >>,
         \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
  PROVE  AgMsgOK(m)'
<1>1. PICK r \in Router :
       /\ AgRtr(r, m.tid) /\ rInCommit[r][m.tid]
       /\ m.shard \in AgShardsOf(rParticipants[r][m.tid])
       /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r][m.tid])
          \/ /\ AgAllPrep(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs = AgTwoPCTs(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs \in Nat
  BY DEF AgMsgOK
<1>2. m.shard \in Shard /\ m.tid \in TxId
  BY DEF AgMsgOK
<1>3. /\ AgRtr(r, m.tid)' /\ rInCommit'[r][m.tid]
      /\ AgShardsOf(rParticipants[r][m.tid])' = AgShardsOf(rParticipants[r][m.tid])
      /\ AgOnePC(rParticipants[r][m.tid])' = AgOnePC(rParticipants[r][m.tid])
      /\ AgAllPrep(rParticipants[r][m.tid], m.tid)' = AgAllPrep(rParticipants[r][m.tid], m.tid)
      /\ AgTwoPCTs(rParticipants[r][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r][m.tid], m.tid)
  BY <1>1, <1>2 DEF AgRtr, AgShardsOf, AgOnePC, AgAllPrep, AgTwoPCTs, AgStarted
<1>. QED BY <1>1, <1>2, <1>3 DEF AgMsgOK

\* ---- from S5 ----

LEMMA AgR5InCommitGrow ==
  ASSUME AgInv,
         \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2],
         UNCHANGED << rTxnReadTs, rParticipants, shardTxnReqs, catalog >>
  PROVE  AgR5'
<1>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs[s2][t2] # <<>>
             PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
  BY DEF AgR5, AgRtr
<1>1. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
  BY DEF AgInv, AgR5
<1>2. AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
  BY <1>1 DEF AgReqOK, AgPList
<1>. QED BY <1>1, <1>2

LEMMA AgStepRouterCommitRO ==
  ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId,
         RouterTxnCommitReadOnly(r, s, tid)
  PROVE  AgInv'
<1>0. /\ Len(rParticipants[r][tid]) > 1
      /\ \A p \in Range(rParticipants[r][tid]) : p[2] = {"read"}
      /\ ~rInCommit[r][tid]
      /\ msgsCommit' = msgsCommit \cup { [shard |-> sp[1], tid |-> tid, commitTs |-> NoValue] : sp \in Range(rParticipants[r][tid])}
      /\ rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE]
      /\ UNCHANGED << rCatalog, shardTxns, aborted, shardTxnReqs, rtxn, log, commitIndex, txnSnapshots, ops,
                      rParticipants, coordInfo, msgsVoteCommit, coordCommitVotes, catalog, msgsAbort, msgsPrepare,
                      rTxnReadTs, shardPreparedTxns, shardOps, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF RouterTxnCommitReadOnly
<1>1. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  BY DEF AgInv, AgTypeOK
<1>2. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>0, <1>1
  <2>. QED BY <2>1 DEF AgInv, AgR2
<1>3. /\ \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
      /\ rInCommit' \in [Router -> [TxId -> BOOLEAN]]
      /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgK2' /\ AgK6'
  BY <1>0, <1>2, AgRInCommitGrow
<1>4. AgTypeOK'
  BY <1>3, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>5. AgR5'
  BY <1>3, <1>0, AgR5InCommitGrow
<1>6. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>7. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>8. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>9. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>10. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit' PROVE AgMsgOK(m)'
    BY AgK5EqP
  <2>1. CASE m \in msgsCommit
    <3>1. AgMsgOK(m) BY <2>1, AgK5Eq DEF AgInv
    <3>. QED BY <3>1, <1>3, <1>0, AgMsgOKPres
  <2>2. CASE m \notin msgsCommit
    <3>1. PICK sp \in Range(rParticipants[r][tid]) : m = [shard |-> sp[1], tid |-> tid, commitTs |-> NoValue]
      BY <2>2, <1>0
    <3>2. PICK i \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][i] = sp
      BY <3>1 DEF Range
    <3>3. sp \in Shard \X SUBSET {"read", "write"}
      BY <3>2, <1>1
    <3>4. m.shard \in AgShardsOf(rParticipants[r][tid])
      BY <3>1, <3>2 DEF AgShardsOf
    <3>5. AgOnePC(rParticipants[r][tid])
      <4>1. \A j \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][j][2] = {"read"}
        BY <1>0 DEF Range
      <4>. QED BY <4>1 DEF AgOnePC
    <3>6. rInCommit'[r][tid]
      BY <1>0, <1>3
    <3>. QED BY <3>1, <3>3, <3>4, <3>5, <3>6, <1>2, <1>0 DEF AgMsgOK, AgRtr, AgShardsOf, AgOnePC
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF AgInv

LEMMA AgStepRouterCommitSS ==
  ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId,
         RouterTxnCommitSingleShard(r, s, tid)
  PROVE  AgInv'
<1>0. /\ Len(rParticipants[r][tid]) = 1 /\ rParticipants[r][tid][1][1] = s
      /\ ~rInCommit[r][tid]
      /\ msgsCommit' = msgsCommit \cup { [shard |-> s, tid |-> tid, commitTs |-> NoValue] }
      /\ rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE]
      /\ UNCHANGED << rCatalog, shardTxns, aborted, shardTxnReqs, rtxn, log, commitIndex, txnSnapshots, ops,
                      rParticipants, coordInfo, msgsVoteCommit, coordCommitVotes, catalog, msgsAbort, msgsPrepare,
                      rTxnReadTs, shardPreparedTxns, shardOps, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF RouterTxnCommitSingleShard
<1>1. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  BY DEF AgInv, AgTypeOK
<1>2. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>0, <1>1
  <2>. QED BY <2>1 DEF AgInv, AgR2
<1>3. /\ \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2]
      /\ rInCommit' \in [Router -> [TxId -> BOOLEAN]]
      /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgK2' /\ AgK6'
  BY <1>0, <1>2, AgRInCommitGrow
<1>4. AgTypeOK'
  BY <1>3, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>5. AgR5'
  BY <1>3, <1>0, AgR5InCommitGrow
<1>6. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>7. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>8. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>9. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>10. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit' PROVE AgMsgOK(m)'
    BY AgK5EqP
  <2>1. CASE m \in msgsCommit
    <3>1. AgMsgOK(m) BY <2>1, AgK5Eq DEF AgInv
    <3>. QED BY <3>1, <1>3, <1>0, AgMsgOKPres
  <2>2. CASE m \notin msgsCommit
    <3>1. m = [shard |-> s, tid |-> tid, commitTs |-> NoValue]
      BY <2>2, <1>0
    <3>2. 1 \in DOMAIN rParticipants[r][tid]
      BY <1>0, <1>1
    <3>3. m.shard \in AgShardsOf(rParticipants[r][tid])
      BY <3>1, <3>2, <1>0 DEF AgShardsOf
    <3>4. AgOnePC(rParticipants[r][tid])
      BY <1>0 DEF AgOnePC
    <3>5. rInCommit'[r][tid]
      BY <1>0, <1>3
    <3>. QED BY <3>1, <3>3, <3>4, <3>5, <1>2, <1>0 DEF AgMsgOK, AgRtr, AgShardsOf, AgOnePC
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF AgInv

\* ---- from S6 ----

LEMMA AgFrameRK ==
  ASSUME AgInv, UNCHANGED << rTxnReadTs, rParticipants, rInCommit, txnSnapshots, log, msgsVoteCommit, msgsCommit, catalog >>
  PROVE  (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgK3 /\ AgK5 /\ AgK6)'
<1>1. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4)'
  BY DEF AgInv, AgR1, AgR2, AgR3, AgR4, AgRtr, AgStarted, AgShardsOf
<1>2. AgK3'
  BY DEF AgInv, AgK3, AgStarted
<1>3. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit' PROVE AgMsgOK(m)'
    BY AgK5EqP
  <2>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
  <2>. QED BY <2>1, AgMsgOKPres
<1>4. AgK6'
  BY DEF AgInv, AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf, AgOnePC, AgIsCE
<1>. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA AgStepShardCoordCommit ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId,
         ShardTxnCoordinateCommit(s, tid)
  PROVE  AgInv'
<1>0. /\ tid \in shardTxns[s]
      /\ shardTxnReqs[s][tid] # <<>>
      /\ Head(shardTxnReqs[s][tid]).op = "coordCommit"
      /\ coordInfo' = [coordInfo EXCEPT ![s][tid] = [self |-> TRUE, participants |-> (Head(shardTxnReqs[s][tid]).participants), committing |-> TRUE]]
      /\ coordCommitVotes' = [coordCommitVotes EXCEPT ![s][tid] = {}]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Tail(shardTxnReqs[s][tid])]
      /\ UNCHANGED << rCatalog, shardTxns, log, commitIndex, aborted, txnSnapshots, msgsVoteCommit, ops, catalog, msgsAbort,
                      msgsCommit, shardPreparedTxns, shardOps, rtxn, rInCommit, rTxnReadTs, rParticipants, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF ShardTxnCoordinateCommit, varsRouter
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ coordInfo \in [Shard -> [TxId -> AgCInfo]]
      /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
  BY DEF AgInv, AgTypeOK
<1>2. PICK q : shardTxnReqs[s][tid] = <<q>>
  BY <1>0, <1>1 DEF AgReqSeqs
<1>3. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, q)
  BY <1>0, <1>2 DEF AgInv, AgR5
<1>4. q.op = "coordCommit"
  BY <1>0, <1>2
<1>5. q \in AgReqCC /\ rInCommit[r][tid] /\ q.participants = AgPList(rParticipants[r][tid])
  BY <1>3, <1>4 DEF AgReqOK, AgReqRW
<1>6a. Head(shardTxnReqs[s][tid]) = q /\ Tail(shardTxnReqs[s][tid]) = <<>>
  BY <1>2, AgSingleSeq
<1>6. /\ coordInfo' = [coordInfo EXCEPT ![s][tid] = [self |-> TRUE, participants |-> q.participants, committing |-> TRUE]]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
  BY <1>0, <1>6a
<1>7. AgStarted(s, tid)
  BY <1>0 DEF AgInv, AgS1, AgStarted
<1>8. AgTypeOK'
  <2>1. coordInfo' \in [Shard -> [TxId -> AgCInfo]]
    BY <1>6, <1>5, <1>1 DEF AgCInfo, AgReqCC
  <2>2. coordCommitVotes' \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
    BY <1>0, <1>1
  <2>3. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY <1>6, <1>1 DEF AgReqSeqs
  <2>. QED BY <2>1, <2>2, <2>3, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>9. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>10. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>11. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>12. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgK3 /\ AgK5 /\ AgK6)'
  BY <1>0, AgFrameRK
<1>13. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>0 DEF AgR5, AgRtr
  <2>1. ~(s2 = s /\ t2 = tid)
    BY <1>6, <1>1
  <2>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
    BY <2>1, <1>6, <1>1
  <2>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
    BY <2>2 DEF AgInv, AgR5
  <2>. QED BY <2>2, <2>3, <1>0 DEF AgReqOK, AgPList
<1>14. AgK1'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~coordInfo'[s2][t2].committing
               PROVE coordCommitVotes'[s2][t2] = {} /\ (coordInfo'[s2][t2].self => coordInfo'[s2][t2].participants = <<s2>>)
    BY DEF AgK1
  <2>1. ~(s2 = s /\ t2 = tid)
    BY <1>6, <1>1
  <2>2. coordInfo'[s2][t2] = coordInfo[s2][t2] /\ coordCommitVotes'[s2][t2] = coordCommitVotes[s2][t2]
    BY <2>1, <1>6, <1>0, <1>1
  <2>. QED BY <2>2 DEF AgInv, AgK1
<1>15. AgK2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, coordInfo'[s2][t2].committing
               PROVE /\ AgStarted(s2, t2)
                     /\ \E r2 \in Router : AgRtr(r2, t2) /\ rInCommit[r2][t2] /\ coordInfo'[s2][t2].participants = AgPList(rParticipants[r2][t2])
    BY <1>0 DEF AgK2, AgStarted, AgRtr, AgPList
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. coordInfo'[s2][t2].participants = q.participants
      BY <2>1, <1>6, <1>1
    <3>. QED BY <3>1, <2>1, <1>3, <1>5, <1>7
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. coordInfo'[s2][t2] = coordInfo[s2][t2]
      BY <2>2, <1>6, <1>1
    <3>. QED BY <3>1 DEF AgInv, AgK2
  <2>. QED BY <2>1, <2>2
<1>16. AgK4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW v \in coordCommitVotes'[s2][t2]
               PROVE AgStarted(v[1], t2) /\ txnSnapshots[v[1]][t2].prepared /\ v[2] = txnSnapshots[v[1]][t2].prepareTs
    BY <1>0 DEF AgK4, AgStarted
  <2>1. ~(s2 = s /\ t2 = tid)
    BY <1>0, <1>1
  <2>2. coordCommitVotes'[s2][t2] = coordCommitVotes[s2][t2]
    BY <2>1, <1>0, <1>1
  <2>. QED BY <2>2 DEF AgInv, AgK4
<1>. QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF AgInv

LEMMA AgStepRecvVote ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, NEW from \in Shard,
         ShardTxnCoordinatorRecvCommitVote(s, tid, from)
  PROVE  AgInv'
<1>0. /\ coordInfo[s][tid].committing
      /\ UNCHANGED << rCatalog, shardTxns, log, commitIndex, shardTxnReqs, rtxn, aborted, txnSnapshots, coordInfo,
                      msgsPrepare, ops, catalog, msgsAbort, msgsCommit, shardPreparedTxns, shardOps,
                      rInCommit, rTxnReadTs, rParticipants, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF ShardTxnCoordinatorRecvCommitVote, varsRouter
<1>1. PICK m \in msgsVoteCommit :
        /\ m.shard = from
        /\ m.tid = tid
        /\ msgsVoteCommit' = msgsVoteCommit \ {m}
        /\ coordCommitVotes' = [coordCommitVotes EXCEPT ![s][tid] = coordCommitVotes[s][tid] \union {<<from, m.prepareTs>>}]
  BY DEF ShardTxnCoordinatorRecvCommitVote
<1>2. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
  BY DEF AgInv, AgTypeOK
<1>3. AgStarted(from, tid) /\ txnSnapshots[from][tid].prepared /\ m.prepareTs = txnSnapshots[from][tid].prepareTs
  BY <1>1 DEF AgInv, AgK3
<1>4. m.prepareTs \in Nat
  <2>1. txnSnapshots[from][tid] \in AgSRec BY <1>3 DEF AgInv, AgTypeOK
  <2>. QED BY <2>1, <1>3 DEF AgSRec
<1>5. AgTypeOK'
  <2>1. coordCommitVotes' \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
    BY <1>1, <1>2, <1>4
  <2>. QED BY <2>1, <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>6. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>7. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>8. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>9. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5 /\ AgK2 /\ AgK5 /\ AgK6)'
  <2>1. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4)'
    BY <1>0 DEF AgInv, AgR1, AgR2, AgR3, AgR4, AgRtr, AgStarted, AgShardsOf
  <2>2. AgR5'
    BY <1>0 DEF AgInv, AgR5, AgReqOK, AgRtr, AgPList
  <2>3. AgK2'
    BY <1>0 DEF AgInv, AgK2, AgRtr, AgPList, AgStarted
  <2>4. AgK5'
    <3>. SUFFICES ASSUME NEW mm \in msgsCommit' PROVE AgMsgOK(mm)'
      BY AgK5EqP
    <3>1. AgMsgOK(mm) BY <1>0, AgK5Eq DEF AgInv
    <3>. QED BY <3>1, <1>0, AgMsgOKPres
  <2>5. AgK6'
    BY <1>0 DEF AgInv, AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf, AgOnePC, AgIsCE
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5
<1>10. AgK1'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~coordInfo[s2][t2].committing
               PROVE coordCommitVotes'[s2][t2] = {} /\ (coordInfo[s2][t2].self => coordInfo[s2][t2].participants = <<s2>>)
    BY <1>0 DEF AgK1
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>0
  <2>2. coordCommitVotes'[s2][t2] = coordCommitVotes[s2][t2] BY <2>1, <1>1, <1>2
  <2>. QED BY <2>2 DEF AgInv, AgK1
<1>11. AgK3'
  BY <1>1, <1>0 DEF AgInv, AgK3, AgStarted
<1>12. AgK4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW v \in coordCommitVotes'[s2][t2]
               PROVE AgStarted(v[1], t2) /\ txnSnapshots[v[1]][t2].prepared /\ v[2] = txnSnapshots[v[1]][t2].prepareTs
    BY <1>0 DEF AgK4, AgStarted
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. v \in coordCommitVotes[s][tid] \/ v = <<from, m.prepareTs>>
      BY <2>1, <1>1, <1>2
    <3>. QED BY <3>1, <2>1, <1>3 DEF AgInv, AgK4
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. coordCommitVotes'[s2][t2] = coordCommitVotes[s2][t2] BY <2>2, <1>1, <1>2
    <3>. QED BY <3>1 DEF AgInv, AgK4
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF AgInv

LEMMA AgStepDecide ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId,
         ShardTxnCoordinatorDecideCommit(s, tid)
  PROVE  AgInv'
<1>. DEFINE votes == coordCommitVotes[s][tid]
            cts == max({v[2] : v \in votes})
<1>0. /\ coordInfo[s][tid].self
      /\ {v[1] : v \in votes} = Range(coordInfo[s][tid].participants)
      /\ msgsCommit' = msgsCommit \cup { [shard |-> p, tid |-> tid, commitTs |-> cts] : p \in Range(coordInfo[s][tid].participants) }
      /\ UNCHANGED << rCatalog, shardTxns, log, commitIndex, shardTxnReqs, aborted, txnSnapshots, coordInfo, msgsPrepare,
                      msgsVoteCommit, ops, coordCommitVotes, catalog, msgsAbort, shardPreparedTxns, shardOps,
                      rtxn, rInCommit, rTxnReadTs, rParticipants, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF ShardTxnCoordinatorDecideCommit, varsRouter
<1>1. /\ coordInfo \in [Shard -> [TxId -> AgCInfo]]
      /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  BY DEF AgInv, AgTypeOK
<1>2. AgTypeOK'
  BY <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>3. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>4. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>5. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>6. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>7. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5 /\ AgK2 /\ AgK6)'
  <2>1. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4)'
    BY <1>0 DEF AgInv, AgR1, AgR2, AgR3, AgR4, AgRtr, AgStarted, AgShardsOf
  <2>2. AgR5'
    BY <1>0 DEF AgInv, AgR5, AgReqOK, AgRtr, AgPList
  <2>3. AgK2'
    BY <1>0 DEF AgInv, AgK2, AgRtr, AgPList, AgStarted
  <2>4. AgK6'
    BY <1>0 DEF AgInv, AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted, AgShardsOf, AgOnePC, AgIsCE
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>8. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit' PROVE AgMsgOK(m)'
    BY AgK5EqP
  <2>1. CASE m \in msgsCommit
    <3>1. AgMsgOK(m) BY <2>1, AgK5Eq DEF AgInv
    <3>. QED BY <3>1, <1>0, AgMsgOKPres
  <2>2. CASE m \notin msgsCommit
    <3>1. PICK p \in Range(coordInfo[s][tid].participants) : m = [shard |-> p, tid |-> tid, commitTs |-> cts]
      BY <2>2, <1>0
    <3>2. coordInfo[s][tid].committing
      <4>. SUFFICES ASSUME ~coordInfo[s][tid].committing PROVE FALSE
        OBVIOUS
      <4>1. votes = {} /\ coordInfo[s][tid].participants = <<s>>
        BY <1>0 DEF AgInv, AgK1
      <4>2. Range(coordInfo[s][tid].participants) = {s}
        BY <4>1 DEF Range
      <4>3. {v[1] : v \in votes} = {}
        BY <4>1
      <4>. QED BY <4>2, <4>3, <1>0
    <3>3. PICK r \in Router : AgRtr(r, tid) /\ rInCommit[r][tid] /\ coordInfo[s][tid].participants = AgPList(rParticipants[r][tid])
      BY <3>2 DEF AgInv, AgK2
    <3>. DEFINE rp == rParticipants[r][tid]
    <3>4. Range(coordInfo[s][tid].participants) = AgShardsOf(rp)
      BY <3>3 DEF Range, AgPList, AgShardsOf
    <3>5. \A v \in votes : AgStarted(v[1], tid) /\ txnSnapshots[v[1]][tid].prepared /\ v[2] = txnSnapshots[v[1]][tid].prepareTs
      BY DEF AgInv, AgK4
    <3>6. AgAllPrep(rp, tid)
      BY <3>4, <3>5, <1>0 DEF AgAllPrep
    <3>7. {v[2] : v \in votes} = {txnSnapshots[pp][tid].prepareTs : pp \in AgShardsOf(rp)}
      BY <3>4, <3>5, <1>0
    <3>8. cts = AgTwoPCTs(rp, tid)
      BY <3>7 DEF AgTwoPCTs
    <3>9. cts \in Nat
      <4>1. IsFiniteSet(AgShardsOf(rp))
        <5>1. IsFiniteSet(DOMAIN rp)
          <6>1. rp \in Seq(Shard \X SUBSET {"read", "write"}) BY <1>1
          <6>2. DOMAIN rp = 1..Len(rp) BY <6>1
          <6>3. Len(rp) \in Nat BY <6>1
          <6>. QED BY <6>2, <6>3, AgFinInterval
        <5>. QED BY TL!Isa, <5>1, AgFinImage DEF AgShardsOf
      <4>2. IsFiniteSet({txnSnapshots[pp][tid].prepareTs : pp \in AgShardsOf(rp)})
        BY TL!Isa, <4>1, AgFinImage
      <4>3. {txnSnapshots[pp][tid].prepareTs : pp \in AgShardsOf(rp)} \subseteq Nat
        <5>1. \A pp \in AgShardsOf(rp) : txnSnapshots[pp][tid] \in AgSRec
          <6>0. rp \in Seq(Shard \X SUBSET {"read", "write"}) BY <1>1
          <6>0a. AgShardsOf(rp) \subseteq Shard BY <6>0 DEF AgShardsOf
          <6>1. \A pp \in AgShardsOf(rp) : AgStarted(pp, tid) /\ pp \in Shard
            BY <3>6, <6>0a DEF AgAllPrep
          <6>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
            BY DEF AgInv, AgTypeOK
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>1 DEF AgSRec
      <4>4. {txnSnapshots[pp][tid].prepareTs : pp \in AgShardsOf(rp)} # {}
        BY <3>1, <3>4
      <4>. QED BY <4>2, <4>3, <4>4, <3>8, AgUMaxProp DEF AgTwoPCTs
    <3>10. p \in Shard
      BY <3>1, <1>1 DEF AgCInfo, Range
    <3>11. AgMsgOK(m)
      BY <3>1, <3>3, <3>4, <3>6, <3>8, <3>9, <3>10 DEF AgMsgOK
    <3>. QED BY <3>11, <1>0, AgMsgOKPres
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF AgInv

\* ---- from S7a ----

LEMMA AgMsgOKPres2 ==
  ASSUME NEW m, AgMsgOK(m),
         UNCHANGED << rTxnReadTs, rParticipants >>,
         \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2],
         AgPrepStable(m.tid),
         rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  PROVE  AgMsgOK(m)'
<1>1. PICK r \in Router :
       /\ AgRtr(r, m.tid) /\ rInCommit[r][m.tid]
       /\ m.shard \in AgShardsOf(rParticipants[r][m.tid])
       /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r][m.tid])
          \/ /\ AgAllPrep(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs = AgTwoPCTs(rParticipants[r][m.tid], m.tid)
             /\ m.commitTs \in Nat
  BY DEF AgMsgOK
<1>2. m.shard \in Shard /\ m.tid \in TxId
  BY DEF AgMsgOK
<1>. DEFINE rp == rParticipants[r][m.tid]
<1>3. AgShardsOf(rp) \subseteq Shard
  BY <1>2 DEF AgShardsOf
<1>4. /\ AgRtr(r, m.tid)' /\ rInCommit'[r][m.tid]
      /\ AgShardsOf(rParticipants[r][m.tid])' = AgShardsOf(rp)
      /\ AgOnePC(rParticipants[r][m.tid])' = AgOnePC(rp)
  BY <1>1, <1>2 DEF AgRtr, AgShardsOf, AgOnePC
<1>5. AgAllPrep(rp, m.tid) =>
        /\ AgAllPrep(rParticipants[r][m.tid], m.tid)'
        /\ AgTwoPCTs(rParticipants[r][m.tid], m.tid)' = AgTwoPCTs(rp, m.tid)
  <2>. SUFFICES ASSUME AgAllPrep(rp, m.tid)
               PROVE /\ AgAllPrep(rParticipants[r][m.tid], m.tid)'
                     /\ AgTwoPCTs(rParticipants[r][m.tid], m.tid)' = AgTwoPCTs(rp, m.tid)
    OBVIOUS
  <2>1. \A p \in AgShardsOf(rp) : AgStarted(p, m.tid) /\ txnSnapshots[p][m.tid].prepared
    BY DEF AgAllPrep
  <2>2. \A p \in AgShardsOf(rp) :
          /\ AgStarted(p, m.tid)' /\ txnSnapshots'[p][m.tid].prepared
          /\ txnSnapshots'[p][m.tid].prepareTs = txnSnapshots[p][m.tid].prepareTs
    BY <2>1, <1>3 DEF AgPrepStable
  <2>3. AgAllPrep(rParticipants[r][m.tid], m.tid)'
    BY <2>2 DEF AgAllPrep, AgShardsOf
  <2>4. {txnSnapshots'[p][m.tid].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][m.tid].prepareTs : p \in AgShardsOf(rp)}
    BY <2>2
  <2>5. AgTwoPCTs(rParticipants[r][m.tid], m.tid)' = AgTwoPCTs(rp, m.tid)
    BY <2>4 DEF AgTwoPCTs, AgShardsOf
  <2>. QED BY <2>3, <2>5
<1>. QED BY <1>1, <1>2, <1>4, <1>5 DEF AgMsgOK

LEMMA AgK6Eq == AgK6 <=> \A s \in Shard : \A i \in DOMAIN log[s] : AgCEOKi(s, i)
  BY DEF AgK6, AgCEOKi

LEMMA AgK6EqP == AgK6' <=> \A s \in Shard : \A i \in DOMAIN log'[s] : AgCEOKi(s, i)'
  BY DEF AgK6, AgCEOKi

LEMMA AgCEOKPres ==
  ASSUME NEW s \in Shard, NEW i, NEW tt \in TxId, AgCEOKi(s, i),
         log'[s][i] = log[s][i],
         AgIsCE(log[s][i]) => log[s][i].tid = tt,
         UNCHANGED << rTxnReadTs, rParticipants >>,
         \A r2 \in Router, t2 \in TxId : rInCommit[r2][t2] => rInCommit'[r2][t2],
         AgPrepStable(tt),
         txnSnapshots'[s][tt].prepared = txnSnapshots[s][tt].prepared,
         rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  PROVE  AgCEOKi(s, i)'
<1>. SUFFICES ASSUME AgIsCE(log[s][i])
             PROVE AgCEOKi(s, i)'
  BY DEF AgCEOKi, AgIsCE
<1>1. log[s][i].tid = tt
  OBVIOUS
<1>2. PICK r \in Router :
       /\ AgRtr(r, tt) /\ rInCommit[r][tt]
       /\ IF txnSnapshots[s][tt].prepared
          THEN /\ AgAllPrep(rParticipants[r][tt], tt)
               /\ log[s][i].ts = AgTwoPCTs(rParticipants[r][tt], tt)
          ELSE AgOnePC(rParticipants[r][tt])
  BY <1>1 DEF AgCEOKi
<1>. DEFINE rp == rParticipants[r][tt]
<1>3. AgShardsOf(rp) \subseteq Shard
  BY DEF AgShardsOf
<1>4. /\ AgRtr(r, tt)' /\ rInCommit'[r][tt]
      /\ AgOnePC(rParticipants[r][tt])' = AgOnePC(rp)
  BY <1>2 DEF AgRtr, AgOnePC
<1>5. AgAllPrep(rp, tt) =>
        /\ AgAllPrep(rParticipants[r][tt], tt)'
        /\ AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
  <2>. SUFFICES ASSUME AgAllPrep(rp, tt)
               PROVE /\ AgAllPrep(rParticipants[r][tt], tt)'
                     /\ AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
    OBVIOUS
  <2>1. \A p \in AgShardsOf(rp) : AgStarted(p, tt) /\ txnSnapshots[p][tt].prepared
    BY DEF AgAllPrep
  <2>2. \A p \in AgShardsOf(rp) :
          /\ AgStarted(p, tt)' /\ txnSnapshots'[p][tt].prepared
          /\ txnSnapshots'[p][tt].prepareTs = txnSnapshots[p][tt].prepareTs
    BY <2>1, <1>3 DEF AgPrepStable
  <2>3. AgAllPrep(rParticipants[r][tt], tt)'
    BY <2>2 DEF AgAllPrep, AgShardsOf
  <2>4. {txnSnapshots'[p][tt].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][tt].prepareTs : p \in AgShardsOf(rp)}
    BY <2>2
  <2>5. AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
    BY <2>4 DEF AgTwoPCTs, AgShardsOf
  <2>. QED BY <2>3, <2>5
<1>6. \E r2 \in Router :
       /\ AgRtr(r2, tt)' /\ rInCommit'[r2][tt]
       /\ IF txnSnapshots'[s][tt].prepared
          THEN /\ AgAllPrep(rParticipants[r2][tt], tt)'
               /\ log[s][i].ts = AgTwoPCTs(rParticipants[r2][tt], tt)'
          ELSE AgOnePC(rParticipants[r2][tt])'
  BY <1>2, <1>4, <1>5
<1>. QED BY <1>6, <1>1 DEF AgCEOKi, AgIsCE

\* ---- from S7b ----

LEMMA AgSRMax ==
  ASSUME NEW s \in Shard, NEW k, NEW r, log[s] \in Seq(AgLE), AgSRSet(s, k, r) # {}
  PROVE  /\ AgMax(AgSRSet(s, k, r)) \in AgSRSet(s, k, r)
         /\ \A j \in AgSRSet(s, k, r) : j <= AgMax(AgSRSet(s, k, r))
<1>1. AgSRSet(s, k, r) \subseteq 1..Len(log[s])
  BY DEF AgSRSet
<1>2. IsFiniteSet(AgSRSet(s, k, r))
  BY <1>1, AgFinInterval, AgFinSub
<1>3. AgSRSet(s, k, r) \subseteq Nat
  BY <1>1
<1>. QED BY <1>2, <1>3, AgMaxProp

LEMMA AgSRVType ==
  ASSUME NEW s \in Shard, NEW k, NEW r, log[s] \in Seq(AgLE), AgS10
  PROVE  AgSRV(s, k, r) \in AgVals
<1>1. CASE AgSRSet(s, k, r) = {}
  BY <1>1 DEF AgSRV, AgVals
<1>2. CASE AgSRSet(s, k, r) # {}
  <2>. DEFINE i0 == AgMax(AgSRSet(s, k, r))
  <2>1. i0 \in AgSRSet(s, k, r)
    BY <1>2, AgSRMax
  <2>2. i0 \in DOMAIN log[s] /\ AgIsCE(log[s][i0]) /\ k \in DOMAIN log[s][i0].data
    BY <2>1 DEF AgSRSet
  <2>3. log[s][i0].data[k] = log[s][i0].tid
    BY <2>2 DEF AgS10
  <2>4. log[s][i0].tid \in TxId
    <3>1. log[s][i0] \in AgLE BY <2>2
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>. QED BY <1>2, <2>3, <2>4 DEF AgSRV, AgVals
<1>. QED BY <1>1, <1>2

LEMMA AgStepStart ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnStart(s, tid)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ coordInfo \in [Shard -> [TxId -> AgCInfo]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardTxns \in [Shard -> SUBSET TxId]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. PICK q : shardTxnReqs[s][tid] = <<q>>
  <2>1. shardTxnReqs[s][tid] # <<>> BY DEF ShardTxnStart
  <2>. QED BY <2>1, <1>1 DEF AgReqSeqs
<1>3. /\ Head(shardTxnReqs[s][tid]) = q
      /\ q.op \in {"read", "write"}
      /\ tid \notin shardTxns[s]
      /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \union {tid}]
      /\ coordInfo' = [coordInfo EXCEPT ![s][tid] = [self |-> q.coord, participants |-> <<s>>, committing |-> FALSE]]
      /\ Storage(s)!StartTransaction(s, tid, q.readTs, q.rc, IgnorePrepareBlocking)
      /\ UNCHANGED << rCatalog, shardTxnReqs, aborted, log, commitIndex, ops, msgsPrepare, msgsVoteCommit,
                      coordCommitVotes, catalog, msgsAbort, msgsCommit, shardPreparedTxns, shardOps,
                      rtxn, rInCommit, rTxnReadTs, rParticipants >>
  BY <1>2 DEF ShardTxnStart, varsRouter
<1>4. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, q)
  <2>1. shardTxnReqs[s][tid][1] = q BY <1>2
  <2>. QED BY <1>2, <2>1 DEF AgInv, AgR5
<1>5. /\ q \in AgReqRW /\ q.shard = s /\ catalog[q.k] = s /\ q.readTs = rTxnReadTs[r][tid]
      /\ \E j \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][j][1] = s /\ q.op \in rParticipants[r][tid][j][2]
  <2>1. q \notin AgReqCC BY <1>3 DEF AgReqCC
  <2>. QED BY <1>4, <2>1 DEF AgReqOK
<1>6. q.readTs \in Nat /\ q.rc = "snapshot" /\ q.coord \in BOOLEAN
  BY <1>5 DEF AgReqRW
<1>7. /\ ~txnSnapshots[s][tid].active /\ ~txnSnapshots[s][tid].committed /\ ~txnSnapshots[s][tid].aborted
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid] = Storage(s)!SnapshotKV(s, q.readTs, q.rc, IgnorePrepareBlocking)]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
  BY <1>3 DEF Storage!StartTransaction, Storage!ActiveTransactions
<1>8. ~AgStarted(s, tid)
  BY <1>7 DEF AgStarted
<1>9. PICK nr : nr = [ts |-> q.readTs, data |-> [k \in Keys |-> AgSRV(s, k, q.readTs)], prepared |-> FALSE,
                      prepareTs |-> 0, aborted |-> FALSE, committed |-> FALSE, readSet |-> {}, writeSet |-> {},
                      active |-> TRUE, ignorePrepare |-> "false"]
  OBVIOUS
<1>10. txnSnapshots' = [txnSnapshots EXCEPT ![s][tid] = nr]
  <2>1. Storage(s)!SnapshotKV(s, q.readTs, q.rc, IgnorePrepareBlocking) = nr
    BY <1>6, <1>9, AgSRVEq DEF Storage!SnapshotKV
  <2>. QED BY <2>1, <1>7
<1>11. nr \in AgSRec
  <2>1. \A k \in Keys : AgSRV(s, k, q.readTs) \in AgVals
    BY <1>1, AgSRVType DEF AgInv
  <2>. QED BY <2>1, <1>6, <1>9 DEF AgSRec
<1>12. /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
       /\ txnSnapshots'[s][tid] = nr
  BY <1>10, <1>1
<1>13. /\ nr.active /\ ~nr.committed /\ ~nr.aborted /\ ~nr.prepared /\ nr.writeSet = {} /\ nr.ts = q.readTs
       /\ \A k \in Keys : nr.data[k] = AgSRV(s, k, q.readTs)
  BY <1>9
<1>14. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].committed <=> txnSnapshots[s2][t2].committed
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId
               PROVE txnSnapshots'[s2][t2].committed <=> txnSnapshots[s2][t2].committed
    OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>12, <1>13, <1>7
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>12
  <2>. QED BY <2>1, <2>2
<1>15. \A s2 \in Shard : \A i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) => (s2 # s \/ log[s2][i].tid # tid)
  BY <1>7 DEF AgInv, AgS4
<1>15b. \A s2 \in Shard : \A i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) =>
          txnSnapshots'[s2][log[s2][i].tid] = txnSnapshots[s2][log[s2][i].tid]
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
               PROVE txnSnapshots'[s2][log[s2][i].tid] = txnSnapshots[s2][log[s2][i].tid]
    OBVIOUS
  <2>1. log[s2][i].tid \in TxId
    <3>1. log[s2][i] \in AgLE BY <1>1
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>2. s2 # s \/ log[s2][i].tid # tid BY <1>15
  <2>. QED BY <2>1, <2>2, <1>12
<1>16. shardOps[s][tid] = <<>>
  BY <1>7 DEF AgInv, AgO1
<1>17. ~coordInfo[s][tid].committing /\ coordCommitVotes[s][tid] = {}
  BY <1>8 DEF AgInv, AgK1, AgK2
<1>18. \A t2 \in TxId : AgPrepStable(t2)
  BY <1>12, <1>8 DEF AgPrepStable, AgStarted
\* ---------------- typing
<1>20. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>10, <1>11, <1>1
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>12, <1>11, <1>1 DEF AgStarted
  <2>3. shardTxns' \in [Shard -> SUBSET TxId]
    BY <1>3, <1>1
  <2>4. coordInfo' \in [Shard -> [TxId -> AgCInfo]]
    BY TL!SMTT("r30"), <1>3, <1>6, <1>1 DEF AgCInfo
  <2>5. txnStatus' \in [Shard -> [TxId -> AgStatus]]
    BY <1>7, <1>1 DEF Storage!STATUS_OK, AgStatus
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>3 DEF AgInv, AgTypeOK
\* ---------------- storage invariants
<1>21. AgS1' /\ AgS2'
  <2>1. AgS1'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE shardTxns'[s2] = {t \in TxId : txnSnapshots'[s2][t].active}
      BY DEF AgS1
    <3>1. shardTxns[s2] = {t \in TxId : txnSnapshots[s2][t].active} BY DEF AgInv, AgS1
    <3>. QED BY <3>1, <1>3, <1>12, <1>13, <1>1
  <2>2. AgS2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE IsFiniteSet(shardTxns'[s2])
      BY DEF AgS2
    <3>1. IsFiniteSet(shardTxns[s2]) BY DEF AgInv, AgS2
    <3>2. IsFiniteSet(shardTxns[s2] \cup {tid}) BY <3>1, AgFinAdd
    <3>. QED BY <3>1, <3>2, <1>3, <1>1
  <2>. QED BY <2>1, <2>2
<1>22. (AgS3 /\ AgS4 /\ AgS5 /\ AgS6)'
  <2>1. AgS3' BY <1>12, <1>13 DEF AgInv, AgS3
  <2>2. AgS4'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
                 PROVE txnSnapshots'[s2][log[s2][i].tid].committed
      BY <1>3 DEF AgS4
    <3>1. txnSnapshots[s2][log[s2][i].tid].committed BY DEF AgInv, AgS4
    <3>. QED BY <3>1, <1>15b
  <2>3. AgS5'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE \E i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) /\ log[s2][i].tid = t2
      BY <1>3 DEF AgS5
    <3>1. txnSnapshots[s2][t2].committed BY <1>14
    <3>. QED BY <3>1 DEF AgInv, AgS5
  <2>4. AgS6' BY <1>3 DEF AgInv, AgS6
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>23. (AgS7 /\ AgS8 /\ AgS9 /\ AgS10)'
  <2>1. AgS7' BY <1>12, <1>13, <1>3 DEF AgInv, AgS7, AgStarted
  <2>2. AgS8' BY <1>15b, <1>3 DEF AgInv, AgS8
  <2>3. AgS9' BY <1>12, <1>13 DEF AgInv, AgS9, AgStarted
  <2>4. AgS10' BY <1>15b, <1>3 DEF AgInv, AgS10
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>24. (AgS11 /\ AgS12 /\ AgS13 /\ AgS14)'
  <2>1. AgS11' BY <1>12, <1>13 DEF AgInv, AgS11, AgStarted
  <2>2. AgS12' BY <1>12, <1>13 DEF AgInv, AgS12
  <2>3. AgS13' BY <1>12, <1>13, <1>3 DEF AgInv, AgS13
  <2>4. AgS14' BY <1>15b, <1>3 DEF AgInv, AgS14
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>25. AgS15'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, k)'
               PROVE txnSnapshots'[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots'[s2][t2].ts)
    BY TL!Isa, <1>3 DEF AgS15, AgSRV, AgSRSet, AgIsCE
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>12, <1>13
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>2, <1>12
    <3>2. AgTrig(s2, t2, k)' = AgTrig(s2, t2, k) BY <3>1, <1>3 DEF AgTrig
    <3>. QED BY <3>1, <3>2 DEF AgInv, AgS15
  <2>. QED BY <2>1, <2>2
\* ---------------- shard-op invariants
<1>26. (AgO1 /\ AgO2 /\ AgO3)'
  <2>1. AgO1' BY <1>12, <1>13, <1>3 DEF AgInv, AgO1
  <2>2. AgO2' BY <1>3 DEF AgInv, AgO2
  <2>3. AgO3'
    <3>1. AgWK(<<>>) = {} BY DEF AgWK
    <3>. QED BY <3>1, <1>16, <1>12, <1>13, <1>3 DEF AgInv, AgO3, AgStarted
  <2>. QED BY <2>1, <2>2, <2>3
<1>27. AgO4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                      NEW i \in DOMAIN shardOps[s2][t2], shardOps[s2][t2][i].op = "read"
               PROVE shardOps[s2][t2][i].value =
                       IF \E j \in 1..(i-1) : shardOps[s2][t2][j].op = "write" /\ shardOps[s2][t2][j].key = shardOps[s2][t2][i].key
                       THEN t2 ELSE AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots'[s2][t2].ts)
    BY TL!Isa, <1>3 DEF AgO4, AgSRV, AgSRSet, AgIsCE
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>16
  <2>2. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>1, <1>12
  <2>. QED BY <2>2 DEF AgInv, AgO4
<1>28. AgO5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW k \in Keys, t # t2,
                      \E i \in DOMAIN shardOps[s2][t] : shardOps[s2][t][i].op = "read" /\ shardOps[s2][t][i].key = k,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, k \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY <1>3 DEF AgO5
  <2>1. ~(s2 = s /\ t = tid) BY <1>16
  <2>2. ~(s2 = s /\ t2 = tid) BY <1>12, <1>13
  <2>. QED BY <2>1, <2>2, <1>12 DEF AgInv, AgO5
\* ---------------- committed-op invariants
<1>29. (AgC1 /\ AgC2 /\ AgC4)'
  <2>1. AgC1'
    <3>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                       /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                       /\ (ops[t][i].op = "write" => ops[t][i].value = t)
      BY <1>3 DEF AgC1
    <3>1. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
      <4>2. catalog \in [Keys -> Shard] BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <4>2 DEF AgOpT
    <3>. QED BY <3>1, <1>14 DEF AgInv, AgC1
  <2>2. AgC2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE \A j \in DOMAIN shardOps[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps[s2][t2][j]
      BY <1>3 DEF AgC2
    <3>. QED BY <1>14 DEF AgInv, AgC2
  <2>3. AgC4' BY TL!Zenon, <1>3 DEF AgInv, AgC4
  <2>. QED BY <2>1, <2>2, <2>3
<1>30. AgC3'
  <2>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
               PROVE ops[t][i].value =
                       IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                       THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots'[catalog[ops[t][i].key]][t].ts)
    BY TL!Isa, <1>3 DEF AgC3, AgSRV, AgSRSet, AgIsCE
  <2>1. txnSnapshots[catalog[ops[t][i].key]][t].committed BY DEF AgInv, AgC1
  <2>2. ~(catalog[ops[t][i].key] = s /\ t = tid) BY <2>1, <1>7
  <2>3. catalog[ops[t][i].key] \in Shard
    <3>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
    <3>2. catalog \in [Keys -> Shard] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1, <3>2 DEF AgOpT
  <2>4. txnSnapshots'[catalog[ops[t][i].key]][t] = txnSnapshots[catalog[ops[t][i].key]][t] BY <2>2, <2>3, <1>12
  <2>. QED BY <2>4 DEF AgInv, AgC3
\* ---------------- router invariants
<1>31. (AgR1 /\ AgR2 /\ AgR5)'
  BY <1>3 DEF AgInv, AgR1, AgR2, AgR5, AgRtr, AgReqOK, AgPList
<1>32. AgR3'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)'
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)
                                        /\ s2 \in AgShardsOf(rParticipants[r2][t2])
                                        /\ txnSnapshots'[s2][t2].ts = rTxnReadTs[r2][t2]
    BY <1>3 DEF AgR3, AgRtr, AgShardsOf
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. s \in AgShardsOf(rParticipants[r][tid]) BY <1>5 DEF AgShardsOf
    <3>. QED BY <2>1, <3>1, <1>4, <1>5, <1>12, <1>13
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>2, <1>12
    <3>2. AgStarted(s2, t2) BY <3>1 DEF AgStarted
    <3>. QED BY <3>1, <3>2 DEF AgInv, AgR3
  <2>. QED BY <2>1, <2>2
<1>33. AgR4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', txnSnapshots'[s2][t2].writeSet # {}
               PROVE \E r2 \in Router : /\ AgRtr(r2, t2)
                                        /\ \E i \in DOMAIN rParticipants[r2][t2] :
                                             rParticipants[r2][t2][i][1] = s2 /\ "write" \in rParticipants[r2][t2][i][2]
    BY <1>3 DEF AgR4, AgRtr
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>12, <1>13
  <2>2. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>1, <1>12
  <2>3. AgStarted(s2, t2) BY <2>2 DEF AgStarted
  <2>. QED BY <2>2, <2>3 DEF AgInv, AgR4
\* ---------------- coordinator invariants
<1>34. AgK1'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~coordInfo'[s2][t2].committing
               PROVE coordCommitVotes[s2][t2] = {} /\ (coordInfo'[s2][t2].self => coordInfo'[s2][t2].participants = <<s2>>)
    BY <1>3 DEF AgK1
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>3, <1>17, <1>1
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. coordInfo'[s2][t2] = coordInfo[s2][t2] BY <2>2, <1>3, <1>1
    <3>. QED BY <3>1 DEF AgInv, AgK1
  <2>. QED BY <2>1, <2>2
<1>35. AgK2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, coordInfo'[s2][t2].committing
               PROVE /\ AgStarted(s2, t2)'
                     /\ \E r2 \in Router : AgRtr(r2, t2) /\ rInCommit[r2][t2] /\ coordInfo'[s2][t2].participants = AgPList(rParticipants[r2][t2])
    BY <1>3 DEF AgK2, AgRtr, AgPList
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>3, <1>1
  <2>2. coordInfo'[s2][t2] = coordInfo[s2][t2] /\ txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
    BY <2>1, <1>3, <1>1, <1>12
  <2>. QED BY <2>2 DEF AgInv, AgK2, AgStarted
<1>36. AgK3'
  <2>. SUFFICES ASSUME NEW m \in msgsVoteCommit
               PROVE /\ m.shard \in Shard /\ m.tid \in TxId
                     /\ AgStarted(m.shard, m.tid)' /\ txnSnapshots'[m.shard][m.tid].prepared
                     /\ m.prepareTs = txnSnapshots'[m.shard][m.tid].prepareTs
    BY <1>3 DEF AgK3
  <2>1. m.shard \in Shard /\ m.tid \in TxId /\ AgStarted(m.shard, m.tid) BY DEF AgInv, AgK3
  <2>2. ~(m.shard = s /\ m.tid = tid) BY <2>1, <1>8
  <2>3. txnSnapshots'[m.shard][m.tid] = txnSnapshots[m.shard][m.tid] BY <2>1, <2>2, <1>12
  <2>. QED BY <2>1, <2>3 DEF AgInv, AgK3, AgStarted
<1>37. AgK4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW v \in coordCommitVotes[s2][t2]
               PROVE AgStarted(v[1], t2)' /\ txnSnapshots'[v[1]][t2].prepared /\ v[2] = txnSnapshots'[v[1]][t2].prepareTs
    BY <1>3 DEF AgK4
  <2>1. AgStarted(v[1], t2) /\ txnSnapshots[v[1]][t2].prepared /\ v[2] = txnSnapshots[v[1]][t2].prepareTs
    BY DEF AgInv, AgK4
  <2>2. v[1] \in Shard
    <3>1. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1
  <2>3. ~(v[1] = s /\ t2 = tid) BY <2>1, <1>8
  <2>4. txnSnapshots'[v[1]][t2] = txnSnapshots[v[1]][t2] BY <2>2, <2>3, <1>12
  <2>. QED BY <2>1, <2>4 DEF AgStarted
<1>38. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit PROVE AgMsgOK(m)'
    BY <1>3, AgK5EqP
  <2>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
  <2>2. m.tid \in TxId BY <2>1 DEF AgMsgOK
  <2>. QED BY <2>1, <2>2, <1>18, <1>3, <1>1, AgMsgOKPres2
<1>39. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2] PROVE AgCEOKi(s2, i)'
    BY <1>3, AgK6EqP
  <2>1. AgCEOKi(s2, i) BY AgK6Eq DEF AgInv
  <2>2. log[s2][i].tid \in TxId
    <3>1. log[s2][i] \in AgLE BY <1>1
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>3. AgIsCE(log[s2][i]) => txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
    BY <1>15, <1>12, <2>2
  <2>4. CASE AgIsCE(log[s2][i])
    BY <2>1, <2>2, <2>3, <2>4, <1>18, <1>3, <1>1, AgCEOKPres
  <2>5. CASE ~AgIsCE(log[s2][i])
    BY <2>5, <1>3 DEF AgCEOKi, AgIsCE
  <2>. QED BY <2>4, <2>5
<1>. QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31,
            <1>32, <1>33, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39 DEF AgInv

AgFldEq(s2, t2) ==
  /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
  /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
  /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
  /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
  /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
  /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
  /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet

LEMMA AgFrameSFld ==
  ASSUME AgInv, UNCHANGED << log, shardTxns >>,
         \A s2 \in Shard, t2 \in TxId : AgFldEq(s2, t2)
  PROVE  (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
          /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
<1>0. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' = AgStarted(s2, t2)
  BY DEF AgFldEq, AgStarted
<1>1. (AgS1 /\ AgS2 /\ AgS3)'
  BY DEF AgInv, AgS1, AgS2, AgS3, AgFldEq
<1>2. (AgS4 /\ AgS5 /\ AgS6 /\ AgS7)'
  <2>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
    <3>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>. QED BY <1>0, <2>0 DEF AgInv, AgS4, AgS5, AgS6, AgS7, AgFldEq
<1>3. (AgS8 /\ AgS9 /\ AgS10 /\ AgS11)'
  <2>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
    <3>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>. QED BY <1>0, <2>0 DEF AgInv, AgS8, AgS9, AgS10, AgS11, AgFldEq
<1>4. (AgS12 /\ AgS13 /\ AgS14)'
  <2>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
    <3>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>. QED BY <2>0 DEF AgInv, AgS12, AgS13, AgS14, AgFldEq
<1>5. AgS15'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, k)'
               PROVE txnSnapshots'[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots'[s2][t2].ts)
    BY DEF AgS15, AgSRV, AgSRSet, AgIsCE
  <2>1. AgTrig(s2, t2, k)' = AgTrig(s2, t2, k)
    BY DEF AgTrig, AgFldEq
  <2>. QED BY <2>1 DEF AgInv, AgS15, AgFldEq
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA AgAppendFacts ==
  ASSUME NEW X, NEW sq \in Seq(X), NEW e \in X
  PROVE  /\ Append(sq, e) \in Seq(X)
         /\ Len(sq) \in Nat
         /\ DOMAIN sq = 1..Len(sq)
         /\ Len(Append(sq, e)) = Len(sq) + 1
         /\ DOMAIN Append(sq, e) = 1..(Len(sq) + 1)
         /\ \A j \in 1..Len(sq) : Append(sq, e)[j] = sq[j]
         /\ Append(sq, e)[Len(sq) + 1] = e
         /\ sq \o <<e>> = Append(sq, e)
<1>1. Append(sq, e) \in Seq(X) /\ Len(sq) \in Nat /\ DOMAIN sq = 1..Len(sq)
  OBVIOUS
<1>2. Len(Append(sq, e)) = Len(sq) + 1 /\ DOMAIN Append(sq, e) = 1..(Len(sq) + 1)
  OBVIOUS
<1>3. \A j \in 1..Len(sq) : Append(sq, e)[j] = sq[j]
  OBVIOUS
<1>4. Append(sq, e)[Len(sq) + 1] = e
  OBVIOUS
<1>5. sq \o <<e>> = Append(sq, e)
  <2>1. <<e>> \in Seq(X) OBVIOUS
  <2>2. sq \o <<e>> \in Seq(X) /\ Len(sq \o <<e>>) = Len(sq) + 1 BY <2>1
  <2>3. \A j \in 1..(Len(sq) + 1) : (sq \o <<e>>)[j] = Append(sq, e)[j] BY <2>1, <1>3, <1>4
  <2>. QED BY <2>2, <2>3, <1>1, <1>2
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA AgWKAppend ==
  ASSUME NEW sq \in Seq(AgOpT), NEW e \in AgOpT
  PROVE  AgWK(Append(sq, e)) = IF e.op = "write" THEN AgWK(sq) \cup {e.key} ELSE AgWK(sq)
<1>1. /\ DOMAIN Append(sq, e) = 1..(Len(sq) + 1)
      /\ \A j \in 1..Len(sq) : Append(sq, e)[j] = sq[j]
      /\ Append(sq, e)[Len(sq) + 1] = e
      /\ DOMAIN sq = 1..Len(sq) /\ Len(sq) \in Nat
  BY AgAppendFacts
<1>2. {j \in DOMAIN Append(sq, e) : Append(sq, e)[j].op = "write"}
        = {j \in DOMAIN sq : sq[j].op = "write"} \cup (IF e.op = "write" THEN {Len(sq) + 1} ELSE {})
  BY <1>1
<1>. QED BY <1>1, <1>2 DEF AgWK

LEMMA AgStepRead ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys, NEW v \in TxId \cup {NoValue},
         ShardTxnRead(s, tid, k, v)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ catalog \in [Keys -> Shard]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. PICK q : shardTxnReqs[s][tid] = <<q>>
  <2>1. shardTxnReqs[s][tid] # <<>> BY DEF ShardTxnRead
  <2>. QED BY <2>1, <1>1 DEF AgReqSeqs
<1>. DEFINE rd == [op |-> "read", key |-> k, value |-> v]
<1>3. /\ tid \in shardTxns[s]
      /\ q.op = "read" /\ q.k = k
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = Append(shardOps[s][tid], rd)]
      /\ Storage(s)!TransactionRead(s, tid, k, v)
      /\ Storage(s)!TransactionPostOpStatus(s, tid) # Storage(s)!STATUS_PREPARE_CONFLICT
      /\ UNCHANGED << rCatalog, shardTxns, aborted, coordInfo, msgsPrepare, msgsVoteCommit, coordCommitVotes, catalog,
                      msgsAbort, msgsCommit, shardPreparedTxns, ops, rtxn, rInCommit, rTxnReadTs, rParticipants, log, commitIndex >>
  <2>1. Head(shardTxnReqs[s][tid]) = q /\ Tail(shardTxnReqs[s][tid]) = <<>> BY <1>2, AgSingleSeq
  <2>2. shardOps[s][tid] \o <<rOp(k, v)>> = Append(shardOps[s][tid], rd)
    <3>1. rOp(k, v) = rd BY DEF rOp, CC!r
    <3>2. rd \in AgOpT BY DEF AgOpT, AgVals
    <3>3. shardOps[s][tid] \in Seq(AgOpT) BY <1>1
    <3>. QED BY <3>1, <3>2, <3>3, AgAppendFacts
  <2>. QED BY <2>1, <2>2, <1>2 DEF ShardTxnRead, varsRouter
<1>4. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, q)
  <2>1. shardTxnReqs[s][tid][1] = q BY TL!SMTT("r30"), <1>2, AgSingleSeq
  <2>. QED BY <1>2, <2>1 DEF AgInv, AgR5
<1>5. catalog[k] = s
  <2>1. q \notin AgReqCC BY <1>3 DEF AgReqCC
  <2>. QED BY <1>4, <2>1, <1>3 DEF AgReqOK
<1>6. /\ txnSnapshots[s][tid].active
      /\ ~txnSnapshots[s][tid].prepared
      /\ ~txnSnapshots[s][tid].aborted
      /\ v = IF AgTrig(s, tid, k) THEN AgSRV(s, k, txnSnapshots[s][tid].ts) ELSE txnSnapshots[s][tid].data[k]
      /\ ~Storage(s)!PrepareConflict(s, tid, k) \/ txnSnapshots[s][tid]["ignorePrepare"] \in {"true", "force"}
      /\ \/ txnSnapshots' = txnSnapshots
         \/ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["readSet"] = @ \cup {k}]
      /\ \/ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
         \/ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_NOTFOUND]
  <2>1. txnStatus'[s][tid] # Storage(s)!STATUS_PREPARE_CONFLICT
    BY <1>3 DEF Storage!TransactionPostOpStatus
  <2>2. ~(txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_PREPARE_CONFLICT])
    BY <2>1, <1>1
  <2>. QED BY <1>3, <2>2, AgSRVEq DEF Storage!TransactionRead, Storage!ActiveTransactions, Storage!PreparedTransactions,
                                    Storage!TxnRead, AgTrig
<1>7. AgStarted(s, tid) /\ txnSnapshots[s][tid] \in AgSRec
  BY <1>6, <1>1 DEF AgStarted
<1>8. txnSnapshots[s][tid].ignorePrepare = "false" /\ txnSnapshots[s][tid].ts \in Nat
  BY <1>7 DEF AgSRec
<1>9. \A t2 \in TxId : t2 # tid /\ txnSnapshots[s][t2].active /\ txnSnapshots[s][t2].prepared
                       /\ k \in txnSnapshots[s][t2].writeSet
                       => txnSnapshots[s][t2].prepareTs > txnSnapshots[s][tid].ts
  <2>. SUFFICES ASSUME NEW t2 \in TxId, t2 # tid, txnSnapshots[s][t2].active, txnSnapshots[s][t2].prepared,
                      k \in txnSnapshots[s][t2].writeSet
               PROVE txnSnapshots[s][t2].prepareTs > txnSnapshots[s][tid].ts
    OBVIOUS
  <2>1. ~Storage(s)!PrepareConflict(s, tid, k) BY <1>6, <1>8
  <2>2. ~(txnSnapshots[s][t2].prepareTs <= txnSnapshots[s][tid].ts)
    BY <2>1 DEF Storage!PrepareConflict, Storage!ActiveTransactions, Storage!SnapshotUpdatedKeys
  <2>3. txnSnapshots[s][t2] \in AgSRec BY <1>1 DEF AgStarted
  <2>. QED BY <2>2, <2>3, <1>8 DEF AgSRec
<1>10. v = IF \E j \in DOMAIN shardOps[s][tid] : shardOps[s][tid][j].op = "write" /\ shardOps[s][tid][j].key = k
           THEN tid ELSE AgSRV(s, k, txnSnapshots[s][tid].ts)
  <2>1. txnSnapshots[s][tid].writeSet = AgWK(shardOps[s][tid])
    BY <1>6, <1>7 DEF AgInv, AgO3
  <2>2. (k \in txnSnapshots[s][tid].writeSet) <=>
          \E j \in DOMAIN shardOps[s][tid] : shardOps[s][tid][j].op = "write" /\ shardOps[s][tid][j].key = k
    BY <2>1 DEF AgWK
  <2>3. CASE k \in txnSnapshots[s][tid].writeSet
    <3>1. ~AgTrig(s, tid, k) BY <2>3 DEF AgTrig
    <3>2. txnSnapshots[s][tid].data[k] = tid BY <2>3, <1>7 DEF AgInv, AgS11
    <3>. QED BY <3>1, <3>2, <2>2, <2>3, <1>6
  <2>4. CASE k \notin txnSnapshots[s][tid].writeSet
    <3>1. ~AgTrig(s, tid, k) => txnSnapshots[s][tid].data[k] = AgSRV(s, k, txnSnapshots[s][tid].ts)
      BY <2>4, <1>6 DEF AgInv, AgS15
    <3>. QED BY <3>1, <2>2, <2>4, <1>6
  <2>. QED BY <2>3, <2>4
<1>11. /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
       /\ \A s2 \in Shard, t2 \in TxId : AgFldEq(s2, t2)
       /\ txnSnapshots'[s][tid] \in AgSRec
  <2>1. CASE txnSnapshots' = txnSnapshots
    BY <2>1, <1>7 DEF AgFldEq
  <2>2. CASE txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["readSet"] = @ \cup {k}]
    <3>1. txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["readSet"] = @ \cup {k}]
      BY <2>2, <1>1
    <3>2. txnSnapshots'[s][tid] \in AgSRec
      BY <3>1, <1>7 DEF AgSRec
    <3>3. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
      BY <2>2, <1>1
    <3>4. AgFldEq(s, tid)
      BY <3>1, <1>7 DEF AgFldEq, AgSRec
    <3>. QED BY <3>2, <3>3, <3>4 DEF AgFldEq
  <2>. QED BY <2>1, <2>2, <1>6
<1>12. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' = AgStarted(s2, t2)
  BY <1>11 DEF AgFldEq, AgStarted
<1>13. \A t2 \in TxId : AgPrepStable(t2)
  BY <1>11, <1>12 DEF AgPrepStable, AgFldEq
<1>14. shardOps'[s][tid] = Append(shardOps[s][tid], rd)
       /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2]
  BY <1>3, <1>1
<1>15. rd \in AgOpT
  BY DEF AgOpT, AgVals
<1>16. PICK sq : sq = shardOps[s][tid]
  OBVIOUS
<1>17. /\ sq \in Seq(AgOpT) /\ Len(sq) \in Nat /\ DOMAIN sq = 1..Len(sq)
       /\ shardOps'[s][tid] = Append(sq, rd)
       /\ DOMAIN shardOps'[s][tid] = 1..(Len(sq) + 1)
       /\ \A j \in 1..Len(sq) : shardOps'[s][tid][j] = sq[j]
       /\ shardOps'[s][tid][Len(sq) + 1] = rd
       /\ AgWK(shardOps'[s][tid]) = AgWK(sq)
  <2>1. sq \in Seq(AgOpT) BY <1>16, <1>1
  <2>2. AgWK(Append(sq, rd)) = AgWK(sq) BY <2>1, <1>15, AgWKAppend
  <2>. QED BY <2>1, <2>2, <1>14, <1>15, <1>16, AgAppendFacts
\* ---------------- typing
<1>20. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>11, <1>1, <1>6
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>11, <1>12, <1>1
  <2>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]]
    BY <1>3, <1>1, <1>15
  <2>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY TL!SMTT("r30"), <1>3, <1>1 DEF AgReqSeqs
  <2>5. txnStatus' \in [Shard -> [TxId -> AgStatus]]
    BY <1>6, <1>1 DEF Storage!STATUS_OK, Storage!STATUS_NOTFOUND, AgStatus
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>3 DEF AgInv, AgTypeOK
<1>21. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
        /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>3, <1>11, AgFrameSFld
\* ---------------- shard-op invariants
<1>22. AgO1'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].active, ~txnSnapshots'[s2][t2].committed
               PROVE shardOps'[s2][t2] = <<>>
    BY DEF AgO1
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>11, <1>6 DEF AgFldEq
  <2>. QED BY <2>1, <1>14, <1>11 DEF AgInv, AgO1, AgFldEq
<1>23. AgO2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW i \in DOMAIN shardOps'[s2][t2]
               PROVE catalog[shardOps'[s2][t2][i].key] = s2 /\ (shardOps'[s2][t2][i].op = "write" => shardOps'[s2][t2][i].value = t2)
    BY <1>3 DEF AgO2
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <2>1, <1>17
    <3>2. CASE i \in 1..Len(sq)
      <4>1. shardOps'[s2][t2][i] = sq[i] BY <3>2, <2>1, <1>17
      <4>2. \A j \in DOMAIN sq : catalog[sq[j].key] = s /\ (sq[j].op = "write" => sq[j].value = tid)
        BY <1>16 DEF AgInv, AgO2
      <4>. QED BY <4>1, <4>2, <3>2, <2>1, <1>17
    <3>3. CASE i = Len(sq) + 1
      <4>1. shardOps'[s2][t2][i] = rd BY <3>3, <2>1, <1>17
      <4>. QED BY <4>1, <1>5, <2>1
    <3>. QED BY <3>1, <3>2, <3>3
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>14 DEF AgInv, AgO2
  <2>. QED BY <2>1, <2>2
<1>24. AgO3'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', ~txnSnapshots'[s2][t2].aborted
               PROVE txnSnapshots'[s2][t2].writeSet = AgWK(shardOps'[s2][t2])
    BY DEF AgO3
  <2>1. AgStarted(s2, t2) /\ ~txnSnapshots[s2][t2].aborted BY <1>11, <1>12 DEF AgFldEq
  <2>2. txnSnapshots[s2][t2].writeSet = AgWK(shardOps[s2][t2]) BY <2>1 DEF AgInv, AgO3
  <2>3. AgWK(shardOps'[s2][t2]) = AgWK(shardOps[s2][t2])
    <3>1. CASE s2 = s /\ t2 = tid
      BY <3>1, <1>17, <1>16
    <3>2. CASE ~(s2 = s /\ t2 = tid)
      BY <3>2, <1>14
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>2, <2>3, <1>11 DEF AgFldEq
<1>25. AgO4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                      NEW i \in DOMAIN shardOps'[s2][t2], shardOps'[s2][t2][i].op = "read"
               PROVE shardOps'[s2][t2][i].value =
                       IF \E j \in 1..(i-1) : shardOps'[s2][t2][j].op = "write" /\ shardOps'[s2][t2][j].key = shardOps'[s2][t2][i].key
                       THEN t2 ELSE AgSRV(s2, shardOps'[s2][t2][i].key, txnSnapshots'[s2][t2].ts)
    BY TL!Isa, <1>3 DEF AgO4, AgSRV, AgSRSet, AgIsCE
  <2>0. ~txnSnapshots[s2][t2].aborted /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts BY <1>11 DEF AgFldEq
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <2>1, <1>17
    <3>2. \A j \in 1..(i-1) : j \in 1..Len(sq) /\ shardOps'[s2][t2][j] = sq[j]
      BY <3>1, <2>1, <1>17
    <3>3. CASE i \in 1..Len(sq)
      <4>1. shardOps'[s2][t2][i] = sq[i] BY <3>3, <2>1, <1>17
      <4>2. ~txnSnapshots[s][tid].aborted BY <1>6
      <4>3. sq[i].op = "read" =>
              sq[i].value = IF \E j \in 1..(i-1) : sq[j].op = "write" /\ sq[j].key = sq[i].key
                            THEN tid ELSE AgSRV(s, sq[i].key, txnSnapshots[s][tid].ts)
        BY <4>2, <3>3, <1>16, <1>17 DEF AgInv, AgO4
      <4>. QED BY <4>1, <4>3, <3>2, <2>0, <2>1
    <3>4. CASE i = Len(sq) + 1
      <4>1. shardOps'[s2][t2][i] = rd BY <3>4, <2>1, <1>17
      <4>2. (\E j \in 1..(i-1) : shardOps'[s2][t2][j].op = "write" /\ shardOps'[s2][t2][j].key = k)
              <=> (\E j \in DOMAIN shardOps[s][tid] : shardOps[s][tid][j].op = "write" /\ shardOps[s][tid][j].key = k)
        BY <3>4, <3>2, <1>16, <1>17
      <4>. QED BY <4>1, <4>2, <1>10, <2>0, <2>1
    <3>. QED BY <3>1, <3>3, <3>4
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <2>0, <1>14 DEF AgInv, AgO4
  <2>. QED BY <2>1, <2>2
<1>26. AgO5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      NEW i \in DOMAIN shardOps'[s2][t], shardOps'[s2][t][i].op = "read", shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>0. /\ txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
        /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
        /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>11 DEF AgFldEq
  <2>1. CASE s2 = s /\ t = tid /\ i = Len(sq) + 1
    <3>1. shardOps'[s2][t][i] = rd BY <2>1, <1>17
    <3>2. kk = k BY <3>1
    <3>. QED BY <3>2, <2>0, <2>1, <1>9
  <2>2. CASE ~(s2 = s /\ t = tid /\ i = Len(sq) + 1)
    <3>1. i \in DOMAIN shardOps[s2][t] /\ shardOps'[s2][t][i] = shardOps[s2][t][i]
      <4>1. CASE s2 = s /\ t = tid
        <5>1. i \in 1..Len(sq) BY <4>1, <2>2, <1>17
        <5>. QED BY <5>1, <4>1, <1>16, <1>17
      <4>2. CASE ~(s2 = s /\ t = tid)
        BY <4>2, <1>14
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <2>0 DEF AgInv, AgO5
  <2>. QED BY <2>1, <2>2
\* ---------------- committed-op invariants
<1>27. AgC1'
  <2>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
               PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                     /\ \E j \in DOMAIN shardOps'[catalog[ops[t][i].key]][t] : shardOps'[catalog[ops[t][i].key]][t][j] = ops[t][i]
                     /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY <1>3 DEF AgC1
  <2>1. catalog[ops[t][i].key] \in Shard
    <3>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1, <1>1 DEF AgOpT
  <2>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
        /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
        /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY DEF AgInv, AgC1
  <2>3. ~(catalog[ops[t][i].key] = s /\ t = tid) BY <2>2, <1>6 DEF AgInv, AgS3
  <2>. QED BY <2>1, <2>2, <2>3, <1>11, <1>14 DEF AgFldEq
<1>28. AgC2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps'[s2][t2][j]
    BY <1>3 DEF AgC2
  <2>1. txnSnapshots[s2][t2].committed BY <1>11 DEF AgFldEq
  <2>2. ~(s2 = s /\ t2 = tid) BY <2>1, <1>6 DEF AgInv, AgS3
  <2>. QED BY <2>1, <2>2, <1>14 DEF AgInv, AgC2
<1>29. (AgC3 /\ AgC4)'
  <2>1. AgC3'
    <3>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
                 PROVE ops[t][i].value =
                         IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                         THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots'[catalog[ops[t][i].key]][t].ts)
      BY TL!SMTT("r30"), <1>3 DEF AgC3, AgSRV, AgSRSet, AgIsCE
    <3>1. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>. QED BY <3>1, <1>11 DEF AgInv, AgC3, AgFldEq
  <2>2. AgC4' BY TL!Zenon, <1>3 DEF AgInv, AgC4
  <2>. QED BY <2>1, <2>2
\* ---------------- router invariants
<1>30. (AgR1 /\ AgR2)'
  BY <1>3 DEF AgInv, AgR1, AgR2, AgRtr
<1>31. (AgR3 /\ AgR4)'
  <2>1. AgR3'
    BY <1>3, <1>11, <1>12 DEF AgInv, AgR3, AgRtr, AgShardsOf, AgFldEq
  <2>2. AgR4'
    BY <1>3, <1>11, <1>12 DEF AgInv, AgR4, AgRtr, AgFldEq
  <2>. QED BY <2>1, <2>2
<1>32. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>3 DEF AgR5, AgRtr
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>3, <1>1
  <2>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <2>1, <1>3, <1>1
  <2>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
    BY <2>2 DEF AgInv, AgR5
  <2>. QED BY <2>2, <2>3, <1>3 DEF AgReqOK, AgPList
\* ---------------- coordinator invariants
<1>33. (AgK1 /\ AgK2 /\ AgK3 /\ AgK4)'
  <2>1. AgK1' BY <1>3 DEF AgInv, AgK1
  <2>2. AgK2' BY <1>3, <1>12 DEF AgInv, AgK2, AgRtr, AgPList
  <2>3. AgK3' BY <1>3, <1>11, <1>12 DEF AgInv, AgK3, AgFldEq
  <2>4. AgK4'
    <3>1. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1, <1>3, <1>11, <1>12 DEF AgInv, AgK4, AgFldEq
  <2>. QED BY TL!SMTT("r30"), <2>1, <2>2, <2>3, <2>4
<1>34. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit PROVE AgMsgOK(m)'
    BY <1>3, AgK5EqP
  <2>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
  <2>2. m.tid \in TxId BY <2>1 DEF AgMsgOK
  <2>. QED BY <2>1, <2>2, <1>13, <1>3, <1>1, AgMsgOKPres2
<1>35. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2] PROVE AgCEOKi(s2, i)'
    BY <1>3, AgK6EqP
  <2>1. AgCEOKi(s2, i) BY AgK6Eq DEF AgInv
  <2>2. log[s2][i].tid \in TxId
    <3>1. log[s2][i] \in AgLE BY <1>1
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
    BY <2>2, <1>11 DEF AgFldEq
  <2>. QED BY <2>1, <2>2, <2>3, <1>13, <1>3, <1>1, AgCEOKPres
<1>. QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31,
            <1>32, <1>33, <1>34, <1>35 DEF AgInv

AgFld6(s2, t2) ==
  /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
  /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
  /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
  /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts

LEMMA AgFrameS9 ==
  ASSUME AgInv, UNCHANGED << log, shardTxns >>,
         \A s2 \in Shard, t2 \in TxId : AgFld6(s2, t2),
         \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' = AgStarted(s2, t2),
         \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].committed => ~txnSnapshots'[s2][t2].aborted
  PROVE  (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9)'
<1>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
  <2>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
  <2>. QED BY <2>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>1. (AgS1 /\ AgS2 /\ AgS3)'
  BY DEF AgInv, AgS1, AgS2, AgS3, AgFld6
<1>2. (AgS4 /\ AgS5 /\ AgS6 /\ AgS7)'
  BY <1>0 DEF AgInv, AgS4, AgS5, AgS6, AgS7, AgFld6
<1>3. (AgS8 /\ AgS9)'
  BY <1>0 DEF AgInv, AgS8, AgS9, AgFld6
<1>. QED BY <1>1, <1>2, <1>3

LEMMA AgStepWrite ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys,
         ShardTxnWrite(s, tid, k)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ catalog \in [Keys -> Shard]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. PICK q : shardTxnReqs[s][tid] = <<q>>
  <2>1. shardTxnReqs[s][tid] # <<>> BY DEF ShardTxnWrite
  <2>. QED BY <2>1, <1>1 DEF AgReqSeqs
<1>. DEFINE wr == [op |-> "write", key |-> k, value |-> tid]
<1>3. /\ tid \in shardTxns[s]
      /\ q.op = "write" /\ q.k = k
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = Append(shardOps[s][tid], wr)]
      /\ Storage(s)!TransactionWrite(s, tid, k, tid, IgnoreWriteConflicts)
      /\ UNCHANGED << rCatalog, shardTxns, log, commitIndex, aborted, coordInfo, msgsPrepare, msgsVoteCommit,
                      coordCommitVotes, catalog, msgsAbort, msgsCommit, shardPreparedTxns, ops,
                      rtxn, rInCommit, rTxnReadTs, rParticipants >>
  <2>1. Head(shardTxnReqs[s][tid]) = q /\ Tail(shardTxnReqs[s][tid]) = <<>> BY <1>2, AgSingleSeq
  <2>2. wOp(k, tid) = wr BY DEF wOp, CC!w
  <2>. QED BY <2>1, <2>2, <1>2 DEF ShardTxnWrite, varsRouter
<1>4. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, q)
  <2>1. shardTxnReqs[s][tid][1] = q BY <1>2, AgSingleSeq
  <2>. QED BY <1>2, <2>1 DEF AgInv, AgR5
<1>5. /\ catalog[k] = s
      /\ \E j \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][j][1] = s /\ "write" \in rParticipants[r][tid][j][2]
  <2>1. q \notin AgReqCC BY <1>3 DEF AgReqCC
  <2>. QED BY TL!SMTT("r30"), <1>4, <2>1, <1>3 DEF AgReqOK
<1>6. /\ txnSnapshots[s][tid].active
      /\ ~txnSnapshots[s][tid].prepared
      /\ ~txnSnapshots[s][tid].aborted
      /\ \/ /\ ~Storage(s)!WriteConflictExists(s, tid, k)
            /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["writeSet"] = @ \cup {k}, ![s][tid].data[k] = tid]
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
         \/ /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["aborted"] = TRUE]
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_ROLLBACK]
  BY <1>3 DEF Storage!TransactionWrite, Storage!ActiveTransactions, Storage!PreparedTransactions
<1>7. AgStarted(s, tid) /\ txnSnapshots[s][tid] \in AgSRec /\ txnSnapshots[s][tid].ts \in Nat
  BY <1>6, <1>1 DEF AgStarted, AgSRec
<1>8. ~txnSnapshots[s][tid].committed
  BY <1>6 DEF AgInv, AgS3
<1>9. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  BY <1>8 DEF AgInv, AgS4
<1>10. PICK sq : sq = shardOps[s][tid]
  OBVIOUS
<1>11. wr \in AgOpT
  BY DEF AgOpT, AgVals
<1>12. /\ sq \in Seq(AgOpT) /\ Len(sq) \in Nat /\ DOMAIN sq = 1..Len(sq)
       /\ shardOps'[s][tid] = Append(sq, wr)
       /\ DOMAIN shardOps'[s][tid] = 1..(Len(sq) + 1)
       /\ \A j \in 1..Len(sq) : shardOps'[s][tid][j] = sq[j]
       /\ shardOps'[s][tid][Len(sq) + 1] = wr
       /\ AgWK(shardOps'[s][tid]) = AgWK(sq) \cup {k}
       /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2]
  <2>1. sq \in Seq(AgOpT) BY <1>10, <1>1
  <2>2. AgWK(Append(sq, wr)) = AgWK(sq) \cup {k} BY <2>1, <1>11, AgWKAppend
  <2>. QED BY <2>1, <2>2, <1>3, <1>10, <1>11, <1>1, AgAppendFacts
<1>13. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>6, <1>1
\* ======== conflict case ========
<1>20. CASE /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["aborted"] = TRUE]
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_ROLLBACK]
  <2>0. /\ txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["aborted"] = TRUE]
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_ROLLBACK]
    BY <1>20, <1>1
  <2>1. txnSnapshots'[s][tid] \in AgSRec /\ txnSnapshots'[s][tid].aborted
    BY <2>0, <1>7 DEF AgSRec
  <2>2. \A s2 \in Shard, t2 \in TxId : AgFld6(s2, t2)
    BY <2>0, <1>13, <1>7 DEF AgFld6, AgSRec
  <2>3. /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
        /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
    BY <2>0, <1>7 DEF AgSRec
  <2>4. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' = AgStarted(s2, t2)
    BY <2>0, <2>1, <1>13, <1>6 DEF AgStarted
  <2>5. \A t2 \in TxId : AgPrepStable(t2)
    BY <2>2, <2>4 DEF AgPrepStable, AgFld6
  <2>6. AgTypeOK'
    <3>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      BY <2>0, <2>1, <1>1, <1>20
    <3>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
      BY <2>1, <2>4, <1>13, <1>1
    <3>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]]
      BY <1>3, <1>1, <1>11
    <3>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
      BY <1>3, <1>1 DEF AgReqSeqs
    <3>5. txnStatus' \in [Shard -> [TxId -> AgStatus]]
      BY <2>0, <1>1 DEF Storage!STATUS_ROLLBACK, AgStatus
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <1>3 DEF AgInv, AgTypeOK
  <2>7. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9)'
    <3>1. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].committed => ~txnSnapshots'[s2][t2].aborted
      BY <2>2, <1>13, <1>8 DEF AgInv, AgS3, AgFld6
    <3>. QED BY <2>2, <2>4, <3>1, <1>3, AgFrameS9
  <2>8. (AgS10 /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
    <3>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
      BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>1. AgS10' BY <3>0, <1>13, <2>3, <1>3 DEF AgInv, AgS10
    <3>2. AgS11' BY <1>13, <2>3, <2>4 DEF AgInv, AgS11
    <3>3. AgS12' BY <1>13, <2>3, <2>2 DEF AgInv, AgS12, AgFld6
    <3>4. AgS13' BY <1>13, <2>3, <2>2, <1>3 DEF AgInv, AgS13, AgFld6
    <3>5. AgS14' BY <3>0, <1>13, <2>2, <1>3 DEF AgInv, AgS14, AgFld6
    <3>6. AgS15'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW kk \in Keys,
                          txnSnapshots'[s2][t2].active, kk \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, kk)'
                   PROVE txnSnapshots'[s2][t2].data[kk] = AgSRV(s2, kk, txnSnapshots'[s2][t2].ts)
        BY TL!Isa, <1>3 DEF AgS15, AgSRV, AgSRSet, AgIsCE
      <4>1. /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
            /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
        BY <1>13, <2>3, <2>2 DEF AgFld6
      <4>2. AgTrig(s2, t2, kk)' = AgTrig(s2, t2, kk) BY <4>1, <1>3 DEF AgTrig
      <4>. QED BY <4>1, <4>2 DEF AgInv, AgS15
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2>9. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
    <3>1. AgO1'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].active, ~txnSnapshots'[s2][t2].committed
                   PROVE shardOps'[s2][t2] = <<>>
        BY DEF AgO1
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>2, <1>6 DEF AgFld6
      <4>. QED BY <4>1, <1>12, <2>2 DEF AgInv, AgO1, AgFld6
    <3>2. AgO2'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW i \in DOMAIN shardOps'[s2][t2]
                   PROVE catalog[shardOps'[s2][t2][i].key] = s2 /\ (shardOps'[s2][t2][i].op = "write" => shardOps'[s2][t2][i].value = t2)
        BY <1>3 DEF AgO2
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <4>1, <1>12
        <5>2. \A j \in DOMAIN sq : catalog[sq[j].key] = s /\ (sq[j].op = "write" => sq[j].value = tid)
          BY <1>10 DEF AgInv, AgO2
        <5>. QED BY <5>1, <5>2, <4>1, <1>12, <1>5
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>12 DEF AgInv, AgO2
      <4>. QED BY <4>1, <4>2
    <3>3. AgO3'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', ~txnSnapshots'[s2][t2].aborted
                   PROVE txnSnapshots'[s2][t2].writeSet = AgWK(shardOps'[s2][t2])
        BY DEF AgO3
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>1
      <4>. QED BY <4>1, <1>12, <1>13, <2>4 DEF AgInv, AgO3
    <3>4. AgO4'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                          NEW i \in DOMAIN shardOps'[s2][t2], shardOps'[s2][t2][i].op = "read"
                   PROVE shardOps'[s2][t2][i].value =
                           IF \E j \in 1..(i-1) : shardOps'[s2][t2][j].op = "write" /\ shardOps'[s2][t2][j].key = shardOps'[s2][t2][i].key
                           THEN t2 ELSE AgSRV(s2, shardOps'[s2][t2][i].key, txnSnapshots'[s2][t2].ts)
        BY TL!SMTT("r30"), <1>3 DEF AgO4, AgSRV, AgSRSet, AgIsCE
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>1
      <4>. QED BY <4>1, <1>12, <1>13 DEF AgInv, AgO4
    <3>5. AgO5'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                          NEW i \in DOMAIN shardOps'[s2][t], shardOps'[s2][t][i].op = "read", shardOps'[s2][t][i].key = kk,
                          txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
                   PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
        BY DEF AgO5
      <4>0. /\ txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
            /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
            /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
        BY <2>2, <2>3, <1>13 DEF AgFld6
      <4>1. i \in DOMAIN shardOps[s2][t] /\ shardOps'[s2][t][i] = shardOps[s2][t][i]
        <5>1. CASE s2 = s /\ t = tid
          <6>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <5>1, <1>12
          <6>2. i # Len(sq) + 1 BY <5>1, <1>12
          <6>. QED BY <6>1, <6>2, <5>1, <1>10, <1>12
        <5>2. CASE ~(s2 = s /\ t = tid)
          BY <5>2, <1>12
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>0, <4>1 DEF AgInv, AgO5
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5
  <2>10. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
    <3>1. AgC1'
      <4>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                   PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                         /\ \E j \in DOMAIN shardOps'[catalog[ops[t][i].key]][t] : shardOps'[catalog[ops[t][i].key]][t][j] = ops[t][i]
                         /\ (ops[t][i].op = "write" => ops[t][i].value = t)
        BY <1>3 DEF AgC1
      <4>1. catalog[ops[t][i].key] \in Shard
        <5>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
        <5>. QED BY <5>1, <1>1 DEF AgOpT
      <4>2. txnSnapshots[catalog[ops[t][i].key]][t].committed BY DEF AgInv, AgC1
      <4>3. ~(catalog[ops[t][i].key] = s /\ t = tid) BY <4>2, <1>8
      <4>. QED BY <4>1, <4>3, <1>12, <1>13 DEF AgInv, AgC1
    <3>2. AgC2'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                   PROVE \A j \in DOMAIN shardOps'[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps'[s2][t2][j]
        BY <1>3 DEF AgC2
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>2, <1>8 DEF AgFld6
      <4>. QED BY <4>1, <1>12, <1>13 DEF AgInv, AgC2
    <3>3. AgC3'
      <4>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
                   PROVE ops[t][i].value =
                           IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                           THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots'[catalog[ops[t][i].key]][t].ts)
        BY TL!SMTT("r30"), <1>3 DEF AgC3, AgSRV, AgSRSet, AgIsCE
      <4>1. catalog[ops[t][i].key] \in Shard
        <5>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
        <5>. QED BY <5>1, <1>1 DEF AgOpT
      <4>. QED BY <4>1, <2>2 DEF AgInv, AgC3, AgFld6
    <3>4. AgC4' BY TL!Zenon, <1>3 DEF AgInv, AgC4
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>11. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5)'
    <3>1. (AgR1 /\ AgR2)' BY <1>3 DEF AgInv, AgR1, AgR2, AgRtr
    <3>2. AgR3' BY <1>3, <2>2, <2>4 DEF AgInv, AgR3, AgRtr, AgShardsOf, AgFld6
    <3>3. AgR4' BY <1>3, <1>13, <2>3, <2>4 DEF AgInv, AgR4, AgRtr
    <3>4. AgR5'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
                   PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
        BY <1>3 DEF AgR5, AgRtr
      <4>1. ~(s2 = s /\ t2 = tid) BY <1>3, <1>1
      <4>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <4>1, <1>3, <1>1
      <4>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
        BY <4>2 DEF AgInv, AgR5
      <4>. QED BY <4>2, <4>3, <1>3 DEF AgReqOK, AgPList
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>12. (AgK1 /\ AgK2 /\ AgK3 /\ AgK4)'
    <3>1. AgK1' BY <1>3 DEF AgInv, AgK1
    <3>2. AgK2' BY <1>3, <2>4 DEF AgInv, AgK2, AgRtr, AgPList
    <3>3. AgK3' BY <1>3, <2>2, <2>4 DEF AgInv, AgK3, AgFld6
    <3>4. AgK4'
      <4>1. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>3, <2>2, <2>4 DEF AgInv, AgK4, AgFld6
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>13. AgK5'
    <3>. SUFFICES ASSUME NEW m \in msgsCommit PROVE AgMsgOK(m)'
      BY <1>3, AgK5EqP
    <3>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
    <3>2. m.tid \in TxId BY <3>1 DEF AgMsgOK
    <3>. QED BY <3>1, <3>2, <2>5, <1>3, <1>1, AgMsgOKPres2
  <2>14. AgK6'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2] PROVE AgCEOKi(s2, i)'
      BY <1>3, AgK6EqP
    <3>1. AgCEOKi(s2, i) BY AgK6Eq DEF AgInv
    <3>2. log[s2][i].tid \in TxId
      <4>1. log[s2][i] \in AgLE BY <1>1
      <4>. QED BY <4>1 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
      BY <3>2, <2>2 DEF AgFld6
    <3>. QED BY <3>1, <3>2, <3>3, <2>5, <1>3, <1>1, AgCEOKPres
  <2>. QED BY <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14 DEF AgInv
\* ======== successful write ========
<1>30. CASE /\ ~Storage(s)!WriteConflictExists(s, tid, k)
            /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["writeSet"] = @ \cup {k}, ![s][tid].data[k] = tid]
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
  <2>0. /\ ~Storage(s)!WriteConflictExists(s, tid, k)
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
    BY <1>30
  <2>1. /\ txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["writeSet"] = @ \cup {k}, !.data[k] = tid]
        /\ txnSnapshots'[s][tid] \in AgSRec
        /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet \cup {k}
        /\ txnSnapshots'[s][tid].data = [txnSnapshots[s][tid].data EXCEPT ![k] = tid]
        /\ ~txnSnapshots'[s][tid].aborted
    BY <1>30, <1>1, <1>7, <1>6 DEF AgSRec, AgVals
  <2>2. \A s2 \in Shard, t2 \in TxId : AgFld6(s2, t2)
    BY <2>1, <1>13, <1>7 DEF AgFld6, AgSRec
  <2>3. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' = AgStarted(s2, t2) /\ (txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted)
    BY <2>1, <1>13, <1>6, <1>7 DEF AgStarted, AgSRec
  <2>4. \A t2 \in TxId : AgPrepStable(t2)
    BY <2>2, <2>3 DEF AgPrepStable, AgFld6
  \* consequences of no write conflict
  <2>5. \A t2 \in TxId : t2 # tid /\ txnSnapshots[s][t2].active => k \notin txnSnapshots[s][t2].writeSet
    BY <2>0, <1>6 DEF Storage!WriteConflictExists, Storage!ActiveTransactions
  <2>6. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ k \in DOMAIN log[s][i].data => log[s][i].ts <= txnSnapshots[s][tid].ts
    <3>. SUFFICES ASSUME NEW i \in DOMAIN log[s], AgIsCE(log[s][i]), k \in DOMAIN log[s][i].data
                 PROVE log[s][i].ts <= txnSnapshots[s][tid].ts
      OBVIOUS
    <3>1. log[s][i].tid \in TxId \ {tid}
      <4>1. log[s][i] \in AgLE BY <1>1
      <4>. QED BY <4>1, <1>9 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>2. ~(log[s][i].ts > txnSnapshots[s][tid].ts)
      BY <3>1, <2>0 DEF Storage!WriteConflictExists, AgIsCE
    <3>3. log[s][i].ts \in Nat
      <4>1. log[s][i] \in AgLE BY <1>1
      <4>. QED BY <4>1 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>. QED BY <3>2, <3>3, <1>7
  <2>7. AgTypeOK'
    <3>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      BY <2>1, <1>1, <1>30
    <3>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
      BY <2>1, <2>3, <1>13, <1>1
    <3>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]]
      BY <1>3, <1>1, <1>11
    <3>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
      BY <1>3, <1>1 DEF AgReqSeqs
    <3>5. txnStatus' \in [Shard -> [TxId -> AgStatus]]
      BY <2>0, <1>1 DEF Storage!STATUS_OK, AgStatus
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <1>3 DEF AgInv, AgTypeOK
  <2>8. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9)'
    <3>1. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].committed => ~txnSnapshots'[s2][t2].aborted
      BY <2>2, <2>3 DEF AgInv, AgS3, AgFld6
    <3>. QED BY <2>2, <2>3, <3>1, <1>3, AgFrameS9
  <2>9. (AgS10 /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
    <3>0. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
      BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>1. AgS10'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
                   PROVE /\ DOMAIN log[s2][i].data = txnSnapshots'[s2][log[s2][i].tid].writeSet
                         /\ \A kk \in DOMAIN log[s2][i].data : log[s2][i].data[kk] = log[s2][i].tid
        BY <1>3 DEF AgS10
      <4>1. ~(s2 = s /\ log[s2][i].tid = tid) BY <1>9
      <4>2. txnSnapshots'[s2][log[s2][i].tid] = txnSnapshots[s2][log[s2][i].tid] BY <4>1, <3>0, <1>13
      <4>. QED BY <4>2 DEF AgInv, AgS10
    <3>2. AgS11'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', NEW kk \in txnSnapshots'[s2][t2].writeSet
                   PROVE txnSnapshots'[s2][t2].data[kk] = t2
        BY DEF AgS11
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. kk = k \/ kk \in txnSnapshots[s][tid].writeSet BY <4>1, <2>1
        <5>2. txnSnapshots[s][tid].data[kk] = tid \/ kk = k BY <5>1, <1>7 DEF AgInv, AgS11
        <5>3. kk \in Keys BY <4>1, <2>1 DEF AgSRec
        <5>. QED BY <5>2, <5>3, <4>1, <2>1, <1>7 DEF AgSRec
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>13, <2>3 DEF AgInv, AgS11
      <4>. QED BY <4>1, <4>2
    <3>3. AgS12'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t1 \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t1 # t2,
                          txnSnapshots'[s2][t1].active, txnSnapshots'[s2][t2].active, kk \in txnSnapshots'[s2][t1].writeSet
                   PROVE kk \notin txnSnapshots'[s2][t2].writeSet
        BY DEF AgS12
      <4>1. txnSnapshots[s2][t1].active /\ txnSnapshots[s2][t2].active BY <2>2 DEF AgFld6
      <4>2. CASE s2 = s /\ t1 = tid
        <5>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <4>2, <1>13
        <5>2. kk = k \/ kk \in txnSnapshots[s][tid].writeSet BY <4>2, <2>1
        <5>. QED BY <5>1, <5>2, <4>1, <4>2, <2>5 DEF AgInv, AgS12
      <4>3. CASE s2 = s /\ t2 = tid
        <5>1. txnSnapshots'[s2][t1] = txnSnapshots[s2][t1] BY <4>3, <1>13
        <5>2. kk # k BY <5>1, <4>1, <4>3, <2>5
        <5>. QED BY <5>1, <5>2, <4>1, <4>3, <2>1 DEF AgInv, AgS12
      <4>4. CASE ~(s2 = s /\ t1 = tid) /\ ~(s2 = s /\ t2 = tid)
        BY <4>4, <4>1, <1>13 DEF AgInv, AgS12
      <4>. QED BY <4>2, <4>3, <4>4
    <3>4. AgS13'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW kk \in Keys,
                          txnSnapshots'[s2][t2].active, kk \in txnSnapshots'[s2][t2].writeSet,
                          NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i]), kk \in DOMAIN log[s2][i].data
                   PROVE log[s2][i].ts <= txnSnapshots'[s2][t2].ts
        BY <1>3 DEF AgS13
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. kk = k \/ kk \in txnSnapshots[s][tid].writeSet BY <4>1, <2>1
        <5>2. txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts BY <2>2 DEF AgFld6
        <5>. QED BY <5>1, <5>2, <4>1, <2>6, <1>6 DEF AgInv, AgS13
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>13 DEF AgInv, AgS13
      <4>. QED BY <4>1, <4>2
    <3>5. AgS14' BY <3>0, <1>13, <2>2, <1>3 DEF AgInv, AgS14, AgFld6
    <3>6. AgS15'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW kk \in Keys,
                          txnSnapshots'[s2][t2].active, kk \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, kk)'
                   PROVE txnSnapshots'[s2][t2].data[kk] = AgSRV(s2, kk, txnSnapshots'[s2][t2].ts)
        BY TL!Isa, <1>3 DEF AgS15, AgSRV, AgSRSet, AgIsCE
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. kk # k /\ kk \notin txnSnapshots[s][tid].writeSet BY <4>1, <2>1
        <5>2. txnSnapshots'[s][tid].data[kk] = txnSnapshots[s][tid].data[kk] BY <5>1, <2>1, <1>7 DEF AgSRec
        <5>3. txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts BY <2>2 DEF AgFld6
        <5>4. AgTrig(s, tid, kk)' = AgTrig(s, tid, kk) BY <5>1, <5>3, <2>1, <1>3 DEF AgTrig
        <5>. QED BY <5>1, <5>2, <5>3, <5>4, <4>1, <1>6 DEF AgInv, AgS15
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        <5>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <4>2, <1>13
        <5>2. AgTrig(s2, t2, kk)' = AgTrig(s2, t2, kk) BY <5>1, <1>3 DEF AgTrig
        <5>. QED BY <5>1, <5>2 DEF AgInv, AgS15
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2>10. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
    <3>1. AgO1'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].active, ~txnSnapshots'[s2][t2].committed
                   PROVE shardOps'[s2][t2] = <<>>
        BY DEF AgO1
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>2, <1>6 DEF AgFld6
      <4>. QED BY <4>1, <1>12, <2>2 DEF AgInv, AgO1, AgFld6
    <3>2. AgO2'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW i \in DOMAIN shardOps'[s2][t2]
                   PROVE catalog[shardOps'[s2][t2][i].key] = s2 /\ (shardOps'[s2][t2][i].op = "write" => shardOps'[s2][t2][i].value = t2)
        BY <1>3 DEF AgO2
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <4>1, <1>12
        <5>2. \A j \in DOMAIN sq : catalog[sq[j].key] = s /\ (sq[j].op = "write" => sq[j].value = tid)
          BY <1>10 DEF AgInv, AgO2
        <5>. QED BY <5>1, <5>2, <4>1, <1>12, <1>5
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>12 DEF AgInv, AgO2
      <4>. QED BY <4>1, <4>2
    <3>3. AgO3'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', ~txnSnapshots'[s2][t2].aborted
                   PROVE txnSnapshots'[s2][t2].writeSet = AgWK(shardOps'[s2][t2])
        BY DEF AgO3
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. txnSnapshots[s][tid].writeSet = AgWK(sq) BY <1>10, <1>7, <1>6 DEF AgInv, AgO3
        <5>. QED BY <5>1, <4>1, <2>1, <1>12
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>12, <1>13, <2>3 DEF AgInv, AgO3
      <4>. QED BY <4>1, <4>2
    <3>4. AgO4'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                          NEW i \in DOMAIN shardOps'[s2][t2], shardOps'[s2][t2][i].op = "read"
                   PROVE shardOps'[s2][t2][i].value =
                           IF \E j \in 1..(i-1) : shardOps'[s2][t2][j].op = "write" /\ shardOps'[s2][t2][j].key = shardOps'[s2][t2][i].key
                           THEN t2 ELSE AgSRV(s2, shardOps'[s2][t2][i].key, txnSnapshots'[s2][t2].ts)
        BY <1>3 DEF AgO4, AgSRV, AgSRSet, AgIsCE
      <4>1. CASE s2 = s /\ t2 = tid
        <5>1. i \in 1..Len(sq) BY <4>1, <1>12
        <5>2. \A j \in 1..(i-1) : j \in 1..Len(sq) /\ shardOps'[s2][t2][j] = sq[j] BY <5>1, <4>1, <1>12
        <5>3. shardOps'[s2][t2][i] = sq[i] BY <5>1, <4>1, <1>12
        <5>4. sq[i].op = "read" =>
                sq[i].value = IF \E j \in 1..(i-1) : sq[j].op = "write" /\ sq[j].key = sq[i].key
                              THEN tid ELSE AgSRV(s, sq[i].key, txnSnapshots[s][tid].ts)
          BY <5>1, <1>10, <1>12, <1>6 DEF AgInv, AgO4
        <5>5. txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts BY <2>2 DEF AgFld6
        <5>. QED BY <5>2, <5>3, <5>4, <5>5, <4>1
      <4>2. CASE ~(s2 = s /\ t2 = tid)
        BY <4>2, <1>12, <1>13 DEF AgInv, AgO4
      <4>. QED BY <4>1, <4>2
    <3>5. AgO5'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                          NEW i \in DOMAIN shardOps'[s2][t], shardOps'[s2][t][i].op = "read", shardOps'[s2][t][i].key = kk,
                          txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
                   PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
        BY DEF AgO5
      <4>0. ~(s2 = s /\ t2 = tid) BY <2>2, <1>6 DEF AgFld6
      <4>1. /\ txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
            /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
            /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
        BY <4>0, <2>2, <1>13 DEF AgFld6
      <4>2. i \in DOMAIN shardOps[s2][t] /\ shardOps'[s2][t][i] = shardOps[s2][t][i]
        <5>1. CASE s2 = s /\ t = tid
          <6>1. i \in 1..Len(sq) \/ i = Len(sq) + 1 BY <5>1, <1>12
          <6>2. i # Len(sq) + 1 BY <5>1, <1>12
          <6>. QED BY <6>1, <6>2, <5>1, <1>10, <1>12
        <5>2. CASE ~(s2 = s /\ t = tid)
          BY <5>2, <1>12
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>1, <4>2 DEF AgInv, AgO5
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5
  <2>11. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
    <3>1. AgC1'
      <4>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                   PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                         /\ \E j \in DOMAIN shardOps'[catalog[ops[t][i].key]][t] : shardOps'[catalog[ops[t][i].key]][t][j] = ops[t][i]
                         /\ (ops[t][i].op = "write" => ops[t][i].value = t)
        BY <1>3 DEF AgC1
      <4>1. catalog[ops[t][i].key] \in Shard
        <5>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
        <5>. QED BY <5>1, <1>1 DEF AgOpT
      <4>2. txnSnapshots[catalog[ops[t][i].key]][t].committed BY DEF AgInv, AgC1
      <4>3. ~(catalog[ops[t][i].key] = s /\ t = tid) BY <4>2, <1>8
      <4>. QED BY <4>1, <4>3, <1>12, <1>13 DEF AgInv, AgC1
    <3>2. AgC2'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                   PROVE \A j \in DOMAIN shardOps'[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps'[s2][t2][j]
        BY <1>3 DEF AgC2
      <4>1. ~(s2 = s /\ t2 = tid) BY <2>2, <1>8 DEF AgFld6
      <4>. QED BY <4>1, <1>12, <1>13 DEF AgInv, AgC2
    <3>3. AgC3'
      <4>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
                   PROVE ops[t][i].value =
                           IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                           THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots'[catalog[ops[t][i].key]][t].ts)
        BY <1>3 DEF AgC3, AgSRV, AgSRSet, AgIsCE
      <4>1. catalog[ops[t][i].key] \in Shard
        <5>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
        <5>. QED BY <5>1, <1>1 DEF AgOpT
      <4>. QED BY <4>1, <2>2 DEF AgInv, AgC3, AgFld6
    <3>4. AgC4' BY TL!Zenon, <1>3 DEF AgInv, AgC4
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>12. (AgR1 /\ AgR2 /\ AgR3 /\ AgR5)'
    <3>1. (AgR1 /\ AgR2)' BY <1>3 DEF AgInv, AgR1, AgR2, AgRtr
    <3>2. AgR3' BY <1>3, <2>2, <2>3 DEF AgInv, AgR3, AgRtr, AgShardsOf, AgFld6
    <3>3. AgR5'
      <4>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
                   PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
        BY <1>3 DEF AgR5, AgRtr
      <4>1. ~(s2 = s /\ t2 = tid) BY <1>3, <1>1
      <4>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <4>1, <1>3, <1>1
      <4>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
        BY <4>2 DEF AgInv, AgR5
      <4>. QED BY <4>2, <4>3, <1>3 DEF AgReqOK, AgPList
    <3>. QED BY <3>1, <3>2, <3>3
  <2>13. AgR4'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', txnSnapshots'[s2][t2].writeSet # {}
                 PROVE \E r2 \in Router : /\ AgRtr(r2, t2)
                                          /\ \E i \in DOMAIN rParticipants[r2][t2] :
                                               rParticipants[r2][t2][i][1] = s2 /\ "write" \in rParticipants[r2][t2][i][2]
      BY <1>3 DEF AgR4, AgRtr
    <3>1. CASE s2 = s /\ t2 = tid
      BY <3>1, <1>4, <1>5
    <3>2. CASE ~(s2 = s /\ t2 = tid)
      BY <3>2, <1>13, <2>3 DEF AgInv, AgR4
    <3>. QED BY <3>1, <3>2
  <2>14. (AgK1 /\ AgK2 /\ AgK3 /\ AgK4)'
    <3>1. AgK1' BY <1>3 DEF AgInv, AgK1
    <3>2. AgK2' BY <1>3, <2>3 DEF AgInv, AgK2, AgRtr, AgPList
    <3>3. AgK3' BY <1>3, <2>2, <2>3 DEF AgInv, AgK3, AgFld6
    <3>4. AgK4'
      <4>1. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>3, <2>2, <2>3 DEF AgInv, AgK4, AgFld6
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>15. AgK5'
    <3>. SUFFICES ASSUME NEW m \in msgsCommit PROVE AgMsgOK(m)'
      BY <1>3, AgK5EqP
    <3>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
    <3>2. m.tid \in TxId BY <3>1 DEF AgMsgOK
    <3>. QED BY <3>1, <3>2, <2>4, <1>3, <1>1, AgMsgOKPres2
  <2>16. AgK6'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2] PROVE AgCEOKi(s2, i)'
      BY <1>3, AgK6EqP
    <3>1. AgCEOKi(s2, i) BY AgK6Eq DEF AgInv
    <3>2. log[s2][i].tid \in TxId
      <4>1. log[s2][i] \in AgLE BY <1>1
      <4>. QED BY <4>1 DEF AgLE, AgCE1, AgCE2, AgPE
    <3>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
      BY <3>2, <2>2 DEF AgFld6
    <3>. QED BY <3>1, <3>2, <3>3, <2>4, <1>3, <1>1, AgCEOKPres
  <2>. QED BY <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16 DEF AgInv
<1>. QED BY <1>6, <1>20, <1>30

LEMMA AgStepAbort ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnAbort(s, tid)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ catalog \in [Keys -> Shard]
      /\ shardTxns \in [Shard -> SUBSET TxId]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. /\ tid \in shardTxns[s]
      /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = <<>>]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
      /\ txnSnapshots[s][tid].active
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["active"] = FALSE, ![s][tid]["aborted"] = TRUE]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
      /\ UNCHANGED << rCatalog, msgsAbort, log, commitIndex, coordInfo, msgsPrepare, msgsVoteCommit, coordCommitVotes,
                      catalog, msgsCommit, shardPreparedTxns, ops, rtxn, rInCommit, rTxnReadTs, rParticipants >>
  BY DEF ShardTxnAbort, Storage!AbortTransaction, Storage!ActiveTransactions, varsRouter
<1>3. AgStarted(s, tid) /\ txnSnapshots[s][tid] \in AgSRec /\ ~txnSnapshots[s][tid].committed
  <2>1. AgStarted(s, tid) BY <1>2 DEF AgStarted
  <2>. QED BY <2>1, <1>1, <1>2 DEF AgInv, AgS3
<1>4. /\ txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["active"] = FALSE, !["aborted"] = TRUE]
      /\ txnSnapshots'[s][tid] \in AgSRec
      /\ ~txnSnapshots'[s][tid].active /\ txnSnapshots'[s][tid].aborted /\ ~txnSnapshots'[s][tid].committed
      /\ txnSnapshots'[s][tid].prepared = txnSnapshots[s][tid].prepared
      /\ txnSnapshots'[s][tid].prepareTs = txnSnapshots[s][tid].prepareTs
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
  BY <1>2, <1>3, <1>1 DEF AgSRec
<1>5. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>2, <1>1
<1>6. \A s2 \in Shard, t2 \in TxId :
        /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
        /\ (txnSnapshots'[s2][t2].committed <=> txnSnapshots[s2][t2].committed)
        /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
        /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
        /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
        /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
        /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
        /\ (txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active)
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId
               PROVE /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
                     /\ (txnSnapshots'[s2][t2].committed <=> txnSnapshots[s2][t2].committed)
                     /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
                     /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
                     /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
                     /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
                     /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
                     /\ (txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active)
    OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>3, <1>4 DEF AgStarted
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>5 DEF AgStarted
  <2>. QED BY <2>1, <2>2
<1>7. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  BY <1>3 DEF AgInv, AgS4
<1>8. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId
  BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>9. \A s2 \in Shard : \A i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) =>
         txnSnapshots'[s2][log[s2][i].tid] = txnSnapshots[s2][log[s2][i].tid]
  BY <1>7, <1>8, <1>5
<1>10. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2]
  BY <1>2, <1>1
<1>11. shardOps'[s][tid] = <<>>
  BY <1>2, <1>1
<1>12. \A t2 \in TxId : AgPrepStable(t2)
  BY <1>6 DEF AgPrepStable
\* ---------------- typing
<1>20. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>2, <1>4, <1>1
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>4, <1>5, <1>6, <1>1
  <2>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]]
    BY <1>2, <1>1
  <2>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY <1>2, <1>1 DEF AgReqSeqs
  <2>5. txnStatus' \in [Shard -> [TxId -> AgStatus]]
    BY <1>2, <1>1 DEF Storage!STATUS_OK, AgStatus
  <2>6. shardTxns' \in [Shard -> SUBSET TxId]
    BY <1>2, <1>1
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>2 DEF AgInv, AgTypeOK
\* ---------------- storage invariants
<1>21. (AgS1 /\ AgS2 /\ AgS3)'
  <2>1. AgS1'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE shardTxns'[s2] = {t \in TxId : txnSnapshots'[s2][t].active}
      BY DEF AgS1
    <3>1. shardTxns[s2] = {t \in TxId : txnSnapshots[s2][t].active} BY DEF AgInv, AgS1
    <3>. QED BY <3>1, <1>2, <1>4, <1>5, <1>1
  <2>2. AgS2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE IsFiniteSet(shardTxns'[s2])
      BY DEF AgS2
    <3>1. IsFiniteSet(shardTxns[s2]) BY DEF AgInv, AgS2
    <3>2. shardTxns'[s2] \subseteq shardTxns[s2] BY <1>2, <1>1
    <3>. QED BY <3>1, <3>2, AgFinSub
  <2>3. AgS3'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE ~txnSnapshots'[s2][t2].active /\ ~txnSnapshots'[s2][t2].aborted
      BY DEF AgS3
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>4
    <3>. QED BY <3>1, <1>5 DEF AgInv, AgS3
  <2>. QED BY <2>1, <2>2, <2>3
<1>22. (AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10)'
  <2>1. AgS4' BY <1>2, <1>9 DEF AgInv, AgS4
  <2>2. AgS5' BY <1>2, <1>6 DEF AgInv, AgS5
  <2>3. AgS6' BY <1>2 DEF AgInv, AgS6
  <2>4. AgS7' BY <1>2, <1>6 DEF AgInv, AgS7
  <2>5. AgS8' BY <1>2, <1>9 DEF AgInv, AgS8
  <2>6. AgS9' BY <1>6 DEF AgInv, AgS9
  <2>7. AgS10' BY <1>2, <1>9 DEF AgInv, AgS10
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7
<1>23. (AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  <2>1. AgS11' BY <1>6 DEF AgInv, AgS11
  <2>2. AgS12' BY <1>6 DEF AgInv, AgS12
  <2>3. AgS13' BY <1>6, <1>2 DEF AgInv, AgS13
  <2>4. AgS14' BY <1>2, <1>9 DEF AgInv, AgS14
  <2>5. AgS15'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW kk \in Keys,
                        txnSnapshots'[s2][t2].active, kk \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, kk)'
                 PROVE txnSnapshots'[s2][t2].data[kk] = AgSRV(s2, kk, txnSnapshots'[s2][t2].ts)
      BY TL!Isa, <1>2 DEF AgS15, AgSRV, AgSRSet, AgIsCE
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>4
    <3>2. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <3>1, <1>5
    <3>3. AgTrig(s2, t2, kk)' = AgTrig(s2, t2, kk) BY <3>2, <1>2 DEF AgTrig
    <3>. QED BY <3>2, <3>3 DEF AgInv, AgS15
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5
\* ---------------- shard-op invariants
<1>24. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4)'
  <2>1. AgO1'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].active, ~txnSnapshots'[s2][t2].committed
                 PROVE shardOps'[s2][t2] = <<>>
      BY DEF AgO1
    <3>1. CASE s2 = s /\ t2 = tid BY <3>1, <1>11
    <3>2. CASE ~(s2 = s /\ t2 = tid) BY <3>2, <1>5, <1>10 DEF AgInv, AgO1
    <3>. QED BY <3>1, <3>2
  <2>2. AgO2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW i \in DOMAIN shardOps'[s2][t2]
                 PROVE catalog[shardOps'[s2][t2][i].key] = s2 /\ (shardOps'[s2][t2][i].op = "write" => shardOps'[s2][t2][i].value = t2)
      BY <1>2 DEF AgO2
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>11
    <3>. QED BY <3>1, <1>10 DEF AgInv, AgO2
  <2>3. AgO3'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', ~txnSnapshots'[s2][t2].aborted
                 PROVE txnSnapshots'[s2][t2].writeSet = AgWK(shardOps'[s2][t2])
      BY DEF AgO3
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>4
    <3>. QED BY <3>1, <1>5, <1>10, <1>6 DEF AgInv, AgO3
  <2>4. AgO4'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                        NEW i \in DOMAIN shardOps'[s2][t2], shardOps'[s2][t2][i].op = "read"
                 PROVE shardOps'[s2][t2][i].value =
                         IF \E j \in 1..(i-1) : shardOps'[s2][t2][j].op = "write" /\ shardOps'[s2][t2][j].key = shardOps'[s2][t2][i].key
                         THEN t2 ELSE AgSRV(s2, shardOps'[s2][t2][i].key, txnSnapshots'[s2][t2].ts)
      BY TL!Isa, <1>2 DEF AgO4, AgSRV, AgSRSet, AgIsCE
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>4
    <3>. QED BY <3>1, <1>5, <1>10 DEF AgInv, AgO4
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>25. AgO5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      NEW i \in DOMAIN shardOps'[s2][t], shardOps'[s2][t][i].op = "read", shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>1. ~(s2 = s /\ t = tid) BY <1>11
  <2>2. shardOps'[s2][t] = shardOps[s2][t] BY <2>1, <1>10
  <2>3. txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
    BY <1>6
  <2>. QED BY <2>2, <2>3, <1>6 DEF AgInv, AgO5
\* ---------------- committed-op invariants
<1>26. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  <2>1. AgC1'
    <3>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                       /\ \E j \in DOMAIN shardOps'[catalog[ops[t][i].key]][t] : shardOps'[catalog[ops[t][i].key]][t][j] = ops[t][i]
                       /\ (ops[t][i].op = "write" => ops[t][i].value = t)
      BY <1>2 DEF AgC1
    <3>1. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>2. txnSnapshots[catalog[ops[t][i].key]][t].committed BY DEF AgInv, AgC1
    <3>3. ~(catalog[ops[t][i].key] = s /\ t = tid) BY <3>2, <1>3
    <3>. QED BY <3>1, <3>3, <1>5, <1>10 DEF AgInv, AgC1
  <2>2. AgC2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE \A j \in DOMAIN shardOps'[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps'[s2][t2][j]
      BY <1>2 DEF AgC2
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>4
    <3>. QED BY <3>1, <1>5, <1>10 DEF AgInv, AgC2
  <2>3. AgC3'
    <3>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
                 PROVE ops[t][i].value =
                         IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                         THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots'[catalog[ops[t][i].key]][t].ts)
      BY TL!Isa, <1>2 DEF AgC3, AgSRV, AgSRSet, AgIsCE
    <3>1. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>. QED BY <3>1, <1>6 DEF AgInv, AgC3
  <2>4. AgC4' BY TL!Zenon, <1>2 DEF AgInv, AgC4
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
\* ---------------- router invariants
<1>27. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4)'
  <2>1. (AgR1 /\ AgR2)' BY <1>2 DEF AgInv, AgR1, AgR2, AgRtr
  <2>2. AgR3' BY <1>2, <1>6 DEF AgInv, AgR3, AgRtr, AgShardsOf
  <2>3. AgR4' BY <1>2, <1>6 DEF AgInv, AgR4, AgRtr
  <2>. QED BY <2>1, <2>2, <2>3
<1>28. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>2 DEF AgR5, AgRtr
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>2, <1>1
  <2>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <2>1, <1>2, <1>1
  <2>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
    BY <2>2 DEF AgInv, AgR5
  <2>. QED BY <2>2, <2>3, <1>2 DEF AgReqOK, AgPList
\* ---------------- coordinator invariants
<1>29. (AgK1 /\ AgK2 /\ AgK3 /\ AgK4)'
  <2>1. AgK1' BY <1>2 DEF AgInv, AgK1
  <2>2. AgK2' BY <1>2, <1>6 DEF AgInv, AgK2, AgRtr, AgPList
  <2>3. AgK3' BY <1>2, <1>6 DEF AgInv, AgK3
  <2>4. AgK4'
    <3>1. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1, <1>2, <1>6 DEF AgInv, AgK4
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>30. AgK5'
  <2>. SUFFICES ASSUME NEW m \in msgsCommit PROVE AgMsgOK(m)'
    BY <1>2, AgK5EqP
  <2>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
  <2>2. m.tid \in TxId BY <2>1 DEF AgMsgOK
  <2>. QED BY <2>1, <2>2, <1>12, <1>2, <1>1, AgMsgOKPres2
<1>31. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2] PROVE AgCEOKi(s2, i)'
    BY <1>2, AgK6EqP
  <2>1. AgCEOKi(s2, i) BY AgK6Eq DEF AgInv
  <2>2. log[s2][i].tid \in TxId BY <1>8
  <2>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
    BY <2>2, <1>6
  <2>. QED BY <2>1, <2>2, <2>3, <1>12, <1>2, <1>1, AgCEOKPres
<1>. QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31 DEF AgInv

LEMMA AgTsBounds ==
  ASSUME AgInv, NEW s \in Shard, NEW t0 \in TxId
  PROVE  LET S == Storage(s)!PrepareOrCommitTimestamps(s) \cup Storage(s)!ActiveReadTimestamps(s)
         IN  /\ S \subseteq Nat /\ IsFiniteSet(S) /\ S # {}
             /\ \A i \in DOMAIN log[s] : log[s][i].ts \in S
             /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts \in S
             /\ Storage(s)!ActiveReadTimestamps(s) \subseteq Nat
             /\ IsFiniteSet(Storage(s)!ActiveReadTimestamps(s))
             /\ Storage(s)!ActiveReadTimestamps(s) # {}
             /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts \in Storage(s)!ActiveReadTimestamps(s)
<1>1. /\ log \in [Shard -> Seq(AgLE)]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
      /\ shardTxns \in [Shard -> SUBSET TxId]
  BY DEF AgInv, AgTypeOK
<1>. DEFINE A == Storage(s)!PrepareOrCommitTimestamps(s)
            B == Storage(s)!ActiveReadTimestamps(s)
<1>2. A = {IF "ts" \in DOMAIN e THEN e.ts ELSE 0 : e \in Range(log[s])}
  BY DEF Storage!PrepareOrCommitTimestamps, Storage!Range, Range
<1>2a. \A i \in DOMAIN log[s] : "ts" \in DOMAIN log[s][i] /\ log[s][i].ts \in Nat
  BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>2b. \A i \in DOMAIN log[s] : log[s][i].ts \in A
  <2>. SUFFICES ASSUME NEW i \in DOMAIN log[s] PROVE log[s][i].ts \in A
    OBVIOUS
  <2>1. log[s][i] \in Range(log[s]) BY DEF Range
  <2>. QED BY <2>1, <1>2, <1>2a
<1>3. A \subseteq Nat /\ IsFiniteSet(A)
  <2>1. \A e \in Range(log[s]) : (IF "ts" \in DOMAIN e THEN e.ts ELSE 0) \in Nat
    BY <1>2a DEF Range
  <2>2. IsFiniteSet(DOMAIN log[s])
    <3>1. DOMAIN log[s] = 1..Len(log[s]) /\ Len(log[s]) \in Nat BY <1>1
    <3>. QED BY <3>1, AgFinInterval
  <2>3. IsFiniteSet(Range(log[s]))
    <3>1. IsFiniteSet({log[s][x] : x \in DOMAIN log[s]}) BY TL!Isa, <2>2, AgFinImage
    <3>. QED BY <3>1 DEF Range
  <2>4. IsFiniteSet({IF "ts" \in DOMAIN e THEN e.ts ELSE 0 : e \in Range(log[s])})
    BY TL!Isa, <2>3, AgFinImage
  <2>. QED BY <1>2, <2>1, <2>4
<1>4. B = {IF ~txnSnapshots[s][tx]["active"] THEN 0 ELSE txnSnapshots[s][tx].ts : tx \in TxId}
  BY <1>1 DEF Storage!ActiveReadTimestamps
<1>5. \A tx \in TxId : txnSnapshots[s][tx].active => txnSnapshots[s][tx].ts \in Nat
  BY <1>1 DEF AgStarted, AgSRec
<1>6. B \subseteq Nat /\ B # {}
  BY <1>4, <1>5
<1>7. IsFiniteSet(B)
  <2>1. B \subseteq {0} \cup {txnSnapshots[s][tx].ts : tx \in shardTxns[s]}
    <3>1. shardTxns[s] = {t \in TxId : txnSnapshots[s][t].active} BY DEF AgInv, AgS1
    <3>. QED BY <1>4, <3>1
  <2>2. IsFiniteSet(shardTxns[s]) BY DEF AgInv, AgS2
  <2>3. IsFiniteSet({txnSnapshots[s][tx].ts : tx \in shardTxns[s]}) BY TL!Isa, <2>2, AgFinImage
  <2>4. IsFiniteSet({0} \cup {txnSnapshots[s][tx].ts : tx \in shardTxns[s]})
    BY TL!Zenon, <2>3, AgFinAdd
  <2>. QED BY <2>1, <2>4, AgFinSub
<1>8. \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts \in B
  BY <1>4
<1>9. IsFiniteSet(A \cup B)
  BY <1>3, <1>7, AgFinUnion
<1>. QED BY <1>2b, <1>3, <1>6, <1>7, <1>8, <1>9

LEMMA AgNextTsProps ==
  ASSUME AgInv, NEW s \in Shard, NEW t0 \in TxId
  PROVE  /\ Storage(s)!NextTs(s) \in Nat
         /\ \A i \in DOMAIN log[s] : log[s][i].ts < Storage(s)!NextTs(s)
         /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < Storage(s)!NextTs(s)
<1>. DEFINE S == Storage(s)!PrepareOrCommitTimestamps(s) \cup Storage(s)!ActiveReadTimestamps(s)
<1>1. /\ S \subseteq Nat /\ IsFiniteSet(S) /\ S # {}
      /\ \A i \in DOMAIN log[s] : log[s][i].ts \in S
      /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts \in S
  BY AgTsBounds
<1>2. AgMax(S) \in S /\ \A y \in S : AgMax(S) >= y
  BY <1>1, AgMaxProp
<1>3. Storage(s)!NextTs(s) = AgMax(S) + 1
  BY AgStorageMaxEq DEF Storage!NextTs
<1>. QED BY <1>1, <1>2, <1>3

LEMMA AgSRVAppend ==
  ASSUME NEW s \in Shard, NEW k, NEW r, NEW e, log[s] \in Seq(AgLE), e \in AgLE,
         log'[s] = Append(log[s], e),
         ~(AgIsCE(e) /\ k \in DOMAIN e.data /\ e.ts <= r)
  PROVE  /\ AgSRSet(s, k, r)' = AgSRSet(s, k, r)
         /\ AgSRV(s, k, r)' = AgSRV(s, k, r)
<1>1. /\ DOMAIN log'[s] = 1..(Len(log[s]) + 1)
      /\ \A j \in 1..Len(log[s]) : log'[s][j] = log[s][j]
      /\ log'[s][Len(log[s]) + 1] = e
      /\ DOMAIN log[s] = 1..Len(log[s])
  BY AgAppendFacts
<1>2. AgSRSet(s, k, r)' = AgSRSet(s, k, r)
  BY <1>1 DEF AgSRSet, AgIsCE
<1>3. AgSRV(s, k, r)' = IF AgSRSet(s, k, r)' = {} THEN NoValue ELSE log'[s][AgMax(AgSRSet(s, k, r)')].data[k]
  BY DEF AgSRV
<1>4. AgSRV(s, k, r) = IF AgSRSet(s, k, r) = {} THEN NoValue ELSE log[s][AgMax(AgSRSet(s, k, r))].data[k]
  BY DEF AgSRV
<1>5. AgSRSet(s, k, r) # {} => log'[s][AgMax(AgSRSet(s, k, r))] = log[s][AgMax(AgSRSet(s, k, r))]
  <2>. SUFFICES ASSUME AgSRSet(s, k, r) # {}
               PROVE log'[s][AgMax(AgSRSet(s, k, r))] = log[s][AgMax(AgSRSet(s, k, r))]
    OBVIOUS
  <2>1. AgMax(AgSRSet(s, k, r)) \in AgSRSet(s, k, r)
    BY AgSRMax
  <2>2. AgMax(AgSRSet(s, k, r)) \in 1..Len(log[s])
    BY <2>1, <1>1 DEF AgSRSet
  <2>. QED BY <2>2, <1>1
<1>. QED BY <1>2, <1>3, <1>4, <1>5

LEMMA AgStepPrepare ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnPrepare(s, tid)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ catalog \in [Keys -> Shard]
      /\ shardTxns \in [Shard -> SUBSET TxId]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. PICK pt : pt = Storage(s)!NextTs(s)
  OBVIOUS
<1>3. PICK m \in msgsPrepare :
        /\ m.shard = s /\ m.tid = tid
        /\ tid \in shardTxns[s]
        /\ msgsVoteCommit' = msgsVoteCommit \cup { [shard |-> s, tid |-> tid, to |-> m.coordinator, prepareTs |-> pt] }
        /\ Storage(s)!PrepareTransaction(s, tid, pt)
        /\ UNCHANGED << rCatalog, shardTxns, shardTxnReqs, aborted, coordInfo, msgsPrepare, ops, coordCommitVotes,
                        catalog, msgsAbort, msgsCommit, shardOps, rtxn, rInCommit, rTxnReadTs, rParticipants, commitIndex >>
  BY <1>2 DEF ShardTxnPrepare, varsRouter
<1>. DEFINE pe == [prepare |-> TRUE, ts |-> pt, tid |-> tid]
<1>4. /\ txnSnapshots[s][tid].active
      /\ ~txnSnapshots[s][tid].prepared
      /\ ~txnSnapshots[s][tid].aborted
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["prepared"] = TRUE, ![s][tid]["prepareTs"] = pt]
      /\ log' = [log EXCEPT ![s] = Append(log[s], pe)]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
  BY <1>3 DEF Storage!PrepareTransaction, Storage!ActiveTransactions, Storage!PrepareTxnToLog
<1>5. /\ pt \in Nat
      /\ \A i \in DOMAIN log[s] : log[s][i].ts < pt
      /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < pt
  BY <1>2, AgNextTsProps
<1>6. AgStarted(s, tid) /\ txnSnapshots[s][tid] \in AgSRec /\ ~txnSnapshots[s][tid].committed
  <2>1. AgStarted(s, tid) BY <1>4 DEF AgStarted
  <2>. QED BY <2>1, <1>1, <1>4 DEF AgInv, AgS3
<1>7. /\ txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["prepared"] = TRUE, !["prepareTs"] = pt]
      /\ txnSnapshots'[s][tid] \in AgSRec
      /\ txnSnapshots'[s][tid].prepared /\ txnSnapshots'[s][tid].prepareTs = pt
      /\ txnSnapshots'[s][tid].active = txnSnapshots[s][tid].active
      /\ txnSnapshots'[s][tid].committed = txnSnapshots[s][tid].committed
      /\ txnSnapshots'[s][tid].aborted = txnSnapshots[s][tid].aborted
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
  BY <1>4, <1>5, <1>6, <1>1 DEF AgSRec
<1>8. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>4, <1>1
<1>9. \A s2 \in Shard, t2 \in TxId :
        /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
        /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
        /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
        /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
        /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
        /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
        /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
        /\ (txnSnapshots[s2][t2].prepared => txnSnapshots'[s2][t2].prepared /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs)
        /\ (txnSnapshots'[s2][t2].prepared => txnSnapshots[s2][t2].prepared \/ (s2 = s /\ t2 = tid))
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId
               PROVE /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
                     /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
                     /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
                     /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
                     /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
                     /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
                     /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
                     /\ (txnSnapshots[s2][t2].prepared => txnSnapshots'[s2][t2].prepared /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs)
                     /\ (txnSnapshots'[s2][t2].prepared => txnSnapshots[s2][t2].prepared \/ (s2 = s /\ t2 = tid))
    OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>7, <1>4 DEF AgStarted
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>8 DEF AgStarted
  <2>. QED BY <2>1, <2>2
<1>10. pe \in AgLE /\ ~AgIsCE(pe) /\ AgIsPE(pe)
  BY <1>5 DEF AgLE, AgPE, AgIsCE, AgIsPE
<1>11. /\ log'[s] = Append(log[s], pe)
       /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
       /\ DOMAIN log'[s] = 1..(Len(log[s]) + 1)
       /\ \A j \in 1..Len(log[s]) : log'[s][j] = log[s][j]
       /\ log'[s][Len(log[s]) + 1] = pe
       /\ DOMAIN log[s] = 1..Len(log[s])
       /\ Len(log[s]) \in Nat
  <2>1. log'[s] = Append(log[s], pe) /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
    BY <1>4, <1>1
  <2>. QED BY <2>1, <1>1, <1>10, AgAppendFacts
<1>12. \A s2 \in Shard : \A i \in DOMAIN log'[s2] :
          \/ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
          \/ s2 = s /\ log'[s2][i] = pe
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2]
               PROVE \/ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
                     \/ s2 = s /\ log'[s2][i] = pe
    OBVIOUS
  <2>1. CASE s2 = s
    <3>1. i \in 1..Len(log[s]) \/ i = Len(log[s]) + 1 BY <2>1, <1>11
    <3>. QED BY <3>1, <2>1, <1>11
  <2>2. CASE s2 # s
    BY <2>2, <1>11
  <2>. QED BY <2>1, <2>2
<1>13. \A s2 \in Shard : \A i \in DOMAIN log[s2] : i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2]
               PROVE i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
    OBVIOUS
  <2>1. CASE s2 = s
    BY <2>1, <1>11
  <2>2. CASE s2 # s
    BY <2>2, <1>11
  <2>. QED BY <2>1, <2>2
<1>14. \A s2 \in Shard, k \in Keys, r \in Nat : AgSRV(s2, k, r)' = AgSRV(s2, k, r) /\ AgSRSet(s2, k, r)' = AgSRSet(s2, k, r)
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW k \in Keys, NEW r \in Nat
               PROVE AgSRV(s2, k, r)' = AgSRV(s2, k, r) /\ AgSRSet(s2, k, r)' = AgSRSet(s2, k, r)
    OBVIOUS
  <2>1. CASE s2 = s
    BY TL!Zenon, <2>1, <1>10, <1>11, <1>1, AgSRVAppend
  <2>2. CASE s2 # s
    BY <2>2, <1>11 DEF AgSRV, AgSRSet, AgIsCE
  <2>. QED BY <2>1, <2>2
<1>15. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  BY <1>6 DEF AgInv, AgS4
<1>16. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId /\ log[s2][i].ts \in Nat
  BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>17. \A t2 \in TxId : AgPrepStable(t2)
  BY <1>9 DEF AgPrepStable
<1>18. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2].ts \in Nat
  BY <1>1 DEF AgSRec
\* ---------------- typing
<1>20. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>4, <1>7, <1>1
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>7, <1>8, <1>9, <1>1
  <2>3. log' \in [Shard -> Seq(AgLE)]
    BY <1>4, <1>10, <1>1
  <2>4. txnStatus' \in [Shard -> [TxId -> AgStatus]]
    BY <1>4, <1>1 DEF Storage!STATUS_OK, AgStatus
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>3 DEF AgInv, AgTypeOK
\* ---------------- storage invariants
<1>21. (AgS1 /\ AgS2 /\ AgS3)'
  BY <1>3, <1>9 DEF AgInv, AgS1, AgS2, AgS3
<1>22. AgS4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE txnSnapshots'[s2][log'[s2][i].tid].committed
    BY DEF AgS4
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>. QED BY <2>1, <1>16, <1>9 DEF AgInv, AgS4
<1>23. AgS5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
               PROVE \E i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) /\ log'[s2][i].tid = t2
    BY DEF AgS5
  <2>1. PICK i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) /\ log[s2][i].tid = t2 BY <1>9 DEF AgInv, AgS5
  <2>. QED BY <2>1, <1>13
<1>24. AgS6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      AgIsCE(log'[s2][i]), AgIsCE(log'[s2][j]), log'[s2][i].tid = log'[s2][j].tid
               PROVE i = j
    BY DEF AgS6
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>2. j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <1>12, <1>10
  <2>. QED BY <2>1, <2>2 DEF AgInv, AgS6
<1>25. AgS7'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', txnSnapshots'[s2][t2].prepared
               PROVE \E i \in DOMAIN log'[s2] : AgIsPE(log'[s2][i]) /\ log'[s2][i].tid = t2
    BY DEF AgS7
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. Len(log[s]) + 1 \in DOMAIN log'[s] /\ log'[s][Len(log[s]) + 1] = pe BY <1>11
    <3>. QED BY <3>1, <2>1, <1>10
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. AgStarted(s2, t2) /\ txnSnapshots[s2][t2].prepared BY <2>2, <1>9
    <3>2. PICK i \in DOMAIN log[s2] : AgIsPE(log[s2][i]) /\ log[s2][i].tid = t2 BY <3>1 DEF AgInv, AgS7
    <3>. QED BY <3>2, <1>13
  <2>. QED BY <2>1, <2>2
<1>26. AgS8'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE log'[s2][i].ts > txnSnapshots'[s2][log'[s2][i].tid].ts
    BY DEF AgS8
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>. QED BY <2>1, <1>16, <1>9 DEF AgInv, AgS8
<1>27. AgS9'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', txnSnapshots'[s2][t2].prepared
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t2].ts
    BY DEF AgS9
  <2>1. CASE s2 = s /\ t2 = tid
    BY <2>1, <1>7, <1>5, <1>4
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>8 DEF AgInv, AgS9, AgStarted
  <2>. QED BY <2>1, <2>2
<1>28. AgS10'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE /\ DOMAIN log'[s2][i].data = txnSnapshots'[s2][log'[s2][i].tid].writeSet
                     /\ \A k \in DOMAIN log'[s2][i].data : log'[s2][i].data[k] = log'[s2][i].tid
    BY DEF AgS10
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>. QED BY <2>1, <1>16, <1>9 DEF AgInv, AgS10
<1>29. (AgS11 /\ AgS12)'
  BY <1>9 DEF AgInv, AgS11, AgS12
<1>30. AgS13'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \in txnSnapshots'[s2][t2].writeSet,
                      NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i]), k \in DOMAIN log'[s2][i].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][t2].ts
    BY DEF AgS13
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>. QED BY <2>1, <1>9 DEF AgInv, AgS13
<1>31. AgS14'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW k \in Keys, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      i < j, AgIsCE(log'[s2][i]), k \in DOMAIN log'[s2][i].data, AgIsCE(log'[s2][j]), k \in DOMAIN log'[s2][j].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][log'[s2][j].tid].ts
    BY DEF AgS14
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>12, <1>10
  <2>2. j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <1>12, <1>10
  <2>. QED BY <2>1, <2>2, <1>16, <1>9 DEF AgInv, AgS14
<1>32. AgS15'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, k)'
               PROVE txnSnapshots'[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots[s2][t2].ts)'
    BY DEF AgS15
  <2>1. txnSnapshots[s2][t2].active /\ k \notin txnSnapshots[s2][t2].writeSet
        /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
    BY <1>9
  <2>2. txnSnapshots[s2][t2].ts \in Nat BY <2>1, <1>18 DEF AgStarted
  <2>3. AgTrig(s2, t2, k) => AgTrig(s2, t2, k)'
    BY <1>13, <1>9 DEF AgTrig
  <2>4. txnSnapshots[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots[s2][t2].ts)
    BY TL!SMTT("r30"), <2>1, <2>3 DEF AgInv, AgS15
  <2>5. AgSRV(s2, k, txnSnapshots[s2][t2].ts)' = AgSRV(s2, k, txnSnapshots[s2][t2].ts)
    BY <2>1, <2>2, <1>14
  <2>. QED BY <2>1, <2>4, <2>5
\* ---------------- shard-op invariants
<1>33. (AgO1 /\ AgO2 /\ AgO3)'
  BY <1>3, <1>9 DEF AgInv, AgO1, AgO2, AgO3
<1>34. AgO4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                      NEW i \in DOMAIN shardOps[s2][t2], shardOps[s2][t2][i].op = "read"
               PROVE shardOps[s2][t2][i].value =
                       IF \E j \in 1..(i-1) : shardOps[s2][t2][j].op = "write" /\ shardOps[s2][t2][j].key = shardOps[s2][t2][i].key
                       THEN t2 ELSE AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)'
    BY <1>3 DEF AgO4
  <2>1. ~txnSnapshots[s2][t2].aborted /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts BY <1>9
  <2>2. shardOps[s2][t2] # <<>> BY <1>1
  <2>3. txnSnapshots[s2][t2].active \/ txnSnapshots[s2][t2].committed BY <2>2 DEF AgInv, AgO1
  <2>4. txnSnapshots[s2][t2].ts \in Nat BY <2>3, <1>18 DEF AgStarted
  <2>5. shardOps[s2][t2][i].key \in Keys BY <1>1 DEF AgOpT
  <2>6. AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)' = AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)
    BY <2>1, <2>4, <2>5, <1>14, <1>3
  <2>. QED BY <2>1, <2>6 DEF AgInv, AgO4
<1>35. AgO5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read", shardOps[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY <1>3 DEF AgO5
  <2>1. txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts BY <1>9
  <2>2. CASE s2 = s /\ t2 = tid
    <3>1. txnSnapshots'[s2][t2].prepareTs = pt BY <2>2, <1>7
    <3>2. shardOps[s][t] # <<>> BY <2>2, <1>1
    <3>3. txnSnapshots[s][t].active \/ txnSnapshots[s][t].committed BY <3>2 DEF AgInv, AgO1
    <3>4. CASE txnSnapshots[s][t].active
      BY <3>4, <3>1, <2>1, <2>2, <1>5
    <3>5. CASE txnSnapshots[s][t].committed
      <4>1. PICK ci \in DOMAIN log[s] : AgIsCE(log[s][ci]) /\ log[s][ci].tid = t BY <3>5 DEF AgInv, AgS5
      <4>2. log[s][ci].ts > txnSnapshots[s][t].ts BY <4>1 DEF AgInv, AgS8
      <4>3. log[s][ci].ts < pt BY <4>1, <1>5
      <4>4. txnSnapshots[s][t].ts \in Nat BY <3>5, <1>18 DEF AgStarted
      <4>. QED BY <4>2, <4>3, <4>4, <3>1, <2>1, <2>2, <1>16, <1>5
    <3>. QED BY <3>3, <3>4, <3>5
  <2>3. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
          /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
      BY <2>3, <1>8
    <3>. QED BY <3>1, <2>1 DEF AgInv, AgO5
  <2>. QED BY <2>2, <2>3
\* ---------------- committed-op invariants
<1>36. (AgC1 /\ AgC2 /\ AgC4)'
  <2>1. AgC1'
    <3>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE /\ txnSnapshots'[catalog[ops[t][i].key]][t].committed
                       /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                       /\ (ops[t][i].op = "write" => ops[t][i].value = t)
      BY <1>3 DEF AgC1
    <3>1. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>. QED BY <3>1, <1>9 DEF AgInv, AgC1
  <2>2. AgC2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE \A j \in DOMAIN shardOps[s2][t2] : \E i \in DOMAIN ops[t2] : ops[t2][i] = shardOps[s2][t2][j]
      BY <1>3 DEF AgC2
    <3>. QED BY <1>9 DEF AgInv, AgC2
  <2>3. AgC4' BY TL!Zenon, <1>3 DEF AgInv, AgC4
  <2>. QED BY <2>1, <2>2, <2>3
<1>37. AgC3'
  <2>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "read"
               PROVE ops[t][i].value =
                       IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                       THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)'
    BY <1>3 DEF AgC3
  <2>1. ops[t][i] \in AgOpT BY DEF AgInv, AgTypeOK
  <2>2. catalog[ops[t][i].key] \in Shard /\ ops[t][i].key \in Keys BY <2>1, <1>1 DEF AgOpT
  <2>3. txnSnapshots[catalog[ops[t][i].key]][t].committed BY DEF AgInv, AgC1
  <2>4. txnSnapshots[catalog[ops[t][i].key]][t].ts \in Nat BY <2>2, <2>3, <1>18 DEF AgStarted
  <2>5. txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts BY <2>2, <1>9
  <2>6. AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)'
          = AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)
    BY <2>2, <2>4, <2>5, <1>14, <1>3
  <2>. QED BY <2>6 DEF AgInv, AgC3
\* ---------------- router invariants
<1>38. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5)'
  <2>1. (AgR1 /\ AgR2 /\ AgR5)' BY <1>3 DEF AgInv, AgR1, AgR2, AgR5, AgRtr, AgReqOK, AgPList
  <2>2. AgR3' BY <1>3, <1>9 DEF AgInv, AgR3, AgRtr, AgShardsOf
  <2>3. AgR4' BY <1>3, <1>9 DEF AgInv, AgR4, AgRtr
  <2>. QED BY <2>1, <2>2, <2>3
\* ---------------- coordinator invariants
<1>39. (AgK1 /\ AgK2)'
  BY <1>3, <1>9 DEF AgInv, AgK1, AgK2, AgRtr, AgPList
<1>40. AgK3'
  <2>. SUFFICES ASSUME NEW mv \in msgsVoteCommit'
               PROVE /\ mv.shard \in Shard /\ mv.tid \in TxId
                     /\ AgStarted(mv.shard, mv.tid)' /\ txnSnapshots'[mv.shard][mv.tid].prepared
                     /\ mv.prepareTs = txnSnapshots'[mv.shard][mv.tid].prepareTs
    BY DEF AgK3
  <2>1. CASE mv \in msgsVoteCommit
    <3>1. mv.shard \in Shard /\ mv.tid \in TxId /\ AgStarted(mv.shard, mv.tid) /\ txnSnapshots[mv.shard][mv.tid].prepared
          /\ mv.prepareTs = txnSnapshots[mv.shard][mv.tid].prepareTs
      BY <2>1 DEF AgInv, AgK3
    <3>. QED BY <3>1, <1>9
  <2>2. CASE mv \notin msgsVoteCommit
    <3>1. mv = [shard |-> s, tid |-> tid, to |-> m.coordinator, prepareTs |-> pt] BY <2>2, <1>3
    <3>. QED BY <3>1, <1>7, <1>9, <1>6
  <2>. QED BY <2>1, <2>2
<1>41. AgK4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW v \in coordCommitVotes[s2][t2]
               PROVE AgStarted(v[1], t2)' /\ txnSnapshots'[v[1]][t2].prepared /\ v[2] = txnSnapshots'[v[1]][t2].prepareTs
    BY <1>3 DEF AgK4
  <2>1. AgStarted(v[1], t2) /\ txnSnapshots[v[1]][t2].prepared /\ v[2] = txnSnapshots[v[1]][t2].prepareTs
    BY DEF AgInv, AgK4
  <2>2. v[1] \in Shard BY <1>1
  <2>. QED BY <2>1, <2>2, <1>9
<1>42. AgK5'
  <2>. SUFFICES ASSUME NEW mc \in msgsCommit PROVE AgMsgOK(mc)'
    BY <1>3, AgK5EqP
  <2>1. AgMsgOK(mc) BY AgK5Eq DEF AgInv
  <2>2. mc.tid \in TxId BY <2>1 DEF AgMsgOK
  <2>. QED BY <2>1, <2>2, <1>17, <1>3, <1>1, AgMsgOKPres2
<1>43. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2] PROVE AgCEOKi(s2, i)'
    BY AgK6EqP
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ AgIsCE(log[s2][i])
    <3>1. AgCEOKi(s2, i) BY <2>1, AgK6Eq DEF AgInv
    <3>2. log[s2][i].tid \in TxId BY <2>1, <1>16
    <3>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
      <4>1. ~(s2 = s /\ log[s2][i].tid = tid) BY <1>15, <2>1
      <4>. QED BY <4>1, <3>2, <1>8
    <3>. QED BY <3>1, <3>2, <3>3, <2>1, <1>17, <1>3, <1>1, AgCEOKPres
  <2>3. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ ~AgIsCE(log[s2][i])
    BY <2>3 DEF AgCEOKi
  <2>2. CASE ~(i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i])
    <3>1. log'[s2][i] = pe BY <2>2, <1>12
    <3>. QED BY <3>1, <1>10 DEF AgCEOKi
  <2>. QED BY <2>1, <2>2, <2>3
<1>. QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31,
            <1>32, <1>33, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40, <1>41, <1>42, <1>43 DEF AgInv

AgCommitFacts(s, tid, m, ce, cts) ==
  /\ m \in msgsCommit /\ m.shard = s /\ m.tid = tid
  /\ msgsCommit' = msgsCommit \ {m}
  /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
  /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
  /\ ops' = [ops EXCEPT ![tid] = ops[tid] \o shardOps[s][tid]]
  /\ UNCHANGED << rCatalog, coordInfo, msgsPrepare, msgsVoteCommit, coordCommitVotes, catalog, msgsAbort, aborted,
                  shardOps, rtxn, rInCommit, rTxnReadTs, rParticipants, commitIndex >>
  /\ tid \in shardTxns[s]
  /\ txnSnapshots[s][tid].active /\ ~txnSnapshots[s][tid].aborted
  /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["active"] = FALSE, ![s][tid]["committed"] = TRUE]
  /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
  /\ log' = [log EXCEPT ![s] = Append(log[s], ce)]
  /\ ce \in AgLE /\ AgIsCE(ce) /\ ~AgIsPE(ce) /\ ce.ts = cts /\ ce.tid = tid
  /\ DOMAIN ce.data = txnSnapshots[s][tid].writeSet
  /\ \A k \in DOMAIN ce.data : ce.data[k] = txnSnapshots[s][tid].data[k]
  /\ cts \in Nat /\ cts > txnSnapshots[s][tid].ts
  /\ \/ /\ ~txnSnapshots[s][tid].prepared /\ m.commitTs = NoValue
        /\ \A i \in DOMAIN log[s] : log[s][i].ts < cts
        /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts
     \/ /\ txnSnapshots[s][tid].prepared /\ m.commitTs # NoValue
        /\ cts = m.commitTs /\ cts >= txnSnapshots[s][tid].prepareTs

LEMMA AgCommitEffect ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnCommit(s, tid)
  PROVE  \E m, ce, cts : AgCommitFacts(s, tid, m, ce, cts)
<1>. USE SnapshotConfiguration
<1>1. /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. PICK m \in msgsCommit :
        /\ tid \in shardTxns[s]
        /\ m.shard = s /\ m.tid = tid
        /\ msgsCommit' = msgsCommit \ {m}
        /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
        /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
        /\ ops' = [ops EXCEPT ![tid] = ops[tid] \o shardOps[s][tid]]
        /\ \/ /\ m.commitTs = NoValue
              /\ Storage(s)!CommitTransaction(s, tid, Storage(s)!NextTs(s))
           \/ /\ m.commitTs # NoValue
              /\ Storage(s)!CommitPreparedTransaction(s, tid, m.commitTs, m.commitTs)
        /\ UNCHANGED << rCatalog, coordInfo, msgsPrepare, msgsVoteCommit, coordCommitVotes, catalog, msgsAbort, aborted,
                        shardOps, rtxn, rInCommit, rTxnReadTs, rParticipants, commitIndex >>
  BY DEF ShardTxnCommit, varsRouter
<1>. DEFINE WS == txnSnapshots[s][tid].writeSet
            D == [key \in WS |-> txnSnapshots[s][tid].data[key]]
<1>3. Storage(s)!SnapshotUpdatedKeys(s, tid) = WS
  <2>1. txnSnapshots[s][tid].active => WS \subseteq Keys
    <3>. SUFFICES ASSUME txnSnapshots[s][tid].active PROVE WS \subseteq Keys
      OBVIOUS
    <3>1. txnSnapshots[s][tid] \in AgSRec BY <1>1 DEF AgStarted
    <3>. QED BY <3>1 DEF AgSRec
  <2>. QED BY <2>1, <1>2 DEF Storage!SnapshotUpdatedKeys, Storage!ActiveTransactions, AgInv, AgS1
<1>4. txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec
  <2>1. txnSnapshots[s][tid].active BY <1>2 DEF AgInv, AgS1
  <2>. QED BY <2>1, <1>1 DEF AgStarted
<1>5. D \in AgDataT
  <2>1. WS \subseteq Keys /\ \A key \in WS : txnSnapshots[s][tid].data[key] \in AgVals
    BY <1>4 DEF AgSRec
  <2>. QED BY <2>1 DEF AgDataT
<1>6. CASE /\ m.commitTs = NoValue
           /\ Storage(s)!CommitTransaction(s, tid, Storage(s)!NextTs(s))
  <2>. DEFINE cts == Storage(s)!NextTs(s)
              ce == [data |-> D, ts |-> cts, tid |-> tid]
  <2>1. /\ cts \in Nat
        /\ \A i \in DOMAIN log[s] : log[s][i].ts < cts
        /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts
    BY AgNextTsProps
  <2>2. /\ ~txnSnapshots[s][tid].prepared /\ ~txnSnapshots[s][tid].aborted
        /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["active"] = FALSE, ![s][tid]["committed"] = TRUE]
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
        /\ log' = [log EXCEPT ![s] = Append(log[s], ce)]
    <3>1. Storage(s)!CommitLogEntry(s, tid, cts) = ce
      BY <1>3 DEF Storage!CommitLogEntry
    <3>. QED BY <1>6, <3>1, <1>4 DEF Storage!CommitTransaction, Storage!ActiveTransactions, Storage!PreparedTransactions,
                                    Storage!CommitTxnToLog
  <2>3. ce \in AgLE /\ AgIsCE(ce) /\ ~AgIsPE(ce)
    BY <2>1, <1>5 DEF AgLE, AgCE1, AgIsCE, AgIsPE
  <2>4. cts > txnSnapshots[s][tid].ts
    BY <2>1, <1>4
  <2>5. AgCommitFacts(s, tid, m, ce, cts)
    BY <1>2, <1>4, <1>6, <2>1, <2>2, <2>3, <2>4 DEF AgCommitFacts
  <2>. QED BY <2>5
<1>7. CASE /\ m.commitTs # NoValue
           /\ Storage(s)!CommitPreparedTransaction(s, tid, m.commitTs, m.commitTs)
  <2>0. m.commitTs \in Nat
    <3>1. AgMsgOK(m) BY AgK5Eq DEF AgInv
    <3>. QED BY <3>1, <1>7 DEF AgMsgOK
  <2>1. /\ txnSnapshots[s][tid].prepared /\ ~txnSnapshots[s][tid].aborted
        /\ m.commitTs >= txnSnapshots[s][tid].prepareTs
        /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["active"] = FALSE, ![s][tid]["committed"] = TRUE]
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
        /\ log' = [log EXCEPT ![s] = Append(log[s], [data |-> D, ts |-> m.commitTs, tid |-> tid] @@ [durableTs |-> m.commitTs])]
    <3>1. Storage(s)!CommitLogEntry(s, tid, m.commitTs) = [data |-> D, ts |-> m.commitTs, tid |-> tid]
      BY <1>3 DEF Storage!CommitLogEntry
    <3>. QED BY TL!Zenon, <1>7, <3>1, <1>4 DEF Storage!CommitPreparedTransaction, Storage!ActiveTransactions, Storage!PreparedTransactions,
                                    Storage!CommitTxnToLogWithDurable
  <2>1a. txnSnapshots[s][tid].prepared /\ m.commitTs >= txnSnapshots[s][tid].prepareTs
    BY TL!Zenon, <2>1
  <2>2. m.commitTs > txnSnapshots[s][tid].ts
    <3>0. AgS9 BY DEF AgInv
    <3>1. txnSnapshots[s][tid].prepareTs > txnSnapshots[s][tid].ts
      BY <3>0, <2>1a, <1>4 DEF AgS9, AgStarted
    <3>2. txnSnapshots[s][tid].prepareTs \in Nat /\ txnSnapshots[s][tid].ts \in Nat BY <1>4 DEF AgSRec
    <3>. QED BY <3>1, <3>2, <2>1a, <2>0
  <2>3. PICK ce : ce = [data |-> D, ts |-> m.commitTs, tid |-> tid, durableTs |-> m.commitTs]
    OBVIOUS
  <2>4. [data |-> D, ts |-> m.commitTs, tid |-> tid] @@ [durableTs |-> m.commitTs] = ce
    BY TL!Isa, <2>3
  <2>5. log' = [log EXCEPT ![s] = Append(log[s], ce)]
    BY TL!Zenon, <2>1, <2>4
  <2>6. ce \in AgLE /\ AgIsCE(ce) /\ ~AgIsPE(ce) /\ ce.ts = m.commitTs /\ ce.tid = tid /\ ce.data = D
    BY <2>0, <2>3, <1>5 DEF AgLE, AgCE2, AgIsCE, AgIsPE
  <2>7. AgCommitFacts(s, tid, m, ce, m.commitTs)
    BY TL!Isa, <1>2, <1>4, <1>7, <2>0, <2>1, <2>2, <2>5, <2>6 DEF AgCommitFacts
  <2>. QED BY <2>7
<1>. QED BY <1>2, <1>6, <1>7

LEMMA AgCEOKNew ==
  ASSUME NEW s \in Shard, NEW i, NEW tt \in TxId, NEW c,
         AgIsCE(log'[s][i]), log'[s][i].tid = tt, log'[s][i].ts = c,
         \E r \in Router : /\ AgRtr(r, tt) /\ rInCommit[r][tt]
                           /\ IF txnSnapshots[s][tt].prepared
                              THEN AgAllPrep(rParticipants[r][tt], tt) /\ c = AgTwoPCTs(rParticipants[r][tt], tt)
                              ELSE AgOnePC(rParticipants[r][tt]),
         UNCHANGED << rTxnReadTs, rParticipants, rInCommit >>,
         AgPrepStable(tt),
         txnSnapshots'[s][tt].prepared = txnSnapshots[s][tt].prepared,
         rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  PROVE  AgCEOKi(s, i)'
<1>1. PICK r \in Router : /\ AgRtr(r, tt) /\ rInCommit[r][tt]
                          /\ IF txnSnapshots[s][tt].prepared
                             THEN AgAllPrep(rParticipants[r][tt], tt) /\ c = AgTwoPCTs(rParticipants[r][tt], tt)
                             ELSE AgOnePC(rParticipants[r][tt])
  OBVIOUS
<1>. DEFINE rp == rParticipants[r][tt]
<1>2. AgShardsOf(rp) \subseteq Shard
  BY DEF AgShardsOf
<1>3. /\ AgRtr(r, tt)' /\ rInCommit'[r][tt]
      /\ AgOnePC(rParticipants[r][tt])' = AgOnePC(rp)
  BY <1>1 DEF AgRtr, AgOnePC
<1>4. AgAllPrep(rp, tt) =>
        /\ AgAllPrep(rParticipants[r][tt], tt)'
        /\ AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
  <2>. SUFFICES ASSUME AgAllPrep(rp, tt)
               PROVE /\ AgAllPrep(rParticipants[r][tt], tt)'
                     /\ AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
    OBVIOUS
  <2>1. \A p \in AgShardsOf(rp) : AgStarted(p, tt) /\ txnSnapshots[p][tt].prepared
    BY DEF AgAllPrep
  <2>2. \A p \in AgShardsOf(rp) :
          /\ AgStarted(p, tt)' /\ txnSnapshots'[p][tt].prepared
          /\ txnSnapshots'[p][tt].prepareTs = txnSnapshots[p][tt].prepareTs
    BY <2>1, <1>2 DEF AgPrepStable
  <2>3. AgAllPrep(rParticipants[r][tt], tt)'
    BY <2>2 DEF AgAllPrep, AgShardsOf
  <2>4. {txnSnapshots'[p][tt].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][tt].prepareTs : p \in AgShardsOf(rp)}
    BY <2>2
  <2>5. AgTwoPCTs(rParticipants[r][tt], tt)' = AgTwoPCTs(rp, tt)
    BY <2>4 DEF AgTwoPCTs, AgShardsOf
  <2>. QED BY <2>3, <2>5
<1>5. \E r2 \in Router :
       /\ AgRtr(r2, tt)' /\ rInCommit'[r2][tt]
       /\ IF txnSnapshots'[s][tt].prepared
          THEN /\ AgAllPrep(rParticipants[r2][tt], tt)'
               /\ c = AgTwoPCTs(rParticipants[r2][tt], tt)'
          ELSE AgOnePC(rParticipants[r2][tt])'
  BY <1>1, <1>3, <1>4
<1>. QED BY <1>5 DEF AgCEOKi, AgIsCE

LEMMA AgStepCommit ==
  ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnCommit(s, tid)
  PROVE  AgInv'
<1>. USE SnapshotConfiguration
<1>0. PICK m, ce, cts : AgCommitFacts(s, tid, m, ce, cts)
  BY AgCommitEffect
<1>1. /\ shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]]
      /\ txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
      /\ ops \in [TxId -> Seq(AgOpT)]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
      /\ catalog \in [Keys -> Shard]
      /\ shardTxns \in [Shard -> SUBSET TxId]
      /\ rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
      /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>2. /\ m \in msgsCommit /\ m.shard = s /\ m.tid = tid
      /\ msgsCommit' = msgsCommit \ {m}
      /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
      /\ ops' = [ops EXCEPT ![tid] = ops[tid] \o shardOps[s][tid]]
      /\ UNCHANGED << rCatalog, coordInfo, msgsPrepare, msgsVoteCommit, coordCommitVotes, catalog, msgsAbort, aborted,
                      shardOps, rtxn, rInCommit, rTxnReadTs, rParticipants, commitIndex >>
      /\ tid \in shardTxns[s]
      /\ txnSnapshots[s][tid].active /\ ~txnSnapshots[s][tid].aborted
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid]["active"] = FALSE, ![s][tid]["committed"] = TRUE]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = Storage(s)!STATUS_OK]
      /\ log' = [log EXCEPT ![s] = Append(log[s], ce)]
  BY <1>0 DEF AgCommitFacts
<1>3. /\ ce \in AgLE /\ AgIsCE(ce) /\ ~AgIsPE(ce) /\ ce.ts = cts /\ ce.tid = tid
      /\ DOMAIN ce.data = txnSnapshots[s][tid].writeSet
      /\ \A k \in DOMAIN ce.data : ce.data[k] = txnSnapshots[s][tid].data[k]
      /\ cts \in Nat /\ cts > txnSnapshots[s][tid].ts
      /\ \/ /\ ~txnSnapshots[s][tid].prepared /\ m.commitTs = NoValue
            /\ \A i \in DOMAIN log[s] : log[s][i].ts < cts
            /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts
         \/ /\ txnSnapshots[s][tid].prepared /\ m.commitTs # NoValue
            /\ cts = m.commitTs /\ cts >= txnSnapshots[s][tid].prepareTs
  BY <1>0 DEF AgCommitFacts
<1>4. /\ AgStarted(s, tid) /\ txnSnapshots[s][tid] \in AgSRec /\ ~txnSnapshots[s][tid].committed
      /\ txnSnapshots[s][tid].ts \in Nat /\ txnSnapshots[s][tid].prepareTs \in Nat
  <2>1. AgStarted(s, tid) BY <1>2 DEF AgStarted
  <2>2. txnSnapshots[s][tid] \in AgSRec BY <2>1, <1>1
  <2>. QED BY <2>1, <2>2, <1>2 DEF AgInv, AgS3, AgSRec
<1>5. /\ txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !["active"] = FALSE, !["committed"] = TRUE]
      /\ txnSnapshots'[s][tid] \in AgSRec
      /\ ~txnSnapshots'[s][tid].active /\ txnSnapshots'[s][tid].committed /\ ~txnSnapshots'[s][tid].aborted
      /\ txnSnapshots'[s][tid].aborted = txnSnapshots[s][tid].aborted
      /\ txnSnapshots'[s][tid].prepared = txnSnapshots[s][tid].prepared
      /\ txnSnapshots'[s][tid].prepareTs = txnSnapshots[s][tid].prepareTs
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
  BY <1>2, <1>4, <1>1 DEF AgSRec
<1>6. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>2, <1>1
<1>7. \A s2 \in Shard, t2 \in TxId :
        /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
        /\ (txnSnapshots[s2][t2].committed => txnSnapshots'[s2][t2].committed)
        /\ (txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active)
        /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
        /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
        /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
        /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
        /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
        /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId
               PROVE /\ AgStarted(s2, t2)' = AgStarted(s2, t2)
                     /\ (txnSnapshots[s2][t2].committed => txnSnapshots'[s2][t2].committed)
                     /\ (txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active)
                     /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
                     /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
                     /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
                     /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
                     /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
                     /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
    OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. AgStarted(s2, t2)' /\ AgStarted(s2, t2) BY <2>1, <1>4, <1>5 DEF AgStarted
    <3>. QED BY <3>1, <2>1, <1>5
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    BY <2>2, <1>6 DEF AgStarted
  <2>. QED BY <2>1, <2>2
<1>8. /\ log'[s] = Append(log[s], ce)
      /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
      /\ DOMAIN log'[s] = 1..(Len(log[s]) + 1)
      /\ \A j \in 1..Len(log[s]) : log'[s][j] = log[s][j]
      /\ log'[s][Len(log[s]) + 1] = ce
      /\ DOMAIN log[s] = 1..Len(log[s])
      /\ Len(log[s]) \in Nat
  <2>1. log'[s] = Append(log[s], ce) /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
    BY <1>2, <1>1
  <2>. QED BY <2>1, <1>1, <1>3, AgAppendFacts
<1>9. \A s2 \in Shard : \A i \in DOMAIN log'[s2] :
         \/ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
         \/ s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2]
               PROVE \/ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
                     \/ s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    OBVIOUS
  <2>1. CASE s2 = s
    <3>1. i \in 1..Len(log[s]) \/ i = Len(log[s]) + 1 BY <2>1, <1>8
    <3>. QED BY <3>1, <2>1, <1>8
  <2>2. CASE s2 # s
    BY <2>2, <1>8
  <2>. QED BY <2>1, <2>2
<1>10. \A s2 \in Shard : \A i \in DOMAIN log[s2] : i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2]
               PROVE i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
    OBVIOUS
  <2>1. CASE s2 = s BY <2>1, <1>8
  <2>2. CASE s2 # s BY <2>2, <1>8
  <2>. QED BY <2>1, <2>2
<1>11. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  BY <1>4 DEF AgInv, AgS4
<1>12. \A s2 \in Shard : \A i \in DOMAIN log[s2] : log[s2][i].tid \in TxId /\ log[s2][i].ts \in Nat
  BY <1>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>13. \A k \in DOMAIN ce.data : ce.data[k] = tid
  <2>1. \A k \in txnSnapshots[s][tid].writeSet : txnSnapshots[s][tid].data[k] = tid
    BY <1>4 DEF AgInv, AgS11
  <2>. QED BY <2>1, <1>3
<1>14. \A t2 \in TxId : AgPrepStable(t2)
  BY <1>7 DEF AgPrepStable
<1>15. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2].ts \in Nat
  BY <1>1 DEF AgSRec
\* the key timestamp property: readers of a key written by the committing transaction read below its commit timestamp
<1>16. \A t2 \in TxId, k \in Keys :
          (\E i \in DOMAIN shardOps[s][t2] : shardOps[s][t2][i].op = "read" /\ shardOps[s][t2][i].key = k)
          /\ k \in DOMAIN ce.data
          => cts > txnSnapshots[s][t2].ts
  <2>. SUFFICES ASSUME NEW t2 \in TxId, NEW k \in Keys,
                      \E i \in DOMAIN shardOps[s][t2] : shardOps[s][t2][i].op = "read" /\ shardOps[s][t2][i].key = k,
                      k \in DOMAIN ce.data
               PROVE cts > txnSnapshots[s][t2].ts
    OBVIOUS
  <2>0. CASE t2 = tid
    BY <2>0, <1>3
  <2>1. CASE t2 # tid
    <3>1. shardOps[s][t2] # <<>> BY <1>1
    <3>2. txnSnapshots[s][t2].active \/ txnSnapshots[s][t2].committed BY <3>1 DEF AgInv, AgO1
    <3>3. txnSnapshots[s][t2].ts \in Nat BY <3>2, <1>15 DEF AgStarted
    <3>a. ~txnSnapshots[s][tid].prepared =>
             /\ \A i \in DOMAIN log[s] : log[s][i].ts < cts
             /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts
      BY <1>3
    <3>b. txnSnapshots[s][tid].prepared => cts >= txnSnapshots[s][tid].prepareTs
      BY <1>3
    <3>4. CASE ~txnSnapshots[s][tid].prepared
      <4>0. /\ \A i \in DOMAIN log[s] : log[s][i].ts < cts
            /\ \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts
        BY <3>4, <3>a
      <4>1. CASE txnSnapshots[s][t2].active
        <5>1. txnSnapshots[s][t2].ts < cts BY <4>1, <4>0
        <5>. QED BY <5>1, <3>3, <1>3
      <4>2. CASE txnSnapshots[s][t2].committed
        <5>1. PICK ci \in DOMAIN log[s] : AgIsCE(log[s][ci]) /\ log[s][ci].tid = t2 BY <4>2 DEF AgInv, AgS5
        <5>2. log[s][ci].ts > txnSnapshots[s][t2].ts BY <5>1 DEF AgInv, AgS8
        <5>3. log[s][ci].ts < cts BY <5>1, <4>0
        <5>. QED BY <5>2, <5>3, <3>3, <1>12, <1>3
      <4>. QED BY <3>2, <4>1, <4>2
    <3>5. CASE txnSnapshots[s][tid].prepared
      <4>0. cts >= txnSnapshots[s][tid].prepareTs BY <3>5, <3>b
      <4>1. k \in txnSnapshots[s][tid].writeSet BY <1>3
      <4>2. txnSnapshots[s][tid].prepareTs > txnSnapshots[s][t2].ts
        BY <4>1, <3>5, <2>1, <1>2 DEF AgInv, AgO5
      <4>. QED BY <4>0, <4>2, <3>3, <1>4, <1>3
    <3>. QED BY <3>4, <3>5
  <2>. QED BY <2>0, <2>1
<1>17. \A s2 \in Shard, k \in Keys, r \in Nat :
          ~(s2 = s /\ k \in DOMAIN ce.data /\ cts <= r) => AgSRV(s2, k, r)' = AgSRV(s2, k, r)
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW k \in Keys, NEW r \in Nat, ~(s2 = s /\ k \in DOMAIN ce.data /\ cts <= r)
               PROVE AgSRV(s2, k, r)' = AgSRV(s2, k, r)
    OBVIOUS
  <2>1. CASE s2 = s
    <3>1. ~(AgIsCE(ce) /\ k \in DOMAIN ce.data /\ ce.ts <= r) BY <2>1, <1>3
    <3>. QED BY TL!Isa, <2>1, <3>1, <1>3, <1>8, <1>1, AgSRVAppend
  <2>2. CASE s2 # s
    BY TL!Zenon, <2>2, <1>8 DEF AgSRV, AgSRSet, AgIsCE
  <2>. QED BY <2>1, <2>2
\* reads recorded on shard s are stable
<1>18. \A t2 \in TxId, k \in Keys :
          (\E i \in DOMAIN shardOps[s][t2] : shardOps[s][t2][i].op = "read" /\ shardOps[s][t2][i].key = k)
          /\ txnSnapshots[s][t2].ts \in Nat
          => AgSRV(s, k, txnSnapshots[s][t2].ts)' = AgSRV(s, k, txnSnapshots[s][t2].ts)
  <2>. SUFFICES ASSUME NEW t2 \in TxId, NEW k \in Keys,
                      \E i \in DOMAIN shardOps[s][t2] : shardOps[s][t2][i].op = "read" /\ shardOps[s][t2][i].key = k,
                      txnSnapshots[s][t2].ts \in Nat
               PROVE AgSRV(s, k, txnSnapshots[s][t2].ts)' = AgSRV(s, k, txnSnapshots[s][t2].ts)
    OBVIOUS
  <2>1. ~(k \in DOMAIN ce.data /\ cts <= txnSnapshots[s][t2].ts) BY <1>16, <1>3
  <2>2. txnSnapshots'[s][t2].ts = txnSnapshots[s][t2].ts BY <1>7
  <2>. QED BY <2>1, <2>2, <1>17
\* ops facts
<1>19. PICK OO : OO = ops[tid]
  OBVIOUS
<1>20. PICK MM : MM = shardOps[s][tid]
  OBVIOUS
<1>21. /\ OO \in Seq(AgOpT) /\ MM \in Seq(AgOpT)
       /\ Len(OO) \in Nat /\ Len(MM) \in Nat
       /\ ops'[tid] = OO \o MM
       /\ ops'[tid] \in Seq(AgOpT)
       /\ Len(ops'[tid]) = Len(OO) + Len(MM)
       /\ DOMAIN ops'[tid] = 1..(Len(OO) + Len(MM))
       /\ \A i \in 1..Len(OO) : ops'[tid][i] = OO[i]
       /\ \A i \in (Len(OO)+1)..(Len(OO) + Len(MM)) : ops'[tid][i] = MM[i - Len(OO)]
       /\ DOMAIN OO = 1..Len(OO) /\ DOMAIN MM = 1..Len(MM)
       /\ \A t \in TxId : t # tid => ops'[t] = ops[t]
  <2>1. OO \in Seq(AgOpT) /\ MM \in Seq(AgOpT) BY <1>19, <1>20, <1>1
  <2>2. ops'[tid] = OO \o MM /\ \A t \in TxId : t # tid => ops'[t] = ops[t] BY <1>2, <1>19, <1>20, <1>1
  <2>. QED BY <2>1, <2>2
<1>22. \A i \in DOMAIN OO : catalog[OO[i].key] # s
  <2>. SUFFICES ASSUME NEW i \in DOMAIN OO, catalog[OO[i].key] = s PROVE FALSE
    OBVIOUS
  <2>1. txnSnapshots[catalog[ops[tid][i].key]][tid].committed BY <1>19 DEF AgInv, AgC1
  <2>. QED BY <2>1, <1>19, <1>4
\* ---------------- typing
<1>30. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    BY <1>2, <1>5, <1>1
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>5, <1>6, <1>7, <1>1
  <2>3. log' \in [Shard -> Seq(AgLE)]
    BY <1>2, <1>3, <1>1
  <2>4. txnStatus' \in [Shard -> [TxId -> AgStatus]]
    BY <1>2, <1>1 DEF Storage!STATUS_OK, AgStatus
  <2>5. ops' \in [TxId -> Seq(AgOpT)]
    BY <1>2, <1>21, <1>1
  <2>6. shardTxns' \in [Shard -> SUBSET TxId] /\ shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    BY <1>2, <1>1 DEF AgReqSeqs
  <2>. QED BY TL!SMTT("r30"), <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>2 DEF AgInv, AgTypeOK
\* ---------------- storage invariants
<1>31. (AgS1 /\ AgS2 /\ AgS3)'
  <2>1. AgS1'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE shardTxns'[s2] = {t \in TxId : txnSnapshots'[s2][t].active}
      BY DEF AgS1
    <3>1. shardTxns[s2] = {t \in TxId : txnSnapshots[s2][t].active} BY DEF AgInv, AgS1
    <3>. QED BY <3>1, <1>2, <1>5, <1>6, <1>1
  <2>2. AgS2'
    <3>. SUFFICES ASSUME NEW s2 \in Shard PROVE IsFiniteSet(shardTxns'[s2])
      BY DEF AgS2
    <3>1. IsFiniteSet(shardTxns[s2]) BY DEF AgInv, AgS2
    <3>2. shardTxns'[s2] \subseteq shardTxns[s2] BY <1>2, <1>1
    <3>. QED BY <3>1, <3>2, AgFinSub
  <2>3. AgS3'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
                 PROVE ~txnSnapshots'[s2][t2].active /\ ~txnSnapshots'[s2][t2].aborted
      BY DEF AgS3
    <3>1. CASE s2 = s /\ t2 = tid BY <3>1, <1>5
    <3>2. CASE ~(s2 = s /\ t2 = tid) BY <3>2, <1>6 DEF AgInv, AgS3
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>2, <2>3
<1>32. AgS4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE txnSnapshots'[s2][log'[s2][i].tid].committed
    BY DEF AgS4
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
    BY <2>1, <1>12, <1>7 DEF AgInv, AgS4
  <2>2. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    BY <2>2, <1>3, <1>5
  <2>. QED BY <2>1, <2>2, <1>9
<1>33. AgS5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed
               PROVE \E i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) /\ log'[s2][i].tid = t2
    BY DEF AgS5
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. Len(log[s]) + 1 \in DOMAIN log'[s] /\ log'[s][Len(log[s]) + 1] = ce BY <1>8
    <3>. QED BY <3>1, <2>1, <1>3
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots[s2][t2].committed BY <2>2, <1>6
    <3>2. PICK i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) /\ log[s2][i].tid = t2 BY <3>1 DEF AgInv, AgS5
    <3>. QED BY <3>2, <1>10
  <2>. QED BY <2>1, <2>2
<1>34. AgS6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      AgIsCE(log'[s2][i]), AgIsCE(log'[s2][j]), log'[s2][i].tid = log'[s2][j].tid
               PROVE i = j
    BY DEF AgS6
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j]
    BY <2>1 DEF AgInv, AgS6
  <2>2. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce /\ j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j]
    BY <2>2, <1>11, <1>3
  <2>3. CASE s2 = s /\ j = Len(log[s]) + 1 /\ log'[s2][j] = ce /\ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
    BY <2>3, <1>11, <1>3
  <2>4. CASE s2 = s /\ i = Len(log[s]) + 1 /\ j = Len(log[s]) + 1
    BY <2>4
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>9
<1>35. AgS7'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)', txnSnapshots'[s2][t2].prepared
               PROVE \E i \in DOMAIN log'[s2] : AgIsPE(log'[s2][i]) /\ log'[s2][i].tid = t2
    BY DEF AgS7
  <2>1. AgStarted(s2, t2) /\ txnSnapshots[s2][t2].prepared BY <1>7
  <2>2. PICK i \in DOMAIN log[s2] : AgIsPE(log[s2][i]) /\ log[s2][i].tid = t2 BY <2>1 DEF AgInv, AgS7
  <2>. QED BY <2>2, <1>10
<1>36. AgS8'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE log'[s2][i].ts > txnSnapshots'[s2][log'[s2][i].tid].ts
    BY DEF AgS8
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
    BY <2>1, <1>12, <1>7 DEF AgInv, AgS8
  <2>2. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    BY <2>2, <1>3, <1>5
  <2>. QED BY <2>1, <2>2, <1>9
<1>37. AgS9'
  BY <1>7 DEF AgInv, AgS9
<1>38. AgS10'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE /\ DOMAIN log'[s2][i].data = txnSnapshots'[s2][log'[s2][i].tid].writeSet
                     /\ \A k \in DOMAIN log'[s2][i].data : log'[s2][i].data[k] = log'[s2][i].tid
    BY DEF AgS10
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
    BY <2>1, <1>12, <1>7 DEF AgInv, AgS10
  <2>2. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    BY <2>2, <1>3, <1>5, <1>13
  <2>. QED BY <2>1, <2>2, <1>9
<1>39. (AgS11 /\ AgS12)'
  <2>1. AgS11' BY <1>7 DEF AgInv, AgS11
  <2>2. AgS12' BY <1>7 DEF AgInv, AgS12
  <2>. QED BY <2>1, <2>2
<1>40. AgS13'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \in txnSnapshots'[s2][t2].writeSet,
                      NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i]), k \in DOMAIN log'[s2][i].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][t2].ts
    BY DEF AgS13
  <2>0. txnSnapshots[s2][t2].active /\ k \in txnSnapshots[s2][t2].writeSet
        /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts BY <1>7
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
    BY <2>0, <2>1 DEF AgInv, AgS13
  <2>2. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    <3>1. t2 # tid BY <1>5, <2>2
    <3>2. k \in txnSnapshots[s][tid].writeSet BY <2>2, <1>3
    <3>. QED BY <3>1, <3>2, <2>0, <2>2, <1>2 DEF AgInv, AgS12
  <2>. QED BY <2>1, <2>2, <1>9
<1>41. AgS14'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW k \in Keys, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      i < j, AgIsCE(log'[s2][i]), k \in DOMAIN log'[s2][i].data, AgIsCE(log'[s2][j]), k \in DOMAIN log'[s2][j].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][log'[s2][j].tid].ts
    BY DEF AgS14
  <2>1. CASE j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j]
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
      <4>1. CASE s2 = s BY <4>1, <2>1, <1>8
      <4>2. CASE s2 # s BY <4>2, <1>8
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>1, <2>1, <1>12, <1>7 DEF AgInv, AgS14
  <2>2. CASE s2 = s /\ j = Len(log[s]) + 1 /\ log'[s2][j] = ce
    <3>1. i \in DOMAIN log[s] /\ log'[s][i] = log[s][i] BY <2>2, <1>8
    <3>2. k \in txnSnapshots[s][tid].writeSet BY <2>2, <1>3
    <3>3. log[s][i].ts <= txnSnapshots[s][tid].ts BY <3>1, <3>2, <2>2, <1>2 DEF AgInv, AgS13
    <3>. QED BY <3>1, <3>3, <2>2, <1>3, <1>5
  <2>. QED BY <2>1, <2>2, <1>9
<1>42. AgS15'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t2].active, k \notin txnSnapshots'[s2][t2].writeSet, ~AgTrig(s2, t2, k)'
               PROVE txnSnapshots'[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots[s2][t2].ts)'
    BY DEF AgS15
  <2>0. /\ ~(s2 = s /\ t2 = tid)
        /\ txnSnapshots[s2][t2].active /\ k \notin txnSnapshots[s2][t2].writeSet
        /\ txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
        /\ txnSnapshots[s2][t2].ts \in Nat
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>5
    <3>. QED BY <3>1, <1>6, <1>15 DEF AgStarted
  <2>1. AgTrig(s2, t2, k) => AgTrig(s2, t2, k)'
    BY <1>10, <2>0 DEF AgTrig
  <2>2. CASE s2 = s /\ k \in DOMAIN ce.data /\ cts <= txnSnapshots[s2][t2].ts
    <3>1. txnSnapshots[s][tid].prepared
      <4>1. ~(\A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts < cts) BY <2>0, <2>2, <1>3
      <4>. QED BY <4>1, <1>3
    <3>2. PICK pm \in DOMAIN log[s] : AgIsPE(log[s][pm]) /\ log[s][pm].tid = tid
      BY <3>1, <1>4 DEF AgInv, AgS7
    <3>3. AgTrig(s2, t2, k)'
      <4>1. pm \in DOMAIN log'[s] /\ log'[s][pm] = log[s][pm] BY <3>2, <1>10
      <4>2. Len(log[s]) + 1 \in DOMAIN log'[s] /\ log'[s][Len(log[s]) + 1] = ce BY <1>8
      <4>3. tid \in TxId \ {t2} BY <2>0, <2>2
      <4>. QED BY <4>1, <4>2, <4>3, <3>2, <2>0, <2>2, <1>3 DEF AgTrig, AgIsPE, AgIsCE
    <3>. QED BY <3>3
  <2>3. CASE ~(s2 = s /\ k \in DOMAIN ce.data /\ cts <= txnSnapshots[s2][t2].ts)
    <3>1. AgSRV(s2, k, txnSnapshots[s2][t2].ts)' = AgSRV(s2, k, txnSnapshots[s2][t2].ts)
      BY <2>3, <2>0, <1>17
    <3>2. txnSnapshots[s2][t2].data[k] = AgSRV(s2, k, txnSnapshots[s2][t2].ts)
      BY <2>0, <2>1 DEF AgInv, AgS15
    <3>. QED BY <3>1, <3>2, <2>0
  <2>. QED BY <2>2, <2>3
\* ---------------- shard-op invariants
<1>43. (AgO1 /\ AgO2 /\ AgO3)'
  <2>1. AgO1'
    <3>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].active, ~txnSnapshots'[s2][t2].committed
                 PROVE shardOps[s2][t2] = <<>>
      BY <1>2 DEF AgO1
    <3>1. ~(s2 = s /\ t2 = tid) BY <1>5
    <3>. QED BY <3>1, <1>6 DEF AgInv, AgO1
  <2>2. AgO2' BY <1>2 DEF AgInv, AgO2
  <2>3. AgO3' BY <1>2, <1>7 DEF AgInv, AgO3
  <2>. QED BY <2>1, <2>2, <2>3
<1>44. AgO4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, ~txnSnapshots'[s2][t2].aborted,
                      NEW i \in DOMAIN shardOps[s2][t2], shardOps[s2][t2][i].op = "read"
               PROVE shardOps[s2][t2][i].value =
                       IF \E j \in 1..(i-1) : shardOps[s2][t2][j].op = "write" /\ shardOps[s2][t2][j].key = shardOps[s2][t2][i].key
                       THEN t2 ELSE AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)'
    BY <1>2 DEF AgO4
  <2>1. ~txnSnapshots[s2][t2].aborted /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts BY <1>7
  <2>2. shardOps[s2][t2] # <<>> BY <1>1
  <2>3. txnSnapshots[s2][t2].active \/ txnSnapshots[s2][t2].committed BY <2>2 DEF AgInv, AgO1
  <2>4. txnSnapshots[s2][t2].ts \in Nat BY <2>3, <1>15 DEF AgStarted
  <2>5. shardOps[s2][t2][i].key \in Keys BY <1>1 DEF AgOpT
  <2>6. AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)' = AgSRV(s2, shardOps[s2][t2][i].key, txnSnapshots[s2][t2].ts)
    <3>1. CASE s2 = s
      BY <3>1, <2>4, <2>5, <2>1, <1>18, <1>2
    <3>2. CASE s2 # s
      BY <3>2, <2>1, <2>4, <2>5, <1>17, <1>2
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>1, <2>6 DEF AgInv, AgO4
<1>45. AgO5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read", shardOps[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY <1>2 DEF AgO5
  <2>1. txnSnapshots[s2][t2].active /\ txnSnapshots[s2][t2].prepared /\ kk \in txnSnapshots[s2][t2].writeSet
        /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
        /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>7
  <2>. QED BY <2>1 DEF AgInv, AgO5
\* ---------------- committed-op invariants
<1>46. AgC1'
  <2>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE /\ txnSnapshots'[catalog[ops'[t][i].key]][t].committed
                     /\ \E j \in DOMAIN shardOps[catalog[ops'[t][i].key]][t] : shardOps[catalog[ops'[t][i].key]][t][j] = ops'[t][i]
                     /\ (ops'[t][i].op = "write" => ops'[t][i].value = t)
    BY <1>2 DEF AgC1
  <2>1. CASE t # tid
    <3>1. ops'[t] = ops[t] BY <2>1, <1>21
    <3>2. catalog[ops[t][i].key] \in Shard
      <4>1. ops[t][i] \in AgOpT BY <3>1, <1>1
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>. QED BY <3>1, <3>2, <1>7 DEF AgInv, AgC1
  <2>2. CASE t = tid /\ i \in 1..Len(OO)
    <3>1. ops'[t][i] = OO[i] BY <2>2, <1>21
    <3>2. catalog[OO[i].key] \in Shard
      <4>1. OO[i] \in AgOpT BY <2>2, <1>21
      <4>. QED BY <4>1, <1>1 DEF AgOpT
    <3>3. i \in DOMAIN ops[tid] /\ ops[tid][i] = OO[i] BY TL!SMTT("r30"), <2>2, <1>19, <1>21
    <3>4. /\ txnSnapshots[catalog[OO[i].key]][tid].committed
          /\ \E j \in DOMAIN shardOps[catalog[OO[i].key]][tid] : shardOps[catalog[OO[i].key]][tid][j] = OO[i]
          /\ (OO[i].op = "write" => OO[i].value = tid)
      BY <3>3 DEF AgInv, AgC1
    <3>. QED BY <3>1, <3>2, <3>4, <2>2, <1>7
  <2>3. CASE t = tid /\ i \in (Len(OO)+1)..(Len(OO) + Len(MM))
    <3>1. ops'[t][i] = MM[i - Len(OO)] /\ i - Len(OO) \in DOMAIN MM BY <2>3, <1>21
    <3>2. catalog[MM[i - Len(OO)].key] = s /\ (MM[i - Len(OO)].op = "write" => MM[i - Len(OO)].value = tid)
      BY <3>1, <1>20 DEF AgInv, AgO2
    <3>. QED BY <3>1, <3>2, <2>3, <1>5, <1>20
  <2>. QED BY <2>1, <2>2, <2>3, <1>21
<1>47. AgC2'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, txnSnapshots'[s2][t2].committed, NEW j \in DOMAIN shardOps[s2][t2]
               PROVE \E i \in DOMAIN ops'[t2] : ops'[t2][i] = shardOps[s2][t2][j]
    BY <1>2 DEF AgC2
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. Len(OO) + j \in DOMAIN ops'[tid] /\ ops'[tid][Len(OO) + j] = MM[j] BY <2>1, <1>20, <1>21
    <3>. QED BY <3>1, <2>1, <1>20
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots[s2][t2].committed BY <2>2, <1>6
    <3>2. PICK i \in DOMAIN ops[t2] : ops[t2][i] = shardOps[s2][t2][j] BY <3>1 DEF AgInv, AgC2
    <3>3. i \in DOMAIN ops'[t2] /\ ops'[t2][i] = ops[t2][i]
      <4>1. CASE t2 = tid BY <4>1, <1>19, <1>21
      <4>2. CASE t2 # tid BY <4>2, <1>21
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>2, <3>3
  <2>. QED BY <2>1, <2>2
<1>48. AgC3'
  <2>. SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t], ops'[t][i].op = "read"
               PROVE ops'[t][i].value =
                       IF \E j \in 1..(i-1) : ops'[t][j].op = "write" /\ ops'[t][j].key = ops'[t][i].key
                       THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)'
    BY DEF AgC3
  \* stability of an old read in ops[t] (keys on any shard)
  <2>0. ASSUME NEW tt \in TxId, NEW ii \in DOMAIN ops[tt], ops[tt][ii].op = "read",
               ~(tt = tid /\ catalog[ops[tt][ii].key] = s)
        PROVE  AgSRV(catalog[ops[tt][ii].key], ops[tt][ii].key, txnSnapshots[catalog[ops[tt][ii].key]][tt].ts)'
                 = AgSRV(catalog[ops[tt][ii].key], ops[tt][ii].key, txnSnapshots[catalog[ops[tt][ii].key]][tt].ts)
    <3>1. ops[tt][ii] \in AgOpT BY <1>1
    <3>2. catalog[ops[tt][ii].key] \in Shard /\ ops[tt][ii].key \in Keys BY <3>1, <1>1 DEF AgOpT
    <3>3. /\ txnSnapshots[catalog[ops[tt][ii].key]][tt].committed
          /\ \E j \in DOMAIN shardOps[catalog[ops[tt][ii].key]][tt] : shardOps[catalog[ops[tt][ii].key]][tt][j] = ops[tt][ii]
      BY DEF AgInv, AgC1
    <3>4. txnSnapshots[catalog[ops[tt][ii].key]][tt].ts \in Nat BY <3>2, <3>3, <1>15 DEF AgStarted
    <3>5. txnSnapshots'[catalog[ops[tt][ii].key]][tt].ts = txnSnapshots[catalog[ops[tt][ii].key]][tt].ts BY <3>2, <1>7
    <3>0. ops'[tt][ii] = ops[tt][ii]
      <4>1. CASE tt = tid
        <5>1. ii \in 1..Len(OO) BY TL!SMTT("r30"), <4>1, <1>19, <1>21
        <5>. QED BY <5>1, <4>1, <1>19, <1>21
      <4>2. CASE tt # tid BY <4>2, <1>21
      <4>. QED BY <4>1, <4>2
    <3>6. CASE catalog[ops[tt][ii].key] = s
      <4>1. tt # tid BY <3>6, <2>0
      <4>2. \E j \in DOMAIN shardOps[s][tt] : shardOps[s][tt][j].op = "read" /\ shardOps[s][tt][j].key = ops[tt][ii].key
        BY <3>3, <3>6, <2>0
      <4>3. AgSRV(s, ops[tt][ii].key, txnSnapshots[s][tt].ts)' = AgSRV(s, ops[tt][ii].key, txnSnapshots[s][tt].ts)
        BY <4>2, <3>2, <3>4, <3>6, <1>18, <3>0, <3>5
      <4>. QED BY <4>3, <3>0, <3>5, <3>6, <1>2
    <3>7. CASE catalog[ops[tt][ii].key] # s
      BY <3>7, <3>0, <3>2, <3>4, <3>5, <1>17, <1>2
    <3>. QED BY <3>6, <3>7
  <2>1. CASE t # tid
    <3>1. ops'[t] = ops[t] BY <2>1, <1>21
    <3>2. ops[t][i].value =
            IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
            THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)
      BY <3>1 DEF AgInv, AgC3
    <3>3. AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)'
            = AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts)
      BY <2>0, <2>1, <3>1
    <3>. QED BY <3>1, <3>2, <3>3
  <2>2. CASE t = tid /\ i \in 1..Len(OO)
    <3>1. \A j \in 1..i : ops'[tid][j] = ops[tid][j] BY <2>2, <1>19, <1>21
    <3>2. i \in DOMAIN ops[tid] BY <2>2, <1>19, <1>21
    <3>3. ops[tid][i].value =
            IF \E j \in 1..(i-1) : ops[tid][j].op = "write" /\ ops[tid][j].key = ops[tid][i].key
            THEN tid ELSE AgSRV(catalog[ops[tid][i].key], ops[tid][i].key, txnSnapshots[catalog[ops[tid][i].key]][tid].ts)
      BY <3>1, <3>2, <2>2 DEF AgInv, AgC3
    <3>4. catalog[ops[tid][i].key] # s BY <3>2, <1>19, <1>22
    <3>5. AgSRV(catalog[ops[tid][i].key], ops[tid][i].key, txnSnapshots[catalog[ops[tid][i].key]][tid].ts)'
            = AgSRV(catalog[ops[tid][i].key], ops[tid][i].key, txnSnapshots[catalog[ops[tid][i].key]][tid].ts)
      BY <2>0, <3>1, <3>2, <3>4, <2>2
    <3>. QED BY <3>1, <3>3, <3>5, <2>2
  <2>3. CASE t = tid /\ i \in (Len(OO)+1)..(Len(OO) + Len(MM))
    <3>. DEFINE ii == i - Len(OO)
    <3>1. ii \in DOMAIN MM /\ ops'[tid][i] = MM[ii] BY <2>3, <1>21
    <3>2. catalog[MM[ii].key] = s /\ MM[ii].key \in Keys
      <4>1. MM[ii] \in AgOpT BY <3>1, <1>21
      <4>. QED BY <4>1, <3>1, <1>20 DEF AgInv, AgO2, AgOpT
    <3>3. MM[ii].value =
            IF \E j \in 1..(ii-1) : MM[j].op = "write" /\ MM[j].key = MM[ii].key
            THEN tid ELSE AgSRV(s, MM[ii].key, txnSnapshots[s][tid].ts)
      BY <3>1, <2>3, <1>20, <1>2 DEF AgInv, AgO4
    <3>4. (\E j \in 1..(i-1) : ops'[tid][j].op = "write" /\ ops'[tid][j].key = MM[ii].key)
            <=> (\E j \in 1..(ii-1) : MM[j].op = "write" /\ MM[j].key = MM[ii].key)
      <4>1. \A j \in 1..Len(OO) : ops'[tid][j].key # MM[ii].key
        <5>. SUFFICES ASSUME NEW j \in 1..Len(OO), ops'[tid][j].key = MM[ii].key PROVE FALSE
          OBVIOUS
        <5>1. ops'[tid][j] = OO[j] BY <1>21
        <5>2. catalog[OO[j].key] # s BY <1>22, <1>21
        <5>. QED BY <5>1, <5>2, <3>2
      <4>2. \A j \in (Len(OO)+1)..(i-1) : ops'[tid][j] = MM[j - Len(OO)] BY <2>3, <1>21
      <4>3. \A j \in 1..(ii-1) : (Len(OO) + j) \in (Len(OO)+1)..(i-1) /\ ops'[tid][Len(OO) + j] = MM[j]
        BY <2>3, <1>21
      <4>. QED BY <4>1, <4>2, <4>3, <2>3, <1>21
    <3>5. AgSRV(s, MM[ii].key, txnSnapshots[s][tid].ts)' = AgSRV(s, MM[ii].key, txnSnapshots[s][tid].ts)
      <4>1. \E j \in DOMAIN shardOps[s][tid] : shardOps[s][tid][j].op = "read" /\ shardOps[s][tid][j].key = MM[ii].key
        BY <3>1, <2>3, <1>20
      <4>. QED BY <4>1, <3>2, <1>4, <1>18
    <3>6. txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts BY <1>5
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <2>3, <1>2
  <2>. QED BY <2>1, <2>2, <2>3, <1>21
<1>49. AgC4'
  <2>1. {t \in TxId : ops'[t] # <<>>} \subseteq {t \in TxId : ops[t] # <<>>} \cup {tid}
    BY <1>21
  <2>2. IsFiniteSet({t \in TxId : ops[t] # <<>>}) BY DEF AgInv, AgC4
  <2>3. IsFiniteSet({t \in TxId : ops[t] # <<>>} \cup {tid}) BY <2>2, AgFinAdd
  <2>. QED BY <2>1, <2>3, AgFinSub DEF AgC4
\* ---------------- router invariants
<1>50. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4)'
  <2>1. (AgR1 /\ AgR2)' BY <1>2 DEF AgInv, AgR1, AgR2, AgRtr
  <2>2. AgR3' BY <1>2, <1>7 DEF AgInv, AgR3, AgRtr, AgShardsOf
  <2>3. AgR4' BY <1>2, <1>7 DEF AgInv, AgR4, AgRtr
  <2>. QED BY <2>1, <2>2, <2>3
<1>51. AgR5'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, shardTxnReqs'[s2][t2] # <<>>
               PROVE \E r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])'
    BY <1>2 DEF AgR5, AgRtr
  <2>1. ~(s2 = s /\ t2 = tid) BY <1>2, <1>1
  <2>2. shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2] BY <2>1, <1>2, <1>1
  <2>3. PICK r2 \in Router : AgRtr(r2, t2) /\ AgReqOK(s2, t2, r2, shardTxnReqs[s2][t2][1])
    BY <2>2 DEF AgInv, AgR5
  <2>. QED BY <2>2, <2>3, <1>2 DEF AgReqOK, AgPList
\* ---------------- coordinator invariants
<1>52. (AgK1 /\ AgK2 /\ AgK3)'
  <2>1. AgK1' BY <1>2 DEF AgInv, AgK1
  <2>2. AgK2' BY <1>2, <1>7 DEF AgInv, AgK2, AgRtr, AgPList
  <2>3. AgK3' BY <1>2, <1>7 DEF AgInv, AgK3
  <2>. QED BY <2>1, <2>2, <2>3
<1>53. AgK4'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, NEW v \in coordCommitVotes[s2][t2]
               PROVE AgStarted(v[1], t2)' /\ txnSnapshots'[v[1]][t2].prepared /\ v[2] = txnSnapshots'[v[1]][t2].prepareTs
    BY <1>2 DEF AgK4
  <2>1. AgStarted(v[1], t2) /\ txnSnapshots[v[1]][t2].prepared /\ v[2] = txnSnapshots[v[1]][t2].prepareTs
    BY DEF AgInv, AgK4
  <2>2. v[1] \in Shard BY <1>1
  <2>. QED BY <2>1, <2>2, <1>7
<1>54. AgK5'
  <2>. SUFFICES ASSUME NEW mc \in msgsCommit' PROVE AgMsgOK(mc)'
    BY AgK5EqP
  <2>1. mc \in msgsCommit BY <1>2
  <2>2. AgMsgOK(mc) BY <2>1, AgK5Eq DEF AgInv
  <2>3. mc.tid \in TxId BY <2>2 DEF AgMsgOK
  <2>. QED BY <2>2, <2>3, <1>14, <1>2, <1>1, AgMsgOKPres2
<1>55. AgK6'
  <2>. SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2] PROVE AgCEOKi(s2, i)'
    BY AgK6EqP
  <2>1. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ AgIsCE(log[s2][i])
    <3>1. AgCEOKi(s2, i) BY <2>1, AgK6Eq DEF AgInv
    <3>2. log[s2][i].tid \in TxId BY <2>1, <1>12
    <3>3. txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
      BY <3>2, <1>7
    <3>. QED BY <3>1, <3>2, <3>3, <2>1, <1>14, <1>2, <1>1, AgCEOKPres
  <2>2. CASE i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ ~AgIsCE(log[s2][i])
    BY <2>2 DEF AgCEOKi
  <2>3. CASE s2 = s /\ i = Len(log[s]) + 1 /\ log'[s2][i] = ce
    <3>1. AgMsgOK(m) BY <1>2, AgK5Eq DEF AgInv
    <3>2. PICK r \in Router :
            /\ AgRtr(r, tid) /\ rInCommit[r][tid]
            /\ s \in AgShardsOf(rParticipants[r][tid])
            /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r][tid])
               \/ /\ AgAllPrep(rParticipants[r][tid], tid)
                  /\ m.commitTs = AgTwoPCTs(rParticipants[r][tid], tid)
                  /\ m.commitTs \in Nat
      BY <3>1, <1>2 DEF AgMsgOK
    <3>3. IF txnSnapshots[s][tid].prepared
          THEN AgAllPrep(rParticipants[r][tid], tid) /\ cts = AgTwoPCTs(rParticipants[r][tid], tid)
          ELSE AgOnePC(rParticipants[r][tid])
      <4>1. CASE txnSnapshots[s][tid].prepared
        <5>1. m.commitTs # NoValue /\ cts = m.commitTs BY <4>1, <1>3
        <5>. QED BY <5>1, <3>2, <4>1
      <4>2. CASE ~txnSnapshots[s][tid].prepared
        <5>1. ~AgAllPrep(rParticipants[r][tid], tid) BY <4>2, <3>2 DEF AgAllPrep
        <5>. QED BY <5>1, <3>2, <4>2
      <4>. QED BY <4>1, <4>2
    <3>4. txnSnapshots'[s][tid].prepared = txnSnapshots[s][tid].prepared BY <1>5
    <3>. QED BY <3>2, <3>3, <3>4, <2>3, <1>3, <1>14, <1>2, <1>1, AgCEOKNew
  <2>. QED BY <2>1, <2>2, <2>3, <1>9
<1>. QED BY <1>30, <1>31, <1>32, <1>33, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40, <1>41, <1>42,
            <1>43, <1>44, <1>45, <1>46, <1>47, <1>48, <1>49, <1>50, <1>51, <1>52, <1>53, <1>54, <1>55 DEF AgInv

LEMMA AgStepStutter ==
  ASSUME AgInv, UNCHANGED vars
  PROVE  AgInv'
<1>0. UNCHANGED << shardTxns, rInCommit, shardTxnReqs, aborted, log, commitIndex, rtxn, txnSnapshots, ops, shardOps,
                   rParticipants, coordInfo, msgsPrepare, msgsVoteCommit, msgsAbort, coordCommitVotes, catalog,
                   msgsCommit, rTxnReadTs, shardPreparedTxns, rCatalog, txnStatus, stableTs, oldestTs, allDurableTs >>
  BY DEF vars
<1>1. AgTypeOK'
  BY <1>0 DEF AgInv, AgTypeOK, AgStarted
<1>2. (AgS1 /\ AgS2 /\ AgS3 /\ AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10
       /\ AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15)'
  BY <1>0, AgFrameS
<1>3. (AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5)'
  BY <1>0, AgFrameO
<1>4. (AgC1 /\ AgC2 /\ AgC3 /\ AgC4)'
  BY <1>0, AgFrameC
<1>5. (AgK1 /\ AgK3 /\ AgK4)'
  BY <1>0, AgFrameK134
<1>6. (AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgK3 /\ AgK5 /\ AgK6)'
  BY <1>0, AgFrameRK
<1>7. (AgR5 /\ AgK2)'
  <2>1. AgR5' BY <1>0 DEF AgInv, AgR5, AgReqOK, AgRtr, AgPList
  <2>2. AgK2' BY <1>0 DEF AgInv, AgK2, AgRtr, AgPList, AgStarted
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF AgInv

LEMMA AgNextInv == AgInv /\ [Next]_vars => AgInv'
<1>. SUFFICES ASSUME AgInv, [Next]_vars PROVE AgInv'
  OBVIOUS
<1>1. ASSUME NEW r \in Router, NEW t \in TxId, NEW ts \in Timestamps, RouterTxnStart(r, t, ts) PROVE AgInv'
  BY <1>1, AgStepRouterStart
<1>2. ASSUME NEW r \in Router, NEW s \in Shard, NEW t \in TxId, NEW k \in Keys, NEW op \in Ops, RouterTxnOp(r, s, t, k, op) PROVE AgInv'
  BY <1>2, AgStepRouterOp
<1>3. ASSUME NEW r \in Router, NEW s \in Shard, NEW t \in TxId, NEW op \in Ops, RouterTxnCoordinateCommit(r, s, t, op) PROVE AgInv'
  BY <1>3, AgStepRouterCoordCommit
<1>4. ASSUME NEW r \in Router, NEW s \in Shard, NEW t \in TxId, RouterTxnCommitReadOnly(r, s, t) PROVE AgInv'
  BY <1>4, AgStepRouterCommitRO
<1>5. ASSUME NEW r \in Router, NEW s \in Shard, NEW t \in TxId, RouterTxnCommitSingleShard(r, s, t) PROVE AgInv'
  BY <1>5, AgStepRouterCommitSS
<1>6. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnStart(s, t) PROVE AgInv'
  BY <1>6, AgStepStart
<1>7. ASSUME NEW s \in Shard, NEW t \in TxId, NEW k \in Keys, NEW v \in TxId \cup {NoValue}, ShardTxnRead(s, t, k, v) PROVE AgInv'
  BY <1>7, AgStepRead
<1>8. ASSUME NEW s \in Shard, NEW t \in TxId, NEW k \in Keys, ShardTxnWrite(s, t, k) PROVE AgInv'
  BY <1>8, AgStepWrite
<1>9. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnCoordinateCommit(s, t) PROVE AgInv'
  BY <1>9, AgStepShardCoordCommit
<1>10. ASSUME NEW s \in Shard, NEW from \in Shard, NEW t \in TxId, ShardTxnCoordinatorRecvCommitVote(s, t, from) PROVE AgInv'
  BY <1>10, AgStepRecvVote
<1>11. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnCoordinatorDecideCommit(s, t) PROVE AgInv'
  BY <1>11, AgStepDecide
<1>12. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnPrepare(s, t) PROVE AgInv'
  BY <1>12, AgStepPrepare
<1>13. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnCommit(s, t) PROVE AgInv'
  BY <1>13, AgStepCommit
<1>14. ASSUME NEW s \in Shard, NEW t \in TxId, ShardTxnAbort(s, t) PROVE AgInv'
  BY <1>14, AgStepAbort
<1>15. CASE UNCHANGED vars
  BY <1>15, AgStepStutter
<1>16. CASE Next
  <2>. HIDE DEF AgInv
  <2>. QED BY <1>16, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14
           DEF Next
<1>. QED BY <1>15, <1>16

THEOREM AgSpecInv == Spec => []AgInv
<1>1. Init => AgInv BY AgInitInv
<1>2. AgInv /\ [Next]_vars => AgInv' BY AgNextInv
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec

LOCAL FST == INSTANCE FiniteSetTheorems
LOCAL NI == INSTANCE NaturalsInduction
LEMMA AgFinBridge == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF FST!IsFiniteSet, IsFiniteSet

LEMMA AgFinBridgeSI == \A S : SI!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF SI!IsFiniteSet, IsFiniteSet

AgPermDef(g, ss) == IF ss = {} THEN {<<>>} ELSE UNION {{Append(sq, x) : sq \in g[ss \ {x}]} : x \in ss}
AgPermF(S) == CHOOSE g : g = [ss \in SUBSET S |-> AgPermDef(g, ss)]

LEMMA AgPermSeqsEq == \A S : SI!PermSeqs(S) = AgPermF(S)[S]
  BY TL!Zenon DEF SI!PermSeqs, AgPermF, AgPermDef

LEMMA AgPermFRec ==
  ASSUME NEW S, IsFiniteSet(S), NEW U \in SUBSET S
  PROVE  AgPermF(S)[U] = AgPermDef(AgPermF(S), U)
<1>1. FST!FiniteSubsetsOf(S) = SUBSET S
  BY FST!FS_FiniteSubsetsOfFinite, AgFinBridge
<1>2. FST!IsWellFoundedOn(FST!StrictSubsetOrdering(S), FST!FiniteSubsetsOf(S))
  BY FST!FS_StrictSubsetOrderingWellFounded
<1>3. FST!WFDefOn(FST!StrictSubsetOrdering(S), FST!FiniteSubsetsOf(S), AgPermDef)
  <2>. SUFFICES ASSUME NEW g, NEW h, NEW x \in FST!FiniteSubsetsOf(S),
                      \A y \in FST!SetLessThan(x, FST!StrictSubsetOrdering(S), FST!FiniteSubsetsOf(S)) : g[y] = h[y]
               PROVE  AgPermDef(g, x) = AgPermDef(h, x)
    BY DEF FST!WFDefOn
  <2>1. \A z \in x : g[x \ {z}] = h[x \ {z}]
    BY <1>1 DEF FST!SetLessThan, FST!StrictSubsetOrdering
  <2>. QED BY <2>1 DEF AgPermDef
<1>4. FST!OpDefinesFcn(AgPermF(S), FST!FiniteSubsetsOf(S), AgPermDef)
  BY TL!Zenon, <1>1 DEF AgPermF, FST!OpDefinesFcn
<1>. HIDE DEF AgPermDef
<1>5. FST!WFInductiveDefines(AgPermF(S), FST!FiniteSubsetsOf(S), AgPermDef)
  BY <1>2, <1>3, <1>4, FST!WFInductiveDef, TL!Isa
<1>. QED BY <1>5, <1>1 DEF FST!WFInductiveDefines

AgSortedProps(sq, T, f) ==
  /\ sq \in Seq(T)
  /\ \A x \in T : \E i \in 1..Len(sq) : sq[i] = x
  /\ \A i, j \in 1..Len(sq) : i # j => sq[i] # sq[j]
  /\ \A i, j \in 1..Len(sq) : i < j => f[sq[i]] <= f[sq[j]]

LEMMA AgSortedPerm ==
  ASSUME NEW S, IsFiniteSet(S), NEW f, \A x \in S : f[x] \in Nat
  PROVE  \E sq \in SI!PermSeqs(S) : AgSortedProps(sq, S, f)
<1>. DEFINE P(T) == \E sq \in AgPermF(S)[T] : AgSortedProps(sq, T, f)
<1>1. ASSUME NEW T \in SUBSET S, \A U \in (SUBSET T) \ {T} : P(U)
      PROVE  P(T)
  <2>0. AgPermF(S)[T] = AgPermDef(AgPermF(S), T)
    BY AgPermFRec
  <2>1. CASE T = {}
    <3>1. <<>> \in AgPermF(S)[T]
      BY <2>0, <2>1 DEF AgPermDef
    <3>2. AgSortedProps(<<>>, T, f)
      BY <2>1 DEF AgSortedProps
    <3>. QED BY <3>1, <3>2
  <2>2. CASE T # {}
    <3>0. IsFiniteSet(T)
      BY AgFinSub
    <3>1. PICK x \in T : \A y \in T : f[y] <= f[x]
      BY <2>2, <3>0, AgFinMax
    <3>. DEFINE U == T \ {x}
    <3>2. U \in (SUBSET T) \ {T}
      OBVIOUS
    <3>3. PICK sq \in AgPermF(S)[U] : AgSortedProps(sq, U, f)
      BY <3>2, <1>1
    <3>4. Append(sq, x) \in AgPermF(S)[T]
      BY <2>0, <2>2 DEF AgPermDef
    <3>5. AgSortedProps(Append(sq, x), T, f)
      <4>1. sq \in Seq(U)
        BY <3>3 DEF AgSortedProps
      <4>1a. sq \in Seq(T)
        <5>1. \A n \in 1..Len(sq) : sq[n] \in T
          BY <4>1
        <5>2. sq \in [1..Len(sq) -> T] BY <4>1, <5>1
        <5>3. Len(sq) \in Nat BY <4>1
        <5>. QED BY <5>2, <5>3
      <4>2. Append(sq, x) \in Seq(T)
        BY <4>1a
      <4>3. \A y \in T : \E i \in 1..Len(Append(sq, x)) : Append(sq, x)[i] = y
        <5>. SUFFICES ASSUME NEW y \in T PROVE \E i \in 1..Len(Append(sq, x)) : Append(sq, x)[i] = y
          OBVIOUS
        <5>1. CASE y = x
          <6>1. Len(Append(sq, x)) = Len(sq) + 1 /\ Append(sq, x)[Len(sq) + 1] = x
            BY <4>1
          <6>2. Len(sq) + 1 \in 1..Len(Append(sq, x))
            BY <6>1, <4>1
          <6>. QED BY <6>1, <6>2, <5>1
        <5>2. CASE y # x
          <6>1. PICK i \in 1..Len(sq) : sq[i] = y
            BY <5>2, <3>3 DEF AgSortedProps
          <6>2. i \in 1..Len(Append(sq, x)) /\ Append(sq, x)[i] = sq[i]
            BY <6>1, <4>1
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>1, <5>2
      <4>4. \A i, j \in 1..Len(Append(sq, x)) : i # j => Append(sq, x)[i] # Append(sq, x)[j]
        <5>. SUFFICES ASSUME NEW i \in 1..Len(Append(sq, x)), NEW j \in 1..Len(Append(sq, x)), i # j
                      PROVE Append(sq, x)[i] # Append(sq, x)[j]
          OBVIOUS
        <5>1. \A n \in 1..Len(sq) : sq[n] \in U
          BY <4>1
        <5>2. \A a, b \in 1..Len(sq) : a # b => sq[a] # sq[b]
          BY <3>3 DEF AgSortedProps
        <5>. QED BY <5>1, <5>2, <4>1
      <4>5. \A i, j \in 1..Len(Append(sq, x)) : i < j => f[Append(sq, x)[i]] <= f[Append(sq, x)[j]]
        <5>. SUFFICES ASSUME NEW i \in 1..Len(Append(sq, x)), NEW j \in 1..Len(Append(sq, x)), i < j
                      PROVE f[Append(sq, x)[i]] <= f[Append(sq, x)[j]]
          OBVIOUS
        <5>1. \A n \in 1..Len(sq) : sq[n] \in U
          BY <4>1
        <5>2. \A a, b \in 1..Len(sq) : a < b => f[sq[a]] <= f[sq[b]]
          BY <3>3 DEF AgSortedProps
        <5>3. CASE j = Len(sq) + 1
          <6>1. i \in 1..Len(sq) BY <5>3, <4>1
          <6>2. Append(sq, x)[i] = sq[i] /\ Append(sq, x)[j] = x BY <5>3, <6>1, <4>1
          <6>. QED BY <6>1, <6>2, <5>1, <3>1
        <5>4. CASE j # Len(sq) + 1
          <6>1. i \in 1..Len(sq) /\ j \in 1..Len(sq) BY <5>4, <4>1
          <6>2. Append(sq, x)[i] = sq[i] /\ Append(sq, x)[j] = sq[j] BY <6>1, <4>1
          <6>. QED BY <6>1, <6>2, <5>2
        <5>. QED BY <5>3, <5>4
      <4>. QED BY <4>2, <4>3, <4>4, <4>5 DEF AgSortedProps
    <3>. QED BY <3>4, <3>5
  <2>. QED BY <2>1, <2>2
<1>. HIDE DEF P
<1>2. P(S) BY <1>1, FST!FS_WFInduction, AgFinBridge, TL!IsaM("blast")
<1>. QED BY <1>2, AgPermSeqsEq DEF P

LEMMA AgOpStRec ==
  ASSUME NEW init, NEW opsq \in Seq(SI!Operation)
  PROVE  SI!OperationStates(init, opsq) =
           [i \in 0..Len(opsq) |-> IF i = 0 THEN init
              ELSE IF opsq[i].op = "write"
                   THEN [SI!OperationStates(init, opsq)[i-1] EXCEPT ![opsq[i].key] = opsq[i].value]
                   ELSE SI!OperationStates(init, opsq)[i-1]]
<1>. DEFINE Def(v, i) == IF opsq[i].op = "write" THEN [v EXCEPT ![opsq[i].key] = opsq[i].value] ELSE v
<1>1. Len(opsq) \in Nat
  OBVIOUS
<1>2. NI!FiniteNatInductiveDefHypothesis(SI!OperationStates(init, opsq), init, Def, 0, Len(opsq))
  BY TL!Zenon DEF SI!OperationStates, NI!FiniteNatInductiveDefHypothesis
<1>3. NI!FiniteNatInductiveDefConclusion(SI!OperationStates(init, opsq), init, Def, 0, Len(opsq))
  BY TL!Zenon, <1>1, <1>2, NI!FiniteNatInductiveDef
<1>. QED BY <1>3 DEF NI!FiniteNatInductiveDefConclusion

LEMMA AgOpStVal ==
  ASSUME NEW init \in [Keys -> AgVals], NEW opsq \in Seq(SI!Operation), NEW t,
         \A i \in 1..Len(opsq) : opsq[i].op = "write" => opsq[i].value = t
  PROVE  \A m \in 0..Len(opsq) :
           SI!OperationStates(init, opsq)[m] =
             [k \in Keys |-> IF \E j \in 1..m : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
<1>. DEFINE st == SI!OperationStates(init, opsq)
            G(m) == [k \in Keys |-> IF \E j \in 1..m : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
            P(m) == m \in 0..Len(opsq) => st[m] = G(m)
<1>1. st = [i \in 0..Len(opsq) |-> IF i = 0 THEN init
              ELSE IF opsq[i].op = "write"
                   THEN [st[i-1] EXCEPT ![opsq[i].key] = opsq[i].value]
                   ELSE st[i-1]]
  BY AgOpStRec
<1>2. P(0)
  <2>1. st[0] = init BY <1>1
  <2>2. G(0) = init BY DEF G
  <2>. QED BY <2>1, <2>2
<1>3. ASSUME NEW m \in Nat, P(m) PROVE P(m+1)
  <2>. SUFFICES ASSUME m+1 \in 0..Len(opsq) PROVE st[m+1] = G(m+1)
    OBVIOUS
  <2>1. st[m] = G(m) BY <1>3
  <2>2. opsq[m+1] \in SI!Operation
    OBVIOUS
  <2>3. opsq[m+1].key \in Keys /\ opsq[m+1].op \in {"read", "write"}
    BY <2>2 DEF SI!Operation
  <2>4. CASE opsq[m+1].op = "write"
    <3>1. st[m+1] = [st[m] EXCEPT ![opsq[m+1].key] = opsq[m+1].value]
      BY <1>1, <2>4
    <3>2. opsq[m+1].value = t
      BY <2>4
    <3>3. \A k \in Keys : (\E j \in 1..(m+1) : opsq[j].op = "write" /\ opsq[j].key = k)
                          <=> (k = opsq[m+1].key \/ \E j \in 1..m : opsq[j].op = "write" /\ opsq[j].key = k)
      BY <2>4
    <3>. QED BY <3>1, <3>2, <3>3, <2>1, <2>3 DEF G
  <2>5. CASE opsq[m+1].op # "write"
    <3>1. st[m+1] = st[m]
      BY <1>1, <2>5
    <3>2. \A k \in Keys : (\E j \in 1..(m+1) : opsq[j].op = "write" /\ opsq[j].key = k)
                          <=> (\E j \in 1..m : opsq[j].op = "write" /\ opsq[j].key = k)
      BY <2>5
    <3>. QED BY <3>1, <3>2, <2>1 DEF G
  <2>. QED BY <2>4, <2>5
<1>. HIDE DEF P
<1>4. \A n \in Nat : P(n)
  BY <1>2, <1>3, NI!NatInduction, TL!Isa
<1>. QED BY <1>4 DEF P

LEMMA AgEffectsVal ==
  ASSUME NEW init \in [Keys -> AgVals], NEW opsq \in Seq(SI!Operation), NEW t,
         \A i \in 1..Len(opsq) : opsq[i].op = "write" => opsq[i].value = t
  PROVE  SI!Effects(init, opsq) = [k \in Keys |-> IF k \in SI!WriteKeys(opsq) THEN t ELSE init[k]]
<1>1. SI!Effects(init, opsq) = [k \in Keys |-> IF \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
  <2>1. Len(opsq) \in 0..Len(opsq) OBVIOUS
  <2>1a. \A m \in 0..Len(opsq) :
           SI!OperationStates(init, opsq)[m] =
             [k \in Keys |-> IF \E j \in 1..m : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
    BY TL!Isa, AgOpStVal
  <2>2. SI!OperationStates(init, opsq)[Len(opsq)] =
          [k \in Keys |-> IF \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
    BY <2>1, <2>1a
  <2>. QED BY <2>2 DEF SI!Effects
<1>2. \A k : k \in SI!WriteKeys(opsq) <=> \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k
  BY DEF SI!WriteKeys
<1>3. \A k \in Keys : (IF k \in SI!WriteKeys(opsq) THEN t ELSE init[k])
                       = (IF \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k])
  BY <1>2
<1>4. [k \in Keys |-> IF k \in SI!WriteKeys(opsq) THEN t ELSE init[k]]
        = [k \in Keys |-> IF \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k THEN t ELSE init[k]]
  BY <1>3
<1>. QED BY <1>1, <1>4

LEMMA AgExStRec ==
  ASSUME NEW init, NEW TT, NEW order \in Seq(TT)
  PROVE  SI!ExecutionStates(init, order) =
           [j \in 0..Len(order) |-> IF j = 0 THEN init
              ELSE SI!Effects(SI!ExecutionStates(init, order)[j-1], order[j].ops)]
<1>. DEFINE Def(v, j) == SI!Effects(v, order[j].ops)
<1>1. Len(order) \in Nat
  OBVIOUS
<1>2. NI!FiniteNatInductiveDefHypothesis(SI!ExecutionStates(init, order), init, Def, 0, Len(order))
  BY TL!Zenon DEF SI!ExecutionStates, NI!FiniteNatInductiveDefHypothesis
<1>3. NI!FiniteNatInductiveDefConclusion(SI!ExecutionStates(init, order), init, Def, 0, Len(order))
  BY TL!Zenon, <1>1, <1>2, NI!FiniteNatInductiveDef
<1>. QED BY <1>3 DEF NI!FiniteNatInductiveDefConclusion

AgRecOK(x) == /\ x.ops \in Seq(SI!Operation)
              /\ x.id \in AgVals
              /\ \A i \in 1..Len(x.ops) : x.ops[i].op = "write" => x.ops[i].value = x.id

AgExQ(es, init, order, m) ==
  /\ es[m] \in [Keys -> AgVals]
  /\ \A k \in Keys :
       \/ \E j \in 1..m : /\ k \in SI!WriteKeys(order[j].ops)
                          /\ es[m][k] = order[j].id
                          /\ \A j2 \in (j+1)..m : k \notin SI!WriteKeys(order[j2].ops)
       \/ /\ \A j \in 1..m : k \notin SI!WriteKeys(order[j].ops)
          /\ es[m][k] = init[k]

LEMMA AgExStVal ==
  ASSUME NEW init \in [Keys -> AgVals], NEW TT, NEW order \in Seq(TT), \A x \in TT : AgRecOK(x)
  PROVE  \A m \in 0..Len(order) : AgExQ(SI!ExecutionStates(init, order), init, order, m)
<1>. DEFINE es == SI!ExecutionStates(init, order)
            P(m) == m \in 0..Len(order) => AgExQ(es, init, order, m)
<1>1. es = [j \in 0..Len(order) |-> IF j = 0 THEN init ELSE SI!Effects(es[j-1], order[j].ops)]
  BY AgExStRec
<1>2. P(0)
  <2>1. es[0] = init BY <1>1
  <2>. QED BY <2>1 DEF AgExQ
<1>3. ASSUME NEW m \in Nat, P(m) PROVE P(m+1)
  <2>. SUFFICES ASSUME m+1 \in 0..Len(order) PROVE AgExQ(es, init, order, m+1)
    OBVIOUS
  <2>1. AgExQ(es, init, order, m) BY <1>3
  <2>2. es[m+1] = SI!Effects(es[m], order[m+1].ops)
    BY <1>1
  <2>3. AgRecOK(order[m+1])
    OBVIOUS
  <2>4. es[m] \in [Keys -> AgVals]
    BY <2>1 DEF AgExQ
  <2>5. es[m+1] = [k \in Keys |-> IF k \in SI!WriteKeys(order[m+1].ops) THEN order[m+1].id ELSE es[m][k]]
    <3>1. order[m+1].ops \in Seq(SI!Operation)
          /\ \A i \in 1..Len(order[m+1].ops) : order[m+1].ops[i].op = "write" => order[m+1].ops[i].value = order[m+1].id
      BY <2>3 DEF AgRecOK
    <3>. QED BY TL!Isa, <2>2, <2>4, <3>1, AgEffectsVal
  <2>6. order[m+1].id \in AgVals
    BY <2>3 DEF AgRecOK
  <2>7. es[m+1] \in [Keys -> AgVals]
    BY <2>4, <2>5, <2>6
  <2>8. ASSUME NEW k \in Keys
        PROVE \/ \E j \in 1..(m+1) : /\ k \in SI!WriteKeys(order[j].ops)
                                     /\ es[m+1][k] = order[j].id
                                     /\ \A j2 \in (j+1)..(m+1) : k \notin SI!WriteKeys(order[j2].ops)
              \/ /\ \A j \in 1..(m+1) : k \notin SI!WriteKeys(order[j].ops)
                 /\ es[m+1][k] = init[k]
    <3>1. CASE k \in SI!WriteKeys(order[m+1].ops)
      <4>1. es[m+1][k] = order[m+1].id BY <2>5, <3>1
      <4>2. \A j2 \in (m+2)..(m+1) : k \notin SI!WriteKeys(order[j2].ops) OBVIOUS
      <4>. QED BY <3>1, <4>1, <4>2
    <3>2. CASE k \notin SI!WriteKeys(order[m+1].ops)
      <4>1. es[m+1][k] = es[m][k] BY <2>5, <3>2
      <4>2. CASE \E j \in 1..m : /\ k \in SI!WriteKeys(order[j].ops)
                                 /\ es[m][k] = order[j].id
                                 /\ \A j2 \in (j+1)..m : k \notin SI!WriteKeys(order[j2].ops)
        <5>1. PICK j \in 1..m : /\ k \in SI!WriteKeys(order[j].ops)
                                /\ es[m][k] = order[j].id
                                /\ \A j2 \in (j+1)..m : k \notin SI!WriteKeys(order[j2].ops)
          BY <4>2
        <5>2. \A j2 \in (j+1)..(m+1) : k \notin SI!WriteKeys(order[j2].ops)
          BY <5>1, <3>2
        <5>. QED BY <5>1, <5>2, <4>1
      <4>3. CASE /\ \A j \in 1..m : k \notin SI!WriteKeys(order[j].ops)
                 /\ es[m][k] = init[k]
        <5>1. \A j \in 1..(m+1) : k \notin SI!WriteKeys(order[j].ops)
          BY <4>3, <3>2
        <5>. QED BY <5>1, <4>1, <4>3
      <4>. QED BY <2>1, <4>2, <4>3 DEF AgExQ
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>7, <2>8 DEF AgExQ
<1>. HIDE DEF P
<1>4. \A n \in Nat : P(n)
  BY <1>2, <1>3, NI!NatInduction, TL!Isa
<1>. QED BY <1>4 DEF P

AgReadOK(Ids, O, rank, snap, t, i) ==
  IF \E j \in 1..(i-1) : O[t][j].op = "write" /\ O[t][j].key = O[t][i].key
  THEN O[t][i].value = t
  ELSE \/ \E u \in Ids : /\ O[t][i].value = u
                         /\ rank[u] <= snap[t]
                         /\ O[t][i].key \in SI!WriteKeys(O[u])
                         /\ \A u2 \in Ids : rank[u2] <= snap[t] /\ O[t][i].key \in SI!WriteKeys(O[u2])
                                              => rank[u2] <= rank[u]
       \/ /\ O[t][i].value = NoValue
          /\ \A u \in Ids : rank[u] <= snap[t] => O[t][i].key \notin SI!WriteKeys(O[u])

THEOREM AgAbsSI ==
  ASSUME NEW Ids, IsFiniteSet(Ids), Ids \subseteq TxId,
         NEW O, NEW rank, NEW snap,
         \A t \in Ids : O[t] \in Seq(SI!Operation),
         \A t \in Ids : \A i \in 1..Len(O[t]) : O[t][i].op = "write" => O[t][i].value = t,
         \A t \in Ids : rank[t] \in Nat /\ snap[t] \in Nat /\ snap[t] < rank[t],
         \A t, u \in Ids : t # u /\ SI!WriteKeys(O[t]) \cap SI!WriteKeys(O[u]) # {}
                             => rank[u] <= snap[t] \/ rank[t] < rank[u],
         \A t \in Ids : \A i \in 1..Len(O[t]) : O[t][i].op = "read" => AgReadOK(Ids, O, rank, snap, t, i)
  PROVE  SI!SnapshotIsolation(InitialState, {[id |-> t, ops |-> O[t]] : t \in Ids})
<1>. DEFINE Txns == {[id |-> t, ops |-> O[t]] : t \in Ids}
            f == [x \in Txns |-> rank[x.id]]
<1>0. InitialState \in [Keys -> AgVals]
  BY DEF InitialState, AgVals
<1>1. SI!WellFormed(InitialState, Txns)
  <2>1. IsFiniteSet(Txns)
    BY TL!Isa, AgFinImage
  <2>2. \A x \in Txns : x.ops \in Seq(SI!Operation)
    OBVIOUS
  <2>3. \A x, y \in Txns : x.id = y.id => x = y
    OBVIOUS
  <2>. QED BY <1>0, <2>1, <2>2, <2>3, AgFinBridgeSI DEF SI!WellFormed, AgVals
<1>2. \A x \in Txns : AgRecOK(x)
  BY DEF AgRecOK, AgVals
<1>3. IsFiniteSet(Txns)
  BY TL!Isa, AgFinImage
<1>4. \A x \in Txns : f[x] \in Nat
  OBVIOUS
<1>5. PICK order \in SI!PermSeqs(Txns) : AgSortedProps(order, Txns, f)
  BY TL!Zenon, <1>3, <1>4, AgSortedPerm
<1>6. /\ order \in Seq(Txns)
      /\ \A x \in Txns : \E i \in 1..Len(order) : order[i] = x
      /\ \A i, j \in 1..Len(order) : i # j => order[i] # order[j]
      /\ \A i, j \in 1..Len(order) : i < j => rank[order[i].id] <= rank[order[j].id]
  BY <1>5 DEF AgSortedProps
<1>6a. Len(order) \in Nat
  BY <1>6
<1>6b. \A i \in 1..Len(order) : /\ order[i].id \in Ids
                               /\ order[i] = [id |-> order[i].id, ops |-> O[order[i].id]]
                               /\ rank[order[i].id] \in Nat
  BY <1>6
<1>7. SI!ExecutionSatisfiesSI(InitialState, order)
  <2>. DEFINE es == SI!ExecutionStates(InitialState, order)
  <2>. SUFFICES ASSUME NEW p \in 1..Len(order)
                PROVE  \E c \in 0..(p-1) : SI!SnapshotAt(es, order, p, c)
    BY DEF SI!ExecutionSatisfiesSI
  <2>1. PICK t \in Ids : order[p] = [id |-> t, ops |-> O[t]]
    BY <1>6
  <2>2. \A i \in 1..Len(order) : \E u \in Ids : order[i] = [id |-> u, ops |-> O[u]]
    BY <1>6
  <2>3. \A n \in 0..Len(order) : AgExQ(es, InitialState, order, n)
    BY <1>0, <1>2, <1>6, AgExStVal
  \* the cut
  <2>4. \E c \in 0..(p-1) : /\ \A i \in 1..c : rank[order[i].id] <= snap[t]
                            /\ \A i \in (c+1)..Len(order) : snap[t] < rank[order[i].id]
    <3>. DEFINE Pr(i) == i \in 1..Len(order) /\ snap[t] < rank[order[i].id]
    <3>1. Pr(p)
      BY <2>1
    <3>. HIDE DEF Pr
    <3>1a. \E mm \in Nat : Pr(mm) /\ \A i \in 0..(mm-1) : ~Pr(i)
      <4>1. p \in Nat OBVIOUS
      <4>. QED BY <3>1, <4>1, NI!SmallestNatural, TL!Isa
    <3>2. PICK mm \in Nat : Pr(mm) /\ \A i \in 0..(mm-1) : ~Pr(i)
      BY <3>1a
    <3>. USE DEF Pr
    <3>3. mm \in 1..p
      BY <3>1, <3>2
    <3>4. \A i \in 1..(mm-1) : rank[order[i].id] <= snap[t]
      <4>. SUFFICES ASSUME NEW i \in 1..(mm-1) PROVE rank[order[i].id] <= snap[t]
        OBVIOUS
      <4>1. ~Pr(i) BY <3>2
      <4>2. i \in 1..Len(order) BY <3>3, <1>6a
      <4>3. rank[order[i].id] \in Nat /\ snap[t] \in Nat
        BY <4>2, <2>2
      <4>. QED BY <4>1, <4>2, <4>3
    <3>5. \A i \in mm..Len(order) : snap[t] < rank[order[i].id]
      <4>. SUFFICES ASSUME NEW i \in mm..Len(order) PROVE snap[t] < rank[order[i].id]
        OBVIOUS
      <4>1. CASE i = mm
        BY <3>2, <4>1
      <4>2. CASE i # mm
        <5>1. rank[order[mm].id] <= rank[order[i].id]
          BY <4>2, <3>3, <1>6
        <5>2. snap[t] < rank[order[mm].id]
          BY <3>2
        <5>3. rank[order[mm].id] \in Nat /\ rank[order[i].id] \in Nat /\ snap[t] \in Nat
          BY <3>3, <1>6a, <1>6b
        <5>. QED BY <5>1, <5>2, <5>3
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>3, <3>4, <3>5
  <2>5. PICK c \in 0..(p-1) : /\ \A i \in 1..c : rank[order[i].id] <= snap[t]
                              /\ \A i \in (c+1)..Len(order) : snap[t] < rank[order[i].id]
    BY <2>4
  \* members with rank <= snap appear within the cut
  <2>6. \A u \in Ids : rank[u] <= snap[t] => \E q \in 1..c : order[q] = [id |-> u, ops |-> O[u]]
    <3>. SUFFICES ASSUME NEW u \in Ids, rank[u] <= snap[t]
                  PROVE \E q \in 1..c : order[q] = [id |-> u, ops |-> O[u]]
      OBVIOUS
    <3>1. PICK q \in 1..Len(order) : order[q] = [id |-> u, ops |-> O[u]]
      BY <1>6
    <3>2. q \in 1..c
      <4>. SUFFICES ASSUME q \notin 1..c PROVE FALSE
        OBVIOUS
      <4>1. q \in (c+1)..Len(order) BY <3>1
      <4>2. snap[t] < rank[u] BY <4>1, <3>1, <2>5
      <4>. QED BY <4>2
    <3>. QED BY <3>1, <3>2
  \* NoConf
  <2>7. SI!NoConf(order, p, c)
    <3>. SUFFICES ASSUME NEW j \in (c+1)..(p-1),
                         SI!WriteKeys(order[j].ops) \cap SI!WriteKeys(order[p].ops) # {}
                  PROVE FALSE
      BY DEF SI!NoConf
    <3>0. j \in 1..Len(order) /\ j \in (c+1)..Len(order) /\ j < p
      BY <1>6a
    <3>1. PICK u \in Ids : order[j] = [id |-> u, ops |-> O[u]]
      BY <2>2, <3>0
    <3>2. u # t
      <4>1. order[j] # order[p] BY <1>6
      <4>. QED BY <4>1, <3>1, <2>1
    <3>3. snap[t] < rank[u]
      BY <2>5, <3>1, <3>0
    <3>4. rank[u] <= rank[t]
      BY <1>6, <3>1, <2>1, <3>0
    <3>5. SI!WriteKeys(O[t]) \cap SI!WriteKeys(O[u]) # {}
      BY <3>1, <2>1
    <3>6. rank[u] <= snap[t] \/ rank[t] < rank[u]
      BY <3>2, <3>5
    <3>. QED BY <3>3, <3>4, <3>6
  \* Complete
  <2>8. SI!Complete(es[c], order[p].ops)
    <3>0. AgExQ(es, InitialState, order, c)
      <4>1. c \in 0..Len(order) BY <1>6a
      <4>. QED BY <2>3, <4>1
    <3>1. es[c] \in [Keys -> AgVals]
      BY <3>0 DEF AgExQ
    <3>2. order[p].ops = O[t]
      BY <2>1
    <3>3. \A m \in 0..Len(O[t]) :
             SI!OperationStates(es[c], O[t])[m] =
               [k \in Keys |-> IF \E j \in 1..m : O[t][j].op = "write" /\ O[t][j].key = k THEN t ELSE es[c][k]]
      <4>1. O[t] \in Seq(SI!Operation) /\ \A i \in 1..Len(O[t]) : O[t][i].op = "write" => O[t][i].value = t
        OBVIOUS
      <4>. QED BY TL!Isa, <3>1, <4>1, AgOpStVal
    <3>. SUFFICES ASSUME NEW i \in 1..Len(O[t]), O[t][i].op = "read"
                  PROVE O[t][i].value = SI!OperationStates(es[c], O[t])[i-1][O[t][i].key]
      BY <3>2 DEF SI!Complete
    <3>. DEFINE k == O[t][i].key
    <3>4. k \in Keys
      BY DEF SI!Operation
    <3>5. SI!OperationStates(es[c], O[t])[i-1][k] =
             IF \E j \in 1..(i-1) : O[t][j].op = "write" /\ O[t][j].key = k THEN t ELSE es[c][k]
      <4>1. i - 1 \in 0..Len(O[t]) OBVIOUS
      <4>. QED BY <3>3, <3>4, <4>1
    <3>6. AgReadOK(Ids, O, rank, snap, t, i)
      OBVIOUS
    <3>7. CASE \E j \in 1..(i-1) : O[t][j].op = "write" /\ O[t][j].key = k
      BY <3>5, <3>6, <3>7 DEF AgReadOK
    <3>8. CASE ~\E j \in 1..(i-1) : O[t][j].op = "write" /\ O[t][j].key = k
      <4>1. SI!OperationStates(es[c], O[t])[i-1][k] = es[c][k]
        BY <3>5, <3>8
      <4>. SUFFICES O[t][i].value = es[c][k]
        BY <4>1
      <4>2. \/ \E u \in Ids : /\ O[t][i].value = u
                              /\ rank[u] <= snap[t]
                              /\ k \in SI!WriteKeys(O[u])
                              /\ \A u2 \in Ids : rank[u2] <= snap[t] /\ k \in SI!WriteKeys(O[u2])
                                                   => rank[u2] <= rank[u]
            \/ /\ O[t][i].value = NoValue
               /\ \A u \in Ids : rank[u] <= snap[t] => k \notin SI!WriteKeys(O[u])
        BY <3>6, <3>8 DEF AgReadOK
      <4>3. \/ \E j \in 1..c : /\ k \in SI!WriteKeys(order[j].ops)
                               /\ es[c][k] = order[j].id
                               /\ \A j2 \in (j+1)..c : k \notin SI!WriteKeys(order[j2].ops)
            \/ /\ \A j \in 1..c : k \notin SI!WriteKeys(order[j].ops)
               /\ es[c][k] = InitialState[k]
        BY <3>0, <3>4 DEF AgExQ
      <4>4. CASE \E j \in 1..c : /\ k \in SI!WriteKeys(order[j].ops)
                                 /\ es[c][k] = order[j].id
                                 /\ \A j2 \in (j+1)..c : k \notin SI!WriteKeys(order[j2].ops)
        <5>1. PICK j \in 1..c : /\ k \in SI!WriteKeys(order[j].ops)
                                /\ es[c][k] = order[j].id
                                /\ \A j2 \in (j+1)..c : k \notin SI!WriteKeys(order[j2].ops)
          BY <4>4
        <5>2. PICK w \in Ids : order[j] = [id |-> w, ops |-> O[w]]
          <6>1. j \in 1..Len(order) BY <1>6a
          <6>. QED BY <2>2, <6>1
        <5>3. rank[w] <= snap[t] /\ k \in SI!WriteKeys(O[w]) /\ es[c][k] = w
          BY <5>1, <5>2, <2>5
        <5>4. CASE \E u \in Ids : /\ O[t][i].value = u
                                  /\ rank[u] <= snap[t]
                                  /\ k \in SI!WriteKeys(O[u])
                                  /\ \A u2 \in Ids : rank[u2] <= snap[t] /\ k \in SI!WriteKeys(O[u2])
                                                       => rank[u2] <= rank[u]
          <6>1. PICK u \in Ids : /\ O[t][i].value = u
                                 /\ rank[u] <= snap[t]
                                 /\ k \in SI!WriteKeys(O[u])
                                 /\ \A u2 \in Ids : rank[u2] <= snap[t] /\ k \in SI!WriteKeys(O[u2])
                                                      => rank[u2] <= rank[u]
            BY <5>4
          <6>2. PICK q \in 1..c : order[q] = [id |-> u, ops |-> O[u]]
            BY <6>1, <2>6
          <6>3. q <= j
            <7>. SUFFICES ASSUME ~(q <= j) PROVE FALSE
              OBVIOUS
            <7>1. q \in (j+1)..c BY <6>2
            <7>. QED BY <7>1, <5>1, <6>2, <6>1
          <6>4. rank[u] <= rank[w]
            <7>1. CASE q = j BY <7>1, <6>2, <5>2
            <7>2. CASE q # j
              <8>1. q < j BY <6>3, <7>2
              <8>. QED BY <8>1, <1>6, <6>2, <5>2
            <7>. QED BY <7>1, <7>2
          <6>5. rank[w] <= rank[u]
            BY <6>1, <5>3
          <6>6. u = w
            <7>. SUFFICES ASSUME u # w PROVE FALSE
              OBVIOUS
            <7>1. SI!WriteKeys(O[u]) \cap SI!WriteKeys(O[w]) # {}
              BY <6>1, <5>3
            <7>2. rank[w] <= snap[u] \/ rank[u] < rank[w]
              BY <7>1
            <7>3. rank[u] \in Nat /\ rank[w] \in Nat /\ snap[u] \in Nat /\ snap[u] < rank[u]
              OBVIOUS
            <7>. QED BY <7>2, <7>3, <6>4, <6>5
          <6>. QED BY <6>1, <6>6, <5>3
        <5>5. CASE /\ O[t][i].value = NoValue
                   /\ \A u \in Ids : rank[u] <= snap[t] => k \notin SI!WriteKeys(O[u])
          BY <5>5, <5>3
        <5>. QED BY <4>2, <5>4, <5>5
      <4>5. CASE /\ \A j \in 1..c : k \notin SI!WriteKeys(order[j].ops)
                 /\ es[c][k] = InitialState[k]
        <5>1. es[c][k] = NoValue
          BY <4>5, <3>4 DEF InitialState
        <5>2. CASE \E u \in Ids : /\ O[t][i].value = u
                                  /\ rank[u] <= snap[t]
                                  /\ k \in SI!WriteKeys(O[u])
                                  /\ \A u2 \in Ids : rank[u2] <= snap[t] /\ k \in SI!WriteKeys(O[u2])
                                                       => rank[u2] <= rank[u]
          <6>1. PICK u \in Ids : /\ rank[u] <= snap[t]
                                 /\ k \in SI!WriteKeys(O[u])
            BY <5>2
          <6>2. PICK q \in 1..c : order[q] = [id |-> u, ops |-> O[u]]
            BY <6>1, <2>6
          <6>. QED BY <6>1, <6>2, <4>5
        <5>3. CASE /\ O[t][i].value = NoValue
                   /\ \A u \in Ids : rank[u] <= snap[t] => k \notin SI!WriteKeys(O[u])
          BY <5>3, <5>1
        <5>. QED BY <4>2, <5>2, <5>3
      <4>. QED BY <4>3, <4>4, <4>5
    <3>. QED BY <3>7, <3>8
  <2>9. SI!SnapshotAt(es, order, p, c)
    BY <2>5, <2>7, <2>8 DEF SI!SnapshotAt
  <2>. QED BY <2>9
<1>. QED BY <1>1, <1>5, <1>7 DEF SI!SnapshotIsolation, SI!Orders

AgIds == {t \in DOMAIN ops : ops[t] # <<>>}
AgRT(t) == txnSnapshots[CHOOSE s \in Shard : txnSnapshots[s][t].committed][t].ts
AgCT(t) == CHOOSE c \in Nat : \E s \in Shard : \E i \in DOMAIN log[s] :
              /\ AgIsCE(log[s][i]) /\ log[s][i].tid = t /\ DOMAIN log[s][i].data # {} /\ log[s][i].ts = c
AgRankF == [t \in AgIds |-> IF SI!WriteKeys(ops[t]) # {} THEN 2 * AgCT(t) ELSE 2 * AgRT(t) + 1]
AgSnapF == [t \in AgIds |-> 2 * AgRT(t)]

LEMMA AgL1RT ==
  ASSUME AgInv, NEW t \in TxId, NEW s \in Shard, AgStarted(s, t),
         NEW s0 \in Shard, txnSnapshots[s0][t].committed
  PROVE  txnSnapshots[s][t].ts = AgRT(t) /\ AgRT(t) \in Nat
<1>. DEFINE sc == CHOOSE s1 \in Shard : txnSnapshots[s1][t].committed
<1>1. sc \in Shard /\ txnSnapshots[sc][t].committed
  OBVIOUS
<1>2. AgStarted(sc, t) BY <1>1 DEF AgStarted
<1>3. PICK r1 \in Router : AgRtr(r1, t) /\ txnSnapshots[s][t].ts = rTxnReadTs[r1][t]
  BY DEF AgInv, AgR3
<1>4. PICK r2 \in Router : AgRtr(r2, t) /\ txnSnapshots[sc][t].ts = rTxnReadTs[r2][t]
  BY <1>1, <1>2 DEF AgInv, AgR3
<1>5. r1 = r2 BY <1>3, <1>4 DEF AgInv, AgR1
<1>6. txnSnapshots[sc][t] \in AgSRec
  <2>1. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec BY TL!SMTT("r30") DEF AgInv, AgTypeOK
  <2>. QED BY <2>1, <1>1, <1>2
<1>. QED BY <1>3, <1>4, <1>5, <1>6 DEF AgRT, AgSRec

LEMMA AgL2W2 ==
  ASSUME AgInv, NEW t \in TxId,
         NEW s1 \in Shard, NEW i1 \in DOMAIN log[s1], NEW s2 \in Shard, NEW i2 \in DOMAIN log[s2],
         AgIsCE(log[s1][i1]), log[s1][i1].tid = t, DOMAIN log[s1][i1].data # {},
         AgIsCE(log[s2][i2]), log[s2][i2].tid = t, DOMAIN log[s2][i2].data # {}
  PROVE  log[s1][i1].ts = log[s2][i2].ts
<1>0. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
  BY DEF AgInv, AgTypeOK
<1>1. PICK r1 \in Router :
        /\ AgRtr(r1, t) /\ rInCommit[r1][t]
        /\ IF txnSnapshots[s1][t].prepared
           THEN AgAllPrep(rParticipants[r1][t], t) /\ log[s1][i1].ts = AgTwoPCTs(rParticipants[r1][t], t)
           ELSE AgOnePC(rParticipants[r1][t])
  BY DEF AgInv, AgK6
<1>2. PICK r2 \in Router :
        /\ AgRtr(r2, t) /\ rInCommit[r2][t]
        /\ IF txnSnapshots[s2][t].prepared
           THEN AgAllPrep(rParticipants[r2][t], t) /\ log[s2][i2].ts = AgTwoPCTs(rParticipants[r2][t], t)
           ELSE AgOnePC(rParticipants[r2][t])
  BY DEF AgInv, AgK6
<1>3. r1 = r2 BY <1>1, <1>2 DEF AgInv, AgR1
<1>. DEFINE rp == rParticipants[r1][t]
\* a non-prepared writer is a single-shard transaction
<1>4. ASSUME NEW sa \in Shard, NEW ia \in DOMAIN log[sa], NEW sb \in Shard, NEW ib \in DOMAIN log[sb],
             AgIsCE(log[sa][ia]), log[sa][ia].tid = t, DOMAIN log[sa][ia].data # {},
             AgIsCE(log[sb][ib]), log[sb][ib].tid = t,
             AgOnePC(rp)
      PROVE  sa = sb /\ ia = ib
  <2>1. txnSnapshots[sa][t].committed /\ txnSnapshots[sb][t].committed
    BY <1>4 DEF AgInv, AgS4
  <2>2. AgStarted(sa, t) /\ AgStarted(sb, t) BY <2>1 DEF AgStarted
  <2>3. txnSnapshots[sa][t].writeSet # {}
    BY <1>4 DEF AgInv, AgS10
  <2>4. PICK r3 \in Router : AgRtr(r3, t) /\ \E i \in DOMAIN rParticipants[r3][t] :
                                rParticipants[r3][t][i][1] = sa /\ "write" \in rParticipants[r3][t][i][2]
    BY <2>2, <2>3 DEF AgInv, AgR4
  <2>5. r3 = r1 BY <2>4, <1>1 DEF AgInv, AgR1
  <2>6. ~(\A i \in DOMAIN rp : rp[i][2] = {"read"})
    BY <2>4, <2>5
  <2>7. Len(rp) = 1 BY <2>6, <1>4 DEF AgOnePC
  <2>8. AgShardsOf(rp) = {rp[1][1]}
    <3>1. DOMAIN rp = {1} BY <2>7, <1>0
    <3>. QED BY <3>1 DEF AgShardsOf
  <2>9. sa \in AgShardsOf(rp) /\ sb \in AgShardsOf(rp)
    <3>1. PICK ra \in Router : AgRtr(ra, t) /\ sa \in AgShardsOf(rParticipants[ra][t]) BY <2>2 DEF AgInv, AgR3
    <3>2. PICK rb \in Router : AgRtr(rb, t) /\ sb \in AgShardsOf(rParticipants[rb][t]) BY <2>2 DEF AgInv, AgR3
    <3>3. ra = r1 /\ rb = r1 BY <3>1, <3>2, <1>1 DEF AgInv, AgR1
    <3>. QED BY <3>1, <3>2, <3>3
  <2>10. sa = sb BY <2>8, <2>9
  <2>. QED BY <2>10, <1>4 DEF AgInv, AgS6
<1>5. CASE txnSnapshots[s1][t].prepared /\ txnSnapshots[s2][t].prepared
  BY <1>5, <1>1, <1>2, <1>3
<1>6. CASE ~txnSnapshots[s1][t].prepared
  <2>1. AgOnePC(rp) BY <1>6, <1>1
  <2>2. s1 = s2 /\ i1 = i2 BY <2>1, <1>4
  <2>. QED BY <2>2
<1>7. CASE ~txnSnapshots[s2][t].prepared
  <2>1. AgOnePC(rp) BY <1>7, <1>2, <1>3
  <2>2. s2 = s1 /\ i2 = i1 BY <2>1, <1>4
  <2>. QED BY <2>2
<1>. QED BY <1>5, <1>6, <1>7

LEMMA AgL3CT ==
  ASSUME AgInv, NEW t \in TxId, NEW s \in Shard, NEW i \in DOMAIN log[s],
         AgIsCE(log[s][i]), log[s][i].tid = t, DOMAIN log[s][i].data # {}
  PROVE  AgCT(t) = log[s][i].ts /\ AgCT(t) \in Nat
<1>1. log[s][i].ts \in Nat
  <2>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
  <2>. QED BY <2>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>2. \E c \in Nat : \E s2 \in Shard : \E i2 \in DOMAIN log[s2] :
         /\ AgIsCE(log[s2][i2]) /\ log[s2][i2].tid = t /\ DOMAIN log[s2][i2].data # {} /\ log[s2][i2].ts = c
  BY <1>1
<1>3. AgCT(t) \in Nat /\ \E s2 \in Shard : \E i2 \in DOMAIN log[s2] :
         /\ AgIsCE(log[s2][i2]) /\ log[s2][i2].tid = t /\ DOMAIN log[s2][i2].data # {} /\ log[s2][i2].ts = AgCT(t)
  BY <1>2 DEF AgCT
<1>4a. PICK s2 \in Shard : \E i2 \in DOMAIN log[s2] :
         /\ AgIsCE(log[s2][i2]) /\ log[s2][i2].tid = t /\ DOMAIN log[s2][i2].data # {} /\ log[s2][i2].ts = AgCT(t)
  BY <1>3
<1>4. PICK i2 \in DOMAIN log[s2] :
         /\ AgIsCE(log[s2][i2]) /\ log[s2][i2].tid = t /\ DOMAIN log[s2][i2].data # {} /\ log[s2][i2].ts = AgCT(t)
  BY <1>4a
<1>5. log[s][i].ts = log[s2][i2].ts
  BY <1>4, AgL2W2
<1>. QED BY <1>3, <1>4, <1>5

LEMMA AgL4Writer ==
  ASSUME AgInv, NEW t \in TxId, NEW k \in Keys, k \in SI!WriteKeys(ops[t])
  PROVE  \E i \in DOMAIN log[catalog[k]] :
            AgIsCE(log[catalog[k]][i]) /\ log[catalog[k]][i].tid = t /\ k \in DOMAIN log[catalog[k]][i].data
<1>0. /\ ops \in [TxId -> Seq(AgOpT)] /\ catalog \in [Keys -> Shard]
  BY DEF AgInv, AgTypeOK
<1>1. PICK j \in 1..Len(ops[t]) : ops[t][j].op = "write" /\ ops[t][j].key = k
  BY DEF SI!WriteKeys
<1>2. j \in DOMAIN ops[t] BY <1>0, <1>1
<1>3. /\ txnSnapshots[catalog[k]][t].committed
      /\ \E j2 \in DOMAIN shardOps[catalog[k]][t] : shardOps[catalog[k]][t][j2] = ops[t][j]
  BY <1>1, <1>2 DEF AgInv, AgC1
<1>. DEFINE s == catalog[k]
<1>4. s \in Shard BY <1>0
<1>5. AgStarted(s, t) /\ ~txnSnapshots[s][t].aborted
  BY <1>3, <1>4 DEF AgInv, AgS3, AgStarted
<1>6. txnSnapshots[s][t].writeSet = AgWK(shardOps[s][t])
  BY <1>4, <1>5 DEF AgInv, AgO3
<1>7. k \in txnSnapshots[s][t].writeSet
  BY <1>3, <1>1, <1>6 DEF AgWK
<1>8. PICK i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ log[s][i].tid = t
  BY <1>3, <1>4 DEF AgInv, AgS5
<1>9. DOMAIN log[s][i].data = txnSnapshots[s][t].writeSet
  BY <1>8, <1>4 DEF AgInv, AgS10
<1>. QED BY <1>7, <1>8, <1>9

LEMMA AgL5Entry ==
  ASSUME AgInv, NEW s \in Shard, NEW i \in DOMAIN log[s], AgIsCE(log[s][i]),
         NEW k, k \in DOMAIN log[s][i].data
  PROVE  /\ log[s][i].tid \in AgIds
         /\ k \in SI!WriteKeys(ops[log[s][i].tid])
         /\ log[s][i].data[k] = log[s][i].tid
         /\ catalog[k] = s
<1>. DEFINE u == log[s][i].tid
<1>0. /\ ops \in [TxId -> Seq(AgOpT)] /\ catalog \in [Keys -> Shard]
      /\ log \in [Shard -> Seq(AgLE)] /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
  BY DEF AgInv, AgTypeOK
<1>1. u \in TxId BY <1>0 DEF AgLE, AgCE1, AgCE2, AgPE
<1>2. txnSnapshots[s][u].committed BY DEF AgInv, AgS4
<1>3. AgStarted(s, u) /\ ~txnSnapshots[s][u].aborted
  BY <1>1, <1>2 DEF AgInv, AgS3, AgStarted
<1>4. /\ DOMAIN log[s][i].data = txnSnapshots[s][u].writeSet
      /\ log[s][i].data[k] = u
  BY TL!SMTT("r30") DEF AgInv, AgS10
<1>5. txnSnapshots[s][u].writeSet = AgWK(shardOps[s][u])
  BY <1>1, <1>3 DEF AgInv, AgO3
<1>6. PICK j \in DOMAIN shardOps[s][u] : shardOps[s][u][j].op = "write" /\ shardOps[s][u][j].key = k
  BY <1>4, <1>5 DEF AgWK
<1>7. catalog[k] = s
  BY <1>6, <1>1 DEF AgInv, AgO2
<1>8. PICK i2 \in DOMAIN ops[u] : ops[u][i2] = shardOps[s][u][j]
  BY <1>1, <1>2, <1>6 DEF AgInv, AgC2
<1>9. i2 \in 1..Len(ops[u]) /\ ops[u][i2].op = "write" /\ ops[u][i2].key = k
  BY <1>8, <1>6, <1>0, <1>1
<1>10. k \in SI!WriteKeys(ops[u])
  BY <1>9 DEF SI!WriteKeys
<1>11. u \in AgIds
  <2>1. ops[u] # <<>> BY <1>9, <1>0, <1>1
  <2>2. DOMAIN ops = TxId BY <1>0
  <2>. QED BY <2>1, <2>2, <1>1 DEF AgIds
<1>. QED BY <1>4, <1>7, <1>10, <1>11

LEMMA AgL6Ord ==
  ASSUME AgInv, NEW s \in Shard, NEW k \in Keys, NEW i \in DOMAIN log[s], NEW j \in DOMAIN log[s], i < j,
         AgIsCE(log[s][i]), k \in DOMAIN log[s][i].data, AgIsCE(log[s][j]), k \in DOMAIN log[s][j].data
  PROVE  log[s][i].ts < log[s][j].ts
<1>1. log[s][i].ts <= txnSnapshots[s][log[s][j].tid].ts BY DEF AgInv, AgS14
<1>2. log[s][j].ts > txnSnapshots[s][log[s][j].tid].ts BY DEF AgInv, AgS8
<1>3. log[s][i].ts \in Nat /\ log[s][j].ts \in Nat
  <2>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
  <2>. QED BY <2>1 DEF AgLE, AgCE1, AgCE2, AgPE
<1>4. txnSnapshots[s][log[s][j].tid].ts \in Nat
  <2>1. log[s][j].tid \in TxId
    <3>1. log \in [Shard -> Seq(AgLE)] BY DEF AgInv, AgTypeOK
    <3>. QED BY <3>1 DEF AgLE, AgCE1, AgCE2, AgPE
  <2>2. txnSnapshots[s][log[s][j].tid].committed BY DEF AgInv, AgS4
  <2>3. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec BY DEF AgInv, AgTypeOK
  <2>. QED BY <2>1, <2>2, <2>3 DEF AgStarted, AgSRec
<1>. QED BY <1>1, <1>2, <1>3, <1>4

THEOREM AgInvSI == AgInv => SnapshotIsolation
<1>. SUFFICES ASSUME AgInv PROVE SnapshotIsolation
  OBVIOUS
<1>0. /\ ops \in [TxId -> Seq(AgOpT)] /\ catalog \in [Keys -> Shard]
      /\ log \in [Shard -> Seq(AgLE)]
      /\ \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => txnSnapshots[s2][t2] \in AgSRec
  BY DEF AgInv, AgTypeOK
<1>1. SnapshotIsolation = SI!SnapshotIsolation(InitialState, {[id |-> t, ops |-> ops[t]] : t \in AgIds})
  BY DEF SnapshotIsolation, SnapshotTransactions, AgIds
<1>2. IsFiniteSet(AgIds) /\ AgIds \subseteq TxId
  <2>1. DOMAIN ops = TxId BY <1>0
  <2>2. AgIds = {t \in TxId : ops[t] # <<>>} BY <2>1 DEF AgIds
  <2>. QED BY <2>2 DEF AgInv, AgC4
<1>3. \A t \in AgIds : ops[t] \in Seq(SI!Operation)
  <2>1. AgOpT = SI!Operation BY DEF AgOpT, SI!Operation, AgVals
  <2>. QED BY <2>1, <1>0, <1>2
<1>4. \A t \in AgIds : \A i \in 1..Len(ops[t]) : ops[t][i].op = "write" => ops[t][i].value = t
  <2>. SUFFICES ASSUME NEW t \in AgIds, NEW i \in 1..Len(ops[t]), ops[t][i].op = "write"
               PROVE ops[t][i].value = t
    OBVIOUS
  <2>1. t \in TxId /\ i \in DOMAIN ops[t] BY <1>0, <1>2
  <2>. QED BY <2>1 DEF AgInv, AgC1
<1>5. \A t \in AgIds : \E s0 \in Shard : txnSnapshots[s0][t].committed
  <2>. SUFFICES ASSUME NEW t \in AgIds PROVE \E s0 \in Shard : txnSnapshots[s0][t].committed
    OBVIOUS
  <2>1. ops[t] # <<>> /\ t \in TxId BY <1>2 DEF AgIds
  <2>2. 1 \in DOMAIN ops[t] BY <2>1, <1>0
  <2>3. txnSnapshots[catalog[ops[t][1].key]][t].committed BY <2>2, <2>1 DEF AgInv, AgC1
  <2>4. catalog[ops[t][1].key] \in Shard
    <3>1. ops[t][1] \in AgOpT BY <2>1, <2>2, <1>0
    <3>. QED BY <3>1, <1>0 DEF AgOpT
  <2>. QED BY <2>3, <2>4
<1>6. \A t \in AgIds : AgRT(t) \in Nat /\ \A s \in Shard : AgStarted(s, t) => txnSnapshots[s][t].ts = AgRT(t)
  <2>. SUFFICES ASSUME NEW t \in AgIds
               PROVE AgRT(t) \in Nat /\ \A s \in Shard : AgStarted(s, t) => txnSnapshots[s][t].ts = AgRT(t)
    OBVIOUS
  <2>1. PICK s0 \in Shard : txnSnapshots[s0][t].committed BY <1>5
  <2>2. t \in TxId BY <1>2
  <2>3. AgStarted(s0, t) BY <2>1 DEF AgStarted
  <2>4. AgRT(t) \in Nat BY <2>1, <2>2, <2>3, AgL1RT
  <2>5. \A s \in Shard : AgStarted(s, t) => txnSnapshots[s][t].ts = AgRT(t)
    BY <2>1, <2>2, AgL1RT
  <2>. QED BY <2>4, <2>5
\* writers: the commit timestamp of every write-key entry is AgCT
<1>7. ASSUME NEW t \in AgIds, NEW k \in SI!WriteKeys(ops[t])
      PROVE  /\ k \in Keys
             /\ \E i \in DOMAIN log[catalog[k]] :
                   /\ AgIsCE(log[catalog[k]][i]) /\ log[catalog[k]][i].tid = t /\ k \in DOMAIN log[catalog[k]][i].data
                   /\ AgCT(t) = log[catalog[k]][i].ts
             /\ AgCT(t) \in Nat
             /\ AgCT(t) > AgRT(t)
             /\ AgRankF[t] = 2 * AgCT(t)
  <2>1. t \in TxId BY <1>2
  <2>2. k \in Keys
    <3>1. ops[t] \in Seq(AgOpT) BY <2>1, <1>0
    <3>. QED BY <3>1 DEF SI!WriteKeys, AgOpT
  <2>3. catalog[k] \in Shard BY <2>2, <1>0
  <2>4. PICK i \in DOMAIN log[catalog[k]] :
           AgIsCE(log[catalog[k]][i]) /\ log[catalog[k]][i].tid = t /\ k \in DOMAIN log[catalog[k]][i].data
    BY <2>1, <2>2, AgL4Writer
  <2>5. AgCT(t) = log[catalog[k]][i].ts /\ AgCT(t) \in Nat
    BY <2>1, <2>3, <2>4, AgL3CT
  <2>6. log[catalog[k]][i].ts > txnSnapshots[catalog[k]][t].ts
    BY <2>3, <2>4 DEF AgInv, AgS8
  <2>7. txnSnapshots[catalog[k]][t].ts = AgRT(t)
    <3>1. txnSnapshots[catalog[k]][t].committed BY <2>3, <2>4 DEF AgInv, AgS4
    <3>2. AgStarted(catalog[k], t) BY <3>1 DEF AgStarted
    <3>. QED BY <3>2, <2>3, <1>6
  <2>8. AgRankF[t] = 2 * AgCT(t) BY DEF AgRankF
  <2>. QED BY <2>2, <2>4, <2>5, <2>6, <2>7, <2>8
<1>8. \A t \in AgIds : AgRankF[t] \in Nat /\ AgSnapF[t] \in Nat /\ AgSnapF[t] < AgRankF[t]
  <2>. SUFFICES ASSUME NEW t \in AgIds PROVE AgRankF[t] \in Nat /\ AgSnapF[t] \in Nat /\ AgSnapF[t] < AgRankF[t]
    OBVIOUS
  <2>1. AgRT(t) \in Nat BY <1>6
  <2>2. AgSnapF[t] = 2 * AgRT(t) BY DEF AgSnapF
  <2>3. CASE SI!WriteKeys(ops[t]) # {}
    <3>1. PICK k \in SI!WriteKeys(ops[t]) : TRUE BY <2>3
    <3>2. AgCT(t) \in Nat /\ AgCT(t) > AgRT(t) /\ AgRankF[t] = 2 * AgCT(t) BY <3>1, <1>7
    <3>. QED BY <3>2, <2>1, <2>2
  <2>4. CASE SI!WriteKeys(ops[t]) = {}
    <3>1. AgRankF[t] = 2 * AgRT(t) + 1 BY <2>4 DEF AgRankF
    <3>. QED BY <3>1, <2>1, <2>2
  <2>. QED BY <2>3, <2>4
<1>9. \A t, u \in AgIds : t # u /\ SI!WriteKeys(ops[t]) \cap SI!WriteKeys(ops[u]) # {}
                            => AgRankF[u] <= AgSnapF[t] \/ AgRankF[t] < AgRankF[u]
  <2>. SUFFICES ASSUME NEW t \in AgIds, NEW u \in AgIds, t # u,
                      NEW k \in SI!WriteKeys(ops[t]) \cap SI!WriteKeys(ops[u])
               PROVE AgRankF[u] <= AgSnapF[t] \/ AgRankF[t] < AgRankF[u]
    OBVIOUS
  <2>1. PICK it \in DOMAIN log[catalog[k]] :
           /\ AgIsCE(log[catalog[k]][it]) /\ log[catalog[k]][it].tid = t /\ k \in DOMAIN log[catalog[k]][it].data
           /\ AgCT(t) = log[catalog[k]][it].ts
    BY <1>7
  <2>2. PICK iu \in DOMAIN log[catalog[k]] :
           /\ AgIsCE(log[catalog[k]][iu]) /\ log[catalog[k]][iu].tid = u /\ k \in DOMAIN log[catalog[k]][iu].data
           /\ AgCT(u) = log[catalog[k]][iu].ts
    BY <1>7
  <2>3. k \in Keys /\ catalog[k] \in Shard /\ AgRankF[t] = 2 * AgCT(t) /\ AgRankF[u] = 2 * AgCT(u)
        /\ AgCT(t) \in Nat /\ AgCT(u) \in Nat
    BY <1>7, <1>0
  <2>4. AgSnapF[t] = 2 * AgRT(t) /\ AgRT(t) \in Nat BY <1>6 DEF AgSnapF
  <2>5. it # iu BY <2>1, <2>2
  <2>6. it \in Nat /\ iu \in Nat
    <3>1. DOMAIN log[catalog[k]] = 1..Len(log[catalog[k]]) BY <2>3, <1>0
    <3>. QED BY <3>1
  <2>7. CASE iu < it
    <3>1. log[catalog[k]][iu].ts <= txnSnapshots[catalog[k]][log[catalog[k]][it].tid].ts
      BY <2>1, <2>2, <2>3, <2>7 DEF AgInv, AgS14
    <3>2. txnSnapshots[catalog[k]][t].ts = AgRT(t)
      <4>1. txnSnapshots[catalog[k]][t].committed BY <2>1, <2>3 DEF AgInv, AgS4
      <4>2. AgStarted(catalog[k], t) BY <4>1 DEF AgStarted
      <4>. QED BY <4>2, <2>3, <1>6
    <3>. QED BY <3>1, <3>2, <2>1, <2>2, <2>3, <2>4
  <2>8. CASE it < iu
    <3>1. log[catalog[k]][it].ts < log[catalog[k]][iu].ts
      BY <2>1, <2>2, <2>3, <2>8, AgL6Ord
    <3>. QED BY <3>1, <2>1, <2>2, <2>3
  <2>. QED BY <2>5, <2>6, <2>7, <2>8
<1>10. \A t \in AgIds : \A i \in 1..Len(ops[t]) : ops[t][i].op = "read" => AgReadOK(AgIds, ops, AgRankF, AgSnapF, t, i)
  <2>. SUFFICES ASSUME NEW t \in AgIds, NEW i \in 1..Len(ops[t]), ops[t][i].op = "read"
               PROVE AgReadOK(AgIds, ops, AgRankF, AgSnapF, t, i)
    OBVIOUS
  <2>. DEFINE k == ops[t][i].key
              s == catalog[k]
              r == AgRT(t)
  <2>1. /\ t \in TxId /\ i \in DOMAIN ops[t]
        /\ ops[t][i] \in AgOpT /\ k \in Keys /\ s \in Shard
    BY <1>0, <1>2 DEF AgOpT
  <2>2. ops[t][i].value =
          IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k
          THEN t ELSE AgSRV(s, k, txnSnapshots[s][t].ts)
    BY <2>1 DEF AgInv, AgC3
  <2>3. txnSnapshots[s][t].ts = r /\ r \in Nat
    <3>1. txnSnapshots[s][t].committed BY <2>1 DEF AgInv, AgC1
    <3>2. AgStarted(s, t) BY <3>1 DEF AgStarted
    <3>. QED BY <3>2, <2>1, <1>6
  <2>4. AgSnapF[t] = 2 * r BY DEF AgSnapF
  <2>5. CASE \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k
    BY <2>5, <2>2 DEF AgReadOK
  <2>6. CASE ~\E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k
    <3>1. ops[t][i].value = AgSRV(s, k, r) BY <2>6, <2>2, <2>3
    <3>2. ASSUME NEW u \in AgIds, k \in SI!WriteKeys(ops[u]), AgRankF[u] <= AgSnapF[t]
          PROVE  \E iu \in AgSRSet(s, k, r) : log[s][iu].tid = u /\ log[s][iu].ts = AgCT(u)
      <4>1. PICK iu \in DOMAIN log[s] :
               /\ AgIsCE(log[s][iu]) /\ log[s][iu].tid = u /\ k \in DOMAIN log[s][iu].data
               /\ AgCT(u) = log[s][iu].ts
        BY <3>2, <1>7
      <4>2. AgRankF[u] = 2 * AgCT(u) /\ AgCT(u) \in Nat BY <3>2, <1>7
      <4>3. AgCT(u) <= r BY <4>2, <3>2, <2>4, <2>3
      <4>. QED BY <4>1, <4>3 DEF AgSRSet
    <3>3. CASE AgSRSet(s, k, r) = {}
      <4>1. ops[t][i].value = NoValue BY TL!SMTT("r30"), <3>1, <3>3 DEF AgSRV
      <4>2. \A u \in AgIds : AgRankF[u] <= AgSnapF[t] => k \notin SI!WriteKeys(ops[u])
        BY <3>2, <3>3
      <4>. QED BY <4>1, <4>2, <2>6 DEF AgReadOK
    <3>4. CASE AgSRSet(s, k, r) # {}
      <4>. DEFINE i0 == AgMax(AgSRSet(s, k, r))
      <4>1. i0 \in AgSRSet(s, k, r) /\ \A j \in AgSRSet(s, k, r) : j <= i0
        BY <3>4, <2>1, <1>0, AgSRMax
      <4>2. i0 \in DOMAIN log[s] /\ AgIsCE(log[s][i0]) /\ k \in DOMAIN log[s][i0].data /\ log[s][i0].ts <= r
        BY <4>1 DEF AgSRSet
      <4>. DEFINE u0 == log[s][i0].tid
      <4>3. u0 \in AgIds /\ k \in SI!WriteKeys(ops[u0]) /\ log[s][i0].data[k] = u0
        BY <4>2, <2>1, AgL5Entry
      <4>4. ops[t][i].value = u0 BY <3>1, <3>4, <4>3 DEF AgSRV
      <4>5. u0 \in TxId BY <4>3, <1>2
      <4>6. AgCT(u0) = log[s][i0].ts /\ AgCT(u0) \in Nat
        BY <4>2, <4>5, <2>1, AgL3CT
      <4>7. AgRankF[u0] = 2 * AgCT(u0) BY <4>3, <1>7
      <4>8. AgRankF[u0] <= AgSnapF[t] BY <4>2, <4>6, <4>7, <2>3, <2>4
      <4>9. \A u2 \in AgIds : AgRankF[u2] <= AgSnapF[t] /\ k \in SI!WriteKeys(ops[u2]) => AgRankF[u2] <= AgRankF[u0]
        <5>. SUFFICES ASSUME NEW u2 \in AgIds, AgRankF[u2] <= AgSnapF[t], k \in SI!WriteKeys(ops[u2])
                     PROVE AgRankF[u2] <= AgRankF[u0]
          OBVIOUS
        <5>1. PICK i2 \in AgSRSet(s, k, r) : log[s][i2].tid = u2 /\ log[s][i2].ts = AgCT(u2)
          BY <3>2
        <5>2. i2 <= i0 BY <5>1, <4>1
        <5>3. i2 \in DOMAIN log[s] /\ AgIsCE(log[s][i2]) /\ k \in DOMAIN log[s][i2].data BY <5>1 DEF AgSRSet
        <5>4. log[s][i2].ts <= log[s][i0].ts
          <6>1. CASE i2 = i0 BY <6>1, <4>6
          <6>2. CASE i2 # i0
            <7>1. i2 < i0 BY <6>2, <5>2, <5>3, <4>2, <2>1, <1>0
            <7>. QED BY <7>1, <5>3, <4>2, <2>1, AgL6Ord
          <6>. QED BY <6>1, <6>2
        <5>5. AgRankF[u2] = 2 * AgCT(u2) /\ AgCT(u2) \in Nat BY <1>7
        <5>. QED BY <5>1, <5>4, <5>5, <4>6, <4>7
      <4>. QED BY <4>3, <4>4, <4>8, <4>9, <2>6 DEF AgReadOK
    <3>. QED BY <3>3, <3>4
  <2>. QED BY <2>5, <2>6
<1>. HIDE DEF AgIds, AgRankF, AgSnapF, AgReadOK
<1>11. SI!SnapshotIsolation(InitialState, {[id |-> t, ops |-> ops[t]] : t \in AgIds})
  BY TL!Zenon, <1>2, <1>3, <1>4, <1>8, <1>9, <1>10, AgAbsSI
<1>. QED BY <1>1, <1>11
\* END AGENT HELPERS

THEOREM SnapshotIsolationCorrect ==
    (Spec /\ []SingleWritePerKey) => []SnapshotIsolation
\* BEGIN AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
<1>1. Spec => []AgInv
  BY AgSpecInv
<1>2. AgInv => SnapshotIsolation
  BY AgInvSI
<1>. QED BY <1>1, <1>2, TL!PTL
\* END AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
====
