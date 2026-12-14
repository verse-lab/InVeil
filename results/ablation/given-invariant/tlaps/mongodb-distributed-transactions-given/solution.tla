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
LOCAL PfTLAPS == INSTANCE TLAPS

LEMMA PfNatInd == ASSUME NEW P(_), P(0), \A n \in Nat : P(n) => P(n+1) PROVE \A n \in Nat : P(n)
  BY PfTLAPS!IsaMT("(intro natInduct, auto)", 200)

LEMMA PfFinDef == \A S : IsFiniteSet(S) <=> \E sq \in Seq(S) : \A x \in S : \E i \in 1..Len(sq) : sq[i] = x
  BY PfTLAPS!SMTT("r30") DEF IsFiniteSet

LEMMA PfFinBasic ==
  /\ IsFiniteSet({})
  /\ \A x : IsFiniteSet({x})
  /\ \A S, x : IsFiniteSet(S) => IsFiniteSet(S \cup {x})
  /\ \A S, T : IsFiniteSet(S) /\ T \subseteq S => IsFiniteSet(T)
  /\ \A S, T : IsFiniteSet(S) /\ IsFiniteSet(T) => IsFiniteSet(S \cup T)
  /\ \A n \in Nat : IsFiniteSet(1..n)
<1> USE PfTLAPS!SMTT("r30")
<1>1. IsFiniteSet({})
  <2>1. <<>> \in Seq({}) OBVIOUS
  <2> QED BY <2>1, PfFinDef
<1>2. \A x : IsFiniteSet({x})
  <2> SUFFICES ASSUME NEW x PROVE IsFiniteSet({x}) OBVIOUS
  <2>1. <<x>> \in Seq({x}) /\ Len(<<x>>) = 1 /\ <<x>>[1] = x OBVIOUS
  <2> QED BY <2>1, PfFinDef
<1>3. \A S, x : IsFiniteSet(S) => IsFiniteSet(S \cup {x})
  <2> SUFFICES ASSUME NEW S, NEW x, IsFiniteSet(S) PROVE IsFiniteSet(S \cup {x}) OBVIOUS
  <2>1. PICK sq \in Seq(S) : \A y \in S : \E i \in 1..Len(sq) : sq[i] = y BY PfFinDef
  <2> DEFINE sq2 == Append(sq, x)
  <2>2. sq \in Seq(S \cup {x}) OBVIOUS
  <2>3. sq2 \in Seq(S \cup {x}) /\ Len(sq2) = Len(sq) + 1 /\ sq2[Len(sq) + 1] = x
        /\ \A i \in 1..Len(sq) : sq2[i] = sq[i]
    BY <2>2
  <2>4. \A y \in S \cup {x} : \E i \in 1..Len(sq2) : sq2[i] = y
    <3> SUFFICES ASSUME NEW y \in S \cup {x} PROVE \E i \in 1..Len(sq2) : sq2[i] = y OBVIOUS
    <3>1. CASE y = x BY <3>1, <2>3
    <3>2. CASE y # x
      <4>1. PICK i \in 1..Len(sq) : sq[i] = y BY <3>2, <2>1
      <4> QED BY <4>1, <2>3
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>3, <2>4, PfFinDef
<1>4. \A S, T : IsFiniteSet(S) /\ T \subseteq S => IsFiniteSet(T)
  <2> SUFFICES ASSUME NEW S, NEW T, IsFiniteSet(S), T \subseteq S PROVE IsFiniteSet(T) OBVIOUS
  <2>1. CASE T = {} BY <2>1, <1>1
  <2>2. CASE T # {}
    <3>1. PICK t0 \in T : TRUE BY <2>2
    <3>2. PICK sq \in Seq(S) : \A y \in S : \E i \in 1..Len(sq) : sq[i] = y BY PfFinDef
    <3> DEFINE sq2 == [i \in 1..Len(sq) |-> IF sq[i] \in T THEN sq[i] ELSE t0]
    <3>3. sq2 \in Seq(T) /\ Len(sq2) = Len(sq) BY <3>1
    <3>4. \A y \in T : \E i \in 1..Len(sq2) : sq2[i] = y
      <4> SUFFICES ASSUME NEW y \in T PROVE \E i \in 1..Len(sq2) : sq2[i] = y OBVIOUS
      <4>1. PICK i \in 1..Len(sq) : sq[i] = y BY <3>2
      <4> QED BY <4>1, <3>3
    <3> QED BY <3>3, <3>4, PfFinDef
  <2> QED BY <2>1, <2>2
<1>5. \A S, T : IsFiniteSet(S) /\ IsFiniteSet(T) => IsFiniteSet(S \cup T)
  <2> SUFFICES ASSUME NEW S, NEW T, IsFiniteSet(S), IsFiniteSet(T) PROVE IsFiniteSet(S \cup T) OBVIOUS
  <2>1. PICK sq \in Seq(S) : \A y \in S : \E i \in 1..Len(sq) : sq[i] = y BY PfFinDef
  <2>2. PICK sr \in Seq(T) : \A y \in T : \E i \in 1..Len(sr) : sr[i] = y BY PfFinDef
  <2> DEFINE sq2 == sq \o sr
  <2>3. sq \in Seq(S \cup T) /\ sr \in Seq(S \cup T) OBVIOUS
  <2>4. /\ sq2 \in Seq(S \cup T) /\ Len(sq2) = Len(sq) + Len(sr)
        /\ \A i \in 1..Len(sq) : sq2[i] = sq[i]
        /\ \A i \in 1..Len(sr) : sq2[Len(sq) + i] = sr[i]
    BY <2>3
  <2>5. \A y \in S \cup T : \E i \in 1..Len(sq2) : sq2[i] = y
    <3> SUFFICES ASSUME NEW y \in S \cup T PROVE \E i \in 1..Len(sq2) : sq2[i] = y OBVIOUS
    <3>1. CASE y \in S
      <4>1. PICK i \in 1..Len(sq) : sq[i] = y BY <3>1, <2>1
      <4> QED BY <4>1, <2>4
    <3>2. CASE y \in T
      <4>1. PICK i \in 1..Len(sr) : sr[i] = y BY <3>2, <2>2
      <4>2. Len(sq) + i \in 1..Len(sq2) BY <2>4
      <4> QED BY <4>1, <4>2, <2>4
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>4, <2>5, PfFinDef
<1>6. \A n \in Nat : IsFiniteSet(1..n)
  <2> SUFFICES ASSUME NEW n \in Nat PROVE IsFiniteSet(1..n) OBVIOUS
  <2> DEFINE sq == [i \in 1..n |-> i]
  <2>1. sq \in Seq(1..n) /\ Len(sq) = n OBVIOUS
  <2> QED BY <2>1, PfFinDef
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA PfFinImage == ASSUME NEW S, IsFiniteSet(S), NEW Op(_) PROVE IsFiniteSet({Op(x) : x \in S})
<1> USE PfTLAPS!SMTT("r30")
<1>1. PICK sq \in Seq(S) : \A y \in S : \E i \in 1..Len(sq) : sq[i] = y BY PfFinDef
<1> DEFINE sq2 == [i \in 1..Len(sq) |-> Op(sq[i])]
<1>2. sq2 \in Seq({Op(x) : x \in S}) /\ Len(sq2) = Len(sq) OBVIOUS
<1>3. \A y \in {Op(x) : x \in S} : \E i \in 1..Len(sq2) : sq2[i] = y
  <2> SUFFICES ASSUME NEW x \in S PROVE \E i \in 1..Len(sq2) : sq2[i] = Op(x) OBVIOUS
  <2>1. PICK i \in 1..Len(sq) : sq[i] = x BY <1>1
  <2> QED BY <2>1, <1>2
<1> QED BY <1>2, <1>3, PfFinDef

LEMMA PfMaxNat == ASSUME NEW S \in SUBSET Nat, S # {}, IsFiniteSet(S)
  PROVE \E m \in S : \A y \in S : m >= y
<1> USE PfTLAPS!SMTT("r30")
<1>1. PICK sq \in Seq(S) : \A y \in S : \E i \in 1..Len(sq) : sq[i] = y BY PfFinDef
<1> DEFINE P(n) == n \in 1..Len(sq) => \E i \in 1..n : \A j \in 1..n : sq[i] >= sq[j]
<1>2. P(0) OBVIOUS
<1>3. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  <2> SUFFICES ASSUME n + 1 \in 1..Len(sq) PROVE \E i \in 1..(n+1) : \A j \in 1..(n+1) : sq[i] >= sq[j] OBVIOUS
  <2>1. CASE n = 0 BY <2>1
  <2>2. CASE n # 0
    <3>1. PICK i \in 1..n : \A j \in 1..n : sq[i] >= sq[j] BY <2>2, <1>3
    <3>2. sq[i] \in Nat /\ sq[n+1] \in Nat BY <3>1
    <3>3. CASE sq[n+1] >= sq[i] BY <3>1, <3>2, <3>3
    <3>4. CASE ~(sq[n+1] >= sq[i]) BY <3>1, <3>2, <3>4
    <3> QED BY <3>3, <3>4
  <2> QED BY <2>1, <2>2
<1> HIDE DEF P
<1>4. \A n \in Nat : P(n) BY <1>2, <1>3, PfNatInd, PfTLAPS!IsaT(200)
<1>5. Len(sq) \in 1..Len(sq)
  <2>1. PICK y0 \in S : TRUE OBVIOUS
  <2> QED BY <2>1, <1>1
<1>6. PICK i \in 1..Len(sq) : \A j \in 1..Len(sq) : sq[i] >= sq[j] BY <1>4, <1>5 DEF P
<1> QED BY <1>6, <1>1

LEMMA PfLogTyping == ASSUME AgTypeOK, NEW s \in Shard
  PROVE /\ log[s] \in Seq(AgLE)
        /\ DOMAIN log[s] = 1..Len(log[s])
        /\ \A i \in DOMAIN log[s] :
             /\ log[s][i].tid \in TxId
             /\ log[s][i].ts \in Nat
             /\ "ts" \in DOMAIN log[s][i]
             /\ AgIsCE(log[s][i]) => /\ DOMAIN log[s][i].data \subseteq Keys
                                     /\ \A k \in DOMAIN log[s][i].data : log[s][i].data[k] \in AgVals
  BY PfTLAPS!SMTT("r30") DEF AgTypeOK, AgLE, AgCE1, AgCE2, AgPE, AgIsCE, AgDataT

LEMMA PfSnapReadEq == ASSUME NEW s, NEW k, NEW r
  PROVE Storage(s)!SnapshotRead(s, k, r).value = AgSRV(s, k, r)
<1> USE PfTLAPS!SMTT("r30")
<1>1. {i \in DOMAIN log[s] : /\ "data" \in DOMAIN log[s][i]
                             /\ \E kk \in DOMAIN log[s][i].data : kk = k
                             /\ log[s][i].ts <= r} = AgSRSet(s, k, r)
  BY DEF AgSRSet, AgIsCE
<1>2. \A X : Storage(s)!Max(X) = AgMax(X) BY PfTLAPS!ZenonT(60) DEF Storage!Max, AgMax
<1>3. Storage(s)!SnapshotRead(s, k, r) =
        IF AgSRSet(s, k, r) = {} THEN [mlogIndex |-> 0, value |-> NoValue]
        ELSE [mlogIndex |-> AgMax(AgSRSet(s, k, r)), value |-> log[s][AgMax(AgSRSet(s, k, r))].data[k]]
  BY <1>1, <1>2, PfTLAPS!ZenonT(60) DEF Storage!SnapshotRead, Storage!NotFoundReadResult
<1> QED BY <1>3 DEF AgSRV

LEMMA PfTxnReadEq == ASSUME NEW s, NEW tid, NEW k
  PROVE Storage(s)!TxnRead(s, tid, k) =
          IF AgTrig(s, tid, k) THEN AgSRV(s, k, txnSnapshots[s][tid].ts) ELSE txnSnapshots[s][tid].data[k]
  BY PfSnapReadEq, PfTLAPS!SMTT("r30") DEF Storage!TxnRead, AgTrig

LEMMA PfAgMaxProp == ASSUME NEW S \in SUBSET Nat, S # {}, IsFiniteSet(S)
  PROVE AgMax(S) \in S /\ \A y \in S : AgMax(S) >= y
  BY PfMaxNat, PfTLAPS!SMTT("r30") DEF AgMax

LEMMA PfUtilMax == ASSUME NEW S \in SUBSET Nat, S # {}, IsFiniteSet(S)
  PROVE max(S) \in S /\ \A y \in S : max(S) >= y
<1> USE PfTLAPS!SMTT("r30")
<1>1. PICK m \in S : \A y \in S : m >= y BY PfMaxNat
<1>2. \E i \in S : ~\E j \in S : j > i BY <1>1
<1>3. max(S) \in S /\ ~\E j \in S : j > max(S) BY <1>2 DEF max
<1> QED BY <1>3

LEMMA PfNextTs == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId
  PROVE /\ Storage(s)!NextTs(s) \in Nat
        /\ \A i \in DOMAIN log[s] : Storage(s)!NextTs(s) > log[s][i].ts
        /\ \A t \in TxId : txnSnapshots[s][t].active => Storage(s)!NextTs(s) > txnSnapshots[s][t].ts
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE PC == Storage(s)!PrepareOrCommitTimestamps(s)
<1> DEFINE AR == Storage(s)!ActiveReadTimestamps(s)
<1> DEFINE X == PC \cup AR
<1>0. /\ log[s] \in Seq(AgLE)
      /\ DOMAIN log[s] = 1..Len(log[s])
      /\ \A i \in DOMAIN log[s] : log[s][i].ts \in Nat /\ "ts" \in DOMAIN log[s][i]
  BY PfLogTyping DEF AgInv
<1>1. PC = {log[s][i].ts : i \in DOMAIN log[s]}
  BY <1>0 DEF Storage!PrepareOrCommitTimestamps, Storage!Range
<1>2. PC \subseteq Nat /\ IsFiniteSet(PC)
  <2>1. IsFiniteSet(DOMAIN log[s]) BY <1>0, PfFinBasic
  <2>2. IsFiniteSet({log[s][i].ts : i \in DOMAIN log[s]}) BY <2>1, PfFinImage, PfTLAPS!IsaT(200)
  <2> QED BY <1>0, <1>1, <2>2
<1>3. txnSnapshots[s] \in [TxId -> {AgInitRec} \cup AgSRec] BY DEF AgInv, AgTypeOK
<1>4. AR = {IF ~txnSnapshots[s][tx].active THEN 0 ELSE txnSnapshots[s][tx].ts : tx \in TxId}
  BY <1>3 DEF Storage!ActiveReadTimestamps
<1>5. AR \subseteq {0} \cup {txnSnapshots[s][t].ts : t \in shardTxns[s]}
  BY <1>4 DEF AgInv, AgS1
<1>6. IsFiniteSet({0} \cup {txnSnapshots[s][t].ts : t \in shardTxns[s]})
  <2>1. IsFiniteSet(shardTxns[s]) BY DEF AgInv, AgS2
  <2>2. IsFiniteSet({txnSnapshots[s][t].ts : t \in shardTxns[s]}) BY <2>1, PfFinImage, PfTLAPS!IsaT(200)
  <2> QED BY <2>2, PfFinBasic
<1>7. AR \subseteq Nat
  <2> SUFFICES ASSUME NEW tx \in TxId PROVE (IF ~txnSnapshots[s][tx].active THEN 0 ELSE txnSnapshots[s][tx].ts) \in Nat
    BY <1>4
  <2>1. txnSnapshots[s][tx].active => txnSnapshots[s][tx] \in AgSRec BY DEF AgInv, AgTypeOK, AgStarted
  <2> QED BY <2>1 DEF AgSRec
<1>8. IsFiniteSet(AR) /\ AR # {} BY <1>4, <1>5, <1>6, PfFinBasic
<1>9. X \subseteq Nat /\ IsFiniteSet(X) /\ X # {} BY <1>2, <1>7, <1>8, PfFinBasic
<1>10. Storage(s)!Max(X) \in X /\ \A y \in X : Storage(s)!Max(X) >= y
  <2>1. Storage(s)!Max(X) = AgMax(X) BY PfTLAPS!ZenonT(60) DEF Storage!Max, AgMax
  <2> QED BY <1>9, <2>1, PfAgMaxProp
<1>11. Storage(s)!NextTs(s) = Storage(s)!Max(X) + 1 BY DEF Storage!NextTs
<1>12. \A t \in TxId : txnSnapshots[s][t].active => txnSnapshots[s][t].ts \in AR BY <1>4
<1> QED BY <1>1, <1>9, <1>10, <1>11, <1>12

LEMMA PfSRVUnch == ASSUME log' = log PROVE \A s, k, r : AgSRV(s, k, r)' = AgSRV(s, k, r)
  BY PfTLAPS!ZenonT(60) DEF AgSRV, AgSRSet, AgIsCE

LEMMA PfTrigUnch == ASSUME NEW s, NEW t, NEW k, log'[s] = log[s],
                           txnSnapshots'[s][t].ts = txnSnapshots[s][t].ts,
                           txnSnapshots'[s][t].writeSet = txnSnapshots[s][t].writeSet
  PROVE AgTrig(s, t, k)' = AgTrig(s, t, k)
  BY PfTLAPS!ZenonT(60) DEF AgTrig

LEMMA PfC3Frame == ASSUME AgTypeOK, AgC3, ops' = ops, catalog' = catalog,
                          \A s2 \in Shard : \A k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r),
                          \A t \in TxId : \A i \in DOMAIN ops[t] :
                             txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
                   PROVE AgC3'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t], ops'[t][i].op = "read"
             PROVE (ops[t][i].value =
                      IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                      THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts))'
  BY DEF AgC3
<1> DEFINE k == ops[t][i].key
<1> DEFINE c == catalog[k]
<1>1. i \in DOMAIN ops[t] /\ ops'[t][i] = ops[t][i] /\ ops'[t] = ops[t] OBVIOUS
<1>2. txnSnapshots'[c][t].ts = txnSnapshots[c][t].ts BY <1>1
<1>2a. c \in Shard BY <1>1 DEF AgTypeOK, AgOpT
<1>3. AgSRV(c, k, txnSnapshots[c][t].ts)' = AgSRV(c, k, txnSnapshots[c][t].ts) BY <1>1, <1>2, <1>2a
<1>4. ops[t][i].value =
        IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
        THEN t ELSE AgSRV(c, k, txnSnapshots[c][t].ts)
  BY <1>1 DEF AgC3
<1> QED BY <1>1, <1>3, <1>4

LEMMA PfO4Frame == ASSUME AgO4,
                          \A s2 \in Shard : \A k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r),
                          \A s2 \in Shard, t \in TxId : ~txnSnapshots'[s2][t].aborted =>
                               \/ shardOps'[s2][t] = <<>>
                               \/ /\ ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t]
                                  /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
                   PROVE AgO4'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].aborted
             PROVE (\A i \in DOMAIN shardOps[s2][t] :
                      shardOps[s2][t][i].op = "read" =>
                        shardOps[s2][t][i].value =
                          IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                          THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
  BY DEF AgO4
<1>1. CASE shardOps'[s2][t] = <<>> BY <1>1
<1>2. CASE /\ ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t]
           /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
  <2> SUFFICES ASSUME NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read"
               PROVE shardOps[s2][t][i].value =
                          IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                          THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)'
    BY <1>2
  <2>0. shardOps'[s2][t][i] = shardOps[s2][t][i] /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts BY <1>2
  <2>1. AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)' = AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)
    BY <2>0
  <2> QED BY <1>2, <2>1 DEF AgO4
<1> QED BY <1>1, <1>2

LEMMA PfO4One == ASSUME NEW s2 \in Shard, NEW t \in TxId, AgO4,
                        \A s3 \in Shard : \A k, r : AgSRV(s3, k, r)' = AgSRV(s3, k, r),
                        ~txnSnapshots[s2][t].aborted, shardOps'[s2][t] = shardOps[s2][t],
                        txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
                 PROVE (\A i \in DOMAIN shardOps[s2][t] :
                          shardOps[s2][t][i].op = "read" =>
                            shardOps[s2][t][i].value =
                              IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                              THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read"
             PROVE shardOps[s2][t][i].value =
                        IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                        THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)'
  OBVIOUS
<1>0. shardOps'[s2][t][i] = shardOps[s2][t][i] OBVIOUS
<1>1. AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)' = AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)
  BY <1>0
<1> QED BY <1>1 DEF AgO4

LEMMA PfSRVLogCE == ASSUME AgTypeOK, log' \in [Shard -> Seq(AgLE)],
                           \A s2 \in Shard : \A i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) => i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i],
                           \A s2 \in Shard : \A i \in DOMAIN log[s2] : i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
                    PROVE \A s2 \in Shard : \A k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r)
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW s2 \in Shard, NEW k, NEW r PROVE AgSRV(s2, k, r)' = AgSRV(s2, k, r) OBVIOUS
<1>1. AgSRSet(s2, k, r)' = AgSRSet(s2, k, r) BY DEF AgSRSet, AgIsCE
<1>2. CASE AgSRSet(s2, k, r) = {} BY <1>1, <1>2 DEF AgSRV
<1>3. CASE AgSRSet(s2, k, r) # {}
  <2>1. DOMAIN log[s2] = 1..Len(log[s2]) /\ Len(log[s2]) \in Nat BY PfLogTyping
  <2>2. AgSRSet(s2, k, r) \subseteq 1..Len(log[s2]) BY <2>1 DEF AgSRSet
  <2>3. IsFiniteSet(AgSRSet(s2, k, r)) BY <2>1, <2>2, PfFinBasic
  <2>4. AgMax(AgSRSet(s2, k, r)) \in AgSRSet(s2, k, r) BY <1>3, <2>2, <2>3, PfAgMaxProp
  <2>5. AgMax(AgSRSet(s2, k, r)') = AgMax(AgSRSet(s2, k, r)) BY <1>1
  <2>6. log'[s2][AgMax(AgSRSet(s2, k, r))] = log[s2][AgMax(AgSRSet(s2, k, r))] BY <2>4 DEF AgSRSet
  <2> QED BY <1>1, <1>3, <2>5, <2>6 DEF AgSRV
<1> QED BY <1>2, <1>3

LEMMA PfDurableEntry == ASSUME NEW D, NEW ct, NEW t
  PROVE [data |-> D, ts |-> ct, tid |-> t] @@ [durableTs |-> ct] = [data |-> D, ts |-> ct, tid |-> t, durableTs |-> ct]
  BY PfTLAPS!IsaT(300)

LEMMA PfCommitEntries == ASSUME NEW s, NEW tid, NEW ct
  PROVE LET D == [key \in Storage(s)!SnapshotUpdatedKeys(s, tid) |-> txnSnapshots[s][tid].data[key]] IN
        /\ Storage(s)!CommitTxnToLog(s, tid, ct) = Append(log[s], [data |-> D, ts |-> ct, tid |-> tid])
        /\ Storage(s)!CommitTxnToLogWithDurable(s, tid, ct, ct) = Append(log[s], [data |-> D, ts |-> ct, tid |-> tid, durableTs |-> ct])
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE D == [key \in Storage(s)!SnapshotUpdatedKeys(s, tid) |-> txnSnapshots[s][tid].data[key]]
<1>1. Storage(s)!CommitLogEntry(s, tid, ct) = [data |-> D, ts |-> ct, tid |-> tid] BY DEF Storage!CommitLogEntry
<1>2. Storage(s)!CommitTxnToLog(s, tid, ct) = Append(log[s], [data |-> D, ts |-> ct, tid |-> tid])
  BY <1>1 DEF Storage!CommitTxnToLog
<1>3. Storage(s)!CommitTxnToLogWithDurable(s, tid, ct, ct) = Append(log[s], [data |-> D, ts |-> ct, tid |-> tid] @@ [durableTs |-> ct])
  BY <1>1, PfTLAPS!IsaT(300) DEF Storage!CommitTxnToLogWithDurable
<1>4. Storage(s)!CommitTxnToLogWithDurable(s, tid, ct, ct) = Append(log[s], [data |-> D, ts |-> ct, tid |-> tid, durableTs |-> ct])
  BY <1>3, PfDurableEntry, PfTLAPS!IsaT(300)
<1> QED BY <1>2, <1>4

LEMMA PfSRVAppend == ASSUME AgTypeOK, NEW s \in Shard, NEW e \in AgLE, log'[s] = Append(log[s], e), NEW k, NEW r,
                            ~(AgIsCE(e) /\ k \in DOMAIN e.data /\ e.ts <= r)
                     PROVE AgSRV(s, k, r)' = AgSRV(s, k, r)
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE n == Len(log[s])
<1>1. log[s] \in Seq(AgLE) /\ n \in Nat /\ DOMAIN log[s] = 1..n BY PfLogTyping
<1>2. /\ DOMAIN log'[s] = 1..(n+1)
      /\ \A i \in 1..n : log'[s][i] = log[s][i]
      /\ log'[s][n+1] = e
  BY <1>1
<1>3. AgSRSet(s, k, r)' = AgSRSet(s, k, r)
  <2>1. AgSRSet(s, k, r)' = {i \in DOMAIN log'[s] : AgIsCE(log'[s][i]) /\ k \in DOMAIN log'[s][i].data /\ log'[s][i].ts <= r}
    BY DEF AgSRSet
  <2>2. \A i \in DOMAIN log'[s] : (AgIsCE(log'[s][i]) /\ k \in DOMAIN log'[s][i].data /\ log'[s][i].ts <= r) => i \in 1..n
    BY <1>1, <1>2
  <2> QED BY <2>1, <2>2, <1>1, <1>2 DEF AgSRSet
<1>4. CASE AgSRSet(s, k, r) = {} BY <1>3, <1>4 DEF AgSRV
<1>5. CASE AgSRSet(s, k, r) # {}
  <2>1. AgSRSet(s, k, r) \subseteq 1..n BY <1>1 DEF AgSRSet
  <2>2. IsFiniteSet(AgSRSet(s, k, r)) BY <1>1, <2>1, PfFinBasic
  <2>3. AgMax(AgSRSet(s, k, r)) \in 1..n BY <1>5, <2>1, <2>2, PfAgMaxProp
  <2>4. log'[s][AgMax(AgSRSet(s, k, r))] = log[s][AgMax(AgSRSet(s, k, r))] BY <2>3, <1>2
  <2> QED BY <1>3, <1>5, <2>4 DEF AgSRV
<1> QED BY <1>4, <1>5

LEMMA PfTrigAppend == ASSUME AgTypeOK, NEW s \in Shard, NEW t, NEW k, NEW e \in AgLE, log'[s] = Append(log[s], e),
                             "prepare" \notin DOMAIN e,
                             ~(AgIsCE(e) /\ k \in DOMAIN e.data /\ e.ts <= txnSnapshots[s][t].ts),
                             txnSnapshots'[s][t].ts = txnSnapshots[s][t].ts,
                             txnSnapshots'[s][t].writeSet = txnSnapshots[s][t].writeSet
                      PROVE AgTrig(s, t, k)' <=> AgTrig(s, t, k)
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE n == Len(log[s])
<1>1. log[s] \in Seq(AgLE) /\ n \in Nat /\ DOMAIN log[s] = 1..n BY PfLogTyping
<1>2. /\ DOMAIN log'[s] = 1..(n+1)
      /\ \A i \in 1..n : log'[s][i] = log[s][i]
      /\ log'[s][n+1] = e
  BY <1>1
<1>3. AgTrig(s, t, k) => AgTrig(s, t, k)' BY <1>1, <1>2 DEF AgTrig
<1>4. AgTrig(s, t, k)' => AgTrig(s, t, k)
  <2> SUFFICES ASSUME NEW tOther \in TxId \ {t}, NEW pmind \in DOMAIN log'[s], NEW cmind \in DOMAIN log'[s],
                      "prepare" \in DOMAIN log'[s][pmind], log'[s][pmind].tid = tOther,
                      "data" \in DOMAIN log'[s][cmind], log'[s][cmind].tid = tOther,
                      log'[s][cmind].ts <= txnSnapshots'[s][t].ts, k \in DOMAIN log'[s][cmind].data,
                      k \notin txnSnapshots'[s][t].writeSet
               PROVE AgTrig(s, t, k)
    BY DEF AgTrig
  <2>1. pmind \in 1..n BY <1>1, <1>2
  <2>2. cmind \in 1..n BY <1>1, <1>2 DEF AgIsCE
  <2>3. /\ "prepare" \in DOMAIN log[s][pmind] /\ log[s][pmind].tid = tOther
        /\ "data" \in DOMAIN log[s][cmind] /\ log[s][cmind].tid = tOther
        /\ log[s][cmind].ts <= txnSnapshots[s][t].ts /\ k \in DOMAIN log[s][cmind].data
        /\ k \notin txnSnapshots[s][t].writeSet
    BY <2>1, <2>2, <1>2
  <2> QED BY <2>1, <2>2, <2>3, <1>1 DEF AgTrig
<1> QED BY <1>3, <1>4

LEMMA PfSRVShard == ASSUME NEW s2, log'[s2] = log[s2] PROVE \A k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r)
  BY PfTLAPS!ZenonT(60) DEF AgSRV, AgSRSet, AgIsCE

LEMMA PfO4One2 == ASSUME NEW s2 \in Shard, NEW t \in TxId, AgO4,
                         ~txnSnapshots[s2][t].aborted, shardOps'[s2][t] = shardOps[s2][t],
                         txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts,
                         \A i \in DOMAIN shardOps[s2][t] : shardOps[s2][t][i].op = "read" =>
                            \A k, r : (k = shardOps[s2][t][i].key /\ r = txnSnapshots[s2][t].ts) => AgSRV(s2, k, r)' = AgSRV(s2, k, r)
                  PROVE (\A i \in DOMAIN shardOps[s2][t] :
                           shardOps[s2][t][i].op = "read" =>
                             shardOps[s2][t][i].value =
                               IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                               THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read"
             PROVE shardOps[s2][t][i].value =
                        IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                        THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)'
  OBVIOUS
<1>0. shardOps'[s2][t][i] = shardOps[s2][t][i] OBVIOUS
<1>1. AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)' = AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts)
  BY <1>0
<1> QED BY <1>1 DEF AgO4

LEMMA PfAppendEmpty == \A x : Append(<<>>, x) = <<x>>
  BY PfTLAPS!SMTT("r30")

PfPT == Shard \X SUBSET {"read", "write"}

LEMMA PfPListType == ASSUME NEW rp \in Seq(PfPT)
  PROVE /\ AgPList(rp) \in Seq(Shard)
        /\ DOMAIN AgPList(rp) = DOMAIN rp
        /\ \A j \in DOMAIN rp : AgPList(rp)[j] = rp[j][1]
        /\ AgShardsOf(rp) = {AgPList(rp)[j] : j \in DOMAIN rp}
  BY PfTLAPS!SMTT("r30") DEF AgPList, AgShardsOf, PfPT

LEMMA PfUpdPart == ASSUME NEW OP \in Seq(PfPT), NEW sn \in Shard, NEW o \in {"read", "write"}, NEW NP,
                          NP = IF (\E el \in Range(OP) : el[1] = sn)
                               THEN [ind \in DOMAIN OP |-> IF OP[ind][1] = sn THEN <<sn, OP[ind][2] \cup {o}>> ELSE OP[ind]]
                               ELSE Append(OP, <<sn, {o}>>)
  PROVE /\ NP \in Seq(PfPT)
        /\ \A sh, o2 : (\E j \in DOMAIN OP : OP[j][1] = sh /\ o2 \in OP[j][2])
                       => (\E j \in DOMAIN NP : NP[j][1] = sh /\ o2 \in NP[j][2])
        /\ \E j \in DOMAIN NP : NP[j][1] = sn /\ o \in NP[j][2]
        /\ AgShardsOf(OP) \subseteq AgShardsOf(NP)
<1> USE PfTLAPS!SMTT("r30")
<1>1. CASE \E el \in Range(OP) : el[1] = sn
  <2> DEFINE N1 == [ind \in DOMAIN OP |-> IF OP[ind][1] = sn THEN <<sn, OP[ind][2] \cup {o}>> ELSE OP[ind]]
  <2>1. NP = N1 BY <1>1
  <2>2. N1 \in Seq(PfPT) BY DEF PfPT
  <2>3. \A j \in DOMAIN OP : N1[j][1] = OP[j][1] /\ OP[j][2] \subseteq N1[j][2] BY DEF PfPT
  <2>4. PICK j0 \in DOMAIN OP : OP[j0][1] = sn BY <1>1 DEF Range
  <2>5. N1[j0][1] = sn /\ o \in N1[j0][2] BY <2>4
  <2>6. DOMAIN N1 = DOMAIN OP OBVIOUS
  <2>7. \A sh, o2 : (\E j \in DOMAIN OP : OP[j][1] = sh /\ o2 \in OP[j][2])
                    => (\E j \in DOMAIN NP : NP[j][1] = sh /\ o2 \in NP[j][2])
    BY <2>1, <2>3, <2>6
  <2>8. \E j \in DOMAIN NP : NP[j][1] = sn /\ o \in NP[j][2] BY <2>1, <2>5, <2>6
  <2>9. AgShardsOf(OP) \subseteq AgShardsOf(NP) BY <2>1, <2>3, <2>6 DEF AgShardsOf
  <2> QED BY <2>1, <2>2, <2>7, <2>8, <2>9
<1>2. CASE ~\E el \in Range(OP) : el[1] = sn
  <2> DEFINE N2 == Append(OP, <<sn, {o}>>)
  <2>1. NP = N2 BY <1>2
  <2>2. <<sn, {o}>> \in PfPT BY DEF PfPT
  <2>3. N2 \in Seq(PfPT) /\ Len(N2) = Len(OP) + 1 /\ N2[Len(OP)+1] = <<sn, {o}>>
        /\ \A j \in 1..Len(OP) : N2[j] = OP[j]
    BY <2>2
  <2>4. DOMAIN OP = 1..Len(OP) /\ DOMAIN N2 = 1..(Len(OP)+1) /\ Len(OP) \in Nat BY <2>3
  <2>7. \A sh, o2 : (\E j \in DOMAIN OP : OP[j][1] = sh /\ o2 \in OP[j][2])
                    => (\E j \in DOMAIN NP : NP[j][1] = sh /\ o2 \in NP[j][2])
    BY <2>1, <2>3, <2>4
  <2>8. \E j \in DOMAIN NP : NP[j][1] = sn /\ o \in NP[j][2]
    <3>1. Len(OP) + 1 \in DOMAIN NP BY <2>1, <2>4
    <3>2. NP[Len(OP)+1][1] = sn /\ o \in NP[Len(OP)+1][2] BY <2>1, <2>3
    <3> QED BY <3>1, <3>2
  <2>9. AgShardsOf(OP) \subseteq AgShardsOf(NP) BY <2>1, <2>3, <2>4 DEF AgShardsOf
  <2> QED BY <2>1, <2>3, <2>7, <2>8, <2>9
<1> QED BY <1>1, <1>2

LEMMA PfFrames ==
  /\ (AgS1 /\ shardTxns' = shardTxns /\ txnSnapshots' = txnSnapshots => AgS1')
  /\ (AgS2 /\ shardTxns' = shardTxns => AgS2')
  /\ (AgS3 /\ txnSnapshots' = txnSnapshots => AgS3')
  /\ (AgS4 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS4')
  /\ (AgS5 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS5')
  /\ (AgS6 /\ log' = log => AgS6')
  /\ (AgS7 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS7')
  /\ (AgS8 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS8')
  /\ (AgS9 /\ txnSnapshots' = txnSnapshots => AgS9')
  /\ (AgS10 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS10')
  /\ (AgS11 /\ txnSnapshots' = txnSnapshots => AgS11')
  /\ (AgS12 /\ txnSnapshots' = txnSnapshots => AgS12')
  /\ (AgS13 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS13')
  /\ (AgS14 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS14')
  /\ (AgS15 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS15')
  /\ (AgO1 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO1')
  /\ (AgO2 /\ catalog' = catalog /\ shardOps' = shardOps => AgO2')
  /\ (AgO3 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO3')
  /\ (AgO4 /\ log' = log /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO4')
  /\ (AgO5 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO5')
  /\ (AgC1 /\ catalog' = catalog /\ ops' = ops /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgC1')
  /\ (AgC2 /\ ops' = ops /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgC2')
  /\ (AgC3 /\ catalog' = catalog /\ log' = log /\ ops' = ops /\ txnSnapshots' = txnSnapshots => AgC3')
  /\ (AgC4 /\ ops' = ops => AgC4')
  /\ (AgR1 /\ rTxnReadTs' = rTxnReadTs => AgR1')
  /\ (AgR2 /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs => AgR2')
  /\ (AgR3 /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgR3')
  /\ (AgR4 /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgR4')
  /\ (AgR5 /\ catalog' = catalog /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ shardTxnReqs' = shardTxnReqs => AgR5')
  /\ (AgK1 /\ coordCommitVotes' = coordCommitVotes /\ coordInfo' = coordInfo => AgK1')
  /\ (AgK2 /\ coordInfo' = coordInfo /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK2')
  /\ (AgK3 /\ msgsVoteCommit' = msgsVoteCommit /\ txnSnapshots' = txnSnapshots => AgK3')
  /\ (AgK4 /\ coordCommitVotes' = coordCommitVotes /\ txnSnapshots' = txnSnapshots => AgK4')
  /\ (AgK5 /\ msgsCommit' = msgsCommit /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK5')
  /\ (AgK6 /\ log' = log /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK6')
<1> USE PfTLAPS!SMTT("r30")
<1>1. AgS1 /\ shardTxns' = shardTxns /\ txnSnapshots' = txnSnapshots => AgS1'
  BY DEF AgS1
<1>2. AgS2 /\ shardTxns' = shardTxns => AgS2'
  BY DEF AgS2
<1>3. AgS3 /\ txnSnapshots' = txnSnapshots => AgS3'
  BY DEF AgS3
<1>4. AgS4 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS4'
  BY DEF AgS4
<1>5. AgS5 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS5'
  BY DEF AgS5
<1>6. AgS6 /\ log' = log => AgS6'
  BY DEF AgS6
<1>7. AgS7 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS7'
  BY DEF AgS7, AgStarted
<1>8. AgS8 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS8'
  BY DEF AgS8
<1>9. AgS9 /\ txnSnapshots' = txnSnapshots => AgS9'
  BY DEF AgS9, AgStarted
<1>10. AgS10 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS10'
  BY DEF AgS10
<1>11. AgS11 /\ txnSnapshots' = txnSnapshots => AgS11'
  BY DEF AgS11, AgStarted
<1>12. AgS12 /\ txnSnapshots' = txnSnapshots => AgS12'
  BY DEF AgS12
<1>13. AgS13 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS13'
  BY DEF AgS13
<1>14. AgS14 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS14'
  BY DEF AgS14
<1>15. AgS15 /\ log' = log /\ txnSnapshots' = txnSnapshots => AgS15'
  BY DEF AgS15, AgTrig, AgSRV, AgSRSet
<1>16. AgO1 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO1'
  BY DEF AgO1
<1>17. AgO2 /\ catalog' = catalog /\ shardOps' = shardOps => AgO2'
  BY DEF AgO2
<1>18. AgO3 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO3'
  BY DEF AgO3, AgStarted
<1>19. AgO4 /\ log' = log /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO4'
  BY DEF AgO4, AgSRV, AgSRSet
<1>20. AgO5 /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgO5'
  BY DEF AgO5
<1>21. AgC1 /\ catalog' = catalog /\ ops' = ops /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgC1'
  BY DEF AgC1
<1>22. AgC2 /\ ops' = ops /\ shardOps' = shardOps /\ txnSnapshots' = txnSnapshots => AgC2'
  BY DEF AgC2
<1>23. AgC3 /\ catalog' = catalog /\ log' = log /\ ops' = ops /\ txnSnapshots' = txnSnapshots => AgC3'
  BY DEF AgC3, AgSRV, AgSRSet
<1>24. AgC4 /\ ops' = ops => AgC4'
  BY PfTLAPS!ZenonT(60) DEF AgC4
<1>25. AgR1 /\ rTxnReadTs' = rTxnReadTs => AgR1'
  BY DEF AgR1, AgRtr
<1>26. AgR2 /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs => AgR2'
  BY DEF AgR2, AgRtr
<1>27. AgR3 /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgR3'
  BY DEF AgR3, AgRtr, AgStarted
<1>28. AgR4 /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgR4'
  BY DEF AgR4, AgRtr, AgStarted
<1>29. AgR5 /\ catalog' = catalog /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ shardTxnReqs' = shardTxnReqs => AgR5'
  BY DEF AgR5, AgRtr, AgReqOK
<1>30. AgK1 /\ coordCommitVotes' = coordCommitVotes /\ coordInfo' = coordInfo => AgK1'
  BY DEF AgK1
<1>31. AgK2 /\ coordInfo' = coordInfo /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK2'
  BY DEF AgK2, AgStarted, AgRtr
<1>32. AgK3 /\ msgsVoteCommit' = msgsVoteCommit /\ txnSnapshots' = txnSnapshots => AgK3'
  BY DEF AgK3, AgStarted
<1>33. AgK4 /\ coordCommitVotes' = coordCommitVotes /\ txnSnapshots' = txnSnapshots => AgK4'
  BY DEF AgK4, AgStarted
<1>34. AgK5 /\ msgsCommit' = msgsCommit /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK5'
  BY DEF AgK5, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted
<1>35. AgK6 /\ log' = log /\ rInCommit' = rInCommit /\ rParticipants' = rParticipants /\ rTxnReadTs' = rTxnReadTs /\ txnSnapshots' = txnSnapshots => AgK6'
  BY DEF AgK6, AgRtr, AgAllPrep, AgTwoPCTs, AgStarted
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, <1>33, <1>34, <1>35

LEMMA PfInitInv == Init => AgInv
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME Init PROVE AgInv OBVIOUS
<1>1. /\ catalog \in [Keys -> Shard]
      /\ ops = [s \in TxId |-> <<>>]
      /\ rParticipants = [r \in Router |-> [t \in TxId |-> <<>>]]
      /\ rTxnReadTs = [r \in Router |-> [t \in TxId |-> NoValue]]
      /\ rInCommit = [r \in Router |-> [t \in TxId |-> FALSE]]
      /\ rCatalog = [r \in Router |-> catalog]
      /\ shardTxnReqs = [s \in Shard |-> [t \in TxId |->  <<>>]]
      /\ shardTxns = [s \in Shard |-> {}]
      /\ coordInfo = [s \in Shard |-> [t \in TxId |-> [self |-> FALSE, participants |-> <<>>, committing |-> FALSE]]]
      /\ coordCommitVotes = [s \in Shard |-> [t \in TxId |-> {}]]
      /\ shardOps = [s \in Shard |-> [t \in TxId |-> <<>>]]
      /\ msgsVoteCommit = {}
      /\ msgsCommit = {}
      /\ log = [s \in Shard |-> <<>>]
      /\ txnSnapshots = [s \in Shard |-> [t \in TxId |-> AgInitRec]]
      /\ txnStatus = [s \in Shard |-> [t \in TxId |-> "OK"]]
  BY DEF Init, Storage!Init_mlog, Storage!Init_mtxnSnapshots, Storage!STATUS_OK, AgInitRec
<1>2. \A s \in Shard, t \in TxId : ~AgStarted(s, t) /\ ~txnSnapshots[s][t].active /\ ~txnSnapshots[s][t].committed
                                   /\ ~txnSnapshots[s][t].aborted
  BY <1>1 DEF AgStarted, AgInitRec
<1>3. AgTypeOK
  <2>1. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>1
  <2>2. txnStatus \in [Shard -> [TxId -> AgStatus]] BY <1>1 DEF AgStatus
  <2>3. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1 DEF AgReqSeqs
  <2>4. rTxnReadTs \in [Router -> [TxId -> Timestamps \cup {NoValue}]] BY <1>1
  <2>5. coordInfo \in [Shard -> [TxId -> AgCInfo]] BY <1>1 DEF AgCInfo
  <2>6. ops \in [TxId -> Seq(AgOpT)] BY <1>1
  <2>7. shardOps \in [Shard -> [TxId -> Seq(AgOpT)]] BY <1>1
  <2>8. log \in [Shard -> Seq(AgLE)] BY <1>1
  <2>9. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]] BY <1>1
  <2>10. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY <1>1
  <2>11. shardTxns \in [Shard -> SUBSET TxId] /\ rInCommit \in [Router -> [TxId -> BOOLEAN]] BY <1>1
  <2> QED BY <1>1, <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11 DEF AgTypeOK
<1>4. AgS1 /\ AgS2 /\ AgS3 BY <1>1, <1>2, PfFinBasic DEF AgS1, AgS2, AgS3
<1>2a. \A s \in Shard : DOMAIN log[s] = {} BY <1>1
<1>2b. \A s \in Shard, t \in TxId : DOMAIN shardOps[s][t] = {} /\ shardOps[s][t] = <<>> BY <1>1
<1>5a. AgS4 BY <1>2a DEF AgS4
<1>5b. AgS5 BY <1>2 DEF AgS5
<1>5c. AgS6 BY <1>2a DEF AgS6
<1>5d. AgS7 BY <1>2 DEF AgS7
<1>5e. AgS8 BY <1>2a DEF AgS8
<1>5f. AgS9 BY <1>2 DEF AgS9
<1>5g. AgS10 BY <1>2a DEF AgS10
<1>5. AgS4 /\ AgS5 /\ AgS6 /\ AgS7 /\ AgS8 /\ AgS9 /\ AgS10 BY <1>5a, <1>5b, <1>5c, <1>5d, <1>5e, <1>5f, <1>5g
<1>6a. AgS11 BY <1>2 DEF AgS11
<1>6b. AgS12 BY <1>2 DEF AgS12
<1>6c. AgS13 BY <1>2 DEF AgS13
<1>6d. AgS14 BY <1>2a DEF AgS14
<1>6e. AgS15 BY <1>2 DEF AgS15
<1>6. AgS11 /\ AgS12 /\ AgS13 /\ AgS14 /\ AgS15 BY <1>6a, <1>6b, <1>6c, <1>6d, <1>6e
<1>7a. AgO1 BY <1>2b DEF AgO1
<1>7b. AgO2 BY <1>2b DEF AgO2
<1>7c. AgO3 BY <1>2 DEF AgO3
<1>7d. AgO4 BY <1>2b DEF AgO4
<1>7e. AgO5 BY <1>2 DEF AgO5
<1>7. AgO1 /\ AgO2 /\ AgO3 /\ AgO4 /\ AgO5 BY <1>7a, <1>7b, <1>7c, <1>7d, <1>7e
<1>8a. AgC1 BY <1>1 DEF AgC1
<1>8b. AgC2 BY <1>2 DEF AgC2
<1>8c. AgC3 BY <1>1 DEF AgC3
<1>8. AgC1 /\ AgC2 /\ AgC3 BY <1>8a, <1>8b, <1>8c
<1>9. AgC4
  <2>1. {t \in TxId : ops[t] # <<>>} = {} BY <1>1
  <2> QED BY <2>1, PfFinBasic DEF AgC4
<1>10. AgR1 /\ AgR2 /\ AgR3 /\ AgR4 /\ AgR5 BY <1>1, <1>2 DEF AgR1, AgR2, AgR3, AgR4, AgR5, AgRtr
<1>11a. AgK1 BY <1>1 DEF AgK1
<1>11b. AgK2 BY <1>1 DEF AgK2
<1>11c. AgK3 BY <1>1 DEF AgK3
<1>11d. AgK4 BY <1>1 DEF AgK4
<1>11e. AgK5 BY <1>1 DEF AgK5
<1>11f. AgK6 BY <1>2a DEF AgK6
<1>11. AgK1 /\ AgK2 /\ AgK3 /\ AgK4 /\ AgK5 /\ AgK6 BY <1>11a, <1>11b, <1>11c, <1>11d, <1>11e, <1>11f
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF AgInv

LEMMA PfActRStart == ASSUME AgInv, NEW r \in Router, NEW tid \in TxId, NEW ts \in Timestamps, RouterTxnStart(r, tid, ts)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF RouterTxnStart, varsNetwork
<1>0. RC = "snapshot" /\ Timestamps \subseteq Nat BY SnapshotConfiguration
<1>1. /\ \A o \in Router : rTxnReadTs[o][tid] = NoValue
      /\ rTxnReadTs' = [rTxnReadTs EXCEPT ![r][tid] = ts]
  BY <1>0 DEF RouterTxnStart
<1>2. \A r2 \in Router, t2 \in TxId : rTxnReadTs'[r2][t2] = IF r2 = r /\ t2 = tid THEN ts ELSE rTxnReadTs[r2][t2]
  BY <1>1 DEF AgInv, AgTypeOK
<1>3. \A r2 \in Router, t2 \in TxId : AgRtr(r2, t2) => AgRtr(r2, t2)' /\ rTxnReadTs'[r2][t2] = rTxnReadTs[r2][t2]
  BY <1>1, <1>2 DEF AgRtr
<1>4. \A r2 \in Router, t2 \in TxId : AgRtr(r2, t2)' => AgRtr(r2, t2) \/ (r2 = r /\ t2 = tid)
  BY <1>2 DEF AgRtr
<1>cAgTypeOK. AgTypeOK'
  <2>1. rTxnReadTs' \in [Router -> [TxId -> Timestamps \cup {NoValue}]] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR1. AgR1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW r1 \in Router, NEW r2 \in Router, AgRtr(r1, t)', AgRtr(r2, t)'
               PROVE r1 = r2
    BY DEF AgR1
  <2>1. CASE t = tid BY <2>1, <1>1, <1>4 DEF AgRtr
  <2>2. CASE t # tid BY <2>2, <1>4 DEF AgInv, AgR1
  <2> QED BY <2>1, <2>2
<1>cAgR2. AgR2'
  <2> SUFFICES ASSUME NEW r2 \in Router, NEW t \in TxId, ~AgRtr(r2, t)'
               PROVE rParticipants'[r2][t] = <<>> /\ ~rInCommit'[r2][t]
    BY DEF AgR2
  <2>1. ~AgRtr(r2, t) BY <1>3
  <2> QED BY <2>1, <1>U DEF AgInv, AgR2
<1>cAgR3. AgR3'
  <2> SUFFICES ASSUME NEW s \in Shard, NEW t \in TxId, AgStarted(s, t)'
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ s \in AgShardsOf(rParticipants[r2][t])
                                         /\ txnSnapshots[s][t].ts = rTxnReadTs[r2][t])'
    BY DEF AgR3
  <2>1. AgStarted(s, t) BY <1>U DEF AgStarted
  <2>2. PICK r2 \in Router : /\ AgRtr(r2, t)
                             /\ s \in AgShardsOf(rParticipants[r2][t])
                             /\ txnSnapshots[s][t].ts = rTxnReadTs[r2][t]
    BY <2>1 DEF AgInv, AgR3
  <2> QED BY <2>2, <1>3, <1>U
<1>cAgR4. AgR4'
  <2> SUFFICES ASSUME NEW s \in Shard, NEW t \in TxId, AgStarted(s, t)', txnSnapshots'[s][t].writeSet # {}
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ \E i \in DOMAIN rParticipants[r2][t] :
                                               rParticipants[r2][t][i][1] = s /\ "write" \in rParticipants[r2][t][i][2])'
    BY DEF AgR4
  <2>1. AgStarted(s, t) /\ txnSnapshots[s][t].writeSet # {} BY <1>U DEF AgStarted
  <2>2. PICK r2 \in Router : /\ AgRtr(r2, t)
                             /\ \E i \in DOMAIN rParticipants[r2][t] :
                                   rParticipants[r2][t][i][1] = s /\ "write" \in rParticipants[r2][t][i][2]
    BY <2>1 DEF AgInv, AgR4
  <2> QED BY <2>2, <1>3, <1>U
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s \in Shard, NEW t \in TxId, shardTxnReqs'[s][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s, t, r2, shardTxnReqs[s][t][1]))'
    BY DEF AgR5
  <2>1. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s, t, r2, shardTxnReqs[s][t][1])
    BY <1>U DEF AgInv, AgR5
  <2>2. rTxnReadTs'[r2][t] = rTxnReadTs[r2][t] /\ AgRtr(r2, t)' BY <2>1, <1>3
  <2> QED BY <2>1, <2>2, <1>U DEF AgReqOK, AgPList
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s \in Shard, NEW t \in TxId, coordInfo'[s][t].committing
               PROVE (/\ AgStarted(s, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. AgStarted(s, t) /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s][t].participants = AgPList(rParticipants[r2][t])
    BY <1>U DEF AgInv, AgK2
  <2> QED BY <2>1, <1>3, <1>U DEF AgStarted, AgPList
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
        /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2> QED BY <2>2, <2>3, <2>4, <1>3, <1>U
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s \in Shard, NEW i \in DOMAIN log'[s], AgIsCE(log'[s][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s][i].tid) /\ rInCommit[r2][log[s][i].tid]
                        /\ IF txnSnapshots[s][log[s][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)
                                /\ log[s][i].ts = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s][i].tid]))'
    BY DEF AgK6
  <2>1. log[s][i].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, log[s][i].tid) /\ rInCommit[r2][log[s][i].tid]
          /\ IF txnSnapshots[s][log[s][i].tid].prepared
             THEN /\ AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)
                  /\ log[s][i].ts = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)
             ELSE AgOnePC(rParticipants[r2][log[s][i].tid])
    BY <1>U DEF AgInv, AgK6
  <2>3. AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)' = AgAllPrep(rParticipants[r2][log[s][i].tid], log[s][i].tid)
        /\ AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)' = AgTwoPCTs(rParticipants[r2][log[s][i].tid], log[s][i].tid)
    BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2> QED BY <2>1, <2>2, <2>3, <1>3, <1>U
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgK1' /\ AgK3' /\ AgK4'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR1, <1>cAgR2, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActROp == ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys, NEW op \in Ops, RouterTxnOp(r, s, tid, k, op)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ rTxnReadTs' = rTxnReadTs /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF RouterTxnOp, varsNetwork
<1>0. RC = "snapshot" /\ Timestamps \subseteq Nat BY SnapshotConfiguration
<1>1. /\ op \in {"read", "write"}
      /\ rInCommit[r][tid] = FALSE
      /\ rTxnReadTs[r][tid] # NoValue
      /\ rCatalog[r][k] = s
      /\ shardTxnReqs[s][tid] = <<>>
      /\ rParticipants' = [rParticipants EXCEPT ![r][tid] = UpdateParticipants(r, tid, s, op)]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Append(shardTxnReqs[s][tid],
                CreateEntry(k, op, s, rtxn[r][tid] = 0, ~\E el \in Range(rParticipants[r][tid]) : el[1] = s, rTxnReadTs[r][tid]))]
  BY DEF RouterTxnOp
<1> DEFINE OP == rParticipants[r][tid]
<1> DEFINE NP == UpdateParticipants(r, tid, s, op)
<1>q. PICK NQ : NQ = CreateEntry(k, op, s, rtxn[r][tid] = 0, ~\E el \in Range(rParticipants[r][tid]) : el[1] = s, rTxnReadTs[r][tid])
  OBVIOUS
<1>2. OP \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
<1>3. /\ NP \in Seq(PfPT)
      /\ \A sh, o2 : (\E j \in DOMAIN OP : OP[j][1] = sh /\ o2 \in OP[j][2])
                     => (\E j \in DOMAIN NP : NP[j][1] = sh /\ o2 \in NP[j][2])
      /\ \E j \in DOMAIN NP : NP[j][1] = s /\ op \in NP[j][2]
      /\ AgShardsOf(OP) \subseteq AgShardsOf(NP)
  <2>1. NP = IF (\E el \in Range(OP) : el[1] = s)
             THEN [ind \in DOMAIN OP |-> IF OP[ind][1] = s THEN <<s, OP[ind][2] \cup {op}>> ELSE OP[ind]]
             ELSE Append(OP, <<s, {op}>>)
    BY DEF UpdateParticipants
  <2> QED BY <2>1, <1>1, <1>2, PfUpdPart
<1>4a. rParticipants' = [rParticipants EXCEPT ![r][tid] = NP] BY <1>1
<1>4b. rParticipants \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]] BY DEF AgInv, AgTypeOK
<1>4. \A r2 \in Router, t2 \in TxId : rParticipants'[r2][t2] = IF r2 = r /\ t2 = tid THEN NP ELSE rParticipants[r2][t2]
  BY <1>4a, <1>4b
<1>5. AgRtr(r, tid) /\ rTxnReadTs[r][tid] \in Nat BY <1>0, <1>1 DEF AgRtr, AgInv, AgTypeOK
<1>6. catalog[k] = s BY <1>1 DEF AgInv, AgTypeOK
<1>7. NQ \in AgReqRW /\ NQ.shard = s /\ NQ.k = k /\ NQ.op = op /\ NQ.readTs = rTxnReadTs[r][tid]
  BY <1>q, <1>0, <1>1, <1>5 DEF CreateEntry, AgReqRW
<1>8c. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Append(shardTxnReqs[s][tid], NQ)] BY <1>q DEF RouterTxnOp
<1>8e. shardTxnReqs[s][tid] = <<>> BY DEF RouterTxnOp
<1>8d. \A x : Append(shardTxnReqs[s][tid], x) = <<x>> BY <1>8e, PfAppendEmpty
<1>8a. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<NQ>>] BY <1>8c, <1>8d
<1>8b. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY DEF AgInv, AgTypeOK
<1>8. \A s2 \in Shard, t2 \in TxId : shardTxnReqs'[s2][t2] = IF s2 = s /\ t2 = tid THEN <<NQ>> ELSE shardTxnReqs[s2][t2]
  BY <1>8a, <1>8b
<1>cAgTypeOK. AgTypeOK'
  <2>1. rParticipants' \in [Router -> [TxId -> Seq(Shard \X SUBSET {"read", "write"})]]
    BY <1>1, <1>3 DEF AgInv, AgTypeOK, PfPT
  <2>2. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]]
    <3>1. <<NQ>> \in AgReqSeqs BY <1>7 DEF AgReqSeqs
    <3> QED BY <3>1, <1>8a, <1>8b
  <2> QED BY <2>1, <2>2, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR2. AgR2'
  <2> SUFFICES ASSUME NEW r2 \in Router, NEW t \in TxId, ~AgRtr(r2, t)'
               PROVE rParticipants'[r2][t] = <<>> /\ ~rInCommit'[r2][t]
    BY DEF AgR2
  <2>1. ~AgRtr(r2, t) /\ (r2 # r \/ t # tid) BY <1>U, <1>5 DEF AgRtr
  <2> QED BY <2>1, <1>4, <1>U DEF AgInv, AgR2
<1>cAgR3. AgR3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)'
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ s2 \in AgShardsOf(rParticipants[r2][t])
                                         /\ txnSnapshots[s2][t].ts = rTxnReadTs[r2][t])'
    BY DEF AgR3
  <2>1. AgStarted(s2, t) BY <1>U DEF AgStarted
  <2>2. PICK r2 \in Router : /\ AgRtr(r2, t)
                             /\ s2 \in AgShardsOf(rParticipants[r2][t])
                             /\ txnSnapshots[s2][t].ts = rTxnReadTs[r2][t]
    BY <2>1 DEF AgInv, AgR3
  <2>3. s2 \in AgShardsOf(rParticipants'[r2][t]) BY <2>2, <1>3, <1>4
  <2> QED BY <2>2, <2>3, <1>U DEF AgRtr
<1>cAgR4. AgR4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].writeSet # {}
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ \E i \in DOMAIN rParticipants[r2][t] :
                                               rParticipants[r2][t][i][1] = s2 /\ "write" \in rParticipants[r2][t][i][2])'
    BY DEF AgR4
  <2>1. AgStarted(s2, t) /\ txnSnapshots[s2][t].writeSet # {} BY <1>U DEF AgStarted
  <2>2. PICK r2 \in Router : /\ AgRtr(r2, t)
                             /\ \E i \in DOMAIN rParticipants[r2][t] :
                                   rParticipants[r2][t][i][1] = s2 /\ "write" \in rParticipants[r2][t][i][2]
    BY <2>1 DEF AgInv, AgR4
  <2>3. \E i \in DOMAIN rParticipants'[r2][t] : rParticipants'[r2][t][i][1] = s2 /\ "write" \in rParticipants'[r2][t][i][2]
    BY <2>2, <1>3, <1>4
  <2> QED BY <2>2, <2>3, <1>U DEF AgRtr
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. CASE s2 = s /\ t = tid
    <3>1. shardTxnReqs'[s][tid][1] = NQ BY <1>8
    <3>2. \E j \in DOMAIN rParticipants'[r][tid] : rParticipants'[r][tid][j][1] = s /\ NQ.op \in rParticipants'[r][tid][j][2]
      BY <1>3, <1>4, <1>7
    <3>3. (AgReqOK(s, tid, r, shardTxnReqs[s][tid][1]))' BY <3>1, <3>2, <1>7, <1>6, <1>U DEF AgReqOK
    <3>4. (AgRtr(r, tid))' BY <1>5, <1>U DEF AgRtr
    <3> QED BY <2>1, <3>3, <3>4
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <2>2, <1>8
    <3>2. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1])
      BY <3>1 DEF AgInv, AgR5
    <3>3. PICK q \in {shardTxnReqs[s2][t][1]} : TRUE OBVIOUS
    <3>4. q = shardTxnReqs[s2][t][1] /\ q = shardTxnReqs'[s2][t][1] BY <3>1, <3>3
    <3>5. AgReqOK(s2, t, r2, q)'
      <4>1. CASE /\ q \in AgReqRW /\ q.shard = s2 /\ catalog[q.k] = s2 /\ q.readTs = rTxnReadTs[r2][t]
                 /\ \E j \in DOMAIN rParticipants[r2][t] : rParticipants[r2][t][j][1] = s2 /\ q.op \in rParticipants[r2][t][j][2]
        <5>1. \E j \in DOMAIN rParticipants'[r2][t] : rParticipants'[r2][t][j][1] = s2 /\ q.op \in rParticipants'[r2][t][j][2]
          BY <4>1, <1>3, <1>4
        <5> QED BY <4>1, <5>1, <1>U DEF AgReqOK
      <4>2. CASE q \in AgReqCC /\ rInCommit[r2][t] /\ q.participants = AgPList(rParticipants[r2][t])
        <5>1. r2 # r \/ t # tid BY <4>2, <1>1
        <5>2. rParticipants'[r2][t] = rParticipants[r2][t] BY <5>1, <1>4
        <5> QED BY <4>2, <5>2, <1>U DEF AgReqOK
      <4> QED BY <3>2, <3>4, <4>1, <4>2 DEF AgReqOK
    <3>6. (AgRtr(r2, t))' BY <3>2, <1>U DEF AgRtr
    <3> QED BY <3>4, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. AgStarted(s2, t) BY <1>U DEF AgInv, AgK2
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
    BY <1>U DEF AgInv, AgK2
  <2>3. rParticipants'[r2][t] = rParticipants[r2][t] BY <2>2, <1>1, <1>4
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgStarted, AgRtr
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants'[r2][m.tid] = rParticipants[r2][m.tid] BY <2>2, <2>3, <1>1, <1>4
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
        /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>4, <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <1>U DEF AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <1>U DEF AgInv, AgK6
  <2>3. rParticipants'[r2][u] = rParticipants[r2][u] BY <2>1, <2>2, <1>1, <1>4
  <2>4. AgAllPrep(rParticipants[r2][u], u)' = AgAllPrep(rParticipants[r2][u], u)
        /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>3, <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>U DEF AgRtr
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgK1' /\ AgK3' /\ AgK4'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR2, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActRCoord == ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, NEW op \in Ops, RouterTxnCoordinateCommit(r, s, tid, op)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF RouterTxnCoordinateCommit, varsNetwork
<1>1. /\ op = "coordCommit"
      /\ shardTxnReqs[s][tid] = <<>>
      /\ Len(rParticipants[r][tid]) > 1
      /\ ~rInCommit[r][tid]
      /\ s = rParticipants[r][tid][1][1]
  BY DEF RouterTxnCoordinateCommit
<1>Ia. rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE] BY DEF RouterTxnCoordinateCommit
<1>Ib. rInCommit \in [Router -> [TxId -> BOOLEAN]] BY DEF AgInv, AgTypeOK
<1>I. \A r2 \in Router, t2 \in TxId : rInCommit'[r2][t2] = IF r2 = r /\ t2 = tid THEN TRUE ELSE rInCommit[r2][t2]
  BY <1>Ia, <1>Ib
<1>Ic. rInCommit' \in [Router -> [TxId -> BOOLEAN]] BY <1>Ia, <1>Ib
<1>Rp. rParticipants[r][tid] \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
<1>A. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>1, <1>Rp
  <2> QED BY <2>1 DEF AgInv, AgR2

<1>q. PICK CCE : CCE = CreateCoordCommitEntry(op, s, [i \in DOMAIN rParticipants[r][tid] |-> rParticipants[r][tid][i][1]])
  OBVIOUS
<1>2. CCE = [op |-> "coordCommit", shard |-> s, participants |-> AgPList(rParticipants[r][tid])]
  BY <1>q, <1>1 DEF CreateCoordCommitEntry, AgPList
<1>3. CCE \in AgReqCC /\ CCE.participants = AgPList(rParticipants[r][tid])
  <2>1. AgPList(rParticipants[r][tid]) \in Seq(Shard) BY <1>Rp, PfPListType
  <2> QED BY <1>2, <2>1 DEF AgReqCC
<1>4. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Append(shardTxnReqs[s][tid], CCE)] BY <1>q DEF RouterTxnCoordinateCommit
<1>5a. shardTxnReqs[s][tid] = <<>> BY DEF RouterTxnCoordinateCommit
<1>5. \A x : Append(shardTxnReqs[s][tid], x) = <<x>> BY <1>5a, PfAppendEmpty
<1>6a. shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<CCE>>] BY <1>4, <1>5
<1>6b. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY DEF AgInv, AgTypeOK
<1>6. \A s2 \in Shard, t2 \in TxId : shardTxnReqs'[s2][t2] = IF s2 = s /\ t2 = tid THEN <<CCE>> ELSE shardTxnReqs[s2][t2]
  BY <1>6a, <1>6b
<1>cAgTypeOK. AgTypeOK'
  <2>1. <<CCE>> \in AgReqSeqs BY <1>3 DEF AgReqSeqs
  <2>2. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <2>1, <1>6a, <1>6b
  <2> QED BY <2>2, <1>Ic, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR2. AgR2'
  <2> SUFFICES ASSUME NEW r2 \in Router, NEW t \in TxId, ~AgRtr(r2, t)'
               PROVE rParticipants'[r2][t] = <<>> /\ ~rInCommit'[r2][t]
    BY DEF AgR2
  <2>1. ~AgRtr(r2, t) /\ (r2 # r \/ t # tid) BY <1>U, <1>A DEF AgRtr
  <2> QED BY <2>1, <1>I, <1>U DEF AgInv, AgR2
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. CASE s2 = s /\ t = tid
    <3>1. shardTxnReqs'[s][tid][1] = CCE BY <1>6
    <3>2. rInCommit'[r][tid] BY <1>I
    <3>3. (AgReqOK(s, tid, r, shardTxnReqs[s][tid][1]))' BY <3>1, <3>2, <1>3, <1>U DEF AgReqOK
    <3>4. (AgRtr(r, tid))' BY <1>A, <1>U DEF AgRtr
    <3> QED BY <2>1, <3>3, <3>4
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <2>2, <1>6
    <3>2. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]) BY <3>1 DEF AgInv, AgR5
    <3>3. rInCommit[r2][t] => rInCommit'[r2][t] BY <1>I
    <3> QED BY <3>1, <3>2, <3>3, <1>U DEF AgRtr, AgReqOK
  <2> QED BY <2>1, <2>2
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. AgStarted(s2, t) BY <1>U DEF AgInv, AgK2
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
    BY <1>U DEF AgInv, AgK2
  <2>3. rInCommit'[r2][t] BY <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgStarted, AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <1>U DEF AgInv, AgK6
  <2>3. AgAllPrep(rParticipants[r2][u], u)' = AgAllPrep(rParticipants[r2][u], u)
        /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2>4. rInCommit'[r2][u] BY <2>1, <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>U DEF AgRtr
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>0. m \in msgsCommit BY <1>U
  <2>1. m.shard \in Shard /\ m.tid \in TxId BY <2>0 DEF AgInv, AgK5
  <2>2. PICK r2 \in Router :
            /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
            /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
            /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
               \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs \in Nat
      BY <2>0 DEF AgInv, AgK5
  <2>3. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
          /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
      BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2>4. rInCommit'[r2][m.tid] BY <2>1, <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>U DEF AgRtr
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR3' /\ AgR4' /\ AgK1' /\ AgK3' /\ AgK4'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR2, <1>cAgR5, <1>cAgK2, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActRReadOnly == ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, RouterTxnCommitReadOnly(r, s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit
  BY DEF RouterTxnCommitReadOnly
<1>1. /\ Len(rParticipants[r][tid]) > 1
      /\ \A p \in Range(rParticipants[r][tid]) : p[2] = {"read"}
      /\ ~rInCommit[r][tid]
      /\ msgsCommit' = msgsCommit \cup { [shard |-> sp[1], tid |-> tid, commitTs |-> NoValue] : sp \in Range(rParticipants[r][tid])}
  BY DEF RouterTxnCommitReadOnly
<1>Ia. rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE] BY DEF RouterTxnCommitReadOnly
<1>Ib. rInCommit \in [Router -> [TxId -> BOOLEAN]] BY DEF AgInv, AgTypeOK
<1>I. \A r2 \in Router, t2 \in TxId : rInCommit'[r2][t2] = IF r2 = r /\ t2 = tid THEN TRUE ELSE rInCommit[r2][t2]
  BY <1>Ia, <1>Ib
<1>Ic. rInCommit' \in [Router -> [TxId -> BOOLEAN]] BY <1>Ia, <1>Ib
<1>Rp. rParticipants[r][tid] \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
<1>A. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>1, <1>Rp
  <2> QED BY <2>1 DEF AgInv, AgR2

<1>cAgTypeOK. AgTypeOK' BY <1>Ic, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR2. AgR2'
  <2> SUFFICES ASSUME NEW r2 \in Router, NEW t \in TxId, ~AgRtr(r2, t)'
               PROVE rParticipants'[r2][t] = <<>> /\ ~rInCommit'[r2][t]
    BY DEF AgR2
  <2>1. ~AgRtr(r2, t) /\ (r2 # r \/ t # tid) BY <1>U, <1>A DEF AgRtr
  <2> QED BY <2>1, <1>I, <1>U DEF AgInv, AgR2
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>U
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]) BY <2>1 DEF AgInv, AgR5
  <2>3. rInCommit[r2][t] => rInCommit'[r2][t] BY <1>I
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgRtr, AgReqOK
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. AgStarted(s2, t) BY <1>U DEF AgInv, AgK2
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
    BY <1>U DEF AgInv, AgK2
  <2>3. rInCommit'[r2][t] BY <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgStarted, AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <1>U DEF AgInv, AgK6
  <2>3. AgAllPrep(rParticipants[r2][u], u)' = AgAllPrep(rParticipants[r2][u], u)
        /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2>4. rInCommit'[r2][u] BY <2>1, <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>U DEF AgRtr
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. CASE m \in msgsCommit
    <3>1. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
    <3>2. PICK r2 \in Router :
            /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
            /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
            /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
               \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs \in Nat
      BY <2>1 DEF AgInv, AgK5
    <3>3. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
          /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
      BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
    <3>4. rInCommit'[r2][m.tid] BY <3>1, <3>2, <1>I
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>U DEF AgRtr
  <2>2. CASE m \notin msgsCommit
    <3> DEFINE rp == rParticipants[r][tid]
    <3>1. PICK sp \in Range(rp) : m = [shard |-> sp[1], tid |-> tid, commitTs |-> NoValue] BY <2>2, <1>1
    <3>2. PICK j \in DOMAIN rp : rp[j] = sp BY <3>1 DEF Range
    <3>3. m.shard = rp[j][1] /\ m.tid = tid /\ m.commitTs = NoValue BY <3>1, <3>2
    <3>4. m.shard \in Shard /\ m.shard \in AgShardsOf(rp) BY <3>3, <1>Rp DEF AgShardsOf, PfPT
    <3>5. AgOnePC(rp) BY <1>1 DEF AgOnePC, Range
    <3>6. rInCommit'[r][tid] BY <1>I
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <1>A, <1>U DEF AgRtr
  <2> QED BY <2>1, <2>2
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR3' /\ AgR4' /\ AgK1' /\ AgK3' /\ AgK4'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR2, <1>cAgR5, <1>cAgK2, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActRSingle == ASSUME AgInv, NEW r \in Router, NEW s \in Shard, NEW tid \in TxId, RouterTxnCommitSingleShard(r, s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit
  BY DEF RouterTxnCommitSingleShard
<1>1. /\ Len(rParticipants[r][tid]) = 1 /\ rParticipants[r][tid][1][1] = s
      /\ ~rInCommit[r][tid]
      /\ msgsCommit' = msgsCommit \cup { [shard |-> s, tid |-> tid, commitTs |-> NoValue] }
  BY DEF RouterTxnCommitSingleShard
<1>Ia. rInCommit' = [rInCommit EXCEPT ![r][tid] = TRUE] BY DEF RouterTxnCommitSingleShard
<1>Ib. rInCommit \in [Router -> [TxId -> BOOLEAN]] BY DEF AgInv, AgTypeOK
<1>I. \A r2 \in Router, t2 \in TxId : rInCommit'[r2][t2] = IF r2 = r /\ t2 = tid THEN TRUE ELSE rInCommit[r2][t2]
  BY <1>Ia, <1>Ib
<1>Ic. rInCommit' \in [Router -> [TxId -> BOOLEAN]] BY <1>Ia, <1>Ib
<1>Rp. rParticipants[r][tid] \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
<1>A. AgRtr(r, tid)
  <2>1. rParticipants[r][tid] # <<>> BY <1>1, <1>Rp
  <2> QED BY <2>1 DEF AgInv, AgR2

<1>cAgTypeOK. AgTypeOK' BY <1>Ic, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR2. AgR2'
  <2> SUFFICES ASSUME NEW r2 \in Router, NEW t \in TxId, ~AgRtr(r2, t)'
               PROVE rParticipants'[r2][t] = <<>> /\ ~rInCommit'[r2][t]
    BY DEF AgR2
  <2>1. ~AgRtr(r2, t) /\ (r2 # r \/ t # tid) BY <1>U, <1>A DEF AgRtr
  <2> QED BY <2>1, <1>I, <1>U DEF AgInv, AgR2
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>U
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]) BY <2>1 DEF AgInv, AgR5
  <2>3. rInCommit[r2][t] => rInCommit'[r2][t] BY <1>I
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgRtr, AgReqOK
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. AgStarted(s2, t) BY <1>U DEF AgInv, AgK2
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
    BY <1>U DEF AgInv, AgK2
  <2>3. rInCommit'[r2][t] BY <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgStarted, AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <1>U DEF AgInv, AgK6
  <2>3. AgAllPrep(rParticipants[r2][u], u)' = AgAllPrep(rParticipants[r2][u], u)
        /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2>4. rInCommit'[r2][u] BY <2>1, <2>2, <1>I
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>U DEF AgRtr
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. CASE m \in msgsCommit
    <3>1. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
    <3>2. PICK r2 \in Router :
            /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
            /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
            /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
               \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs \in Nat
      BY <2>1 DEF AgInv, AgK5
    <3>3. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
          /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
      BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
    <3>4. rInCommit'[r2][m.tid] BY <3>1, <3>2, <1>I
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>U DEF AgRtr
  <2>2. CASE m \notin msgsCommit
    <3> DEFINE rp == rParticipants[r][tid]
    <3>1. m = [shard |-> s, tid |-> tid, commitTs |-> NoValue] BY <2>2, <1>1
    <3>2. 1 \in DOMAIN rp BY <1>1, <1>Rp
    <3>3. s \in AgShardsOf(rp) BY <3>2, <1>1 DEF AgShardsOf
    <3>4. AgOnePC(rp) BY <1>1 DEF AgOnePC
    <3>5. rInCommit'[r][tid] BY <1>I
    <3> QED BY <3>1, <3>3, <3>4, <3>5, <1>A, <1>U DEF AgRtr
  <2> QED BY <2>1, <2>2
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR3' /\ AgR4' /\ AgK1' /\ AgK3' /\ AgK4'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR2, <1>cAgR5, <1>cAgK2, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSCoord == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnCoordinateCommit(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnCoordinateCommit, varsRouter
<1>1. /\ tid \in shardTxns[s]
      /\ shardTxnReqs[s][tid] # <<>>
      /\ Head(shardTxnReqs[s][tid]).op = "coordCommit"
      /\ coordInfo[s][tid].self
      /\ coordInfo' = [coordInfo EXCEPT ![s][tid] = [self |-> TRUE, participants |-> (Head(shardTxnReqs[s][tid]).participants), committing |-> TRUE]]
      /\ coordCommitVotes' = [coordCommitVotes EXCEPT ![s][tid] = {}]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Tail(shardTxnReqs[s][tid])]
  BY DEF ShardTxnCoordinateCommit
<1> DEFINE H == shardTxnReqs[s][tid][1]
<1>2. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY DEF AgInv, AgTypeOK
<1>3. shardTxnReqs[s][tid] = <<H>> /\ Head(shardTxnReqs[s][tid]) = H /\ Tail(shardTxnReqs[s][tid]) = <<>>
  BY <1>1, <1>2 DEF AgReqSeqs
<1>4. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, H) BY <1>1 DEF AgInv, AgR5
<1>5. H \in AgReqCC /\ rInCommit[r][tid] /\ H.participants = AgPList(rParticipants[r][tid])
  BY <1>1, <1>3, <1>4 DEF AgReqOK, AgReqRW
<1>6. H.participants \in Seq(Shard) BY <1>5 DEF AgReqCC
<1>7. coordInfo \in [Shard -> [TxId -> AgCInfo]] /\ coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]]
  BY DEF AgInv, AgTypeOK
<1>8. /\ \A s2 \in Shard, t2 \in TxId : coordInfo'[s2][t2] = IF s2 = s /\ t2 = tid THEN [self |-> TRUE, participants |-> H.participants, committing |-> TRUE] ELSE coordInfo[s2][t2]
      /\ \A s2 \in Shard, t2 \in TxId : coordCommitVotes'[s2][t2] = IF s2 = s /\ t2 = tid THEN {} ELSE coordCommitVotes[s2][t2]
      /\ \A s2 \in Shard, t2 \in TxId : shardTxnReqs'[s2][t2] = IF s2 = s /\ t2 = tid THEN <<>> ELSE shardTxnReqs[s2][t2]
  BY <1>1, <1>2, <1>3, <1>7
<1>9. txnSnapshots[s][tid].active BY <1>1 DEF AgInv, AgS1
<1>cAgTypeOK. AgTypeOK'
  <2>1. coordInfo' \in [Shard -> [TxId -> AgCInfo]] BY <1>1, <1>3, <1>6, <1>7 DEF AgCInfo
  <2>2. coordCommitVotes' \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY <1>1, <1>7
  <2>3. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1, <1>2, <1>3 DEF AgReqSeqs
  <2> QED BY <2>1, <2>2, <2>3, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. ~(s2 = s /\ t = tid) /\ shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>8
  <2>2. PICK r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]) BY <2>1 DEF AgInv, AgR5
  <2> QED BY <2>1, <2>2, <1>U DEF AgRtr, AgReqOK, AgPList
<1>cAgK1. AgK1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~coordInfo'[s2][t].committing
               PROVE coordCommitVotes'[s2][t] = {} /\ (coordInfo'[s2][t].self => coordInfo'[s2][t].participants = <<s2>>)
    BY DEF AgK1
  <2>1. ~(s2 = s /\ t = tid) BY <1>8
  <2> QED BY <2>1, <1>8 DEF AgInv, AgK1
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>1. CASE s2 = s /\ t = tid
    <3>1. coordInfo'[s][tid].participants = H.participants BY <1>8
    <3> QED BY <2>1, <3>1, <1>4, <1>5, <1>9, <1>U DEF AgStarted, AgRtr
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. coordInfo'[s2][t] = coordInfo[s2][t] BY <2>2, <1>8
    <3>2. AgStarted(s2, t) /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
      BY <3>1, <2>2 DEF AgInv, AgK2
    <3> QED BY <3>1, <3>2, <1>U DEF AgStarted, AgRtr
  <2> QED BY <2>1, <2>2
<1>cAgK4. AgK4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW v \in coordCommitVotes'[s2][t]
               PROVE (AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs)'
    BY DEF AgK4
  <2>1. ~(s2 = s /\ t = tid) /\ v \in coordCommitVotes[s2][t] BY <1>8
  <2> QED BY <2>1, <1>U DEF AgInv, AgK4, AgStarted
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgK3' /\ AgK5' /\ AgK6'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgR5, <1>cAgK1, <1>cAgK2, <1>cAgK4 DEF AgInv

LEMMA PfActSRecv == ASSUME AgInv, NEW s \in Shard, NEW from \in Shard, NEW tid \in TxId, ShardTxnCoordinatorRecvCommitVote(s, tid, from)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnCoordinatorRecvCommitVote, varsRouter
<1>1. /\ tid \in shardTxns[s]
      /\ coordInfo[s][tid].committing
      /\ \E m \in msgsVoteCommit :
            /\ m.shard = from
            /\ m.tid = tid
            /\ msgsVoteCommit' = msgsVoteCommit \ {m}
            /\ coordCommitVotes' = [coordCommitVotes EXCEPT ![s][tid] = coordCommitVotes[s][tid] \union {<<from,m.prepareTs>>}]
  BY DEF ShardTxnCoordinatorRecvCommitVote
<1>2. PICK m \in msgsVoteCommit :
            /\ m.shard = from
            /\ m.tid = tid
            /\ msgsVoteCommit' = msgsVoteCommit \ {m}
            /\ coordCommitVotes' = [coordCommitVotes EXCEPT ![s][tid] = coordCommitVotes[s][tid] \union {<<from,m.prepareTs>>}]
  BY <1>1
<1>3. AgStarted(from, tid) /\ txnSnapshots[from][tid].prepared /\ m.prepareTs = txnSnapshots[from][tid].prepareTs
  BY <1>2 DEF AgInv, AgK3
<1>4. m.prepareTs \in Nat BY <1>3 DEF AgInv, AgTypeOK, AgSRec
<1>5. coordCommitVotes \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY DEF AgInv, AgTypeOK
<1>6. \A s2 \in Shard, t2 \in TxId : coordCommitVotes'[s2][t2] = IF s2 = s /\ t2 = tid THEN coordCommitVotes[s][tid] \cup {<<from, m.prepareTs>>} ELSE coordCommitVotes[s2][t2]
  BY <1>2, <1>5
<1>cAgTypeOK. AgTypeOK'
  <2>1. coordCommitVotes' \in [Shard -> [TxId -> SUBSET (Shard \X Nat)]] BY <1>2, <1>4, <1>5
  <2> QED BY <2>1, <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgK1. AgK1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~coordInfo'[s2][t].committing
               PROVE coordCommitVotes'[s2][t] = {} /\ (coordInfo'[s2][t].self => coordInfo'[s2][t].participants = <<s2>>)
    BY DEF AgK1
  <2>1. ~(s2 = s /\ t = tid) BY <1>1, <1>U
  <2> QED BY <2>1, <1>6, <1>U DEF AgInv, AgK1
<1>cAgK3. AgK3'
  <2> SUFFICES ASSUME NEW m2 \in msgsVoteCommit'
               PROVE (/\ m2.shard \in Shard /\ m2.tid \in TxId
                      /\ AgStarted(m2.shard, m2.tid) /\ txnSnapshots[m2.shard][m2.tid].prepared
                      /\ m2.prepareTs = txnSnapshots[m2.shard][m2.tid].prepareTs)'
    BY DEF AgK3
  <2>1. m2 \in msgsVoteCommit BY <1>2
  <2> QED BY <2>1, <1>U DEF AgInv, AgK3, AgStarted
<1>cAgK4. AgK4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW v \in coordCommitVotes'[s2][t]
               PROVE (AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs)'
    BY DEF AgK4
  <2>1. CASE v = <<from, m.prepareTs>> /\ s2 = s /\ t = tid
    BY <2>1, <1>3, <1>U DEF AgStarted
  <2>2. CASE ~(v = <<from, m.prepareTs>> /\ s2 = s /\ t = tid)
    <3>1. v \in coordCommitVotes[s2][t] BY <2>2, <1>6
    <3> QED BY <3>1, <1>U DEF AgInv, AgK4, AgStarted
  <2> QED BY <2>1, <2>2
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgR5' /\ AgK2' /\ AgK5' /\ AgK6'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgK1, <1>cAgK3, <1>cAgK4 DEF AgInv

LEMMA PfActSDecide == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnCoordinatorDecideCommit(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit
  BY DEF ShardTxnCoordinatorDecideCommit, varsRouter
<1> DEFINE V == coordCommitVotes[s][tid]
<1> DEFINE P == coordInfo[s][tid].participants
<1> DEFINE CT == max({v[2] : v \in V})
<1>1. /\ tid \in shardTxns[s]
      /\ coordInfo[s][tid].self
      /\ {v[1] : v \in V} = Range(P)
      /\ msgsCommit' = msgsCommit \cup { [shard |-> p, tid |-> tid, commitTs |-> CT] : p \in Range(P) }
  BY DEF ShardTxnCoordinatorDecideCommit
<1>cAgTypeOK. AgTypeOK' BY <1>U DEF AgInv, AgTypeOK, AgStarted
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. CASE m \in msgsCommit
    <3>1. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
    <3>2. PICK r2 \in Router :
            /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
            /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
            /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
               \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                  /\ m.commitTs \in Nat
      BY <2>1 DEF AgInv, AgK5
    <3>3. AgAllPrep(rParticipants[r2][m.tid], m.tid)' = AgAllPrep(rParticipants[r2][m.tid], m.tid)
          /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
      BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
    <3> QED BY <3>1, <3>2, <3>3, <1>U DEF AgRtr
  <2>2. CASE m \notin msgsCommit
    <3>1. PICK p \in Range(P) : m = [shard |-> p, tid |-> tid, commitTs |-> CT] BY <2>2, <1>1
    <3>2. coordInfo[s][tid].committing
      <4>1. SUFFICES ASSUME ~coordInfo[s][tid].committing PROVE FALSE OBVIOUS
      <4>2. V = {} /\ P = <<s>> BY <4>1, <1>1 DEF AgInv, AgK1
      <4>3. Range(P) = {s} BY <4>2 DEF Range
      <4> QED BY <4>2, <4>3, <1>1
    <3>3. PICK r \in Router : AgRtr(r, tid) /\ rInCommit[r][tid] /\ P = AgPList(rParticipants[r][tid])
      BY <3>2 DEF AgInv, AgK2
    <3> DEFINE rp == rParticipants[r][tid]
    <3>4. rp \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
    <3>5. Range(P) = AgShardsOf(rp) /\ AgShardsOf(rp) \subseteq Shard
      BY <3>3, <3>4, PfPListType DEF Range, PfPT, AgShardsOf
    <3>6. \A v \in V : AgStarted(v[1], tid) /\ txnSnapshots[v[1]][tid].prepared /\ v[2] = txnSnapshots[v[1]][tid].prepareTs
      BY DEF AgInv, AgK4
    <3>7. AgAllPrep(rp, tid) BY <3>5, <3>6, <1>1 DEF AgAllPrep
    <3>8. {v[2] : v \in V} = {txnSnapshots[q][tid].prepareTs : q \in AgShardsOf(rp)}
      BY <3>5, <3>6, <1>1
    <3>9. CT = AgTwoPCTs(rp, tid) BY <3>8 DEF AgTwoPCTs
    <3>10. CT \in Nat
      <4>1. IsFiniteSet(AgShardsOf(rp))
        <5>1. IsFiniteSet(DOMAIN rp) BY <3>4, PfFinBasic
        <5> QED BY <5>1, PfFinImage, PfTLAPS!IsaT(200) DEF AgShardsOf
      <4>2. IsFiniteSet({txnSnapshots[q][tid].prepareTs : q \in AgShardsOf(rp)}) BY <4>1, PfFinImage, PfTLAPS!IsaT(200)
      <4>3. {txnSnapshots[q][tid].prepareTs : q \in AgShardsOf(rp)} \subseteq Nat
        BY <3>5, <3>7 DEF AgAllPrep, AgInv, AgTypeOK, AgSRec
      <4>4. {txnSnapshots[q][tid].prepareTs : q \in AgShardsOf(rp)} # {} BY <3>1, <3>5
      <4> QED BY <3>9, <4>2, <4>3, <4>4, PfUtilMax DEF AgTwoPCTs
    <3>11. AgAllPrep(rp, tid)' = AgAllPrep(rp, tid) /\ AgTwoPCTs(rp, tid)' = AgTwoPCTs(rp, tid)
      BY <1>U DEF AgAllPrep, AgTwoPCTs, AgStarted
    <3>12. m.shard = p /\ m.tid = tid /\ m.commitTs = CT BY <3>1
    <3> QED BY <3>1, <3>3, <3>5, <3>7, <3>9, <3>10, <3>11, <3>12, <1>U DEF AgRtr
  <2> QED BY <2>1, <2>2
<1>Frm. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgR5' /\ AgK1' /\ AgK2' /\ AgK3' /\ AgK4' /\ AgK6'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgK5 DEF AgInv

LEMMA PfActSAbort == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnAbort(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ log' = log /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnAbort, Storage!AbortTransaction, varsRouter
<1>1. /\ tid \in shardTxns[s]
      /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = <<>>]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].active = FALSE, ![s][tid].aborted = TRUE]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
  BY DEF ShardTxnAbort, Storage!AbortTransaction, Storage!STATUS_OK
<1>2. txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec /\ ~txnSnapshots[s][tid].committed
  BY <1>1 DEF AgInv, AgS1, AgS3, AgTypeOK, AgStarted
<1>3. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY DEF AgInv, AgTypeOK
<1>4. txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !.active = FALSE, !.aborted = TRUE] BY <1>1, <1>3
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>1, <1>3
<1>N. /\ txnSnapshots'[s][tid] \in AgSRec
      /\ txnSnapshots'[s][tid].active = FALSE /\ txnSnapshots'[s][tid].aborted = TRUE
      /\ txnSnapshots'[s][tid].committed = FALSE
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
      /\ txnSnapshots'[s][tid].prepared = txnSnapshots[s][tid].prepared
      /\ txnSnapshots'[s][tid].prepareTs = txnSnapshots[s][tid].prepareTs
  BY <1>2, <1>4 DEF AgSRec
<1>Fa. ASSUME NEW s2 \in Shard, NEW t2 \in TxId
      PROVE /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
            /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>N, <1>2 DEF AgSRec
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>Fb. \A s2 \in Shard, t2 \in TxId :
        /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
        /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  BY <1>T, <1>N
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' <=> AgStarted(s2, t2)
  BY <1>T, <1>N, <1>2 DEF AgStarted
<1>Fd. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active /\ (s2 # s \/ t2 # tid)
  BY <1>T, <1>N
<1>Fe. \A s2 \in Shard, t2 \in TxId : ~txnSnapshots'[s2][t2].aborted => ~txnSnapshots[s2][t2].aborted /\ (s2 # s \/ t2 # tid)
  BY <1>T, <1>N
<1>G. \A rp \in Seq(PfPT), t2 \in TxId : /\ (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2))
                                        /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
  <2> SUFFICES ASSUME NEW rp \in Seq(PfPT), NEW t2 \in TxId
               PROVE (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2)) /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
    OBVIOUS
  <2>1. AgShardsOf(rp) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. \A p \in AgShardsOf(rp) : /\ (AgStarted(p, t2)' <=> AgStarted(p, t2))
                                  /\ txnSnapshots'[p][t2].prepared = txnSnapshots[p][t2].prepared
                                  /\ txnSnapshots'[p][t2].prepareTs = txnSnapshots[p][t2].prepareTs
    BY <2>1, <1>Fc, <1>Fb
  <2>3. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp)}
    BY <2>2
  <2> QED BY <2>2, <2>3 DEF AgAllPrep, AgTwoPCTs

<1>H. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2] /\ shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
  BY <1>1 DEF AgInv, AgTypeOK
<1>H2. shardOps'[s][tid] = <<>> /\ shardTxnReqs'[s][tid] = <<>> BY <1>1 DEF AgInv, AgTypeOK
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>1, <1>3, <1>N
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>T, <1>N, <1>Fc DEF AgInv, AgTypeOK
  <2>3. shardTxns' \in [Shard -> SUBSET TxId] BY <1>1 DEF AgInv, AgTypeOK
  <2>4. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]] BY <1>1 DEF AgInv, AgTypeOK
  <2>5. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1 DEF AgInv, AgTypeOK, AgReqSeqs
  <2>6. txnStatus' \in [Shard -> [TxId -> AgStatus]] BY <1>1 DEF AgInv, AgTypeOK, AgStatus
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1'
  <2>1. \A s2 \in Shard : shardTxns'[s2] = IF s2 = s THEN shardTxns[s] \ {tid} ELSE shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, <1>T, <1>N DEF AgInv, AgS1
<1>cAgS2. AgS2'
  <2>1. \A s2 \in Shard : shardTxns'[s2] \subseteq shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, PfFinBasic DEF AgInv, AgS2
<1>cAgS3. AgS3' BY <1>Fa, <1>Fd, <1>Fe, <1>T, <1>N, <1>2 DEF AgInv, AgS3
<1>cAgS4. AgS4' BY <1>Fa, <1>U, PfLogTyping DEF AgInv, AgS4
<1>cAgS5. AgS5' BY <1>Fa, <1>U DEF AgInv, AgS5
<1>cAgS7. AgS7' BY <1>Fb, <1>Fc, <1>U DEF AgInv, AgS7
<1>cAgS8. AgS8' BY <1>Fa, <1>U, PfLogTyping DEF AgInv, AgS8
<1>cAgS9. AgS9' BY <1>Fa, <1>Fb, <1>Fc DEF AgInv, AgS9
<1>cAgS10. AgS10' BY <1>Fa, <1>U, PfLogTyping DEF AgInv, AgS10
<1>cAgS11. AgS11' BY <1>Fa, <1>Fc DEF AgInv, AgS11
<1>cAgS12. AgS12' BY <1>Fa, <1>Fd DEF AgInv, AgS12
<1>cAgS13. AgS13' BY <1>Fa, <1>Fd, <1>U DEF AgInv, AgS13
<1>cAgS14. AgS14' BY <1>Fa, <1>U, PfLogTyping DEF AgInv, AgS14
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t].active, k \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, k)'
               PROVE (txnSnapshots[s2][t].data[k] = AgSRV(s2, k, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>1. (s2 # s \/ t # tid) /\ txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <1>Fd, <1>T
  <2>2. AgTrig(s2, t, k)' = AgTrig(s2, t, k) BY <2>1, <1>U, PfTrigUnch
  <2>3. AgSRV(s2, k, txnSnapshots[s2][t].ts)' = AgSRV(s2, k, txnSnapshots[s2][t].ts) BY <2>1, <1>U, PfSRVUnch
  <2> QED BY <2>1, <2>2, <2>3 DEF AgInv, AgS15
<1>cAgO1. AgO1' BY <1>Fa, <1>T, <1>H, <1>H2 DEF AgInv, AgO1
<1>cAgO2. AgO2' BY <1>H, <1>H2, <1>U DEF AgInv, AgO2
<1>cAgO3. AgO3' BY <1>Fa, <1>Fc, <1>Fe, <1>H DEF AgInv, AgO3
<1>cAgO4. AgO4'
  <2>1. \A s2, k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r) BY <1>U, PfSRVUnch
  <2>2. \A s2 \in Shard, t \in TxId : ~txnSnapshots'[s2][t].aborted =>
           \/ shardOps'[s2][t] = <<>>
           \/ /\ ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t]
              /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>Fe, <1>H, <1>Fa
  <2> QED BY <2>1, <2>2, PfO4Frame DEF AgInv
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW k \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = k,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, k \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>1. (s2 # s \/ t # tid) BY <1>H2
  <2>2. shardOps'[s2][t] = shardOps[s2][t] BY <2>1, <1>H
  <2> QED BY <2>2, <1>Fa, <1>Fb, <1>Fd DEF AgInv, AgO5
<1>cAgC1. AgC1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE (/\ txnSnapshots[catalog[ops[t][i].key]][t].committed
                      /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                      /\ (ops[t][i].op = "write" => ops[t][i].value = t))'
    BY DEF AgC1
  <2>1. i \in DOMAIN ops[t] BY <1>U
  <2>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
        /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
        /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY <2>1 DEF AgInv, AgC1
  <2>3. catalog[ops[t][i].key] \in Shard BY <2>1 DEF AgInv, AgTypeOK, AgOpT
  <2>4. catalog[ops[t][i].key] # s \/ t # tid BY <2>2, <1>2
  <2> QED BY <2>2, <2>3, <2>4, <1>Fa, <1>H, <1>U
<1>cAgC2. AgC2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t] : \E i \in DOMAIN ops'[t] : ops'[t][i] = shardOps'[s2][t][j]
    BY DEF AgC2
  <2>1. txnSnapshots[s2][t].committed /\ (s2 # s \/ t # tid) BY <1>Fa, <1>2
  <2> QED BY <2>1, <1>H, <1>U DEF AgInv, AgC2
<1>cAgC3. AgC3'
  <2>1. \A s2, k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r) BY <1>U, PfSRVUnch
  <2>2. \A t \in TxId : \A i \in DOMAIN ops[t] :
           txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
    BY <1>Fa DEF AgInv, AgTypeOK, AgOpT
  <2> QED BY <2>1, <2>2, <1>U, PfC3Frame DEF AgInv
<1>cAgR3. AgR3' BY <1>Fa, <1>Fc, <1>U DEF AgInv, AgR3, AgRtr
<1>cAgR4. AgR4' BY <1>Fa, <1>Fc, <1>U DEF AgInv, AgR4, AgRtr
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. (s2 # s \/ t # tid) /\ shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>H, <1>H2
  <2> QED BY <2>1, <1>U DEF AgInv, AgR5, AgRtr, AgReqOK
<1>cAgK2. AgK2' BY <1>Fc, <1>U DEF AgInv, AgK2, AgRtr
<1>cAgK3. AgK3' BY <1>Fb, <1>Fc, <1>U DEF AgInv, AgK3
<1>cAgK4. AgK4' BY <1>Fb, <1>Fc, <1>U DEF AgInv, AgK4, AgTypeOK
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId /\ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <2>1 DEF AgInv, AgK6
  <2>3. rParticipants[r2][u] \in Seq(PfPT) BY <2>1 DEF AgInv, AgTypeOK, PfPT
  <2>4. AgAllPrep(rParticipants[r2][u], u) =>
           /\ AgAllPrep(rParticipants[r2][u], u)'
           /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>1, <2>3, <1>G, <1>U
  <2>5. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <2>1, <1>Fb
  <2> QED BY <2>1, <2>2, <2>4, <2>5, <1>U DEF AgRtr
<1>Frm. AgS6' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgK1'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS2, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO2, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSStart == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnStart(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnStart, Storage!StartTransaction, varsRouter
<1>0. RC = "snapshot" /\ IgnorePrepareBlocking = "false" /\ Timestamps \subseteq Nat BY SnapshotConfiguration
<1> DEFINE H == shardTxnReqs[s][tid][1]
<1>1. /\ shardTxnReqs[s][tid] # <<>>
      /\ H.op \in {"read", "write"}
      /\ tid \notin shardTxns[s]
      /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \union {tid}]
      /\ coordInfo' = [coordInfo EXCEPT ![s][tid] = [self |-> H.coord, participants |-> <<s>>, committing |-> FALSE]]
      /\ ~txnSnapshots[s][tid].committed
      /\ ~txnSnapshots[s][tid].aborted
      /\ ~\E i \in DOMAIN log[s] : log[s][i].tid = tid
      /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid] = Storage(s)!SnapshotKV(s, H.readTs, H.rc, IgnorePrepareBlocking)]
      /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
  BY DEF ShardTxnStart, Storage!StartTransaction, Storage!STATUS_OK
<1>2. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, H) BY <1>1 DEF AgInv, AgR5
<1>3. /\ H \in AgReqRW /\ H.shard = s /\ H.readTs = rTxnReadTs[r][tid]
      /\ \E j \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][j][1] = s /\ H.op \in rParticipants[r][tid][j][2]
  BY <1>1, <1>2 DEF AgReqOK, AgReqCC
<1> DEFINE R == H.readTs
<1>4. R \in Nat /\ H.rc = "snapshot" /\ H.coord \in BOOLEAN BY <1>3 DEF AgReqRW
<1>5. ~txnSnapshots[s][tid].active BY <1>1 DEF AgInv, AgS1
<1>6. ~AgStarted(s, tid) BY <1>1, <1>5 DEF AgStarted
<1> DEFINE NR == [ts |-> R, data |-> [k \in Keys |-> AgSRV(s, k, R)], prepared |-> FALSE, prepareTs |-> 0,
                  aborted |-> FALSE, committed |-> FALSE, readSet |-> {}, writeSet |-> {}, active |-> TRUE,
                  ignorePrepare |-> "false"]
<1>7. Storage(s)!SnapshotKV(s, H.readTs, H.rc, IgnorePrepareBlocking) = NR
  <2>1. \A k : Storage(s)!SnapshotRead(s, k, R).value = AgSRV(s, k, R) BY PfSnapReadEq
  <2> QED BY <2>1, <1>0, <1>4 DEF Storage!SnapshotKV
<1>8. NR \in AgSRec
  <2>1. \A k \in Keys : AgSRV(s, k, R) \in AgVals
    <3> SUFFICES ASSUME NEW k \in Keys PROVE AgSRV(s, k, R) \in AgVals OBVIOUS
    <3>1. CASE AgSRSet(s, k, R) = {} BY <3>1 DEF AgSRV, AgVals
    <3>2. CASE AgSRSet(s, k, R) # {}
      <4>1. DOMAIN log[s] = 1..Len(log[s]) /\ Len(log[s]) \in Nat BY PfLogTyping DEF AgInv
      <4>2. AgSRSet(s, k, R) \subseteq 1..Len(log[s]) BY <4>1 DEF AgSRSet
      <4>3. IsFiniteSet(AgSRSet(s, k, R)) BY <4>1, <4>2, PfFinBasic
      <4>4. AgMax(AgSRSet(s, k, R)) \in AgSRSet(s, k, R) BY <3>2, <4>2, <4>3, PfAgMaxProp
      <4>5. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => \A kk \in DOMAIN log[s][i].data : log[s][i].data[kk] \in AgVals
        BY PfLogTyping DEF AgInv
      <4> QED BY <3>2, <4>4, <4>5 DEF AgSRV, AgSRSet
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <1>4 DEF AgSRec
<1>9. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY DEF AgInv, AgTypeOK
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>1, <1>9
<1>N. /\ txnSnapshots'[s][tid] = NR
      /\ txnSnapshots'[s][tid].ts = R /\ txnSnapshots'[s][tid].active = TRUE
      /\ txnSnapshots'[s][tid].committed = FALSE /\ txnSnapshots'[s][tid].aborted = FALSE
      /\ txnSnapshots'[s][tid].prepared = FALSE /\ txnSnapshots'[s][tid].prepareTs = 0
      /\ txnSnapshots'[s][tid].writeSet = {}
      /\ txnSnapshots'[s][tid].data = [k \in Keys |-> AgSRV(s, k, R)]
  BY <1>1, <1>7, <1>9
<1>L. \A i \in DOMAIN log[s] : log[s][i].tid # tid BY <1>1
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2) => AgStarted(s2, t2)'
  BY <1>T, <1>N, <1>6 DEF AgStarted
<1>Fp. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].prepared => (s2 # s \/ t2 # tid)
  BY <1>N
<1>Fq. ASSUME NEW s2 \in Shard, NEW t2 \in TxId PROVE txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. txnSnapshots[s][tid].committed \in BOOLEAN BY <1>9 DEF AgInitRec, AgSRec
    <3> QED BY <2>1, <3>1, <1>N, <1>1
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>shardOps0. shardOps[s][tid] = <<>> BY <1>5, <1>1 DEF AgInv, AgO1
<1>G. \A rp \in Seq(PfPT), t2 \in TxId : /\ (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2))
                                        /\ (AgAllPrep(rp, t2) => AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2))
  <2> SUFFICES ASSUME NEW rp \in Seq(PfPT), NEW t2 \in TxId
               PROVE /\ (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2))
                     /\ (AgAllPrep(rp, t2) => AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2))
    OBVIOUS
  <2>1. AgShardsOf(rp) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. CASE t2 = tid /\ s \in AgShardsOf(rp)
    <3>1. ~AgAllPrep(rp, t2) BY <2>2, <1>6 DEF AgAllPrep
    <3>2. ~AgAllPrep(rp, t2)' BY <2>2, <1>N DEF AgAllPrep
    <3> QED BY <3>1, <3>2
  <2>3. CASE ~(t2 = tid /\ s \in AgShardsOf(rp))
    <3>1. \A p \in AgShardsOf(rp) : txnSnapshots'[p][t2] = txnSnapshots[p][t2] BY <2>1, <2>3, <1>T
    <3>2. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp)}
      BY <3>1
    <3> QED BY <3>1, <3>2 DEF AgAllPrep, AgTwoPCTs, AgStarted
  <2> QED BY <2>2, <2>3
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>1, <1>7, <1>8, <1>9
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    <3> SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId, AgStarted(s2, t2)' PROVE txnSnapshots'[s2][t2] \in AgSRec
      OBVIOUS
    <3>1. CASE s2 = s /\ t2 = tid BY <3>1, <1>N, <1>8
    <3>2. CASE ~(s2 = s /\ t2 = tid) BY <3>2, <1>T DEF AgInv, AgTypeOK, AgStarted
    <3> QED BY <3>1, <3>2
  <2>3. shardTxns' \in [Shard -> SUBSET TxId] BY <1>1 DEF AgInv, AgTypeOK
  <2>4. coordInfo' \in [Shard -> [TxId -> AgCInfo]] BY <1>1, <1>4 DEF AgInv, AgTypeOK, AgCInfo
  <2>5. txnStatus' \in [Shard -> [TxId -> AgStatus]] BY <1>1 DEF AgInv, AgTypeOK, AgStatus
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1'
  <2>1. \A s2 \in Shard : shardTxns'[s2] = IF s2 = s THEN shardTxns[s] \cup {tid} ELSE shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, <1>T, <1>N DEF AgInv, AgS1
<1>cAgS2. AgS2'
  <2>1. \A s2 \in Shard : shardTxns'[s2] = IF s2 = s THEN shardTxns[s] \cup {tid} ELSE shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, PfFinBasic DEF AgInv, AgS2
<1>cAgS3. AgS3' BY <1>T, <1>N DEF AgInv, AgS3
<1>cAgS4. AgS4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE txnSnapshots'[s2][log'[s2][i].tid].committed
    BY DEF AgS4
  <2>1. log'[s2] = log[s2] /\ log[s2][i].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2> QED BY <2>1, <1>Fq DEF AgInv, AgS4
<1>cAgS5. AgS5' BY <1>Fq, <1>U DEF AgInv, AgS5
<1>cAgS7. AgS7' BY <1>T, <1>Fp, <1>U DEF AgInv, AgS7, AgStarted
<1>cAgS8. AgS8'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE log'[s2][i].ts > txnSnapshots'[s2][log'[s2][i].tid].ts
    BY DEF AgS8
  <2>1. log'[s2] = log[s2] /\ log[s2][i].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. s2 # s \/ log[s2][i].tid # tid BY <1>L, <2>1
  <2> QED BY <2>1, <2>2, <1>T DEF AgInv, AgS8
<1>cAgS9. AgS9' BY <1>T, <1>Fp DEF AgInv, AgS9, AgStarted
<1>cAgS10. AgS10'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (/\ DOMAIN log[s2][i].data = txnSnapshots[s2][log[s2][i].tid].writeSet
                      /\ \A k \in DOMAIN log[s2][i].data : log[s2][i].data[k] = log[s2][i].tid)'
    BY DEF AgS10
  <2>1. log'[s2] = log[s2] /\ log[s2][i].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. s2 # s \/ log[s2][i].tid # tid BY <1>L, <2>1
  <2> QED BY <2>1, <2>2, <1>T DEF AgInv, AgS10
<1>cAgS11. AgS11' BY <1>T, <1>N DEF AgInv, AgS11, AgStarted
<1>cAgS12. AgS12' BY <1>T, <1>N DEF AgInv, AgS12
<1>cAgS13. AgS13' BY <1>T, <1>N, <1>U DEF AgInv, AgS13
<1>cAgS14. AgS14'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW k \in Keys, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      i < j, AgIsCE(log'[s2][i]), k \in DOMAIN log'[s2][i].data,
                      AgIsCE(log'[s2][j]), k \in DOMAIN log'[s2][j].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][log'[s2][j].tid].ts
    BY DEF AgS14
  <2>1. log'[s2] = log[s2] /\ log[s2][j].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. s2 # s \/ log[s2][j].tid # tid BY <1>L, <2>1
  <2> QED BY <2>1, <2>2, <1>T DEF AgInv, AgS14
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW k \in Keys,
                      txnSnapshots'[s2][t].active, k \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, k)'
               PROVE (txnSnapshots[s2][t].data[k] = AgSRV(s2, k, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>1. CASE s2 = s /\ t = tid
    <3>1. AgSRV(s, k, txnSnapshots[s][tid].ts)' = AgSRV(s, k, R) BY <1>N, <1>U, PfSRVUnch
    <3> QED BY <2>1, <3>1, <1>N
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <2>2, <1>T
    <3>2. AgTrig(s2, t, k)' = AgTrig(s2, t, k) BY <3>1, <1>U, PfTrigUnch
    <3>3. AgSRV(s2, k, txnSnapshots[s2][t].ts)' = AgSRV(s2, k, txnSnapshots[s2][t].ts) BY <3>1, <1>U, PfSRVUnch
    <3> QED BY <3>1, <3>2, <3>3 DEF AgInv, AgS15
  <2> QED BY <2>1, <2>2
<1>cAgO1. AgO1' BY <1>T, <1>N, <1>U DEF AgInv, AgO1
<1>cAgO3. AgO3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', ~txnSnapshots'[s2][t].aborted
               PROVE txnSnapshots'[s2][t].writeSet = AgWK(shardOps'[s2][t])
    BY DEF AgO3
  <2>1. CASE s2 = s /\ t = tid BY <2>1, <1>N, <1>shardOps0, <1>U DEF AgWK
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>T, <1>U DEF AgInv, AgO3, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgO4. AgO4'
  <2>1. \A s2, k, r2 : AgSRV(s2, k, r2)' = AgSRV(s2, k, r2) BY <1>U, PfSRVUnch
  <2>2. \A s2 \in Shard, t \in TxId : ~txnSnapshots'[s2][t].aborted =>
           \/ shardOps'[s2][t] = <<>>
           \/ /\ ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t]
              /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>T, <1>shardOps0, <1>U
  <2> QED BY <2>1, <2>2, PfO4Frame DEF AgInv
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW k \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = k,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, k \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>1. (s2 # s \/ t # tid) BY <1>shardOps0, <1>U
  <2>2. (s2 # s \/ t2 # tid) BY <1>Fp
  <2> QED BY <2>1, <2>2, <1>T, <1>U DEF AgInv, AgO5
<1>cAgC1. AgC1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE (/\ txnSnapshots[catalog[ops[t][i].key]][t].committed
                      /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                      /\ (ops[t][i].op = "write" => ops[t][i].value = t))'
    BY DEF AgC1
  <2>1. i \in DOMAIN ops[t] BY <1>U
  <2>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
        /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
        /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY <2>1 DEF AgInv, AgC1
  <2>3. catalog[ops[t][i].key] \in Shard BY <2>1 DEF AgInv, AgTypeOK, AgOpT
  <2> QED BY <2>2, <2>3, <1>Fq, <1>U
<1>cAgC2. AgC2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t] : \E i \in DOMAIN ops'[t] : ops'[t][i] = shardOps'[s2][t][j]
    BY DEF AgC2
  <2>1. txnSnapshots[s2][t].committed BY <1>Fq
  <2> QED BY <2>1, <1>U DEF AgInv, AgC2
<1>cAgC3. AgC3'
  <2>1. \A s2, k, r2 : AgSRV(s2, k, r2)' = AgSRV(s2, k, r2) BY <1>U, PfSRVUnch
  <2>2. \A t \in TxId : \A i \in DOMAIN ops[t] :
           txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
    <3> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
      OBVIOUS
    <3>1. txnSnapshots[catalog[ops[t][i].key]][t].committed /\ catalog[ops[t][i].key] \in Shard
      BY DEF AgInv, AgC1, AgTypeOK, AgOpT
    <3>2. catalog[ops[t][i].key] # s \/ t # tid BY <3>1, <1>1
    <3> QED BY <3>1, <3>2, <1>T
  <2> QED BY <2>1, <2>2, <1>U, PfC3Frame DEF AgInv
<1>cAgR3. AgR3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)'
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ s2 \in AgShardsOf(rParticipants[r2][t])
                                         /\ txnSnapshots[s2][t].ts = rTxnReadTs[r2][t])'
    BY DEF AgR3
  <2>1. CASE s2 = s /\ t = tid
    <3>1. s \in AgShardsOf(rParticipants[r][tid]) BY <1>3 DEF AgShardsOf
    <3> QED BY <2>1, <3>1, <1>2, <1>3, <1>N, <1>U DEF AgRtr
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <2>2, <1>T
    <3>2. AgStarted(s2, t) BY <3>1 DEF AgStarted
    <3> QED BY <3>1, <3>2, <1>U DEF AgInv, AgR3, AgRtr
  <2> QED BY <2>1, <2>2
<1>cAgR4. AgR4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].writeSet # {}
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ \E i \in DOMAIN rParticipants[r2][t] :
                                               rParticipants[r2][t][i][1] = s2 /\ "write" \in rParticipants[r2][t][i][2])'
    BY DEF AgR4
  <2>1. ~(s2 = s /\ t = tid) BY <1>N
  <2>2. txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <2>1, <1>T
  <2> QED BY <2>2, <1>U DEF AgInv, AgR4, AgRtr, AgStarted
<1>cAgK1. AgK1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~coordInfo'[s2][t].committing
               PROVE coordCommitVotes'[s2][t] = {} /\ (coordInfo'[s2][t].self => coordInfo'[s2][t].participants = <<s2>>)
    BY DEF AgK1
  <2>0. coordInfo \in [Shard -> [TxId -> AgCInfo]] BY DEF AgInv, AgTypeOK
  <2>1. CASE s2 = s /\ t = tid
    <3>1. ~coordInfo[s][tid].committing BY <1>6 DEF AgInv, AgK2
    <3>2. coordCommitVotes[s][tid] = {} BY <3>1 DEF AgInv, AgK1
    <3> QED BY <2>1, <3>2, <1>1, <2>0, <1>U
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. coordInfo'[s2][t] = coordInfo[s2][t] BY <2>2, <1>1, <2>0
    <3> QED BY <3>1, <1>U DEF AgInv, AgK1
  <2> QED BY <2>1, <2>2
<1>cAgK2. AgK2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, coordInfo'[s2][t].committing
               PROVE (/\ AgStarted(s2, t)
                      /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t]))'
    BY DEF AgK2
  <2>0. coordInfo \in [Shard -> [TxId -> AgCInfo]] BY DEF AgInv, AgTypeOK
  <2>1. ~(s2 = s /\ t = tid) /\ coordInfo'[s2][t] = coordInfo[s2][t] BY <1>1, <2>0
  <2>2. AgStarted(s2, t) /\ \E r2 \in Router : AgRtr(r2, t) /\ rInCommit[r2][t] /\ coordInfo[s2][t].participants = AgPList(rParticipants[r2][t])
    BY <2>1 DEF AgInv, AgK2
  <2> QED BY <2>1, <2>2, <1>Fc, <1>U DEF AgRtr
<1>cAgK3. AgK3'
  <2> SUFFICES ASSUME NEW m \in msgsVoteCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ AgStarted(m.shard, m.tid) /\ txnSnapshots[m.shard][m.tid].prepared
                      /\ m.prepareTs = txnSnapshots[m.shard][m.tid].prepareTs)'
    BY DEF AgK3
  <2>1. m \in msgsVoteCommit /\ m.shard \in Shard /\ m.tid \in TxId /\ AgStarted(m.shard, m.tid)
        /\ txnSnapshots[m.shard][m.tid].prepared /\ m.prepareTs = txnSnapshots[m.shard][m.tid].prepareTs
    BY <1>U DEF AgInv, AgK3
  <2>2. ~(m.shard = s /\ m.tid = tid) BY <2>1, <1>6
  <2> QED BY <2>1, <2>2, <1>T DEF AgStarted
<1>cAgK4. AgK4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW v \in coordCommitVotes'[s2][t]
               PROVE (AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs)'
    BY DEF AgK4
  <2>1. v \in coordCommitVotes[s2][t] BY <1>U
  <2>2. AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs BY <2>1 DEF AgInv, AgK4
  <2>3. v[1] \in Shard BY <2>1 DEF AgInv, AgTypeOK
  <2>4. ~(v[1] = s /\ t = tid) BY <2>2, <1>6
  <2> QED BY <2>2, <2>3, <2>4, <1>T DEF AgStarted
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>Fpp. \A s2 \in Shard : \A i \in DOMAIN log[s2] : txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
  BY <1>T, <1>L, PfLogTyping DEF AgInv
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId /\ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <2>1 DEF AgInv, AgK6
  <2>3. rParticipants[r2][u] \in Seq(PfPT) BY <2>1 DEF AgInv, AgTypeOK, PfPT
  <2>4. AgAllPrep(rParticipants[r2][u], u) =>
           /\ AgAllPrep(rParticipants[r2][u], u)'
           /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>1, <2>3, <1>G, <1>U
  <2>5. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <2>1, <1>Fpp
  <2> QED BY <2>1, <2>2, <2>4, <2>5, <1>U DEF AgRtr
<1>Frm. AgS6' /\ AgO2' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR5'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS2, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgR3, <1>cAgR4, <1>cAgK1, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSRead == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys, NEW v \in TxId \cup {NoValue}, ShardTxnRead(s, tid, k, v)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ log' = log /\ shardTxns' = shardTxns /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnRead, Storage!TransactionRead, varsRouter
<1>0. IgnorePrepareBlocking = "false" BY SnapshotConfiguration
<1> DEFINE H == shardTxnReqs[s][tid][1]
<1>1. /\ shardTxnReqs[s][tid] # <<>>
      /\ tid \in shardTxns[s]
      /\ Head(shardTxnReqs[s][tid]).op = "read"
      /\ Head(shardTxnReqs[s][tid]).k = k
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Tail(shardTxnReqs[s][tid])]
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = shardOps[s][tid] \o <<rOp(k, v)>>]
      /\ tid \notin Storage(s)!PreparedTransactions(s)
      /\ ~txnSnapshots[s][tid].aborted
      /\ v = Storage(s)!TxnRead(s, tid, k)
      /\ \/ /\ ~Storage(s)!PrepareConflict(s, tid, k) \/ txnSnapshots[s][tid].ignorePrepare \in {"true", "force"}
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
            /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].readSet = @ \cup {k}]
         \/ /\ ~Storage(s)!PrepareConflict(s, tid, k) \/ txnSnapshots[s][tid].ignorePrepare \in {"true", "force"}
            /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "WT_NOTFOUND"]
            /\ txnSnapshots' = txnSnapshots
         \/ /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "WT_PREPARE_CONFLICT"]
      /\ txnStatus'[s][tid] # "WT_PREPARE_CONFLICT"
  BY DEF ShardTxnRead, Storage!TransactionRead, Storage!TransactionPostOpStatus,
         Storage!STATUS_OK, Storage!STATUS_NOTFOUND, Storage!STATUS_PREPARE_CONFLICT
<1>2. /\ txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec
      /\ ~txnSnapshots[s][tid].prepared /\ ~txnSnapshots[s][tid].committed
  BY <1>1 DEF AgInv, AgS1, AgS3, AgTypeOK, AgStarted, Storage!PreparedTransactions, Storage!ActiveTransactions
<1>3. txnSnapshots[s][tid].ignorePrepare = "false" BY <1>2 DEF AgSRec
<1>4. txnStatus \in [Shard -> [TxId -> AgStatus]] BY DEF AgInv, AgTypeOK
<1>5. /\ ~Storage(s)!PrepareConflict(s, tid, k)
      /\ \/ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].readSet = @ \cup {k}]
         \/ txnSnapshots' = txnSnapshots
      /\ txnStatus' \in [Shard -> [TxId -> AgStatus]]
  <2>1. ~(txnStatus' = [txnStatus EXCEPT ![s][tid] = "WT_PREPARE_CONFLICT"]) BY <1>1, <1>4
  <2> QED BY <1>1, <1>3, <1>4, <2>1 DEF AgStatus
<1>6. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, H) BY <1>1 DEF AgInv, AgR5
<1>7. H \in AgReqRW /\ catalog[k] = s BY <1>1, <1>6 DEF AgReqOK, AgReqCC
<1>8. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY DEF AgInv, AgTypeOK
<1>9. Tail(shardTxnReqs[s][tid]) = <<>> BY <1>1, <1>8 DEF AgReqSeqs
<1>10. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY DEF AgInv, AgTypeOK
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>5, <1>10
<1>N. /\ txnSnapshots'[s][tid] \in AgSRec
      /\ txnSnapshots'[s][tid].active = txnSnapshots[s][tid].active
      /\ txnSnapshots'[s][tid].committed = txnSnapshots[s][tid].committed
      /\ txnSnapshots'[s][tid].aborted = txnSnapshots[s][tid].aborted
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
      /\ txnSnapshots'[s][tid].prepared = txnSnapshots[s][tid].prepared
      /\ txnSnapshots'[s][tid].prepareTs = txnSnapshots[s][tid].prepareTs
  <2>1. CASE txnSnapshots' = txnSnapshots BY <2>1, <1>2
  <2>2. CASE txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].readSet = @ \cup {k}]
    <3>1. txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !.readSet = @ \cup {k}] BY <2>2, <1>10
    <3> QED BY <3>1, <1>2 DEF AgSRec
  <2> QED BY <1>5, <2>1, <2>2
<1>F. ASSUME NEW s2 \in Shard, NEW t2 \in TxId
      PROVE /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
            /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
            /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
            /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
            /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
            /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>N
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' <=> AgStarted(s2, t2) BY <1>F DEF AgStarted
<1>G. \A rp \in Seq(PfPT), t2 \in TxId : /\ (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2))
                                        /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
  <2> SUFFICES ASSUME NEW rp \in Seq(PfPT), NEW t2 \in TxId
               PROVE (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2)) /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
    OBVIOUS
  <2>1. AgShardsOf(rp) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp)}
    BY <2>1, <1>F
  <2> QED BY <2>1, <2>2, <1>F, <1>Fc DEF AgAllPrep, AgTwoPCTs
<1> DEFINE OS == shardOps[s][tid]
<1> DEFINE n == Len(OS)
<1>H0. OS \in Seq(AgOpT) BY DEF AgInv, AgTypeOK
<1>H1. rOp(k, v) = [op |-> "read", key |-> k, value |-> v] /\ rOp(k, v) \in AgOpT BY DEF rOp, CC!r, AgOpT, AgVals
<1>H2. /\ shardOps'[s][tid] = OS \o <<rOp(k, v)>>
       /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2]
  BY <1>1 DEF AgInv, AgTypeOK
<1>H3. /\ shardOps'[s][tid] \in Seq(AgOpT)
       /\ Len(shardOps'[s][tid]) = n + 1
       /\ \A j \in 1..n : shardOps'[s][tid][j] = OS[j]
       /\ shardOps'[s][tid][n+1] = rOp(k, v)
       /\ DOMAIN shardOps'[s][tid] = 1..(n+1)
  BY <1>H0, <1>H1, <1>H2
<1>R1. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
  BY <1>1, <1>8
<1>R2. shardTxnReqs'[s][tid] = <<>> BY <1>1, <1>8, <1>9
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]]
    <3>1. CASE txnSnapshots' = txnSnapshots BY <3>1, <1>10
    <3>2. CASE txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].readSet = @ \cup {k}] BY <3>2, <1>10, <1>N
    <3> QED BY <3>1, <3>2, <1>5
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>T, <1>N, <1>Fc DEF AgInv, AgTypeOK
  <2>3a. shardOps' = [shardOps EXCEPT ![s][tid] = OS \o <<rOp(k, v)>>] BY <1>1
  <2>3b. shardOps \in [Shard -> [TxId -> Seq(AgOpT)]] BY DEF AgInv, AgTypeOK
  <2>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]] BY <2>3a, <2>3b, <1>H3
  <2>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1, <1>8, <1>9 DEF AgReqSeqs
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>5, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1' BY <1>F, <1>U DEF AgInv, AgS1
<1>cAgS3. AgS3' BY <1>F DEF AgInv, AgS3
<1>cAgS4. AgS4' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS4
<1>cAgS5. AgS5' BY <1>F, <1>U DEF AgInv, AgS5
<1>cAgS7. AgS7' BY <1>F, <1>Fc, <1>U DEF AgInv, AgS7
<1>cAgS8. AgS8' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS8
<1>cAgS9. AgS9' BY <1>F, <1>Fc DEF AgInv, AgS9
<1>cAgS10. AgS10' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS10
<1>cAgS11. AgS11' BY <1>F, <1>Fc DEF AgInv, AgS11
<1>cAgS12. AgS12' BY <1>F DEF AgInv, AgS12
<1>cAgS13. AgS13' BY <1>F, <1>U DEF AgInv, AgS13
<1>cAgS14. AgS14' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS14
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, kk)'
               PROVE (txnSnapshots[s2][t].data[kk] = AgSRV(s2, kk, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>1. /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
        /\ txnSnapshots'[s2][t].writeSet = txnSnapshots[s2][t].writeSet
        /\ txnSnapshots'[s2][t].data = txnSnapshots[s2][t].data
        /\ txnSnapshots'[s2][t].active = txnSnapshots[s2][t].active
    BY <1>F
  <2>2. AgTrig(s2, t, kk)' = AgTrig(s2, t, kk) BY <2>1, <1>U, PfTrigUnch
  <2>3. AgSRV(s2, kk, txnSnapshots[s2][t].ts)' = AgSRV(s2, kk, txnSnapshots[s2][t].ts) BY <2>1, <1>U, PfSRVUnch
  <2> QED BY <2>1, <2>2, <2>3 DEF AgInv, AgS15
<1>cAgO1. AgO1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].active, ~txnSnapshots'[s2][t].committed
               PROVE shardOps'[s2][t] = <<>>
    BY DEF AgO1
  <2>1. ~(s2 = s /\ t = tid) BY <1>F, <1>2
  <2> QED BY <2>1, <1>F, <1>H2 DEF AgInv, AgO1
<1>cAgO2. AgO2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW i \in DOMAIN shardOps'[s2][t]
               PROVE catalog'[shardOps'[s2][t][i].key] = s2 /\ (shardOps'[s2][t][i].op = "write" => shardOps'[s2][t][i].value = t)
    BY DEF AgO2
  <2>1. CASE s2 = s /\ t = tid
    <3>1. CASE i \in 1..n
      <4>1. shardOps'[s][tid][i] = OS[i] /\ i \in DOMAIN OS BY <3>1, <1>H3, <1>H0
      <4>2. catalog[OS[i].key] = s /\ (OS[i].op = "write" => OS[i].value = tid) BY <4>1 DEF AgInv, AgO2
      <4> QED BY <2>1, <4>1, <4>2, <1>U
    <3>2. CASE i = n + 1 BY <2>1, <3>2, <1>H3, <1>H1, <1>7, <1>U
    <3> QED BY <2>1, <3>1, <3>2, <1>H3, <1>H0
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>H2, <1>U DEF AgInv, AgO2
  <2> QED BY <2>1, <2>2
<1>cAgO3. AgO3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', ~txnSnapshots'[s2][t].aborted
               PROVE txnSnapshots'[s2][t].writeSet = AgWK(shardOps'[s2][t])
    BY DEF AgO3
  <2>1. CASE s2 = s /\ t = tid
    <3>1. txnSnapshots[s][tid].writeSet = AgWK(OS) BY <1>2, <1>1 DEF AgInv, AgO3, AgStarted
    <3>2. AgWK(shardOps'[s][tid]) = AgWK(OS)
      <4>1. {j \in DOMAIN shardOps'[s][tid] : shardOps'[s][tid][j].op = "write"} = {j \in DOMAIN OS : OS[j].op = "write"}
        BY <1>H3, <1>H1, <1>H0
      <4> QED BY <4>1, <1>H3, <1>H0 DEF AgWK
    <3> QED BY <2>1, <3>1, <3>2, <1>N
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>T, <1>H2 DEF AgInv, AgO3, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgO4. AgO4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].aborted
               PROVE (\A i \in DOMAIN shardOps[s2][t] :
                        shardOps[s2][t][i].op = "read" =>
                          shardOps[s2][t][i].value =
                            IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                            THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
    BY DEF AgO4
  <2>0. \A s3, k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>U, PfSRVUnch
  <2>1. CASE ~(s2 = s /\ t = tid)
    <3>1. ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t] /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
      BY <2>1, <1>H2, <1>F
    <3> QED BY <3>1, <2>0, PfO4One DEF AgInv
  <2>2. CASE s2 = s /\ t = tid
    <3> SUFFICES ASSUME NEW i \in DOMAIN shardOps'[s][tid], shardOps'[s][tid][i].op = "read"
                 PROVE shardOps'[s][tid][i].value =
                          IF \E j \in 1..(i-1) : shardOps'[s][tid][j].op = "write" /\ shardOps'[s][tid][j].key = shardOps'[s][tid][i].key
                          THEN tid ELSE AgSRV(s, shardOps'[s][tid][i].key, txnSnapshots'[s][tid].ts)
      BY <2>2, <2>0, <1>N
    <3>1. CASE i \in 1..n
      <4>1. OS[i].op = "read" /\ shardOps'[s][tid][i] = OS[i] BY <3>1, <1>H3
      <4>2. \A j \in 1..(i-1) : shardOps'[s][tid][j] = OS[j] BY <3>1, <1>H3, <1>H0
      <4>3. OS[i].value = IF \E j \in 1..(i-1) : OS[j].op = "write" /\ OS[j].key = OS[i].key
                          THEN tid ELSE AgSRV(s, OS[i].key, txnSnapshots[s][tid].ts)
        BY <3>1, <4>1, <1>1, <1>H0 DEF AgInv, AgO4
      <4> QED BY <4>1, <4>2, <4>3, <1>N
    <3>2. CASE i = n + 1
      <4>1. shardOps'[s][tid][i] = [op |-> "read", key |-> k, value |-> v] BY <3>2, <1>H3, <1>H1
      <4>2. \A j \in 1..(i-1) : shardOps'[s][tid][j] = OS[j] BY <3>2, <1>H3, <1>H0
      <4>3. v = IF AgTrig(s, tid, k) THEN AgSRV(s, k, txnSnapshots[s][tid].ts) ELSE txnSnapshots[s][tid].data[k]
        BY <1>1, PfTxnReadEq
      <4>4. txnSnapshots[s][tid].writeSet = AgWK(OS) BY <1>2, <1>1 DEF AgInv, AgO3, AgStarted
      <4>5. (\E j \in 1..n : OS[j].op = "write" /\ OS[j].key = k) <=> k \in txnSnapshots[s][tid].writeSet
        BY <4>4, <1>H0 DEF AgWK
      <4>6. (\E j \in 1..(i-1) : shardOps'[s][tid][j].op = "write" /\ shardOps'[s][tid][j].key = k)
              <=> k \in txnSnapshots[s][tid].writeSet
        BY <3>2, <4>2, <4>5, <1>H0
      <4>7. v = IF k \in txnSnapshots[s][tid].writeSet THEN tid ELSE AgSRV(s, k, txnSnapshots[s][tid].ts)
        <5>1. CASE k \in txnSnapshots[s][tid].writeSet
          <6>1. ~AgTrig(s, tid, k) BY <5>1 DEF AgTrig
          <6>2. txnSnapshots[s][tid].data[k] = tid BY <5>1, <1>2 DEF AgInv, AgS11, AgStarted
          <6> QED BY <4>3, <5>1, <6>1, <6>2
        <5>2. CASE k \notin txnSnapshots[s][tid].writeSet
          <6>1. ~AgTrig(s, tid, k) => txnSnapshots[s][tid].data[k] = AgSRV(s, k, txnSnapshots[s][tid].ts)
            BY <5>2, <1>2 DEF AgInv, AgS15
          <6> QED BY <4>3, <5>2, <6>1
        <5> QED BY <5>1, <5>2
      <4>8. shardOps'[s][tid][i].value = v /\ shardOps'[s][tid][i].key = k BY <4>1
      <4> QED BY <4>6, <4>7, <4>8, <1>N
    <3> QED BY <3>1, <3>2, <1>H3, <1>H0
  <2> QED BY <2>1, <2>2
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>1. CASE s2 = s /\ t = tid
    <3>1. PICK i \in DOMAIN shardOps'[s][tid] : shardOps'[s][tid][i].op = "read" /\ shardOps'[s][tid][i].key = kk BY <2>1
    <3>2. CASE i \in 1..n
      <4>1. shardOps'[s][tid][i] = OS[i] /\ i \in DOMAIN OS BY <3>2, <1>H3, <1>H0
      <4>2. \E i2 \in DOMAIN shardOps[s][tid] : shardOps[s][tid][i2].op = "read" /\ shardOps[s][tid][i2].key = kk
        BY <3>1, <4>1
      <4>3. txnSnapshots[s][t2].active /\ txnSnapshots[s][t2].prepared /\ kk \in txnSnapshots[s][t2].writeSet
        BY <2>1, <1>F
      <4>4. txnSnapshots[s][t2].prepareTs > txnSnapshots[s][tid].ts BY <2>1, <4>2, <4>3 DEF AgInv, AgO5
      <4> QED BY <2>1, <4>4, <1>F
    <3>3. CASE i = n + 1
      <4>1. kk = k BY <3>1, <3>3, <1>H3, <1>H1
      <4>2. ~Storage(s)!PrepareConflict(s, tid, k) BY <1>5
      <4>3. txnSnapshots[s][t2].active /\ txnSnapshots[s][t2].prepared /\ k \in txnSnapshots[s][t2].writeSet
        BY <2>1, <4>1, <1>F
      <4>4. txnSnapshots[s][t2] \in AgSRec BY <4>3 DEF AgInv, AgTypeOK, AgStarted
      <4>5. ~(txnSnapshots[s][t2].prepareTs <= txnSnapshots[s][tid].ts)
        BY <2>1, <4>2, <4>3 DEF Storage!PrepareConflict, Storage!ActiveTransactions, Storage!SnapshotUpdatedKeys
      <4> QED BY <2>1, <4>4, <4>5, <1>2, <1>F DEF AgSRec
    <3> QED BY <3>1, <3>2, <3>3, <1>H3, <1>H0
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>H2, <1>F DEF AgInv, AgO5
  <2> QED BY <2>1, <2>2
<1>cAgC1. AgC1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE (/\ txnSnapshots[catalog[ops[t][i].key]][t].committed
                      /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                      /\ (ops[t][i].op = "write" => ops[t][i].value = t))'
    BY DEF AgC1
  <2>1. i \in DOMAIN ops[t] BY <1>U
  <2>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
        /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
        /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY <2>1 DEF AgInv, AgC1
  <2>3. catalog[ops[t][i].key] \in Shard BY <2>1 DEF AgInv, AgTypeOK, AgOpT
  <2>4. catalog[ops[t][i].key] # s \/ t # tid BY <2>2, <1>2
  <2> QED BY <2>2, <2>3, <2>4, <1>F, <1>H2, <1>U
<1>cAgC2. AgC2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t] : \E i \in DOMAIN ops'[t] : ops'[t][i] = shardOps'[s2][t][j]
    BY DEF AgC2
  <2>1. txnSnapshots[s2][t].committed /\ (s2 # s \/ t # tid) BY <1>F, <1>2
  <2> QED BY <2>1, <1>H2, <1>U DEF AgInv, AgC2
<1>cAgC3. AgC3'
  <2>1. \A s3, k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>U, PfSRVUnch
  <2>2. \A t \in TxId : \A i \in DOMAIN ops[t] :
           txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
    <3> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
      OBVIOUS
    <3>1. catalog[ops[t][i].key] \in Shard BY DEF AgInv, AgTypeOK, AgOpT
    <3> QED BY <3>1, <1>F
  <2> QED BY <2>1, <2>2, <1>U, PfC3Frame DEF AgInv
<1>cAgR3. AgR3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR3, AgRtr
<1>cAgR4. AgR4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR4, AgRtr
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. (s2 # s \/ t # tid) /\ shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>R1, <1>R2
  <2> QED BY <2>1, <1>U DEF AgInv, AgR5, AgRtr, AgReqOK
<1>cAgK2. AgK2' BY <1>Fc, <1>U DEF AgInv, AgK2, AgRtr
<1>cAgK3. AgK3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK3
<1>cAgK4. AgK4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK4, AgTypeOK
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>Fb. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared BY <1>F
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId /\ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <2>1 DEF AgInv, AgK6
  <2>3. rParticipants[r2][u] \in Seq(PfPT) BY <2>1 DEF AgInv, AgTypeOK, PfPT
  <2>4. AgAllPrep(rParticipants[r2][u], u) =>
           /\ AgAllPrep(rParticipants[r2][u], u)'
           /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>1, <2>3, <1>G, <1>U
  <2>5. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <2>1, <1>Fb
  <2> QED BY <2>1, <2>2, <2>4, <2>5, <1>U DEF AgRtr
<1>Frm. AgS2' /\ AgS6' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgK1'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO2, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSWrite == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, NEW k \in Keys, ShardTxnWrite(s, tid, k)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ log' = log /\ shardTxns' = shardTxns /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnWrite, Storage!TransactionWrite, varsRouter
<1>0. IgnoreWriteConflicts = "false" BY SnapshotConfiguration
<1> DEFINE H == shardTxnReqs[s][tid][1]
<1> DEFINE WCE == Storage(s)!WriteConflictExists(s, tid, k)
<1> DEFINE BrA == /\ ~WCE
                  /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].writeSet = @ \cup {k}, ![s][tid].data[k] = tid]
                  /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
<1> DEFINE BrB == /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].aborted = TRUE]
                  /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "WT_ROLLBACK"]
<1>1. /\ tid \in shardTxns[s]
      /\ shardTxnReqs[s][tid] # <<>>
      /\ Head(shardTxnReqs[s][tid]).op = "write"
      /\ Head(shardTxnReqs[s][tid]).k = k
      /\ shardOps' = [shardOps EXCEPT ![s][tid] = Append(shardOps[s][tid], wOp(k, tid))]
      /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = Tail(shardTxnReqs[s][tid])]
      /\ tid \notin Storage(s)!PreparedTransactions(s)
      /\ ~txnSnapshots[s][tid].aborted
      /\ BrA \/ BrB
  BY <1>0 DEF ShardTxnWrite, Storage!TransactionWrite, Storage!STATUS_OK, Storage!STATUS_ROLLBACK
<1>2. /\ txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec
      /\ ~txnSnapshots[s][tid].prepared /\ ~txnSnapshots[s][tid].committed
  BY <1>1 DEF AgInv, AgS1, AgS3, AgTypeOK, AgStarted, Storage!PreparedTransactions, Storage!ActiveTransactions
<1>6. PICK r \in Router : AgRtr(r, tid) /\ AgReqOK(s, tid, r, H) BY <1>1 DEF AgInv, AgR5
<1>7. /\ H \in AgReqRW /\ catalog[k] = s
      /\ \E j \in DOMAIN rParticipants[r][tid] : rParticipants[r][tid][j][1] = s /\ "write" \in rParticipants[r][tid][j][2]
  BY <1>1, <1>6 DEF AgReqOK, AgReqCC
<1>8. shardTxnReqs \in [Shard -> [TxId -> AgReqSeqs]] BY DEF AgInv, AgTypeOK
<1>9. Tail(shardTxnReqs[s][tid]) = <<>> BY <1>1, <1>8 DEF AgReqSeqs
<1>10. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY DEF AgInv, AgTypeOK
<1>11. txnStatus \in [Shard -> [TxId -> AgStatus]] BY DEF AgInv, AgTypeOK
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>1, <1>10
<1> DEFINE OR == txnSnapshots[s][tid]
<1>NA. BrA => /\ txnSnapshots'[s][tid] \in AgSRec
              /\ txnSnapshots'[s][tid].active = OR.active /\ txnSnapshots'[s][tid].committed = OR.committed
              /\ txnSnapshots'[s][tid].aborted = OR.aborted /\ txnSnapshots'[s][tid].ts = OR.ts
              /\ txnSnapshots'[s][tid].prepared = OR.prepared /\ txnSnapshots'[s][tid].prepareTs = OR.prepareTs
              /\ txnSnapshots'[s][tid].writeSet = OR.writeSet \cup {k}
              /\ txnSnapshots'[s][tid].data = [OR.data EXCEPT ![k] = tid]
  <2> SUFFICES ASSUME BrA PROVE txnSnapshots'[s][tid] = [OR EXCEPT !.writeSet = OR.writeSet \cup {k}, !.data = [OR.data EXCEPT ![k] = tid]]
    BY <1>2 DEF AgSRec, AgVals
  <2> QED BY <1>10
<1>NB. BrB => /\ txnSnapshots'[s][tid] \in AgSRec
              /\ txnSnapshots'[s][tid].active = OR.active /\ txnSnapshots'[s][tid].committed = OR.committed
              /\ txnSnapshots'[s][tid].aborted = TRUE /\ txnSnapshots'[s][tid].ts = OR.ts
              /\ txnSnapshots'[s][tid].prepared = OR.prepared /\ txnSnapshots'[s][tid].prepareTs = OR.prepareTs
              /\ txnSnapshots'[s][tid].writeSet = OR.writeSet
              /\ txnSnapshots'[s][tid].data = OR.data
  <2> SUFFICES ASSUME BrB PROVE txnSnapshots'[s][tid] = [OR EXCEPT !.aborted = TRUE]
    BY <1>2 DEF AgSRec
  <2> QED BY <1>10
<1>F. ASSUME NEW s2 \in Shard, NEW t2 \in TxId
      PROVE /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
            /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
            /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>1, <1>NA, <1>NB
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' <=> AgStarted(s2, t2)
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId PROVE AgStarted(s2, t2)' <=> AgStarted(s2, t2) OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>2, <1>F DEF AgStarted
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T DEF AgStarted
  <2> QED BY <2>1, <2>2
<1>G. \A rp \in Seq(PfPT), t2 \in TxId : /\ (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2))
                                        /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
  <2> SUFFICES ASSUME NEW rp \in Seq(PfPT), NEW t2 \in TxId
               PROVE (AgAllPrep(rp, t2)' <=> AgAllPrep(rp, t2)) /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
    OBVIOUS
  <2>1. AgShardsOf(rp) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp)}
    BY <2>1, <1>F
  <2> QED BY <2>1, <2>2, <1>F, <1>Fc DEF AgAllPrep, AgTwoPCTs
<1>W1. BrA => \A t2 \in TxId \ {tid} : ~(txnSnapshots[s][t2].active /\ k \in txnSnapshots[s][t2].writeSet)
  BY <1>2 DEF Storage!WriteConflictExists, Storage!ActiveTransactions
<1>W2. BrA => \A ind \in DOMAIN log[s] : AgIsCE(log[s][ind]) /\ k \in DOMAIN log[s][ind].data => log[s][ind].ts <= OR.ts
  <2> SUFFICES ASSUME BrA, NEW ind \in DOMAIN log[s], AgIsCE(log[s][ind]), k \in DOMAIN log[s][ind].data
               PROVE log[s][ind].ts <= OR.ts
    OBVIOUS
  <2>1. log[s][ind].tid \in TxId /\ log[s][ind].ts \in Nat BY PfLogTyping DEF AgInv
  <2>2. txnSnapshots[s][log[s][ind].tid].committed BY DEF AgInv, AgS4
  <2>3. log[s][ind].tid # tid BY <2>2, <1>2
  <2>4. ~(log[s][ind].ts > OR.ts) BY <2>1, <2>3 DEF Storage!WriteConflictExists, AgIsCE
  <2> QED BY <2>1, <2>4, <1>2 DEF AgSRec
<1> DEFINE OS == shardOps[s][tid]
<1> DEFINE n == Len(OS)
<1>H0. OS \in Seq(AgOpT) BY DEF AgInv, AgTypeOK
<1>H1. wOp(k, tid) = [op |-> "write", key |-> k, value |-> tid] /\ wOp(k, tid) \in AgOpT BY DEF wOp, CC!w, AgOpT, AgVals
<1>H2. /\ shardOps'[s][tid] = Append(OS, wOp(k, tid))
       /\ \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardOps'[s2][t2] = shardOps[s2][t2]
  BY <1>1 DEF AgInv, AgTypeOK
<1>H3. /\ shardOps'[s][tid] \in Seq(AgOpT)
       /\ Len(shardOps'[s][tid]) = n + 1
       /\ \A j \in 1..n : shardOps'[s][tid][j] = OS[j]
       /\ shardOps'[s][tid][n+1] = wOp(k, tid)
       /\ DOMAIN shardOps'[s][tid] = 1..(n+1)
       /\ n \in Nat /\ DOMAIN OS = 1..n
  BY <1>H0, <1>H1, <1>H2
<1>R1. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
  BY <1>1, <1>8
<1>R2. shardTxnReqs'[s][tid] = <<>> BY <1>1, <1>8, <1>9
<1>WS. OR.writeSet = AgWK(OS) BY <1>2, <1>1 DEF AgInv, AgO3, AgStarted
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>1, <1>10, <1>NA, <1>NB
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>T, <1>NA, <1>NB, <1>1, <1>Fc DEF AgInv, AgTypeOK
  <2>3a. shardOps' = [shardOps EXCEPT ![s][tid] = Append(OS, wOp(k, tid))] BY <1>1
  <2>3b. shardOps \in [Shard -> [TxId -> Seq(AgOpT)]] BY DEF AgInv, AgTypeOK
  <2>3. shardOps' \in [Shard -> [TxId -> Seq(AgOpT)]] BY <2>3a, <2>3b, <1>H3
  <2>4. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1, <1>8, <1>9 DEF AgReqSeqs
  <2>5. txnStatus' \in [Shard -> [TxId -> AgStatus]] BY <1>1, <1>11 DEF AgStatus
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1' BY <1>F, <1>U DEF AgInv, AgS1
<1>cAgS3. AgS3' BY <1>F, <1>T, <1>2 DEF AgInv, AgS3
<1>cAgS4. AgS4' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS4
<1>cAgS5. AgS5' BY <1>F, <1>U DEF AgInv, AgS5
<1>cAgS7. AgS7' BY <1>F, <1>Fc, <1>U DEF AgInv, AgS7
<1>cAgS8. AgS8' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS8
<1>cAgS9. AgS9' BY <1>F, <1>Fc DEF AgInv, AgS9
<1>cAgS10. AgS10'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (/\ DOMAIN log[s2][i].data = txnSnapshots[s2][log[s2][i].tid].writeSet
                      /\ \A kk \in DOMAIN log[s2][i].data : log[s2][i].data[kk] = log[s2][i].tid)'
    BY DEF AgS10
  <2>1. log'[s2] = log[s2] /\ log[s2][i].tid \in TxId BY <1>U, PfLogTyping DEF AgInv
  <2>2. txnSnapshots[s2][log[s2][i].tid].committed BY <2>1 DEF AgInv, AgS4
  <2>3. s2 # s \/ log[s2][i].tid # tid BY <2>2, <1>2
  <2> QED BY <2>1, <2>3, <1>T DEF AgInv, AgS10
<1>cAgS11. AgS11'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', NEW kk \in txnSnapshots'[s2][t].writeSet
               PROVE txnSnapshots'[s2][t].data[kk] = t
    BY DEF AgS11
  <2>1. CASE s2 = s /\ t = tid
    <3>1. CASE BrA
      <4>1. OR.data \in [Keys -> AgVals] /\ OR.writeSet \subseteq Keys /\ k \in Keys BY <1>2 DEF AgSRec
      <4> QED BY <2>1, <3>1, <4>1, <1>NA, <1>2 DEF AgInv, AgS11, AgStarted
    <3>2. CASE BrB BY <2>1, <3>2, <1>NB, <1>2 DEF AgInv, AgS11, AgStarted
    <3> QED BY <3>1, <3>2, <1>1
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>T DEF AgInv, AgS11, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgS12. AgS12'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t1 \in TxId, NEW t2 \in TxId, NEW kk \in Keys,
                      t1 # t2, txnSnapshots'[s2][t1].active, txnSnapshots'[s2][t2].active, kk \in txnSnapshots'[s2][t1].writeSet
               PROVE kk \notin txnSnapshots'[s2][t2].writeSet
    BY DEF AgS12
  <2>1. CASE BrB BY <2>1, <1>T, <1>NB, <1>F DEF AgInv, AgS12
  <2>2. CASE BrA
    <3>1. CASE s2 = s /\ kk = k /\ (t1 = tid \/ t2 = tid) BY <2>2, <3>1, <1>W1, <1>T, <1>F
    <3>2. CASE ~(s2 = s /\ kk = k /\ (t1 = tid \/ t2 = tid)) BY <2>2, <3>2, <1>T, <1>NA, <1>F DEF AgInv, AgS12
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, <1>1
<1>cAgS13. AgS13'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \in txnSnapshots'[s2][t].writeSet,
                      NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i]), kk \in DOMAIN log'[s2][i].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][t].ts
    BY DEF AgS13
  <2>0. log'[s2] = log[s2] BY <1>U
  <2>1. CASE s2 = s /\ t = tid /\ kk = k /\ BrA BY <2>1, <2>0, <1>W2, <1>F
  <2>2. CASE ~(s2 = s /\ t = tid /\ kk = k /\ BrA)
    <3>1. txnSnapshots[s2][t].active /\ kk \in txnSnapshots[s2][t].writeSet BY <2>2, <1>T, <1>NA, <1>NB, <1>1, <1>F
    <3> QED BY <3>1, <2>0, <1>F DEF AgInv, AgS13
  <2> QED BY <2>1, <2>2
<1>cAgS14. AgS14' BY <1>F, <1>U, PfLogTyping DEF AgInv, AgS14
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, kk)'
               PROVE (txnSnapshots[s2][t].data[kk] = AgSRV(s2, kk, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>1. CASE s2 = s /\ t = tid
    <3>1. kk \notin OR.writeSet /\ txnSnapshots'[s][tid].data[kk] = OR.data[kk]
      <4>1. CASE BrA
        <5>1. kk # k BY <2>1, <4>1, <1>NA
        <5>2. OR.data \in [Keys -> AgVals] BY <1>2 DEF AgSRec
        <5> QED BY <2>1, <4>1, <5>1, <5>2, <1>NA
      <4>2. CASE BrB BY <2>1, <4>2, <1>NB
      <4> QED BY <4>1, <4>2, <1>1
    <3>2. txnSnapshots'[s][tid].ts = OR.ts BY <1>F
    <3>3. AgTrig(s, tid, kk)' = AgTrig(s, tid, kk)
      <4>1. (kk \notin txnSnapshots'[s][tid].writeSet) <=> (kk \notin OR.writeSet) BY <2>1, <3>1
      <4> QED BY <4>1, <3>2, <1>U DEF AgTrig
    <3>4. AgSRV(s, kk, txnSnapshots[s][tid].ts)' = AgSRV(s, kk, OR.ts) BY <3>2, <1>U, PfSRVUnch
    <3> QED BY <2>1, <3>1, <3>3, <3>4, <1>2 DEF AgInv, AgS15
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <2>2, <1>T
    <3>2. AgTrig(s2, t, kk)' = AgTrig(s2, t, kk) BY <3>1, <1>U, PfTrigUnch
    <3>3. AgSRV(s2, kk, txnSnapshots[s2][t].ts)' = AgSRV(s2, kk, txnSnapshots[s2][t].ts) BY <3>1, <1>U, PfSRVUnch
    <3> QED BY <3>1, <3>2, <3>3 DEF AgInv, AgS15
  <2> QED BY <2>1, <2>2
<1>cAgO1. AgO1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].active, ~txnSnapshots'[s2][t].committed
               PROVE shardOps'[s2][t] = <<>>
    BY DEF AgO1
  <2>1. ~(s2 = s /\ t = tid) BY <1>F, <1>2
  <2> QED BY <2>1, <1>F, <1>H2 DEF AgInv, AgO1
<1>cAgO2. AgO2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW i \in DOMAIN shardOps'[s2][t]
               PROVE catalog'[shardOps'[s2][t][i].key] = s2 /\ (shardOps'[s2][t][i].op = "write" => shardOps'[s2][t][i].value = t)
    BY DEF AgO2
  <2>1. CASE s2 = s /\ t = tid
    <3>1. CASE i \in 1..n
      <4>1. shardOps'[s][tid][i] = OS[i] /\ i \in DOMAIN OS BY <3>1, <1>H3
      <4>2. catalog[OS[i].key] = s /\ (OS[i].op = "write" => OS[i].value = tid) BY <4>1 DEF AgInv, AgO2
      <4> QED BY <2>1, <4>1, <4>2, <1>U
    <3>2. CASE i = n + 1 BY <2>1, <3>2, <1>H3, <1>H1, <1>7, <1>U
    <3> QED BY <2>1, <3>1, <3>2, <1>H3
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>H2, <1>U DEF AgInv, AgO2
  <2> QED BY <2>1, <2>2
<1>cAgO3. AgO3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', ~txnSnapshots'[s2][t].aborted
               PROVE txnSnapshots'[s2][t].writeSet = AgWK(shardOps'[s2][t])
    BY DEF AgO3
  <2>1. CASE s2 = s /\ t = tid
    <3>1. BrA BY <2>1, <1>1, <1>NB
    <3>2. AgWK(shardOps'[s][tid]) = AgWK(OS) \cup {k}
      <4>1. {j \in DOMAIN shardOps'[s][tid] : shardOps'[s][tid][j].op = "write"} = {j \in DOMAIN OS : OS[j].op = "write"} \cup {n+1}
        BY <1>H3, <1>H1
      <4> QED BY <4>1, <1>H3, <1>H1 DEF AgWK
    <3> QED BY <2>1, <3>1, <3>2, <1>NA, <1>WS
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>T, <1>H2 DEF AgInv, AgO3, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgO4. AgO4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].aborted
               PROVE (\A i \in DOMAIN shardOps[s2][t] :
                        shardOps[s2][t][i].op = "read" =>
                          shardOps[s2][t][i].value =
                            IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                            THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
    BY DEF AgO4
  <2>0. \A s3, k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>U, PfSRVUnch
  <2>1. CASE ~(s2 = s /\ t = tid)
    <3>1. ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t] /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
      BY <2>1, <1>H2, <1>T
    <3> QED BY <3>1, <2>0, PfO4One DEF AgInv
  <2>2. CASE s2 = s /\ t = tid
    <3> SUFFICES ASSUME NEW i \in DOMAIN shardOps'[s][tid], shardOps'[s][tid][i].op = "read"
                 PROVE shardOps'[s][tid][i].value =
                          IF \E j \in 1..(i-1) : shardOps'[s][tid][j].op = "write" /\ shardOps'[s][tid][j].key = shardOps'[s][tid][i].key
                          THEN tid ELSE AgSRV(s, shardOps'[s][tid][i].key, txnSnapshots'[s][tid].ts)
      BY <2>2, <2>0, <1>F
    <3>1. i \in 1..n BY <1>H3, <1>H1
    <3>2. OS[i].op = "read" /\ shardOps'[s][tid][i] = OS[i] /\ i \in DOMAIN OS BY <3>1, <1>H3
    <3>3. \A j \in 1..(i-1) : shardOps'[s][tid][j] = OS[j] BY <3>1, <1>H3
    <3>4. OS[i].value = IF \E j \in 1..(i-1) : OS[j].op = "write" /\ OS[j].key = OS[i].key
                        THEN tid ELSE AgSRV(s, OS[i].key, txnSnapshots[s][tid].ts)
      BY <3>2, <1>1 DEF AgInv, AgO4
    <3> QED BY <3>2, <3>3, <3>4, <1>F
  <2> QED BY <2>1, <2>2
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>0. ~(s2 = s /\ t2 = tid) BY <1>F, <1>2
  <2>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>0, <1>T
  <2>2. \E i \in DOMAIN shardOps[s2][t] : shardOps[s2][t][i].op = "read" /\ shardOps[s2][t][i].key = kk
    <3>1. CASE s2 = s /\ t = tid
      <4>1. PICK i \in DOMAIN shardOps'[s][tid] : shardOps'[s][tid][i].op = "read" /\ shardOps'[s][tid][i].key = kk BY <3>1
      <4>2. i \in 1..n /\ shardOps'[s][tid][i] = OS[i] BY <4>1, <1>H3, <1>H1
      <4> QED BY <3>1, <4>1, <4>2, <1>H3
    <3>2. CASE ~(s2 = s /\ t = tid) BY <3>2, <1>H2
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, <1>F DEF AgInv, AgO5
<1>cAgC1. AgC1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE (/\ txnSnapshots[catalog[ops[t][i].key]][t].committed
                      /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                      /\ (ops[t][i].op = "write" => ops[t][i].value = t))'
    BY DEF AgC1
  <2>1. i \in DOMAIN ops[t] BY <1>U
  <2>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
        /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
        /\ (ops[t][i].op = "write" => ops[t][i].value = t)
    BY <2>1 DEF AgInv, AgC1
  <2>3. catalog[ops[t][i].key] \in Shard BY <2>1 DEF AgInv, AgTypeOK, AgOpT
  <2>4. catalog[ops[t][i].key] # s \/ t # tid BY <2>2, <1>2
  <2> QED BY <2>2, <2>3, <2>4, <1>F, <1>H2, <1>U
<1>cAgC2. AgC2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t] : \E i \in DOMAIN ops'[t] : ops'[t][i] = shardOps'[s2][t][j]
    BY DEF AgC2
  <2>1. txnSnapshots[s2][t].committed /\ (s2 # s \/ t # tid) BY <1>F, <1>2
  <2> QED BY <2>1, <1>H2, <1>U DEF AgInv, AgC2
<1>cAgC3. AgC3'
  <2>1. \A s3, k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>U, PfSRVUnch
  <2>2. \A t \in TxId : \A i \in DOMAIN ops[t] :
           txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
    <3> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
      OBVIOUS
    <3>1. catalog[ops[t][i].key] \in Shard BY DEF AgInv, AgTypeOK, AgOpT
    <3> QED BY <3>1, <1>F
  <2> QED BY <2>1, <2>2, <1>U, PfC3Frame DEF AgInv
<1>cAgR3. AgR3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR3, AgRtr
<1>cAgR4. AgR4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].writeSet # {}
               PROVE (\E r2 \in Router : /\ AgRtr(r2, t)
                                         /\ \E i \in DOMAIN rParticipants[r2][t] :
                                               rParticipants[r2][t][i][1] = s2 /\ "write" \in rParticipants[r2][t][i][2])'
    BY DEF AgR4
  <2>1. CASE s2 = s /\ t = tid BY <2>1, <1>6, <1>7, <1>U DEF AgRtr
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. txnSnapshots'[s2][t] = txnSnapshots[s2][t] BY <2>2, <1>T
    <3> QED BY <3>1, <1>U DEF AgInv, AgR4, AgRtr, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. (s2 # s \/ t # tid) /\ shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>R1, <1>R2
  <2> QED BY <2>1, <1>U DEF AgInv, AgR5, AgRtr, AgReqOK
<1>cAgK2. AgK2' BY <1>Fc, <1>U DEF AgInv, AgK2, AgRtr
<1>cAgK3. AgK3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK3
<1>cAgK4. AgK4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK4, AgTypeOK
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>Fb. \A s2 \in Shard, t2 \in TxId : txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared BY <1>F
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>1. u \in TxId /\ i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>U, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <2>1 DEF AgInv, AgK6
  <2>3. rParticipants[r2][u] \in Seq(PfPT) BY <2>1 DEF AgInv, AgTypeOK, PfPT
  <2>4. AgAllPrep(rParticipants[r2][u], u) =>
           /\ AgAllPrep(rParticipants[r2][u], u)'
           /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>1, <2>3, <1>G, <1>U
  <2>5. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <2>1, <1>Fb
  <2> QED BY <2>1, <2>2, <2>4, <2>5, <1>U DEF AgRtr
<1>Frm. AgS2' /\ AgS6' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgK1'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO2, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSPrepare == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnPrepare(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsCommit' = msgsCommit
  BY DEF ShardTxnPrepare, Storage!PrepareTransaction, varsRouter
<1> DEFINE PT == Storage(s)!NextTs(s)
<1> DEFINE PE == [prepare |-> TRUE, ts |-> PT, tid |-> tid]
<1>1. PICK mpr \in msgsPrepare :
        /\ mpr.shard = s /\ mpr.tid = tid
        /\ tid \in shardTxns[s]
        /\ msgsVoteCommit' = msgsVoteCommit \cup { [shard |-> s, tid |-> tid, to |-> mpr.coordinator, prepareTs |-> PT] }
        /\ ~txnSnapshots[s][tid].prepared
        /\ ~txnSnapshots[s][tid].aborted
        /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].prepared = TRUE, ![s][tid].prepareTs = PT]
        /\ log' = [log EXCEPT ![s] = Append(log[s], PE)]
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
  BY DEF ShardTxnPrepare, Storage!PrepareTransaction, Storage!PrepareTxnToLog, Storage!STATUS_OK
<1>2. /\ txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec
      /\ ~txnSnapshots[s][tid].committed
  BY <1>1 DEF AgInv, AgS1, AgS3, AgTypeOK, AgStarted
<1>3. /\ PT \in Nat
      /\ \A i \in DOMAIN log[s] : PT > log[s][i].ts
      /\ \A t \in TxId : txnSnapshots[s][t].active => PT > txnSnapshots[s][t].ts
  BY PfNextTs
<1>4. PE \in AgPE /\ ~AgIsCE(PE) /\ AgIsPE(PE) BY <1>3 DEF AgPE, AgIsCE, AgIsPE
<1>5. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] /\ log \in [Shard -> Seq(AgLE)]
  BY DEF AgInv, AgTypeOK
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>1, <1>5
<1>N. /\ txnSnapshots'[s][tid] \in AgSRec
      /\ txnSnapshots'[s][tid].active = TRUE /\ txnSnapshots'[s][tid].committed = FALSE
      /\ txnSnapshots'[s][tid].aborted = txnSnapshots[s][tid].aborted
      /\ txnSnapshots'[s][tid].ts = txnSnapshots[s][tid].ts
      /\ txnSnapshots'[s][tid].data = txnSnapshots[s][tid].data
      /\ txnSnapshots'[s][tid].writeSet = txnSnapshots[s][tid].writeSet
      /\ txnSnapshots'[s][tid].prepared = TRUE /\ txnSnapshots'[s][tid].prepareTs = PT
  <2>1. txnSnapshots'[s][tid] = [txnSnapshots[s][tid] EXCEPT !.prepared = TRUE, !.prepareTs = PT] BY <1>1, <1>5
  <2> QED BY <2>1, <1>2, <1>3 DEF AgSRec
<1>F. ASSUME NEW s2 \in Shard, NEW t2 \in TxId
      PROVE /\ txnSnapshots'[s2][t2].active = txnSnapshots[s2][t2].active
            /\ txnSnapshots'[s2][t2].committed = txnSnapshots[s2][t2].committed
            /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
            /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>N, <1>2 DEF AgSRec
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' <=> AgStarted(s2, t2) BY <1>F DEF AgStarted
<1>Fb. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) =>
          /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
          /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
  BY <1>T
<1> DEFINE n == Len(log[s])
<1>L0. log[s] \in Seq(AgLE) /\ n \in Nat /\ DOMAIN log[s] = 1..n BY <1>5
<1>L1. /\ log'[s] = Append(log[s], PE)
       /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
  BY <1>1, <1>5
<1>L2. /\ log'[s] \in Seq(AgLE) /\ Len(log'[s]) = n + 1 /\ DOMAIN log'[s] = 1..(n+1)
       /\ \A i \in 1..n : log'[s][i] = log[s][i]
       /\ log'[s][n+1] = PE
  BY <1>L0, <1>L1, <1>4 DEF AgLE
<1>LT. log' \in [Shard -> Seq(AgLE)] BY <1>1, <1>5, <1>L2
<1>LC. \A s2 \in Shard : \A i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) => i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i]
  BY <1>L0, <1>L1, <1>L2, <1>4
<1>LO. \A s2 \in Shard : \A i \in DOMAIN log[s2] : i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
  BY <1>L0, <1>L1, <1>L2
<1>LN. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  <2> SUFFICES ASSUME NEW i \in DOMAIN log[s], AgIsCE(log[s][i]) PROVE log[s][i].tid # tid OBVIOUS
  <2>1. txnSnapshots[s][log[s][i].tid].committed BY DEF AgInv, AgS4
  <2> QED BY <2>1, <1>2
<1>SRV. \A s2 \in Shard : \A k, r : AgSRV(s2, k, r)' = AgSRV(s2, k, r)
  BY <1>LT, <1>LC, <1>LO, PfSRVLogCE DEF AgInv
<1>TRIGo. ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW k \in Keys, s2 # s PROVE AgTrig(s2, t, k)' <=> AgTrig(s2, t, k)
  <2>1. txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts /\ txnSnapshots'[s2][t].writeSet = txnSnapshots[s2][t].writeSet BY <1>F
  <2>2. log'[s2] = log[s2] BY <1>L1, <1>TRIGo
  <2> QED BY <2>1, <2>2, PfTrigUnch
<1>TRIGs. ASSUME NEW t \in TxId, NEW k \in Keys PROVE AgTrig(s, t, k)' <=> AgTrig(s, t, k)
  <2>1. txnSnapshots'[s][t].ts = txnSnapshots[s][t].ts /\ txnSnapshots'[s][t].writeSet = txnSnapshots[s][t].writeSet BY <1>F
  <2>2. AgTrig(s, t, k) => AgTrig(s, t, k)' BY <2>1, <1>LO DEF AgTrig
  <2>3. AgTrig(s, t, k)' => AgTrig(s, t, k)
    <3> SUFFICES ASSUME NEW tOther \in TxId \ {t}, NEW pmind \in DOMAIN log'[s], NEW cmind \in DOMAIN log'[s],
                        "prepare" \in DOMAIN log'[s][pmind], log'[s][pmind].tid = tOther,
                        "data" \in DOMAIN log'[s][cmind], log'[s][cmind].tid = tOther,
                        log'[s][cmind].ts <= txnSnapshots'[s][t].ts, k \in DOMAIN log'[s][cmind].data,
                        k \notin txnSnapshots'[s][t].writeSet
                 PROVE AgTrig(s, t, k)
      BY DEF AgTrig
    <3>1. cmind \in DOMAIN log[s] /\ log'[s][cmind] = log[s][cmind] /\ AgIsCE(log[s][cmind]) BY <1>LC DEF AgIsCE
    <3>2. tOther # tid BY <3>1, <1>LN
    <3>3. pmind \in DOMAIN log[s] /\ log'[s][pmind] = log[s][pmind] BY <3>2, <1>L2, <1>L0
    <3>4. /\ "prepare" \in DOMAIN log[s][pmind] /\ log[s][pmind].tid = tOther
          /\ "data" \in DOMAIN log[s][cmind] /\ log[s][cmind].tid = tOther
          /\ log[s][cmind].ts <= txnSnapshots[s][t].ts /\ k \in DOMAIN log[s][cmind].data
          /\ k \notin txnSnapshots[s][t].writeSet
      BY <3>1, <3>3, <2>1
    <3> QED BY <3>1, <3>3, <3>4 DEF AgTrig
  <2> QED BY <2>2, <2>3
<1>TRIG. \A s2 \in Shard, t \in TxId, k \in Keys : AgTrig(s2, t, k)' <=> AgTrig(s2, t, k)
  BY <1>TRIGo, <1>TRIGs
<1>G. \A rp \in Seq(PfPT), t2 \in TxId : AgAllPrep(rp, t2) =>
          /\ AgAllPrep(rp, t2)'
          /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
  <2> SUFFICES ASSUME NEW rp \in Seq(PfPT), NEW t2 \in TxId, AgAllPrep(rp, t2)
               PROVE AgAllPrep(rp, t2)' /\ AgTwoPCTs(rp, t2)' = AgTwoPCTs(rp, t2)
    OBVIOUS
  <2>1. AgShardsOf(rp) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. \A p \in AgShardsOf(rp) : p # s \/ t2 # tid BY <2>1, <1>1 DEF AgAllPrep
  <2>3. \A p \in AgShardsOf(rp) : txnSnapshots'[p][t2] = txnSnapshots[p][t2] BY <2>1, <2>2, <1>T
  <2>4. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp)}
    BY <2>3
  <2> QED BY <2>3, <2>4 DEF AgAllPrep, AgTwoPCTs, AgStarted
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>1, <1>5, <1>N
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>T, <1>N, <1>Fc DEF AgInv, AgTypeOK
  <2>3. txnStatus' \in [Shard -> [TxId -> AgStatus]] BY <1>1 DEF AgInv, AgTypeOK, AgStatus
  <2> QED BY <2>1, <2>2, <2>3, <1>LT, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1' BY <1>F, <1>U DEF AgInv, AgS1
<1>cAgS3. AgS3' BY <1>F DEF AgInv, AgS3
<1>cAgS4. AgS4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE txnSnapshots'[s2][log'[s2][i].tid].committed
    BY DEF AgS4
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ log[s2][i].tid \in TxId BY <1>LC, PfLogTyping DEF AgInv
  <2> QED BY <2>1, <1>F DEF AgInv, AgS4
<1>cAgS5. AgS5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \E i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) /\ log'[s2][i].tid = t
    BY DEF AgS5
  <2>1. PICK i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) /\ log[s2][i].tid = t BY <1>F DEF AgInv, AgS5
  <2> QED BY <2>1, <1>LO
<1>cAgS6. AgS6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      AgIsCE(log'[s2][i]), AgIsCE(log'[s2][j]), log'[s2][i].tid = log'[s2][j].tid
               PROVE i = j
    BY DEF AgS6
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <1>LC
  <2> QED BY <2>1 DEF AgInv, AgS6
<1>cAgS7. AgS7'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].prepared
               PROVE \E i \in DOMAIN log'[s2] : AgIsPE(log'[s2][i]) /\ log'[s2][i].tid = t
    BY DEF AgS7
  <2>1. CASE s2 = s /\ t = tid
    <3>1. n + 1 \in DOMAIN log'[s] /\ AgIsPE(log'[s][n+1]) /\ log'[s][n+1].tid = tid BY <1>L0, <1>L2, <1>4
    <3> QED BY <2>1, <3>1
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. PICK i \in DOMAIN log[s2] : AgIsPE(log[s2][i]) /\ log[s2][i].tid = t BY <2>2, <1>T DEF AgInv, AgS7, AgStarted
    <3> QED BY <3>1, <1>LO
  <2> QED BY <2>1, <2>2
<1>cAgS8. AgS8'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE log'[s2][i].ts > txnSnapshots'[s2][log'[s2][i].tid].ts
    BY DEF AgS8
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ log[s2][i].tid \in TxId BY <1>LC, PfLogTyping DEF AgInv
  <2> QED BY <2>1, <1>F DEF AgInv, AgS8
<1>cAgS9. AgS9'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].prepared
               PROVE txnSnapshots'[s2][t].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgS9
  <2>1. CASE s2 = s /\ t = tid BY <2>1, <1>N, <1>3, <1>2
  <2>2. CASE ~(s2 = s /\ t = tid) BY <2>2, <1>T DEF AgInv, AgS9, AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgS10. AgS10'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (/\ DOMAIN log[s2][i].data = txnSnapshots[s2][log[s2][i].tid].writeSet
                      /\ \A kk \in DOMAIN log[s2][i].data : log[s2][i].data[kk] = log[s2][i].tid)'
    BY DEF AgS10
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ log[s2][i].tid \in TxId BY <1>LC, PfLogTyping DEF AgInv
  <2> QED BY <2>1, <1>F DEF AgInv, AgS10
<1>cAgS11. AgS11' BY <1>F, <1>Fc DEF AgInv, AgS11
<1>cAgS12. AgS12' BY <1>F DEF AgInv, AgS12
<1>cAgS13. AgS13'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \in txnSnapshots'[s2][t].writeSet,
                      NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i]), kk \in DOMAIN log'[s2][i].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][t].ts
    BY DEF AgS13
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>LC
  <2> QED BY <2>1, <1>F DEF AgInv, AgS13
<1>cAgS14. AgS14'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW kk \in Keys, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      i < j, AgIsCE(log'[s2][i]), kk \in DOMAIN log'[s2][i].data,
                      AgIsCE(log'[s2][j]), kk \in DOMAIN log'[s2][j].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][log'[s2][j].tid].ts
    BY DEF AgS14
  <2>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <1>LC
  <2>2. log[s2][j].tid \in TxId BY <2>1, PfLogTyping DEF AgInv
  <2> QED BY <2>1, <2>2, <1>F DEF AgInv, AgS14
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, kk)'
               PROVE (txnSnapshots[s2][t].data[kk] = AgSRV(s2, kk, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>1. /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
        /\ txnSnapshots'[s2][t].writeSet = txnSnapshots[s2][t].writeSet
        /\ txnSnapshots'[s2][t].data = txnSnapshots[s2][t].data
        /\ txnSnapshots'[s2][t].active = txnSnapshots[s2][t].active
    BY <1>F
  <2>2. AgTrig(s2, t, kk)' <=> AgTrig(s2, t, kk) BY <1>TRIG
  <2>3. AgSRV(s2, kk, txnSnapshots[s2][t].ts)' = AgSRV(s2, kk, txnSnapshots[s2][t].ts) BY <2>1, <1>SRV
  <2> QED BY <2>1, <2>2, <2>3 DEF AgInv, AgS15
<1>cAgO1. AgO1' BY <1>F, <1>U DEF AgInv, AgO1
<1>cAgO3. AgO3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgO3
<1>cAgO4. AgO4'
  <2>1. \A s3 \in Shard : \A k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>SRV
  <2>2. \A s2 \in Shard, t \in TxId : ~txnSnapshots'[s2][t].aborted =>
           \/ shardOps'[s2][t] = <<>>
           \/ /\ ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t]
              /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>F, <1>U
  <2> QED BY <2>1, <2>2, PfO4Frame DEF AgInv
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>0. shardOps'[s2][t] = shardOps[s2][t] /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts BY <1>U, <1>F
  <2>1. CASE s2 = s /\ t2 = tid
    <3>1. shardOps[s][t] # <<>> BY <2>0, <2>1
    <3>2. txnSnapshots[s][t].active \/ txnSnapshots[s][t].committed BY <3>1, <2>1 DEF AgInv, AgO1
    <3>3. txnSnapshots[s][t].ts \in Nat
      <4>1. AgStarted(s, t) BY <3>2 DEF AgStarted
      <4> QED BY <4>1 DEF AgInv, AgTypeOK, AgSRec
    <3>4. PT > txnSnapshots[s][t].ts
      <4>1. CASE txnSnapshots[s][t].active BY <4>1, <1>3
      <4>2. CASE txnSnapshots[s][t].committed
        <5>1. PICK i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ log[s][i].tid = t BY <4>2 DEF AgInv, AgS5
        <5>2. log[s][i].ts > txnSnapshots[s][t].ts BY <5>1 DEF AgInv, AgS8
        <5>3. PT > log[s][i].ts /\ log[s][i].ts \in Nat BY <5>1, <1>3, PfLogTyping DEF AgInv
        <5> QED BY <5>2, <5>3, <3>3, <1>3
      <4> QED BY <4>1, <4>2, <3>2
    <3> QED BY <2>0, <2>1, <3>4, <1>N
  <2>2. CASE ~(s2 = s /\ t2 = tid)
    <3>1. txnSnapshots'[s2][t2] = txnSnapshots[s2][t2] BY <2>2, <1>T
    <3> QED BY <3>1, <2>0 DEF AgInv, AgO5
  <2> QED BY <2>1, <2>2
<1>cAgC1. AgC1' BY <1>F, <1>U DEF AgInv, AgC1, AgTypeOK, AgOpT
<1>cAgC2. AgC2' BY <1>F, <1>U DEF AgInv, AgC2
<1>cAgC3. AgC3'
  <2>1. \A s3 \in Shard : \A k3, r3 : AgSRV(s3, k3, r3)' = AgSRV(s3, k3, r3) BY <1>SRV
  <2>2. \A t \in TxId : \A i \in DOMAIN ops[t] :
           txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
    <3> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops[t]
                 PROVE txnSnapshots'[catalog[ops[t][i].key]][t].ts = txnSnapshots[catalog[ops[t][i].key]][t].ts
      OBVIOUS
    <3>1. catalog[ops[t][i].key] \in Shard BY DEF AgInv, AgTypeOK, AgOpT
    <3> QED BY <3>1, <1>F
  <2> QED BY <2>1, <2>2, <1>U, PfC3Frame DEF AgInv
<1>cAgR3. AgR3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR3, AgRtr
<1>cAgR4. AgR4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR4, AgRtr
<1>cAgK2. AgK2' BY <1>Fc, <1>U DEF AgInv, AgK2, AgRtr
<1>cAgK3. AgK3'
  <2> SUFFICES ASSUME NEW m2 \in msgsVoteCommit'
               PROVE (/\ m2.shard \in Shard /\ m2.tid \in TxId
                      /\ AgStarted(m2.shard, m2.tid) /\ txnSnapshots[m2.shard][m2.tid].prepared
                      /\ m2.prepareTs = txnSnapshots[m2.shard][m2.tid].prepareTs)'
    BY DEF AgK3
  <2>1. CASE m2 \in msgsVoteCommit
    <3>1. m2.shard \in Shard /\ m2.tid \in TxId /\ AgStarted(m2.shard, m2.tid)
          /\ txnSnapshots[m2.shard][m2.tid].prepared /\ m2.prepareTs = txnSnapshots[m2.shard][m2.tid].prepareTs
      BY <2>1 DEF AgInv, AgK3
    <3>2. ~(m2.shard = s /\ m2.tid = tid) BY <3>1, <1>1
    <3> QED BY <3>1, <3>2, <1>T DEF AgStarted
  <2>2. CASE m2 \notin msgsVoteCommit
    <3>1. m2 = [shard |-> s, tid |-> tid, to |-> mpr.coordinator, prepareTs |-> PT] BY <2>2, <1>1
    <3> QED BY <3>1, <1>N DEF AgStarted
  <2> QED BY <2>1, <2>2
<1>cAgK4. AgK4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW v \in coordCommitVotes'[s2][t]
               PROVE (AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs)'
    BY DEF AgK4
  <2>1. v \in coordCommitVotes[s2][t] BY <1>U
  <2>2. AgStarted(v[1], t) /\ txnSnapshots[v[1]][t].prepared /\ v[2] = txnSnapshots[v[1]][t].prepareTs BY <2>1 DEF AgInv, AgK4
  <2>3. v[1] \in Shard BY <2>1 DEF AgInv, AgTypeOK
  <2>4. ~(v[1] = s /\ t = tid) BY <2>2, <1>1
  <2> QED BY <2>2, <2>3, <2>4, <1>T DEF AgStarted
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>U
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>Fpp. \A s2 \in Shard : \A i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) =>
          txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log[s2], AgIsCE(log[s2][i])
               PROVE txnSnapshots'[s2][log[s2][i].tid].prepared = txnSnapshots[s2][log[s2][i].tid].prepared
    OBVIOUS
  <2>1. log[s2][i].tid \in TxId BY PfLogTyping DEF AgInv
  <2>2. s2 # s \/ log[s2][i].tid # tid BY <1>LN
  <2> QED BY <2>1, <2>2, <1>Fb
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2> DEFINE u == log[s2][i].tid
  <2>0. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <1>LC
  <2>1. u \in TxId /\ AgIsCE(log[s2][i]) BY <2>0, PfLogTyping DEF AgInv
  <2>2. PICK r2 \in Router :
          /\ AgRtr(r2, u) /\ rInCommit[r2][u]
          /\ IF txnSnapshots[s2][u].prepared
             THEN /\ AgAllPrep(rParticipants[r2][u], u)
                  /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
             ELSE AgOnePC(rParticipants[r2][u])
    BY <2>0, <2>1 DEF AgInv, AgK6
  <2>3. rParticipants[r2][u] \in Seq(PfPT) BY <2>1 DEF AgInv, AgTypeOK, PfPT
  <2>4. AgAllPrep(rParticipants[r2][u], u) =>
           /\ AgAllPrep(rParticipants[r2][u], u)'
           /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
    BY <2>0, <2>1, <2>3, <1>G, <1>U
  <2>5. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <2>0, <2>1, <1>Fpp
  <2> QED BY <2>0, <2>1, <2>2, <2>4, <2>5, <1>U DEF AgRtr
<1>Frm. AgS2' /\ AgO2' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR5' /\ AgK1'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS6, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgR3, <1>cAgR4, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfActSCommit == ASSUME AgInv, NEW s \in Shard, NEW tid \in TxId, ShardTxnCommit(s, tid)
  PROVE AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ shardOps' = shardOps /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit
  BY DEF ShardTxnCommit, varsRouter
<1>0. tid \in shardTxns[s] BY DEF ShardTxnCommit
<1>1. PICK mc \in msgsCommit :
        /\ mc.shard = s /\ mc.tid = tid
        /\ msgsCommit' = msgsCommit \ {mc}
        /\ shardTxns' = [shardTxns EXCEPT ![s] = shardTxns[s] \ {tid}]
        /\ shardTxnReqs' = [shardTxnReqs EXCEPT ![s][tid] = <<>>]
        /\ ops' = [ops EXCEPT ![tid] = ops[tid] \o shardOps[s][tid]]
        /\ \/ mc.commitTs = NoValue /\ Storage(s)!CommitTransaction(s, tid, Storage(s)!NextTs(s))
           \/ mc.commitTs # NoValue /\ Storage(s)!CommitPreparedTransaction(s, tid, mc.commitTs, mc.commitTs)
  BY DEF ShardTxnCommit
<1>2. /\ txnSnapshots[s][tid].active /\ txnSnapshots[s][tid] \in AgSRec /\ ~txnSnapshots[s][tid].committed
  BY <1>0 DEF AgInv, AgS1, AgS3, AgTypeOK, AgStarted
<1> DEFINE OR == txnSnapshots[s][tid]
<1> DEFINE WS == OR.writeSet
<1> DEFINE D == [key \in WS |-> tid]
<1>3. /\ Storage(s)!SnapshotUpdatedKeys(s, tid) = WS
      /\ [key \in Storage(s)!SnapshotUpdatedKeys(s, tid) |-> txnSnapshots[s][tid].data[key]] = D
      /\ WS \subseteq Keys /\ D \in AgDataT
  <2>1. WS \subseteq Keys BY <1>2 DEF AgSRec
  <2>2. \A key \in WS : OR.data[key] = tid BY <1>2 DEF AgInv, AgS11, AgStarted
  <2>3. Storage(s)!SnapshotUpdatedKeys(s, tid) = WS BY <1>2, <2>1 DEF Storage!SnapshotUpdatedKeys, Storage!ActiveTransactions
  <2>4. D \in AgDataT BY <2>1 DEF AgDataT, AgVals
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>K. PICK r \in Router :
        /\ AgRtr(r, tid) /\ rInCommit[r][tid]
        /\ s \in AgShardsOf(rParticipants[r][tid])
        /\ \/ mc.commitTs = NoValue /\ AgOnePC(rParticipants[r][tid])
           \/ /\ AgAllPrep(rParticipants[r][tid], tid)
              /\ mc.commitTs = AgTwoPCTs(rParticipants[r][tid], tid)
              /\ mc.commitTs \in Nat
  BY <1>1 DEF AgInv, AgK5
<1> DEFINE rp == rParticipants[r][tid]
<1>TY. /\ ops \in [TxId -> Seq(AgOpT)] /\ catalog \in [Keys -> Shard]
       /\ shardOps \in [Shard -> [TxId -> Seq(AgOpT)]]
  BY DEF AgInv, AgTypeOK
<1>4. txnSnapshots \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] /\ log \in [Shard -> Seq(AgLE)]
      /\ txnStatus \in [Shard -> [TxId -> AgStatus]]
  BY DEF AgInv, AgTypeOK
<1>NT. /\ Storage(s)!NextTs(s) \in Nat
       /\ \A i \in DOMAIN log[s] : Storage(s)!NextTs(s) > log[s][i].ts
       /\ \A t \in TxId : txnSnapshots[s][t].active => Storage(s)!NextTs(s) > txnSnapshots[s][t].ts
  BY PfNextTs
<1>E. PICK CE \in AgLE :
        /\ log' = [log EXCEPT ![s] = Append(log[s], CE)]
        /\ AgIsCE(CE) /\ "prepare" \notin DOMAIN CE
        /\ CE.data = D /\ CE.tid = tid /\ CE.ts \in Nat /\ CE.ts > OR.ts
        /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].active = FALSE, ![s][tid].committed = TRUE]
        /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
        /\ ~OR.aborted
        /\ (OR.prepared => AgAllPrep(rp, tid) /\ CE.ts = AgTwoPCTs(rp, tid))
        /\ (~OR.prepared => AgOnePC(rp) /\ CE.ts = Storage(s)!NextTs(s))
  <2>1. CASE mc.commitTs = NoValue /\ Storage(s)!CommitTransaction(s, tid, Storage(s)!NextTs(s))
    <3> DEFINE NT == Storage(s)!NextTs(s)
    <3>1. /\ ~OR.prepared /\ ~OR.aborted
          /\ log' = [log EXCEPT ![s] = Storage(s)!CommitTxnToLog(s, tid, NT)]
          /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].active = FALSE, ![s][tid].committed = TRUE]
          /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
      BY <2>1, <1>2 DEF Storage!CommitTransaction, Storage!PreparedTransactions, Storage!ActiveTransactions, Storage!STATUS_OK
    <3>2. Storage(s)!CommitTxnToLog(s, tid, NT) = Append(log[s], [data |-> D, ts |-> NT, tid |-> tid])
      BY <1>3, PfCommitEntries
    <3>3. [data |-> D, ts |-> NT, tid |-> tid] \in AgLE BY <1>3, <1>NT DEF AgLE, AgCE1
    <3>4. ~(AgAllPrep(rp, tid) /\ mc.commitTs = AgTwoPCTs(rp, tid) /\ mc.commitTs \in Nat) BY <3>1, <1>K DEF AgAllPrep
    <3>5. AgOnePC(rp) BY <3>4, <1>K
    <3>6. NT > OR.ts BY <1>NT, <1>2
    <3> QED BY <3>1, <3>2, <3>3, <3>5, <3>6, <1>NT DEF AgIsCE
  <2>2. CASE mc.commitTs # NoValue /\ Storage(s)!CommitPreparedTransaction(s, tid, mc.commitTs, mc.commitTs)
    <3> DEFINE CT == mc.commitTs
    <3>1. /\ OR.prepared /\ ~OR.aborted /\ CT >= OR.prepareTs
          /\ log' = [log EXCEPT ![s] = Storage(s)!CommitTxnToLogWithDurable(s, tid, CT, CT)]
          /\ txnSnapshots' = [txnSnapshots EXCEPT ![s][tid].active = FALSE, ![s][tid].committed = TRUE]
          /\ txnStatus' = [txnStatus EXCEPT ![s][tid] = "OK"]
      BY <2>2, <1>2 DEF Storage!CommitPreparedTransaction, Storage!PreparedTransactions, Storage!ActiveTransactions, Storage!STATUS_OK
    <3>2. Storage(s)!CommitTxnToLogWithDurable(s, tid, CT, CT) = Append(log[s], [data |-> D, ts |-> CT, tid |-> tid, durableTs |-> CT])
      BY <1>3, PfCommitEntries
    <3>3. AgAllPrep(rp, tid) /\ CT = AgTwoPCTs(rp, tid) /\ CT \in Nat BY <2>2, <1>K
    <3>4. [data |-> D, ts |-> CT, tid |-> tid, durableTs |-> CT] \in AgLE BY <1>3, <3>3 DEF AgLE, AgCE2
    <3>5. OR.prepareTs > OR.ts /\ OR.prepareTs \in Nat BY <3>1, <1>2 DEF AgInv, AgS9, AgStarted, AgSRec
    <3>6. CT > OR.ts BY <3>1, <3>3, <3>5, <1>2 DEF AgSRec
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>6 DEF AgIsCE
  <2> QED BY <2>1, <2>2, <1>1
<1>E2. ~OR.prepared => /\ \A t \in TxId : txnSnapshots[s][t].active => CE.ts > txnSnapshots[s][t].ts
                      /\ \A i \in DOMAIN log[s] : CE.ts > log[s][i].ts
  BY <1>E, <1>NT
<1>T. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => txnSnapshots'[s2][t2] = txnSnapshots[s2][t2]
  BY <1>E, <1>4
<1>N. /\ txnSnapshots'[s][tid] \in AgSRec
      /\ txnSnapshots'[s][tid].active = FALSE /\ txnSnapshots'[s][tid].committed = TRUE
      /\ txnSnapshots'[s][tid].aborted = OR.aborted /\ txnSnapshots'[s][tid].ts = OR.ts
      /\ txnSnapshots'[s][tid].data = OR.data /\ txnSnapshots'[s][tid].writeSet = WS
      /\ txnSnapshots'[s][tid].prepared = OR.prepared /\ txnSnapshots'[s][tid].prepareTs = OR.prepareTs
  <2>1. txnSnapshots'[s][tid] = [OR EXCEPT !.active = FALSE, !.committed = TRUE] BY <1>E, <1>4
  <2> QED BY <2>1, <1>2 DEF AgSRec
<1>F. ASSUME NEW s2 \in Shard, NEW t2 \in TxId
      PROVE /\ txnSnapshots'[s2][t2].aborted = txnSnapshots[s2][t2].aborted
            /\ txnSnapshots'[s2][t2].ts = txnSnapshots[s2][t2].ts
            /\ txnSnapshots'[s2][t2].data = txnSnapshots[s2][t2].data
            /\ txnSnapshots'[s2][t2].writeSet = txnSnapshots[s2][t2].writeSet
            /\ txnSnapshots'[s2][t2].prepared = txnSnapshots[s2][t2].prepared
            /\ txnSnapshots'[s2][t2].prepareTs = txnSnapshots[s2][t2].prepareTs
            /\ (txnSnapshots'[s2][t2].active => txnSnapshots[s2][t2].active /\ (s2 # s \/ t2 # tid))
            /\ (txnSnapshots[s2][t2].committed => txnSnapshots'[s2][t2].committed)
            /\ (txnSnapshots'[s2][t2].committed => txnSnapshots[s2][t2].committed \/ (s2 = s /\ t2 = tid))
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>N
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T
  <2> QED BY <2>1, <2>2
<1>Fc. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' <=> AgStarted(s2, t2)
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t2 \in TxId PROVE AgStarted(s2, t2)' <=> AgStarted(s2, t2) OBVIOUS
  <2>1. CASE s2 = s /\ t2 = tid BY <2>1, <1>N, <1>2 DEF AgStarted
  <2>2. CASE ~(s2 = s /\ t2 = tid) BY <2>2, <1>T DEF AgStarted
  <2> QED BY <2>1, <2>2
<1>G. \A rp2 \in Seq(PfPT), t2 \in TxId : /\ (AgAllPrep(rp2, t2)' <=> AgAllPrep(rp2, t2))
                                         /\ AgTwoPCTs(rp2, t2)' = AgTwoPCTs(rp2, t2)
  <2> SUFFICES ASSUME NEW rp2 \in Seq(PfPT), NEW t2 \in TxId
               PROVE (AgAllPrep(rp2, t2)' <=> AgAllPrep(rp2, t2)) /\ AgTwoPCTs(rp2, t2)' = AgTwoPCTs(rp2, t2)
    OBVIOUS
  <2>1. AgShardsOf(rp2) \subseteq Shard BY DEF AgShardsOf, PfPT
  <2>2. {txnSnapshots'[p][t2].prepareTs : p \in AgShardsOf(rp2)} = {txnSnapshots[p][t2].prepareTs : p \in AgShardsOf(rp2)}
    BY <2>1, <1>F
  <2> QED BY <2>1, <2>2, <1>F, <1>Fc DEF AgAllPrep, AgTwoPCTs
<1> DEFINE n == Len(log[s])
<1>L0. log[s] \in Seq(AgLE) /\ n \in Nat /\ DOMAIN log[s] = 1..n BY <1>4
<1>L1. /\ log'[s] = Append(log[s], CE)
       /\ \A s2 \in Shard : s2 # s => log'[s2] = log[s2]
  BY <1>E, <1>4
<1>L2. /\ log'[s] \in Seq(AgLE) /\ DOMAIN log'[s] = 1..(n+1)
       /\ \A i \in 1..n : log'[s][i] = log[s][i]
       /\ log'[s][n+1] = CE
  BY <1>L0, <1>L1
<1>LT. log' \in [Shard -> Seq(AgLE)] BY <1>E, <1>4, <1>L2
<1>LO. \A s2 \in Shard : \A i \in DOMAIN log[s2] : i \in DOMAIN log'[s2] /\ log'[s2][i] = log[s2][i]
  BY <1>L0, <1>L1, <1>L2
<1>LD. \A s2 \in Shard : \A i \in DOMAIN log'[s2] : (s2 = s /\ i = n+1) \/ (i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i])
  BY <1>L0, <1>L1, <1>L2
<1>LN. \A i \in DOMAIN log[s] : AgIsCE(log[s][i]) => log[s][i].tid # tid
  <2> SUFFICES ASSUME NEW i \in DOMAIN log[s], AgIsCE(log[s][i]) PROVE log[s][i].tid # tid OBVIOUS
  <2>1. txnSnapshots[s][log[s][i].tid].committed BY DEF AgInv, AgS4
  <2> QED BY <2>1, <1>2
<1>RD. ASSUME NEW t \in TxId, NEW k \in WS, t # tid,
              \E i \in DOMAIN shardOps[s][t] : shardOps[s][t][i].op = "read" /\ shardOps[s][t][i].key = k,
              txnSnapshots[s][t].active \/ txnSnapshots[s][t].committed
       PROVE txnSnapshots[s][t].ts < CE.ts
  <2>0. txnSnapshots[s][t].ts \in Nat
    <3>1. AgStarted(s, t) BY <1>RD DEF AgStarted
    <3> QED BY <3>1 DEF AgInv, AgTypeOK, AgSRec
  <2>1. CASE OR.prepared
    <3>1. OR.prepareTs > txnSnapshots[s][t].ts BY <2>1, <1>RD, <1>2, <1>3 DEF AgInv, AgO5
    <3>2. CE.ts >= OR.prepareTs /\ OR.prepareTs \in Nat
      <4>1. AgAllPrep(rp, tid) /\ CE.ts = AgTwoPCTs(rp, tid) BY <2>1, <1>E
      <4>2. rp \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
      <4>3. {txnSnapshots[p][tid].prepareTs : p \in AgShardsOf(rp)} \subseteq Nat
        BY <4>1, <4>2 DEF AgAllPrep, AgShardsOf, PfPT, AgInv, AgTypeOK, AgSRec
      <4>4. IsFiniteSet({txnSnapshots[p][tid].prepareTs : p \in AgShardsOf(rp)})
        <5>1. IsFiniteSet(DOMAIN rp) BY <4>2, PfFinBasic
        <5>2. IsFiniteSet(AgShardsOf(rp)) BY <5>1, PfFinImage, PfTLAPS!IsaT(200) DEF AgShardsOf
        <5> QED BY <5>2, PfFinImage, PfTLAPS!IsaT(200)
      <4>5. OR.prepareTs \in {txnSnapshots[p][tid].prepareTs : p \in AgShardsOf(rp)} BY <1>K
      <4>6. AgTwoPCTs(rp, tid) >= OR.prepareTs BY <4>3, <4>4, <4>5, PfUtilMax DEF AgTwoPCTs
      <4> QED BY <4>1, <4>3, <4>5, <4>6
    <3> QED BY <3>1, <3>2, <2>0, <1>E
  <2>2. CASE ~OR.prepared
    <3>1. CASE txnSnapshots[s][t].active BY <3>1, <2>2, <1>E2
    <3>2. CASE txnSnapshots[s][t].committed
      <4>1. PICK i \in DOMAIN log[s] : AgIsCE(log[s][i]) /\ log[s][i].tid = t BY <3>2 DEF AgInv, AgS5
      <4>2. log[s][i].ts > txnSnapshots[s][t].ts /\ log[s][i].ts \in Nat BY <4>1, PfLogTyping DEF AgInv, AgS8
      <4> QED BY <4>1, <4>2, <2>2, <1>E2, <2>0, <1>E
    <3> QED BY <3>1, <3>2, <1>RD
  <2> QED BY <2>1, <2>2
<1>SRVo. \A s2 \in Shard : s2 # s => \A k, r2 : AgSRV(s2, k, r2)' = AgSRV(s2, k, r2)
  BY <1>L1, PfSRVShard
<1>SRVs. \A k, r2 : ~(k \in WS /\ CE.ts <= r2) => AgSRV(s, k, r2)' = AgSRV(s, k, r2)
  <2> SUFFICES ASSUME NEW k, NEW r2, ~(k \in WS /\ CE.ts <= r2) PROVE AgSRV(s, k, r2)' = AgSRV(s, k, r2) OBVIOUS
  <2>1. ~(AgIsCE(CE) /\ k \in DOMAIN CE.data /\ CE.ts <= r2) BY <1>E
  <2> QED BY <2>1, <1>L1, PfSRVAppend DEF AgInv
<1>H. \A s2 \in Shard, t2 \in TxId : (s2 # s \/ t2 # tid) => shardTxnReqs'[s2][t2] = shardTxnReqs[s2][t2]
  BY <1>1 DEF AgInv, AgTypeOK
<1>H2. shardTxnReqs'[s][tid] = <<>> BY <1>1 DEF AgInv, AgTypeOK
<1> DEFINE SO == shardOps[s][tid]
<1> DEFINE L == Len(ops[tid])
<1> DEFINE M == Len(SO)
<1>P0. ops[tid] \in Seq(AgOpT) /\ SO \in Seq(AgOpT) /\ L \in Nat /\ M \in Nat BY DEF AgInv, AgTypeOK
<1>P1. /\ ops'[tid] = ops[tid] \o SO
       /\ \A t \in TxId : t # tid => ops'[t] = ops[t]
  BY <1>1 DEF AgInv, AgTypeOK
<1>P2. /\ ops'[tid] \in Seq(AgOpT) /\ Len(ops'[tid]) = L + M /\ DOMAIN ops'[tid] = 1..(L+M)
       /\ \A i \in 1..L : ops'[tid][i] = ops[tid][i]
       /\ \A j \in 1..M : ops'[tid][L + j] = SO[j]
  BY <1>P0, <1>P1
<1>P3. \A i \in 1..L : catalog[ops[tid][i].key] # s
  <2> SUFFICES ASSUME NEW i \in 1..L PROVE catalog[ops[tid][i].key] # s OBVIOUS
  <2>1. txnSnapshots[catalog[ops[tid][i].key]][tid].committed BY <1>P0 DEF AgInv, AgC1
  <2> QED BY <2>1, <1>2
<1>P4. \A j \in 1..M : catalog[SO[j].key] = s /\ (SO[j].op = "write" => SO[j].value = tid) BY <1>P0 DEF AgInv, AgO2
<1>cAgTypeOK. AgTypeOK'
  <2>1. txnSnapshots' \in [Shard -> [TxId -> {AgInitRec} \cup AgSRec]] BY <1>E, <1>4, <1>N
  <2>2. \A s2 \in Shard, t2 \in TxId : AgStarted(s2, t2)' => txnSnapshots'[s2][t2] \in AgSRec
    BY <1>T, <1>N, <1>Fc DEF AgInv, AgTypeOK
  <2>3. txnStatus' \in [Shard -> [TxId -> AgStatus]] BY <1>E, <1>4 DEF AgStatus
  <2>4. shardTxns' \in [Shard -> SUBSET TxId] BY <1>1 DEF AgInv, AgTypeOK
  <2>5. shardTxnReqs' \in [Shard -> [TxId -> AgReqSeqs]] BY <1>1 DEF AgInv, AgTypeOK, AgReqSeqs
  <2>6. ops' \in [TxId -> Seq(AgOpT)]
    <3>1. ops \in [TxId -> Seq(AgOpT)] BY DEF AgInv, AgTypeOK
    <3> QED BY <3>1, <1>1, <1>P2
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>LT, <1>U DEF AgInv, AgTypeOK
<1>cAgS1. AgS1'
  <2>1. \A s2 \in Shard : shardTxns'[s2] = IF s2 = s THEN shardTxns[s] \ {tid} ELSE shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, <1>T, <1>N DEF AgInv, AgS1
<1>cAgS2. AgS2'
  <2>1. \A s2 \in Shard : shardTxns'[s2] \subseteq shardTxns[s2] BY <1>1 DEF AgInv, AgTypeOK
  <2> QED BY <2>1, PfFinBasic DEF AgInv, AgS2
<1>cAgS3. AgS3' BY <1>T, <1>N, <1>E DEF AgInv, AgS3
<1>cAgS4. AgS4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE txnSnapshots'[s2][log'[s2][i].tid].committed
    BY DEF AgS4
  <2>1. CASE s2 = s /\ i = n + 1 BY <2>1, <1>L2, <1>E, <1>N
  <2>2. CASE ~(s2 = s /\ i = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>2, <1>LD
    <3>2. log[s2][i].tid \in TxId /\ txnSnapshots[s2][log[s2][i].tid].committed BY <3>1, PfLogTyping DEF AgInv, AgS4
    <3> QED BY <3>1, <3>2, <1>F
  <2> QED BY <2>1, <2>2
<1>cAgS5. AgS5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \E i \in DOMAIN log'[s2] : AgIsCE(log'[s2][i]) /\ log'[s2][i].tid = t
    BY DEF AgS5
  <2>1. CASE s2 = s /\ t = tid
    <3>1. n + 1 \in DOMAIN log'[s] /\ AgIsCE(log'[s][n+1]) /\ log'[s][n+1].tid = tid BY <1>L0, <1>L2, <1>E
    <3> QED BY <2>1, <3>1
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. PICK i \in DOMAIN log[s2] : AgIsCE(log[s2][i]) /\ log[s2][i].tid = t BY <2>2, <1>F DEF AgInv, AgS5
    <3> QED BY <3>1, <1>LO
  <2> QED BY <2>1, <2>2
<1>cAgS6. AgS6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      AgIsCE(log'[s2][i]), AgIsCE(log'[s2][j]), log'[s2][i].tid = log'[s2][j].tid
               PROVE i = j
    BY DEF AgS6
  <2>1. CASE (s2 = s /\ i = n + 1) /\ (s2 = s /\ j = n + 1) BY <2>1
  <2>2. CASE (s2 = s /\ i = n + 1) /\ ~(s2 = s /\ j = n + 1)
    <3>1. j \in DOMAIN log[s] /\ log'[s][j] = log[s][j] BY <2>2, <1>LD
    <3> QED BY <2>2, <3>1, <1>L2, <1>E, <1>LN
  <2>3. CASE ~(s2 = s /\ i = n + 1) /\ (s2 = s /\ j = n + 1)
    <3>1. i \in DOMAIN log[s] /\ log'[s][i] = log[s][i] BY <2>3, <1>LD
    <3> QED BY <2>3, <3>1, <1>L2, <1>E, <1>LN
  <2>4. CASE ~(s2 = s /\ i = n + 1) /\ ~(s2 = s /\ j = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] /\ j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <2>4, <1>LD
    <3> QED BY <3>1 DEF AgInv, AgS6
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>cAgS7. AgS7'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', txnSnapshots'[s2][t].prepared
               PROVE \E i \in DOMAIN log'[s2] : AgIsPE(log'[s2][i]) /\ log'[s2][i].tid = t
    BY DEF AgS7
  <2>1. AgStarted(s2, t) /\ txnSnapshots[s2][t].prepared BY <1>Fc, <1>F
  <2>2. PICK i \in DOMAIN log[s2] : AgIsPE(log[s2][i]) /\ log[s2][i].tid = t BY <2>1 DEF AgInv, AgS7
  <2> QED BY <2>2, <1>LO
<1>cAgS8. AgS8'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE log'[s2][i].ts > txnSnapshots'[s2][log'[s2][i].tid].ts
    BY DEF AgS8
  <2>1. CASE s2 = s /\ i = n + 1 BY <2>1, <1>L2, <1>E, <1>N
  <2>2. CASE ~(s2 = s /\ i = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>2, <1>LD
    <3>2. log[s2][i].tid \in TxId BY <3>1, PfLogTyping DEF AgInv
    <3> QED BY <3>1, <3>2, <1>F DEF AgInv, AgS8
  <2> QED BY <2>1, <2>2
<1>cAgS9. AgS9' BY <1>F, <1>Fc DEF AgInv, AgS9
<1>cAgS10. AgS10'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (/\ DOMAIN log[s2][i].data = txnSnapshots[s2][log[s2][i].tid].writeSet
                      /\ \A kk \in DOMAIN log[s2][i].data : log[s2][i].data[kk] = log[s2][i].tid)'
    BY DEF AgS10
  <2>1. CASE s2 = s /\ i = n + 1 BY <2>1, <1>L2, <1>E, <1>N
  <2>2. CASE ~(s2 = s /\ i = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>2, <1>LD
    <3>2. log[s2][i].tid \in TxId BY <3>1, PfLogTyping DEF AgInv
    <3> QED BY <3>1, <3>2, <1>F DEF AgInv, AgS10
  <2> QED BY <2>1, <2>2
<1>cAgS11. AgS11' BY <1>F, <1>Fc DEF AgInv, AgS11
<1>cAgS12. AgS12' BY <1>F DEF AgInv, AgS12
<1>cAgS13. AgS13'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \in txnSnapshots'[s2][t].writeSet,
                      NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i]), kk \in DOMAIN log'[s2][i].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][t].ts
    BY DEF AgS13
  <2>0. txnSnapshots[s2][t].active /\ (s2 # s \/ t # tid) /\ kk \in txnSnapshots[s2][t].writeSet
        /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>F
  <2>1. CASE s2 = s /\ i = n + 1
    <3>1. kk \in WS BY <2>1, <1>L2, <1>E
    <3>2. kk \notin txnSnapshots[s][t].writeSet BY <2>0, <2>1, <3>1, <1>2 DEF AgInv, AgS12
    <3> QED BY <2>0, <2>1, <3>2
  <2>2. CASE ~(s2 = s /\ i = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>2, <1>LD
    <3> QED BY <2>0, <3>1 DEF AgInv, AgS13
  <2> QED BY <2>1, <2>2
<1>cAgS14. AgS14'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW kk \in Keys, NEW i \in DOMAIN log'[s2], NEW j \in DOMAIN log'[s2],
                      i < j, AgIsCE(log'[s2][i]), kk \in DOMAIN log'[s2][i].data,
                      AgIsCE(log'[s2][j]), kk \in DOMAIN log'[s2][j].data
               PROVE log'[s2][i].ts <= txnSnapshots'[s2][log'[s2][j].tid].ts
    BY DEF AgS14
  <2>1. ~(s2 = s /\ i = n + 1) BY <1>LD, <1>L0
  <2>2. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>1, <1>LD
  <2>3. CASE s2 = s /\ j = n + 1
    <3>1. log'[s][j] = CE /\ kk \in WS BY <2>3, <1>L2, <1>E
    <3>2. log[s][i].ts <= OR.ts BY <2>2, <2>3, <3>1, <1>2 DEF AgInv, AgS13
    <3> QED BY <2>2, <2>3, <3>1, <3>2, <1>N, <1>E
  <2>4. CASE ~(s2 = s /\ j = n + 1)
    <3>1. j \in DOMAIN log[s2] /\ log'[s2][j] = log[s2][j] BY <2>4, <1>LD
    <3>2. log[s2][j].tid \in TxId BY <3>1, PfLogTyping DEF AgInv
    <3> QED BY <2>2, <3>1, <3>2, <1>F DEF AgInv, AgS14
  <2> QED BY <2>3, <2>4
<1>cAgS15. AgS15'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW kk \in Keys,
                      txnSnapshots'[s2][t].active, kk \notin txnSnapshots'[s2][t].writeSet, ~AgTrig(s2, t, kk)'
               PROVE (txnSnapshots[s2][t].data[kk] = AgSRV(s2, kk, txnSnapshots[s2][t].ts))'
    BY DEF AgS15
  <2>0. /\ txnSnapshots[s2][t].active /\ (s2 # s \/ t # tid)
        /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
        /\ txnSnapshots'[s2][t].writeSet = txnSnapshots[s2][t].writeSet
        /\ txnSnapshots'[s2][t].data = txnSnapshots[s2][t].data
    BY <1>F
  <2>1. CASE s2 # s
    <3>1. log'[s2] = log[s2] BY <2>1, <1>L1
    <3>2. AgTrig(s2, t, kk)' = AgTrig(s2, t, kk) BY <3>1, <2>0, PfTrigUnch
    <3>3. AgSRV(s2, kk, txnSnapshots[s2][t].ts)' = AgSRV(s2, kk, txnSnapshots[s2][t].ts) BY <2>0, <2>1, <1>SRVo
    <3> QED BY <2>0, <3>2, <3>3 DEF AgInv, AgS15
  <2>2. CASE s2 = s /\ kk \in WS /\ CE.ts <= txnSnapshots[s][t].ts
    <3>1. OR.prepared
      <4>1. SUFFICES ASSUME ~OR.prepared PROVE FALSE OBVIOUS
      <4> QED BY <4>1, <2>0, <2>2, <1>E2, <1>E, <1>2 DEF AgInv, AgTypeOK, AgSRec, AgStarted
    <3>2. PICK p \in DOMAIN log[s] : AgIsPE(log[s][p]) /\ log[s][p].tid = tid BY <3>1, <1>2 DEF AgInv, AgS7, AgStarted
    <3>3. AgTrig(s, t, kk)'
      <4>1. /\ p \in DOMAIN log'[s] /\ log'[s][p] = log[s][p]
            /\ n + 1 \in DOMAIN log'[s] /\ log'[s][n+1] = CE
        BY <1>LO, <1>L0, <1>L2
      <4>2. tid \in TxId \ {t} /\ "prepare" \in DOMAIN log'[s][p] /\ log'[s][p].tid = tid BY <4>1, <3>2, <2>0, <2>2 DEF AgIsPE
      <4>3. /\ "data" \in DOMAIN log'[s][n+1] /\ log'[s][n+1].tid = tid
            /\ log'[s][n+1].ts <= txnSnapshots'[s][t].ts /\ kk \in DOMAIN log'[s][n+1].data
        BY <4>1, <1>E, <2>0, <2>2 DEF AgIsCE
      <4>4. kk \notin txnSnapshots'[s][t].writeSet BY <2>2
      <4> QED BY <4>1, <4>2, <4>3, <4>4, <2>2 DEF AgTrig
    <3> QED BY <3>3, <2>2
  <2>3. CASE s2 = s /\ ~(kk \in WS /\ CE.ts <= txnSnapshots[s][t].ts)
    <3>1. ~(AgIsCE(CE) /\ kk \in DOMAIN CE.data /\ CE.ts <= txnSnapshots[s][t].ts) BY <2>3, <1>E
    <3>2. AgTrig(s, t, kk)' <=> AgTrig(s, t, kk) BY <3>1, <2>0, <2>3, <1>L1, <1>E, PfTrigAppend DEF AgInv
    <3>3. AgSRV(s, kk, txnSnapshots[s][t].ts)' = AgSRV(s, kk, txnSnapshots[s][t].ts) BY <2>0, <2>3, <1>SRVs
    <3> QED BY <2>0, <2>3, <3>2, <3>3 DEF AgInv, AgS15
  <2> QED BY <2>1, <2>2, <2>3
<1>cAgO1. AgO1'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].active, ~txnSnapshots'[s2][t].committed
               PROVE shardOps'[s2][t] = <<>>
    BY DEF AgO1
  <2>1. ~(s2 = s /\ t = tid) BY <1>N
  <2> QED BY <2>1, <1>T, <1>U DEF AgInv, AgO1
<1>cAgO3. AgO3'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, AgStarted(s2, t)', ~txnSnapshots'[s2][t].aborted
               PROVE txnSnapshots'[s2][t].writeSet = AgWK(shardOps'[s2][t])
    BY DEF AgO3
  <2>1. AgStarted(s2, t) /\ ~txnSnapshots[s2][t].aborted BY <1>Fc, <1>F
  <2> QED BY <2>1, <1>F, <1>U DEF AgInv, AgO3
<1>cAgO4. AgO4'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, ~txnSnapshots'[s2][t].aborted
               PROVE (\A i \in DOMAIN shardOps[s2][t] :
                        shardOps[s2][t][i].op = "read" =>
                          shardOps[s2][t][i].value =
                            IF \E j \in 1..(i-1) : shardOps[s2][t][j].op = "write" /\ shardOps[s2][t][j].key = shardOps[s2][t][i].key
                            THEN t ELSE AgSRV(s2, shardOps[s2][t][i].key, txnSnapshots[s2][t].ts))'
    BY DEF AgO4
  <2>1. ~txnSnapshots[s2][t].aborted /\ shardOps'[s2][t] = shardOps[s2][t] /\ txnSnapshots'[s2][t].ts = txnSnapshots[s2][t].ts
    BY <1>F, <1>U
  <2>2. \A i \in DOMAIN shardOps[s2][t] : shardOps[s2][t][i].op = "read" =>
           \A k, r2 : (k = shardOps[s2][t][i].key /\ r2 = txnSnapshots[s2][t].ts) => AgSRV(s2, k, r2)' = AgSRV(s2, k, r2)
    <3> SUFFICES ASSUME NEW i \in DOMAIN shardOps[s2][t], shardOps[s2][t][i].op = "read",
                        NEW k, NEW r2, k = shardOps[s2][t][i].key, r2 = txnSnapshots[s2][t].ts
                 PROVE AgSRV(s2, k, r2)' = AgSRV(s2, k, r2)
      OBVIOUS
    <3>1. CASE s2 # s BY <3>1, <1>SRVo
    <3>2. CASE s2 = s /\ t = tid
      <4>1. ~(CE.ts <= r2) BY <3>2, <1>E, <1>2 DEF AgSRec
      <4> QED BY <3>2, <4>1, <1>SRVs
    <3>3. CASE s2 = s /\ t # tid
      <4>1. CASE k \notin WS BY <4>1, <3>3, <1>SRVs
      <4>2. CASE k \in WS
        <5>1. shardOps[s][t] # <<>> BY <3>3
        <5>2. txnSnapshots[s][t].active \/ txnSnapshots[s][t].committed BY <5>1, <3>3 DEF AgInv, AgO1
        <5>3. txnSnapshots[s][t].ts < CE.ts BY <3>3, <4>2, <5>2, <1>RD
        <5>4. CE.ts \in Nat /\ txnSnapshots[s][t].ts \in Nat
          <6>1. AgStarted(s, t) BY <5>2 DEF AgStarted
          <6> QED BY <6>1, <1>E DEF AgInv, AgTypeOK, AgSRec
        <5> QED BY <3>3, <5>3, <5>4, <1>SRVs
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2, PfO4One2 DEF AgInv
<1>cAgO5. AgO5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, NEW t2 \in TxId, NEW kk \in Keys, t # t2,
                      \E i \in DOMAIN shardOps'[s2][t] : shardOps'[s2][t][i].op = "read" /\ shardOps'[s2][t][i].key = kk,
                      txnSnapshots'[s2][t2].active, txnSnapshots'[s2][t2].prepared, kk \in txnSnapshots'[s2][t2].writeSet
               PROVE txnSnapshots'[s2][t2].prepareTs > txnSnapshots'[s2][t].ts
    BY DEF AgO5
  <2>1. shardOps'[s2][t] = shardOps[s2][t] BY <1>U
  <2> QED BY <2>1, <1>F DEF AgInv, AgO5
<1>cAgC1. AgC1'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t]
               PROVE (/\ txnSnapshots[catalog[ops[t][i].key]][t].committed
                      /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
                      /\ (ops[t][i].op = "write" => ops[t][i].value = t))'
    BY DEF AgC1
  <2>1. CASE t # tid
    <3>1. ops'[t] = ops[t] /\ i \in DOMAIN ops[t] BY <2>1, <1>P1
    <3>2. /\ txnSnapshots[catalog[ops[t][i].key]][t].committed
          /\ \E j \in DOMAIN shardOps[catalog[ops[t][i].key]][t] : shardOps[catalog[ops[t][i].key]][t][j] = ops[t][i]
          /\ (ops[t][i].op = "write" => ops[t][i].value = t)
      BY <3>1 DEF AgInv, AgC1
    <3>3. catalog[ops[t][i].key] \in Shard BY <3>1, <1>TY DEF AgOpT
    <3> QED BY <3>1, <3>2, <3>3, <1>F, <1>U
  <2>2. CASE t = tid /\ i \in 1..L
    <3>1. ops'[tid][i] = ops[tid][i] /\ i \in DOMAIN ops[tid] BY <2>2, <1>P2, <1>P0
    <3>2. /\ txnSnapshots[catalog[ops[tid][i].key]][tid].committed
          /\ \E j \in DOMAIN shardOps[catalog[ops[tid][i].key]][tid] : shardOps[catalog[ops[tid][i].key]][tid][j] = ops[tid][i]
          /\ (ops[tid][i].op = "write" => ops[tid][i].value = tid)
      BY <3>1 DEF AgInv, AgC1
    <3>3. catalog[ops[tid][i].key] \in Shard BY <3>1, <1>P0, <1>TY DEF AgOpT
    <3> QED BY <2>2, <3>1, <3>2, <3>3, <1>F, <1>U
  <2>3. CASE t = tid /\ i \notin 1..L
    <3>0. i \in 1..(L+M) /\ i - L \in 1..M /\ i = L + (i - L) BY <2>3, <1>P2, <1>P0
    <3>1. PICK j \in 1..M : i = L + j BY <3>0
    <3>2. ops'[tid][i] = SO[j] /\ catalog[SO[j].key] = s /\ (SO[j].op = "write" => SO[j].value = tid) BY <3>1, <1>P2, <1>P4
    <3>3. j \in DOMAIN shardOps[s][tid] BY <3>1, <1>P0
    <3> QED BY <2>3, <3>2, <3>3, <1>N, <1>U
  <2> QED BY <2>1, <2>2, <2>3
<1>cAgC2. AgC2'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, txnSnapshots'[s2][t].committed
               PROVE \A j \in DOMAIN shardOps'[s2][t] : \E i \in DOMAIN ops'[t] : ops'[t][i] = shardOps'[s2][t][j]
    BY DEF AgC2
  <2>1. CASE s2 = s /\ t = tid
    <3> SUFFICES ASSUME NEW j \in DOMAIN SO PROVE \E i \in DOMAIN ops'[tid] : ops'[tid][i] = SO[j] BY <2>1, <1>U
    <3>1. j \in 1..M /\ L + j \in DOMAIN ops'[tid] /\ ops'[tid][L + j] = SO[j] BY <1>P0, <1>P2
    <3> QED BY <3>1
  <2>2. CASE ~(s2 = s /\ t = tid)
    <3>1. txnSnapshots[s2][t].committed BY <2>2, <1>F
    <3>2. \A j \in DOMAIN shardOps[s2][t] : \E i \in DOMAIN ops[t] : ops[t][i] = shardOps[s2][t][j] BY <3>1 DEF AgInv, AgC2
    <3>3. \A i \in DOMAIN ops[t] : i \in DOMAIN ops'[t] /\ ops'[t][i] = ops[t][i] BY <1>P0, <1>P1, <1>P2
    <3> QED BY <3>2, <3>3, <1>U
  <2> QED BY <2>1, <2>2
<1>cAgC3. AgC3'
  <2> SUFFICES ASSUME NEW t \in TxId, NEW i \in DOMAIN ops'[t], ops'[t][i].op = "read"
               PROVE (ops[t][i].value =
                        IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = ops[t][i].key
                        THEN t ELSE AgSRV(catalog[ops[t][i].key], ops[t][i].key, txnSnapshots[catalog[ops[t][i].key]][t].ts))'
    BY DEF AgC3
  <2>1. CASE t # tid
    <3>1. ops'[t] = ops[t] /\ i \in DOMAIN ops[t] BY <2>1, <1>P1
    <3>k. PICK k : k = ops[t][i].key OBVIOUS
    <3>c. PICK c : c = catalog[k] OBVIOUS
    <3>2. c \in Shard /\ k \in Keys BY <3>1, <3>k, <3>c, <1>TY DEF AgOpT
    <3>r. PICK rr : rr = txnSnapshots[c][t].ts OBVIOUS
    <3>3. ops[t][i].value = IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k
                            THEN t ELSE AgSRV(c, k, rr)
      BY <3>1, <3>k, <3>c, <3>r DEF AgInv, AgC3
    <3>4. txnSnapshots'[c][t].ts = rr BY <3>2, <3>r, <1>F
    <3>5. AgSRV(c, k, rr)' = AgSRV(c, k, rr)
      <4>1. CASE c # s BY <4>1, <3>2, <1>SRVo
      <4>2. CASE c = s
        <5>1. txnSnapshots[s][t].committed /\ \E j \in DOMAIN shardOps[s][t] : shardOps[s][t][j] = ops[t][i]
          BY <4>2, <3>1, <3>k, <3>c DEF AgInv, AgC1
        <5>2. CASE k \notin WS BY <4>2, <5>2, <1>SRVs
        <5>3. CASE k \in WS
          <6>1. \E j \in DOMAIN shardOps[s][t] : shardOps[s][t][j].op = "read" /\ shardOps[s][t][j].key = k
            BY <5>1, <2>1, <3>1, <3>k
          <6>2. txnSnapshots[s][t].ts < CE.ts BY <2>1, <5>1, <5>3, <6>1, <1>RD
          <6>3. CE.ts \in Nat /\ txnSnapshots[s][t].ts \in Nat
            <7>1. AgStarted(s, t) BY <5>1 DEF AgStarted
            <7> QED BY <7>1, <1>E DEF AgInv, AgTypeOK, AgSRec
          <6>4. ~(k \in WS /\ CE.ts <= rr) BY <4>2, <3>r, <6>2, <6>3
          <6> QED BY <6>4, <4>2, <1>SRVs
        <5> QED BY <5>2, <5>3
      <4> QED BY <4>1, <4>2
    <3>6. ops'[t][i] = ops[t][i] /\ catalog'[k] = c /\ (\A j \in 1..(i-1) : ops'[t][j] = ops[t][j]) BY <3>1, <3>c, <1>U
    <3> QED BY <3>1, <3>k, <3>3, <3>4, <3>5, <3>6
  <2>2. CASE t = tid /\ i \in 1..L
    <3>1. ops'[tid][i] = ops[tid][i] /\ i \in DOMAIN ops[tid] /\ \A j \in 1..(i-1) : ops'[tid][j] = ops[tid][j]
      BY <2>2, <1>P2, <1>P0
    <3>k. PICK k : k = ops[tid][i].key OBVIOUS
    <3>c. PICK c : c = catalog[k] OBVIOUS
    <3>2. c \in Shard /\ c # s BY <3>1, <3>k, <3>c, <2>2, <1>P0, <1>P3, <1>TY DEF AgOpT
    <3>r. PICK rr : rr = txnSnapshots[c][tid].ts OBVIOUS
    <3>3. ops[tid][i].value = IF \E j \in 1..(i-1) : ops[tid][j].op = "write" /\ ops[tid][j].key = k
                              THEN tid ELSE AgSRV(c, k, rr)
      BY <3>1, <3>k, <3>c, <3>r, <2>2 DEF AgInv, AgC3
    <3>4. txnSnapshots'[c][tid].ts = rr BY <3>2, <3>r, <1>F
    <3>5. AgSRV(c, k, rr)' = AgSRV(c, k, rr) BY <3>2, <1>SRVo
    <3>6. catalog'[k] = c BY <3>c, <1>U
    <3> QED BY <2>2, <3>1, <3>k, <3>3, <3>4, <3>5, <3>6
  <2>3. CASE t = tid /\ i \notin 1..L
    <3>0. i \in 1..(L+M) /\ i - L \in 1..M /\ i = L + (i - L) BY <2>3, <1>P2, <1>P0
    <3>1. PICK j \in 1..M : i = L + j BY <3>0
    <3>2. ops'[tid][i] = SO[j] /\ j \in DOMAIN SO BY <3>1, <1>P2, <1>P0
    <3>k. PICK k : k = SO[j].key OBVIOUS
    <3>3. catalog[k] = s /\ k \in Keys BY <3>1, <3>k, <1>P4, <1>P0 DEF AgOpT
    <3>4. SO[j].op = "read" BY <2>3, <3>2
    <3>r. PICK rr : rr = OR.ts OBVIOUS
    <3>5. SO[j].value = IF \E j2 \in 1..(j-1) : SO[j2].op = "write" /\ SO[j2].key = k
                        THEN tid ELSE AgSRV(s, k, rr)
      BY <3>2, <3>4, <3>k, <3>r, <1>E DEF AgInv, AgO4
    <3>6a. \A i2 \in 1..L : ops'[tid][i2].key # k BY <1>P2, <1>P3, <3>3, <1>P0
    <3>6b. \A j2 \in 1..(j-1) : L + j2 \in 1..(i-1) /\ ops'[tid][L + j2] = SO[j2] BY <3>1, <1>P2, <1>P0
    <3>6c. \A i2 \in 1..(i-1) : i2 \notin 1..L => (i2 - L \in 1..(j-1) /\ i2 = L + (i2 - L)) BY <3>1, <1>P0
    <3>6. (\E i2 \in 1..(i-1) : ops'[tid][i2].op = "write" /\ ops'[tid][i2].key = k)
            <=> (\E j2 \in 1..(j-1) : SO[j2].op = "write" /\ SO[j2].key = k)
      <4>1. ASSUME NEW i2 \in 1..(i-1), ops'[tid][i2].op = "write", ops'[tid][i2].key = k
            PROVE \E j2 \in 1..(j-1) : SO[j2].op = "write" /\ SO[j2].key = k
        <5>1. i2 \notin 1..L BY <4>1, <3>6a
        <5>2. i2 - L \in 1..(j-1) /\ i2 = L + (i2 - L) BY <4>1, <5>1, <3>6c
        <5>3. ops'[tid][i2] = SO[i2 - L] BY <5>2, <3>6b
        <5> QED BY <4>1, <5>2, <5>3
      <4>2. ASSUME NEW j2 \in 1..(j-1), SO[j2].op = "write", SO[j2].key = k
            PROVE \E i2 \in 1..(i-1) : ops'[tid][i2].op = "write" /\ ops'[tid][i2].key = k
        <5>1. L + j2 \in 1..(i-1) /\ ops'[tid][L + j2] = SO[j2] BY <4>2, <3>6b
        <5> QED BY <4>2, <5>1
      <4> QED BY <4>1, <4>2
    <3>7. txnSnapshots'[s][tid].ts = rr BY <3>r, <1>N
    <3>8. AgSRV(s, k, rr)' = AgSRV(s, k, rr)
      <4>1. ~(CE.ts <= rr) BY <3>r, <1>E, <1>2 DEF AgSRec
      <4> QED BY <4>1, <1>SRVs
    <3>9. ops'[tid][i].key = k /\ ops'[tid][i].value = SO[j].value /\ catalog'[k] = s BY <3>2, <3>k, <3>3, <1>U
    <3> QED BY <2>3, <3>5, <3>6, <3>7, <3>8, <3>9
  <2> QED BY <2>1, <2>2, <2>3
<1>cAgC4. AgC4'
  <2>1. {t \in TxId : ops'[t] # <<>>} \subseteq {t \in TxId : ops[t] # <<>>} \cup {tid} BY <1>P1
  <2>2. IsFiniteSet({t \in TxId : ops[t] # <<>>} \cup {tid}) BY PfFinBasic DEF AgInv, AgC4
  <2> QED BY <2>1, <2>2, PfFinBasic DEF AgC4
<1>cAgR3. AgR3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR3, AgRtr
<1>cAgR4. AgR4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgR4, AgRtr
<1>cAgR5. AgR5'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW t \in TxId, shardTxnReqs'[s2][t] # <<>>
               PROVE (\E r2 \in Router : AgRtr(r2, t) /\ AgReqOK(s2, t, r2, shardTxnReqs[s2][t][1]))'
    BY DEF AgR5
  <2>1. (s2 # s \/ t # tid) /\ shardTxnReqs'[s2][t] = shardTxnReqs[s2][t] BY <1>H, <1>H2
  <2> QED BY <2>1, <1>U DEF AgInv, AgR5, AgRtr, AgReqOK
<1>cAgK2. AgK2' BY <1>Fc, <1>U DEF AgInv, AgK2, AgRtr
<1>cAgK3. AgK3' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK3
<1>cAgK4. AgK4' BY <1>F, <1>Fc, <1>U DEF AgInv, AgK4, AgTypeOK
<1>cAgK5. AgK5'
  <2> SUFFICES ASSUME NEW m \in msgsCommit'
               PROVE (/\ m.shard \in Shard /\ m.tid \in TxId
                      /\ \E r2 \in Router :
                           /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
                           /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
                           /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
                              \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                                 /\ m.commitTs \in Nat)'
    BY DEF AgK5
  <2>1. m \in msgsCommit BY <1>1
  <2>2. m.shard \in Shard /\ m.tid \in TxId BY <2>1 DEF AgInv, AgK5
  <2>3. PICK r2 \in Router :
          /\ AgRtr(r2, m.tid) /\ rInCommit[r2][m.tid]
          /\ m.shard \in AgShardsOf(rParticipants[r2][m.tid])
          /\ \/ m.commitTs = NoValue /\ AgOnePC(rParticipants[r2][m.tid])
             \/ /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
                /\ m.commitTs \in Nat
    BY <2>1 DEF AgInv, AgK5
  <2>4. rParticipants[r2][m.tid] \in Seq(PfPT) BY <2>2 DEF AgInv, AgTypeOK, PfPT
  <2>5. AgAllPrep(rParticipants[r2][m.tid], m.tid) =>
           /\ AgAllPrep(rParticipants[r2][m.tid], m.tid)'
           /\ AgTwoPCTs(rParticipants[r2][m.tid], m.tid)' = AgTwoPCTs(rParticipants[r2][m.tid], m.tid)
    BY <2>2, <2>4, <1>G, <1>U
  <2> QED BY <2>2, <2>3, <2>5, <1>U DEF AgRtr
<1>cAgK6. AgK6'
  <2> SUFFICES ASSUME NEW s2 \in Shard, NEW i \in DOMAIN log'[s2], AgIsCE(log'[s2][i])
               PROVE (\E r2 \in Router :
                        /\ AgRtr(r2, log[s2][i].tid) /\ rInCommit[r2][log[s2][i].tid]
                        /\ IF txnSnapshots[s2][log[s2][i].tid].prepared
                           THEN /\ AgAllPrep(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                                /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][log[s2][i].tid], log[s2][i].tid)
                           ELSE AgOnePC(rParticipants[r2][log[s2][i].tid]))'
    BY DEF AgK6
  <2>0. rp \in Seq(PfPT) BY DEF AgInv, AgTypeOK, PfPT
  <2>1. CASE s2 = s /\ i = n + 1
    <3>1. log'[s][n+1] = CE /\ CE.tid = tid BY <1>L2, <1>E
    <3>2. txnSnapshots'[s][tid].prepared = OR.prepared BY <1>N
    <3>3. (AgAllPrep(rp, tid)' <=> AgAllPrep(rp, tid)) /\ AgTwoPCTs(rp, tid)' = AgTwoPCTs(rp, tid) BY <2>0, <1>G, <1>U
    <3> QED BY <2>1, <3>1, <3>2, <3>3, <1>K, <1>E, <1>U DEF AgRtr
  <2>2. CASE ~(s2 = s /\ i = n + 1)
    <3>1. i \in DOMAIN log[s2] /\ log'[s2][i] = log[s2][i] BY <2>2, <1>LD
    <3> DEFINE u == log[s2][i].tid
    <3>2. u \in TxId /\ AgIsCE(log[s2][i]) BY <3>1, PfLogTyping DEF AgInv
    <3>3. PICK r2 \in Router :
            /\ AgRtr(r2, u) /\ rInCommit[r2][u]
            /\ IF txnSnapshots[s2][u].prepared
               THEN /\ AgAllPrep(rParticipants[r2][u], u)
                    /\ log[s2][i].ts = AgTwoPCTs(rParticipants[r2][u], u)
               ELSE AgOnePC(rParticipants[r2][u])
      BY <3>1, <3>2 DEF AgInv, AgK6
    <3>4. rParticipants[r2][u] \in Seq(PfPT) BY <3>2 DEF AgInv, AgTypeOK, PfPT
    <3>5. (AgAllPrep(rParticipants[r2][u], u)' <=> AgAllPrep(rParticipants[r2][u], u))
          /\ AgTwoPCTs(rParticipants[r2][u], u)' = AgTwoPCTs(rParticipants[r2][u], u)
      BY <3>1, <3>2, <3>4, <1>G, <1>U
    <3>6. txnSnapshots'[s2][u].prepared = txnSnapshots[s2][u].prepared BY <3>2, <1>F
    <3> QED BY <3>1, <3>2, <3>3, <3>5, <3>6, <1>U DEF AgRtr
  <2> QED BY <2>1, <2>2
<1>Frm. AgO2' /\ AgR1' /\ AgR2' /\ AgK1'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>Frm, <1>cAgTypeOK, <1>cAgS1, <1>cAgS2, <1>cAgS3, <1>cAgS4, <1>cAgS5, <1>cAgS6, <1>cAgS7, <1>cAgS8, <1>cAgS9, <1>cAgS10, <1>cAgS11, <1>cAgS12, <1>cAgS13, <1>cAgS14, <1>cAgS15, <1>cAgO1, <1>cAgO3, <1>cAgO4, <1>cAgO5, <1>cAgC1, <1>cAgC2, <1>cAgC3, <1>cAgC4, <1>cAgR3, <1>cAgR4, <1>cAgR5, <1>cAgK2, <1>cAgK3, <1>cAgK4, <1>cAgK5, <1>cAgK6 DEF AgInv

LEMMA PfNext == AgInv /\ Next => AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME AgInv, Next PROVE AgInv' OBVIOUS
<1>1. CASE \E r \in Router, t \in TxId, ts \in Timestamps : RouterTxnStart(r, t, ts) BY <1>1, PfActRStart
<1>2. CASE \E r \in Router, s \in Shard, t \in TxId, k \in Keys, op \in Ops : RouterTxnOp(r, s, t, k, op) BY <1>2, PfActROp
<1>3. CASE \E r \in Router, s \in Shard, t \in TxId, op \in Ops : RouterTxnCoordinateCommit(r, s, t, op) BY <1>3, PfActRCoord
<1>4. CASE \E r \in Router, s \in Shard, t \in TxId : RouterTxnCommitReadOnly(r, s, t) BY <1>4, PfActRReadOnly
<1>5. CASE \E r \in Router, s \in Shard, t \in TxId : RouterTxnCommitSingleShard(r, s, t) BY <1>5, PfActRSingle
<1>6. CASE \E s \in Shard, tid \in TxId : ShardTxnStart(s, tid) BY <1>6, PfActSStart
<1>7. CASE \E s \in Shard, tid \in TxId, k \in Keys, v \in TxId \cup {NoValue} : ShardTxnRead(s, tid, k, v) BY <1>7, PfActSRead
<1>8. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnWrite(s, tid, k) BY <1>8, PfActSWrite
<1>9. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnCoordinateCommit(s, tid) BY <1>9, PfActSCoord
<1>10. CASE \E s, from \in Shard, tid \in TxId, k \in Keys : ShardTxnCoordinatorRecvCommitVote(s, tid, from) BY <1>10, PfActSRecv
<1>11. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnCoordinatorDecideCommit(s, tid) BY <1>11, PfActSDecide
<1>12. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnPrepare(s, tid) BY <1>12, PfActSPrepare
<1>13. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnCommit(s, tid) BY <1>13, PfActSCommit
<1>14. CASE \E s \in Shard, tid \in TxId, k \in Keys : ShardTxnAbort(s, tid) BY <1>14, PfActSAbort
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF Next

LEMMA PfStutter == AgInv /\ UNCHANGED vars => AgInv'
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME AgInv, UNCHANGED vars PROVE AgInv' OBVIOUS
<1>U. catalog' = catalog /\ rCatalog' = rCatalog /\ ops' = ops /\ shardOps' = shardOps /\ log' = log /\ txnSnapshots' = txnSnapshots /\ txnStatus' = txnStatus /\ shardTxns' = shardTxns /\ shardTxnReqs' = shardTxnReqs /\ rTxnReadTs' = rTxnReadTs /\ rParticipants' = rParticipants /\ rInCommit' = rInCommit /\ coordInfo' = coordInfo /\ coordCommitVotes' = coordCommitVotes /\ msgsVoteCommit' = msgsVoteCommit /\ msgsCommit' = msgsCommit
  BY DEF vars
<1>T. AgTypeOK' BY <1>U DEF AgInv, AgTypeOK, AgStarted
<1>F. AgS1' /\ AgS2' /\ AgS3' /\ AgS4' /\ AgS5' /\ AgS6' /\ AgS7' /\ AgS8' /\ AgS9' /\ AgS10' /\ AgS11' /\ AgS12' /\ AgS13' /\ AgS14' /\ AgS15' /\ AgO1' /\ AgO2' /\ AgO3' /\ AgO4' /\ AgO5' /\ AgC1' /\ AgC2' /\ AgC3' /\ AgC4' /\ AgR1' /\ AgR2' /\ AgR3' /\ AgR4' /\ AgR5' /\ AgK1' /\ AgK2' /\ AgK3' /\ AgK4' /\ AgK5' /\ AgK6'
  BY <1>U, PfFrames DEF AgInv
<1> QED BY <1>T, <1>F DEF AgInv

LEMMA PfFinNatDef == ASSUME NEW Def(_,_), NEW f, NEW c, NEW n \in Nat,
                        f = CHOOSE g : g = [i \in 0..n |-> IF i = 0 THEN c ELSE Def(g[i-1], i)]
                     PROVE f = [i \in 0..n |-> IF i = 0 THEN c ELSE Def(f[i-1], i)]
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE P(m) == \E g : g = [i \in 0..m |-> IF i = 0 THEN c ELSE Def(g[i-1], i)]
<1>1. P(0)
  <2> DEFINE g0 == [i \in 0..0 |-> c]
  <2>1. g0 = [i \in 0..0 |-> IF i = 0 THEN c ELSE Def(g0[i-1], i)] OBVIOUS
  <2> QED BY <2>1, PfTLAPS!ZenonT(60)
<1>2. ASSUME NEW m \in Nat, P(m) PROVE P(m+1)
  <2>1. PICK g : g = [i \in 0..m |-> IF i = 0 THEN c ELSE Def(g[i-1], i)] BY <1>2, PfTLAPS!ZenonT(60)
  <2> DEFINE h == [i \in 0..(m+1) |-> IF i <= m THEN g[i] ELSE Def(g[m], m+1)]
  <2>2. \A i \in 0..(m+1) : h[i] = IF i = 0 THEN c ELSE Def(h[i-1], i)
    <3> SUFFICES ASSUME NEW i \in 0..(m+1) PROVE h[i] = IF i = 0 THEN c ELSE Def(h[i-1], i) OBVIOUS
    <3>1. CASE i <= m
      <4>1. h[i] = g[i] BY <3>1
      <4>2. i # 0 => h[i-1] = g[i-1] BY <3>1
      <4> QED BY <4>1, <4>2, <2>1, <3>1
    <3>2. CASE i = m + 1
      <4>1. h[i] = Def(g[m], m+1) /\ h[i-1] = g[m] BY <3>2
      <4> QED BY <4>1, <3>2
    <3> QED BY <3>1, <3>2
  <2>3. h = [i \in 0..(m+1) |-> IF i = 0 THEN c ELSE Def(h[i-1], i)] BY <2>2
  <2> QED BY <2>3, PfTLAPS!ZenonT(60)
<1> HIDE DEF P
<1>3. \A m \in Nat : P(m) BY <1>1, <1>2, PfNatInd, PfTLAPS!IsaT(200)
<1>4. P(n) BY <1>3
<1> QED BY <1>4, PfTLAPS!ZenonT(60) DEF P

PfPermDef(g, ss) == IF ss = {} THEN {<<>>} ELSE UNION {{Append(sq, x) : sq \in g[ss \ {x}]} : x \in ss}
PfPerms(S) == CHOOSE g : g = [ss \in SUBSET S |-> PfPermDef(g, ss)]

LEMMA PfPermUnfold == \A S : PermSeqs(S) = PfPerms(S)[S]
  BY PfTLAPS!ZenonT(60) DEF PermSeqs, PfPerms, PfPermDef

PfEnums(T) == {sq \in Seq(T) : /\ \A i, j \in 1..Len(sq) : sq[i] = sq[j] => i = j
                               /\ \A x \in T : \E i \in 1..Len(sq) : sq[i] = x}

LEMMA PfEnumsEq == ASSUME NEW S, NEW ss \in SUBSET S
  PROVE PfEnums(ss) = PfPermDef([T \in SUBSET S |-> PfEnums(T)], ss)
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE g0 == [T \in SUBSET S |-> PfEnums(T)]
<1>1. CASE ss = {}
  <2>1. PfEnums({}) = {<<>>}
    <3>1. <<>> \in PfEnums({}) BY DEF PfEnums
    <3>2. \A sq \in PfEnums({}) : sq = <<>> BY DEF PfEnums
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>1, <2>1 DEF PfPermDef
<1>2. CASE ss # {}
  <2>1. PfPermDef(g0, ss) = UNION {{Append(sq, x) : sq \in PfEnums(ss \ {x})} : x \in ss}
    <3>1. \A x \in ss : g0[ss \ {x}] = PfEnums(ss \ {x}) OBVIOUS
    <3> QED BY <1>2, <3>1 DEF PfPermDef
  <2>2. ASSUME NEW x \in ss, NEW sq \in PfEnums(ss \ {x}) PROVE Append(sq, x) \in PfEnums(ss)
    <3>1. sq \in Seq(ss \ {x}) /\ (\A i, j \in 1..Len(sq) : sq[i] = sq[j] => i = j)
          /\ (\A y \in ss \ {x} : \E i \in 1..Len(sq) : sq[i] = y)
      BY <2>2 DEF PfEnums
    <3>2. sq \in Seq(ss) /\ Len(sq) \in Nat BY <3>1
    <3>3. /\ Append(sq, x) \in Seq(ss) /\ Len(Append(sq, x)) = Len(sq) + 1
          /\ Append(sq, x)[Len(sq) + 1] = x /\ \A i \in 1..Len(sq) : Append(sq, x)[i] = sq[i] /\ sq[i] # x
      BY <3>1, <3>2, <2>2
    <3>4. \A i, j \in 1..Len(Append(sq, x)) : Append(sq, x)[i] = Append(sq, x)[j] => i = j
      BY <3>1, <3>3
    <3>5. \A y \in ss : \E i \in 1..Len(Append(sq, x)) : Append(sq, x)[i] = y
      <4> SUFFICES ASSUME NEW y \in ss PROVE \E i \in 1..Len(Append(sq, x)) : Append(sq, x)[i] = y OBVIOUS
      <4>1. CASE y = x BY <4>1, <3>3, <3>2
      <4>2. CASE y # x BY <4>2, <3>1, <3>3
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>3, <3>4, <3>5 DEF PfEnums
  <2>3. ASSUME NEW sq \in PfEnums(ss) PROVE \E x \in ss : \E sq0 \in PfEnums(ss \ {x}) : sq = Append(sq0, x)
    <3>1. sq \in Seq(ss) /\ (\A i, j \in 1..Len(sq) : sq[i] = sq[j] => i = j)
          /\ (\A y \in ss : \E i \in 1..Len(sq) : sq[i] = y)
      BY <2>3 DEF PfEnums
    <3> DEFINE n == Len(sq)
    <3>2. n \in Nat /\ n >= 1
      <4>1. PICK y \in ss : TRUE BY <1>2
      <4> QED BY <4>1, <3>1
    <3> DEFINE x == sq[n]
    <3> DEFINE sq0 == [i \in 1..(n-1) |-> sq[i]]
    <3>3. x \in ss BY <3>1, <3>2
    <3>4. \A i \in 1..(n-1) : sq[i] # x /\ sq[i] \in ss BY <3>1, <3>2
    <3>5. sq0 \in Seq(ss \ {x}) /\ Len(sq0) = n - 1 BY <3>2, <3>4
    <3>6. \A i, j \in 1..Len(sq0) : sq0[i] = sq0[j] => i = j BY <3>1, <3>2, <3>5
    <3>7. \A y \in ss \ {x} : \E i \in 1..Len(sq0) : sq0[i] = y
      <4> SUFFICES ASSUME NEW y \in ss \ {x} PROVE \E i \in 1..Len(sq0) : sq0[i] = y OBVIOUS
      <4>1. PICK i \in 1..n : sq[i] = y BY <3>1
      <4>2. i # n BY <4>1
      <4> QED BY <4>1, <4>2, <3>2, <3>5
    <3>8. sq0 \in PfEnums(ss \ {x}) BY <3>5, <3>6, <3>7 DEF PfEnums
    <3>9. sq = Append(sq0, x)
      <4>1. Append(sq0, x) \in Seq(ss) /\ Len(Append(sq0, x)) = n BY <3>3, <3>5, <3>2
      <4>2. \A i \in 1..n : Append(sq0, x)[i] = sq[i] BY <3>2, <3>5
      <4> QED BY <4>1, <4>2, <3>1, <3>2
    <3> QED BY <3>3, <3>8, <3>9
  <2>4. PfEnums(ss) \subseteq UNION {{Append(sq, x) : sq \in PfEnums(ss \ {x})} : x \in ss} BY <2>3
  <2>5. UNION {{Append(sq, x) : sq \in PfEnums(ss \ {x})} : x \in ss} \subseteq PfEnums(ss) BY <2>2
  <2>6. PfEnums(ss) = UNION {{Append(sq, x) : sq \in PfEnums(ss \ {x})} : x \in ss} BY <2>4, <2>5, PfTLAPS!ZenonT(60)
  <2> QED BY <2>1, <2>6
<1> QED BY <1>1, <1>2

LEMMA PfPermsEq == ASSUME NEW S
  PROVE PfPerms(S) = [ss \in SUBSET S |-> PfPermDef(PfPerms(S), ss)]
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE g0 == [T \in SUBSET S |-> PfEnums(T)]
<1>1. g0 = [ss \in SUBSET S |-> PfPermDef(g0, ss)]
  <2>1. \A ss \in SUBSET S : g0[ss] = PfPermDef(g0, ss) BY PfEnumsEq
  <2> QED BY <2>1, PfTLAPS!SMTT("r30")
<1>2. \E g : g = [ss \in SUBSET S |-> PfPermDef(g, ss)] BY <1>1
<1> QED BY <1>2, PfTLAPS!ZenonT(60) DEF PfPerms

PfGoodOrd(T, ord, K(_)) ==
  /\ ord \in Seq(T)
  /\ \A x \in T : \E i \in 1..Len(ord) : ord[i] = x
  /\ \A i, j \in 1..Len(ord) : ord[i] = ord[j] => i = j
  /\ \A i, j \in 1..Len(ord) : i < j => K(ord[i]) <= K(ord[j])

LEMMA PfAppendFacts == ASSUME NEW T, NEW U \in SUBSET T, NEW ou \in Seq(U), NEW x \in T
  PROVE /\ Append(ou, x) \in Seq(T)
        /\ Len(Append(ou, x)) = Len(ou) + 1
        /\ Append(ou, x)[Len(ou) + 1] = x
        /\ \A i \in 1..Len(ou) : Append(ou, x)[i] = ou[i] /\ ou[i] \in U
<1>1. ou \in Seq(T) BY PfTLAPS!SMTT("r30")
<1> QED BY <1>1, PfTLAPS!SMTT("r30")

LEMMA PfSortedPerm == ASSUME NEW S, IsFiniteSet(S), NEW K(_)
  PROVE (\A x \in S : K(x) \in Nat) => \E ord \in PermSeqs(S) : PfGoodOrd(S, ord, K)
<1> USE PfTLAPS!SMTT("r30")
<1>0. PfPerms(S) = [ss \in SUBSET S |-> PfPermDef(PfPerms(S), ss)] BY PfPermsEq
<1> DEFINE Q(T) == (\A x \in T : K(x) \in Nat) => \E ord \in PfPerms(S)[T] : PfGoodOrd(T, ord, K)
<1> DEFINE P(n) == \A T \in SUBSET S : \A c \in Seq(S) :
                      (Len(c) <= n /\ \A x \in T : \E i \in 1..Len(c) : c[i] = x) => Q(T)
<1>1. P(0)
  <2> SUFFICES ASSUME NEW T \in SUBSET S, NEW c \in Seq(S), Len(c) <= 0, \A x \in T : \E i \in 1..Len(c) : c[i] = x
               PROVE Q(T)
    OBVIOUS
  <2>1. T = {} OBVIOUS
  <2>2. PfPerms(S)[T] = {<<>>} BY <1>0, <2>1 DEF PfPermDef
  <2>3. PfGoodOrd(T, <<>>, K) BY <2>1 DEF PfGoodOrd
  <2> QED BY <2>2, <2>3
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  <2> SUFFICES ASSUME NEW T \in SUBSET S, NEW c \in Seq(S), Len(c) <= n + 1,
                      \A x \in T : \E i \in 1..Len(c) : c[i] = x,
                      \A x \in T : K(x) \in Nat
               PROVE \E ord \in PfPerms(S)[T] : PfGoodOrd(T, ord, K)
    OBVIOUS
  <2>1. CASE T = {}
    <3>1. PfPerms(S)[T] = {<<>>} BY <1>0, <2>1 DEF PfPermDef
    <3>2. PfGoodOrd(T, <<>>, K) BY <2>1 DEF PfGoodOrd
    <3> QED BY <3>1, <3>2
  <2>2. CASE T # {}
    <3>0. Len(c) \in Nat OBVIOUS
    <3>1. IsFiniteSet(T)
      <4>1. IsFiniteSet(1..Len(c)) BY <3>0, PfFinBasic
      <4>2. IsFiniteSet({c[i] : i \in 1..Len(c)}) BY <4>1, PfFinImage, PfTLAPS!IsaT(200)
      <4>3. T \subseteq {c[i] : i \in 1..Len(c)} OBVIOUS
      <4> QED BY <4>2, <4>3, PfFinBasic
    <3>2. IsFiniteSet({K(y) : y \in T}) BY <3>1, PfFinImage, PfTLAPS!IsaT(200)
    <3>3. \E mm \in {K(y) : y \in T} : \A z \in {K(y) : y \in T} : mm >= z
      <4>1. {K(y) : y \in T} \subseteq Nat /\ {K(y) : y \in T} # {} BY <2>2
      <4> QED BY <3>2, <4>1, PfMaxNat
    <3>4. PICK x \in T : \A y \in T : K(x) >= K(y) BY <3>3
    <3> DEFINE U == T \ {x}
    <3>5. PICK p \in 1..Len(c) : c[p] = x BY <3>4
    <3> DEFINE c2 == [i \in 1..(Len(c) - 1) |-> IF i < p THEN c[i] ELSE c[i+1]]
    <3>6. c2 \in Seq(S) /\ Len(c2) = Len(c) - 1 /\ Len(c2) <= n BY <3>0, <3>5
    <3>7. \A y \in U : \E i \in 1..Len(c2) : c2[i] = y
      <4> SUFFICES ASSUME NEW y \in U PROVE \E i \in 1..Len(c2) : c2[i] = y OBVIOUS
      <4>1. PICK q \in 1..Len(c) : c[q] = y OBVIOUS
      <4>2. q # p BY <4>1, <3>5
      <4>3. CASE q < p
        <5>1. q \in 1..Len(c2) /\ c2[q] = c[q] BY <4>3, <3>0, <3>5, <3>6
        <5> QED BY <5>1, <4>1, PfTLAPS!ZenonT(60)
      <4>4. CASE q > p
        <5>1. q - 1 \in 1..Len(c2) /\ c2[q-1] = c[q] BY <4>4, <3>0, <3>5, <3>6
        <5> QED BY <5>1, <4>1, PfTLAPS!ZenonT(60)
      <4>5. q < p \/ q > p BY <4>1, <4>2, <3>5
      <4> QED BY <4>3, <4>4, <4>5, PfTLAPS!ZenonT(60)
    <3>8. \A y \in U : K(y) \in Nat OBVIOUS
    <3>9. Q(U) BY <1>2, <3>6, <3>7, PfTLAPS!ZenonT(60)
    <3>10. PICK ou \in PfPerms(S)[U] : PfGoodOrd(U, ou, K) BY <3>8, <3>9
    <3> DEFINE ord == Append(ou, x)
    <3>11. ord \in PfPerms(S)[T]
      <4>1. PfPerms(S)[T] = UNION {{Append(sq, y) : sq \in PfPerms(S)[T \ {y}]} : y \in T}
        BY <1>0, <2>2 DEF PfPermDef
      <4> QED BY <4>1, <3>10
    <3>12. ou \in Seq(U) BY <3>10 DEF PfGoodOrd
    <3>13. /\ ord \in Seq(T)
           /\ Len(ord) = Len(ou) + 1
           /\ ord[Len(ou) + 1] = x
           /\ \A i \in 1..Len(ou) : ord[i] = ou[i] /\ ou[i] \in U
      BY <3>12, PfAppendFacts
    <3>14. Len(ou) \in Nat BY <3>12
    <3>15. PfGoodOrd(T, ord, K)
      <4>1. \A z \in T : \E i \in 1..Len(ord) : ord[i] = z
        <5> SUFFICES ASSUME NEW z \in T PROVE \E i \in 1..Len(ord) : ord[i] = z OBVIOUS
        <5>1. CASE z = x BY <5>1, <3>13, <3>14
        <5>2. CASE z # x
          <6>1. PICK i \in 1..Len(ou) : ou[i] = z BY <5>2, <3>10 DEF PfGoodOrd
          <6> QED BY <6>1, <3>13, <3>14
        <5> QED BY <5>1, <5>2
      <4>2. \A i, j \in 1..Len(ord) : ord[i] = ord[j] => i = j
        <5> SUFFICES ASSUME NEW i \in 1..Len(ord), NEW j \in 1..Len(ord), ord[i] = ord[j] PROVE i = j
          OBVIOUS
        <5>1. CASE i \in 1..Len(ou) /\ j \in 1..Len(ou)
          <6>1. ou[i] = ou[j] BY <5>1, <3>13
          <6> QED BY <6>1, <5>1, <3>10 DEF PfGoodOrd
        <5>2. CASE i = Len(ou) + 1 /\ j = Len(ou) + 1 BY <5>2
        <5>3. CASE i \in 1..Len(ou) /\ j = Len(ou) + 1
          <6>1. ord[i] \in U /\ ord[j] = x BY <5>3, <3>13
          <6> QED BY <6>1
        <5>4. CASE j \in 1..Len(ou) /\ i = Len(ou) + 1
          <6>1. ord[j] \in U /\ ord[i] = x BY <5>4, <3>13
          <6> QED BY <6>1
        <5> QED BY <5>1, <5>2, <5>3, <5>4, <3>13, <3>14
      <4>3. \A i, j \in 1..Len(ord) : i < j => K(ord[i]) <= K(ord[j])
        <5> SUFFICES ASSUME NEW i \in 1..Len(ord), NEW j \in 1..Len(ord), i < j PROVE K(ord[i]) <= K(ord[j])
          OBVIOUS
        <5>1. i \in 1..Len(ou) BY <3>13, <3>14
        <5>2. CASE j \in 1..Len(ou)
          <6>1. ord[i] = ou[i] /\ ord[j] = ou[j] BY <5>1, <5>2, <3>13
          <6> QED BY <6>1, <5>1, <5>2, <3>10 DEF PfGoodOrd
        <5>3. CASE j = Len(ou) + 1
          <6>1. ord[i] \in T /\ ord[j] = x BY <5>1, <5>3, <3>13
          <6> QED BY <6>1, <3>4
        <5> QED BY <5>2, <5>3, <3>13, <3>14
      <4> QED BY <3>13, <4>1, <4>2, <4>3 DEF PfGoodOrd
    <3> QED BY <3>11, <3>15
  <2> QED BY <2>1, <2>2
<1> HIDE DEF P, Q
<1>3. \A n \in Nat : P(n) BY <1>1, <1>2, PfNatInd, PfTLAPS!IsaT(200)
<1>4. PICK c \in Seq(S) : \A x \in S : \E i \in 1..Len(c) : c[i] = x BY PfFinDef
<1>5. Q(S)
  <2>1. Len(c) \in Nat OBVIOUS
  <2>2. P(Len(c)) BY <2>1, <1>3
  <2> QED BY <2>2, <1>4 DEF P
<1> QED BY <1>5, PfPermUnfold DEF Q

LEMMA PfOpStatesEq == ASSUME NEW st, NEW opsq, Len(opsq) \in Nat
  PROVE SI!OperationStates(st, opsq) =
          [i \in 0..Len(opsq) |-> IF i = 0 THEN st
                                  ELSE IF opsq[i].op = "write"
                                       THEN [SI!OperationStates(st, opsq)[i-1] EXCEPT ![opsq[i].key] = opsq[i].value]
                                       ELSE SI!OperationStates(st, opsq)[i-1]]
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE Df(v, i) == IF opsq[i].op = "write" THEN [v EXCEPT ![opsq[i].key] = opsq[i].value] ELSE v
<1>1. SI!OperationStates(st, opsq) = CHOOSE g : g = [i \in 0..Len(opsq) |-> IF i = 0 THEN st ELSE Df(g[i-1], i)]
  BY PfTLAPS!ZenonT(60) DEF SI!OperationStates
<1> HIDE DEF Df
<1>2. SI!OperationStates(st, opsq) = [i \in 0..Len(opsq) |-> IF i = 0 THEN st ELSE Df(SI!OperationStates(st, opsq)[i-1], i)]
  BY <1>1, PfFinNatDef, PfTLAPS!IsaT(200)
<1> QED BY <1>2 DEF Df


LEMMA PfOpStates == ASSUME NEW st \in [Keys -> AgVals], NEW opsq \in Seq(AgOpT), NEW u \in AgVals,
                          \A j \in 1..Len(opsq) : opsq[j].op = "write" => opsq[j].value = u
  PROVE \A i \in 0..Len(opsq) :
          /\ SI!OperationStates(st, opsq)[i] \in [Keys -> AgVals]
          /\ \A k \in Keys : SI!OperationStates(st, opsq)[i][k] =
                IF \E j \in 1..i : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE f == SI!OperationStates(st, opsq)
<1> DEFINE P(i) == i \in 0..Len(opsq) =>
          /\ f[i] \in [Keys -> AgVals]
          /\ \A k \in Keys : f[i][k] = IF \E j \in 1..i : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
<1>0. f = [i \in 0..Len(opsq) |-> IF i = 0 THEN st
                                  ELSE IF opsq[i].op = "write"
                                       THEN [f[i-1] EXCEPT ![opsq[i].key] = opsq[i].value]
                                       ELSE f[i-1]]
  BY PfOpStatesEq
<1>1. P(0) BY <1>0
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  <2> SUFFICES ASSUME n + 1 \in 0..Len(opsq) PROVE P(n+1) OBVIOUS
  <2>1. f[n] \in [Keys -> AgVals] /\ \A k \in Keys : f[n][k] = IF \E j \in 1..n : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
    BY <1>2
  <2>2. opsq[n+1] \in AgOpT OBVIOUS
  <2>3. CASE opsq[n+1].op = "write"
    <3>1. f[n+1] = [f[n] EXCEPT ![opsq[n+1].key] = opsq[n+1].value] BY <1>0, <2>3
    <3>2. opsq[n+1].value = u /\ opsq[n+1].key \in Keys BY <2>3, <2>2 DEF AgOpT
    <3>3. f[n+1] \in [Keys -> AgVals] BY <3>1, <3>2, <2>1
    <3>4. \A k \in Keys : f[n+1][k] = IF \E j \in 1..(n+1) : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
      <4> SUFFICES ASSUME NEW k \in Keys PROVE f[n+1][k] = IF \E j \in 1..(n+1) : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
        OBVIOUS
      <4>1. CASE k = opsq[n+1].key
        <5>1. f[n+1][k] = u BY <4>1, <3>1, <3>2, <2>1
        <5>2. \E j \in 1..(n+1) : opsq[j].op = "write" /\ opsq[j].key = k BY <4>1, <2>3
        <5> QED BY <5>1, <5>2
      <4>2. CASE k # opsq[n+1].key
        <5>1. f[n+1][k] = f[n][k] BY <4>2, <3>1, <3>2, <2>1
        <5>2. (\E j \in 1..(n+1) : opsq[j].op = "write" /\ opsq[j].key = k) <=> (\E j \in 1..n : opsq[j].op = "write" /\ opsq[j].key = k)
          BY <4>2
        <5> QED BY <5>1, <5>2, <2>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>3, <3>4
  <2>4. CASE opsq[n+1].op # "write"
    <3>1. f[n+1] = f[n] BY <1>0, <2>4
    <3>2. \A k \in Keys : (\E j \in 1..(n+1) : opsq[j].op = "write" /\ opsq[j].key = k) <=> (\E j \in 1..n : opsq[j].op = "write" /\ opsq[j].key = k)
      BY <2>4
    <3> QED BY <3>1, <3>2, <2>1
  <2> QED BY <2>3, <2>4
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n) BY <1>1, <1>2, PfNatInd, PfTLAPS!IsaT(200)
<1> QED BY <1>3 DEF P



LEMMA PfEffects == ASSUME NEW st \in [Keys -> AgVals], NEW opsq \in Seq(AgOpT), NEW u \in AgVals,
                          \A j \in 1..Len(opsq) : opsq[j].op = "write" => opsq[j].value = u
  PROVE /\ SI!Effects(st, opsq) \in [Keys -> AgVals]
        /\ \A k \in Keys : SI!Effects(st, opsq)[k] = IF k \in SI!WriteKeys(opsq) THEN u ELSE st[k]
<1> USE PfTLAPS!SMTT("r30")
<1>1. Len(opsq) \in 0..Len(opsq) OBVIOUS
<1>2. SI!Effects(st, opsq) = SI!OperationStates(st, opsq)[Len(opsq)] BY DEF SI!Effects
<1>3. \A k \in Keys : (k \in SI!WriteKeys(opsq)) <=> \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k
  BY DEF SI!WriteKeys
<1>4. /\ SI!OperationStates(st, opsq)[Len(opsq)] \in [Keys -> AgVals]
      /\ \A k \in Keys : SI!OperationStates(st, opsq)[Len(opsq)][k] =
            IF \E j \in 1..Len(opsq) : opsq[j].op = "write" /\ opsq[j].key = k THEN u ELSE st[k]
  BY <1>1, PfOpStates
<1> QED BY <1>2, <1>3, <1>4

LEMMA PfExecStatesEq == ASSUME NEW init, NEW ord, Len(ord) \in Nat
  PROVE SI!ExecutionStates(init, ord) =
          [j \in 0..Len(ord) |-> IF j = 0 THEN init ELSE SI!Effects(SI!ExecutionStates(init, ord)[j-1], ord[j].ops)]
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE Df(v, j) == SI!Effects(v, ord[j].ops)
<1>1. SI!ExecutionStates(init, ord) = CHOOSE g : g = [j \in 0..Len(ord) |-> IF j = 0 THEN init ELSE Df(g[j-1], j)]
  BY PfTLAPS!ZenonT(60) DEF SI!ExecutionStates
<1> HIDE DEF Df
<1>2. SI!ExecutionStates(init, ord) = [j \in 0..Len(ord) |-> IF j = 0 THEN init ELSE Df(SI!ExecutionStates(init, ord)[j-1], j)]
  BY <1>1, PfFinNatDef, PfTLAPS!IsaT(200)
<1> QED BY <1>2 DEF Df

PfTxOK(x) == /\ x.ops \in Seq(AgOpT)
             /\ x.id \in AgVals
             /\ \A j \in 1..Len(x.ops) : x.ops[j].op = "write" => x.ops[j].value = x.id

LEMMA PfExecStates == ASSUME NEW init \in [Keys -> AgVals], NEW ord, Len(ord) \in Nat,
                             \A i \in 1..Len(ord) : PfTxOK(ord[i])
  PROVE \A c \in 0..Len(ord) :
          /\ SI!ExecutionStates(init, ord)[c] \in [Keys -> AgVals]
          /\ \A k \in Keys :
               /\ (\A i \in 1..c : k \notin SI!WriteKeys(ord[i].ops)) => SI!ExecutionStates(init, ord)[c][k] = init[k]
               /\ \A i \in 1..c : (k \in SI!WriteKeys(ord[i].ops) /\ \A i2 \in (i+1)..c : k \notin SI!WriteKeys(ord[i2].ops))
                                  => SI!ExecutionStates(init, ord)[c][k] = ord[i].id
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE E == SI!ExecutionStates(init, ord)
<1> DEFINE P(c) == c \in 0..Len(ord) =>
          /\ E[c] \in [Keys -> AgVals]
          /\ \A k \in Keys :
               /\ (\A i \in 1..c : k \notin SI!WriteKeys(ord[i].ops)) => E[c][k] = init[k]
               /\ \A i \in 1..c : (k \in SI!WriteKeys(ord[i].ops) /\ \A i2 \in (i+1)..c : k \notin SI!WriteKeys(ord[i2].ops))
                                  => E[c][k] = ord[i].id
<1>0. E = [j \in 0..Len(ord) |-> IF j = 0 THEN init ELSE SI!Effects(E[j-1], ord[j].ops)]
  BY PfExecStatesEq
<1>1. P(0) BY <1>0
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  <2> SUFFICES ASSUME n + 1 \in 0..Len(ord) PROVE P(n+1) OBVIOUS
  <2>1. E[n] \in [Keys -> AgVals] BY <1>2
  <2>2. E[n+1] = SI!Effects(E[n], ord[n+1].ops) BY <1>0
  <2>3. PfTxOK(ord[n+1]) OBVIOUS
  <2>4. /\ SI!Effects(E[n], ord[n+1].ops) \in [Keys -> AgVals]
        /\ \A k \in Keys : SI!Effects(E[n], ord[n+1].ops)[k] = IF k \in SI!WriteKeys(ord[n+1].ops) THEN ord[n+1].id ELSE E[n][k]
    BY <2>1, <2>3, PfEffects DEF PfTxOK
  <2>5. E[n+1] \in [Keys -> AgVals] BY <2>2, <2>4
  <2>6. ASSUME NEW k \in Keys, \A i \in 1..(n+1) : k \notin SI!WriteKeys(ord[i].ops) PROVE E[n+1][k] = init[k]
    <3>1. E[n+1][k] = E[n][k] BY <2>6, <2>2, <2>4
    <3>2. \A i \in 1..n : k \notin SI!WriteKeys(ord[i].ops) BY <2>6
    <3> QED BY <3>1, <3>2, <1>2
  <2>7. ASSUME NEW k \in Keys, NEW i \in 1..(n+1), k \in SI!WriteKeys(ord[i].ops),
               \A i2 \in (i+1)..(n+1) : k \notin SI!WriteKeys(ord[i2].ops)
        PROVE E[n+1][k] = ord[i].id
    <3>1. CASE i = n + 1 BY <3>1, <2>7, <2>2, <2>4
    <3>2. CASE i # n + 1
      <4>1. i \in 1..n BY <3>2
      <4>2. k \notin SI!WriteKeys(ord[n+1].ops) BY <4>1, <2>7
      <4>3. E[n+1][k] = E[n][k] BY <4>2, <2>2, <2>4
      <4>4. \A i2 \in (i+1)..n : k \notin SI!WriteKeys(ord[i2].ops) BY <2>7
      <4> QED BY <4>1, <4>3, <4>4, <2>7, <1>2
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>5, <2>6, <2>7
<1> HIDE DEF P
<1>3. \A n \in Nat : P(n) BY <1>1, <1>2, PfNatInd, PfTLAPS!IsaT(200)
<1> QED BY <1>3 DEF P

LEMMA PfSplit == ASSUME NEW n \in Nat, NEW G(_), NEW th \in Int
  PROVE (/\ \A i \in 1..n : G(i) \in Int
         /\ \A i, j \in 1..n : i < j => G(i) <= G(j))
        => \E c \in 0..n : /\ \A i \in 1..c : G(i) <= th
                           /\ \A i \in (c+1)..n : G(i) > th
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME \A i \in 1..n : G(i) \in Int, \A i, j \in 1..n : i < j => G(i) <= G(j)
             PROVE \E c \in 0..n : /\ \A i \in 1..c : G(i) <= th
                                   /\ \A i \in (c+1)..n : G(i) > th
  OBVIOUS
<1> DEFINE C0 == {i \in 1..n : G(i) <= th}
<1>1. CASE C0 = {}
  <2>1. \A i \in 1..n : G(i) > th BY <1>1
  <2>2. /\ 0 \in 0..n
        /\ \A i \in 1..0 : G(i) <= th
        /\ \A i \in (0+1)..n : G(i) > th
    BY <2>1
  <2> QED BY <2>2
<1>2. CASE C0 # {}
  <2>0. IsFiniteSet(1..n) BY PfFinBasic
  <2>0b. C0 \subseteq 1..n OBVIOUS
  <2>1. IsFiniteSet(C0) BY <2>0, <2>0b, PfFinBasic, PfTLAPS!ZenonT(60)
  <2>2. PICK m \in C0 : \A y \in C0 : m >= y BY <2>1, <1>2, PfMaxNat
  <2>3. \A i \in 1..m : G(i) <= th
    <3> SUFFICES ASSUME NEW i \in 1..m PROVE G(i) <= th OBVIOUS
    <3>1. CASE i = m BY <3>1, <2>2
    <3>2. CASE i < m
      <4>1. G(i) <= G(m) BY <3>2, <2>2
      <4> QED BY <4>1, <2>2
    <3> QED BY <3>1, <3>2
  <2>4. \A i \in (m+1)..n : G(i) > th
    <3> SUFFICES ASSUME NEW i \in (m+1)..n PROVE G(i) > th OBVIOUS
    <3>1. i \notin C0 BY <2>2
    <3> QED BY <3>1
  <2> QED BY <2>3, <2>4
<1> QED BY <1>1, <1>2

PfCT == {t \in TxId : ops[t] # <<>>}
PfTx(t) == [id |-> t, ops |-> ops[t]]
PfIsW(t) == \E i \in DOMAIN ops[t] : ops[t][i].op = "write"
PfRtrOf(t) == CHOOSE r \in Router : AgRtr(r, t)
PfRTs(t) == rTxnReadTs[PfRtrOf(t)][t]
PfWTs(t) == CHOOSE c \in Nat : \A s \in Shard : \A i \in DOMAIN log[s] :
               (AgIsCE(log[s][i]) /\ log[s][i].tid = t /\ DOMAIN log[s][i].data # {}) => log[s][i].ts = c
PfKey(x) == IF PfIsW(x.id) THEN 2 * PfWTs(x.id) ELSE 2 * PfRTs(x.id) + 1

LEMMA PfSRSetMax == ASSUME AgTypeOK, NEW s \in Shard, NEW k, NEW r, AgSRSet(s, k, r) # {}
  PROVE AgMax(AgSRSet(s, k, r)) \in AgSRSet(s, k, r) /\ \A y \in AgSRSet(s, k, r) : AgMax(AgSRSet(s, k, r)) >= y
<1> USE PfTLAPS!SMTT("r30")
<1>1. DOMAIN log[s] = 1..Len(log[s]) /\ Len(log[s]) \in Nat BY PfLogTyping
<1>2. AgSRSet(s, k, r) \subseteq 1..Len(log[s]) BY <1>1 DEF AgSRSet
<1>3. IsFiniteSet(AgSRSet(s, k, r)) BY <1>1, <1>2, PfFinBasic, PfFinBasic
<1> QED BY <1>2, <1>3, PfAgMaxProp

LEMMA PfFactRts == ASSUME AgInv, NEW s \in Shard, NEW t \in TxId, AgStarted(s, t)
  PROVE txnSnapshots[s][t].ts = PfRTs(t) /\ PfRTs(t) \in Nat
<1> USE PfTLAPS!SMTT("r30")
<1>1. PICK r \in Router : /\ AgRtr(r, t)
                          /\ s \in AgShardsOf(rParticipants[r][t])
                          /\ txnSnapshots[s][t].ts = rTxnReadTs[r][t]
  BY DEF AgInv, AgR3
<1>2. AgRtr(PfRtrOf(t), t) /\ PfRtrOf(t) \in Router BY <1>1 DEF PfRtrOf
<1>3. PfRtrOf(t) = r BY <1>1, <1>2 DEF AgInv, AgR1
<1>4. txnSnapshots[s][t] \in AgSRec BY DEF AgInv, AgTypeOK
<1> QED BY <1>1, <1>3, <1>4 DEF PfRTs, AgSRec

LEMMA PfFactW1 == ASSUME AgInv, NEW t \in TxId, NEW i \in DOMAIN ops[t], ops[t][i].op = "write"
  PROVE \E idx \in DOMAIN log[catalog[ops[t][i].key]] :
           /\ AgIsCE(log[catalog[ops[t][i].key]][idx])
           /\ log[catalog[ops[t][i].key]][idx].tid = t
           /\ ops[t][i].key \in DOMAIN log[catalog[ops[t][i].key]][idx].data
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE k == ops[t][i].key
<1> DEFINE s == catalog[k]
<1>0. ops[t] \in Seq(AgOpT) /\ catalog \in [Keys -> Shard] BY DEF AgInv, AgTypeOK
<1>1. k \in Keys /\ s \in Shard BY <1>0 DEF AgOpT
<1>2. txnSnapshots[s][t].committed /\ \E j \in DOMAIN shardOps[s][t] : shardOps[s][t][j] = ops[t][i]
  BY DEF AgInv, AgC1
<1>3. PICK idx \in DOMAIN log[s] : AgIsCE(log[s][idx]) /\ log[s][idx].tid = t
  BY <1>1, <1>2 DEF AgInv, AgS5
<1>4. DOMAIN log[s][idx].data = txnSnapshots[s][t].writeSet
  BY <1>1, <1>3 DEF AgInv, AgS10
<1>5. AgStarted(s, t) /\ ~txnSnapshots[s][t].aborted BY <1>1, <1>2 DEF AgInv, AgS3, AgStarted
<1>6. txnSnapshots[s][t].writeSet = AgWK(shardOps[s][t]) BY <1>1, <1>5 DEF AgInv, AgO3
<1>7. k \in AgWK(shardOps[s][t]) BY <1>2 DEF AgWK
<1> QED BY <1>3, <1>4, <1>6, <1>7

LEMMA PfFactW2 == ASSUME AgInv, NEW s \in Shard, NEW idx \in DOMAIN log[s], AgIsCE(log[s][idx]),
                         NEW k \in DOMAIN log[s][idx].data
  PROVE /\ log[s][idx].tid \in PfCT
        /\ catalog[k] = s
        /\ log[s][idx].data[k] = log[s][idx].tid
        /\ \E i \in DOMAIN ops[log[s][idx].tid] : ops[log[s][idx].tid][i].op = "write" /\ ops[log[s][idx].tid][i].key = k
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE u == log[s][idx].tid
<1>0. u \in TxId BY PfLogTyping DEF AgInv
<1>1. txnSnapshots[s][u].committed BY DEF AgInv, AgS4
<1>2. DOMAIN log[s][idx].data = txnSnapshots[s][u].writeSet /\ log[s][idx].data[k] = u BY DEF AgInv, AgS10
<1>3. AgStarted(s, u) /\ ~txnSnapshots[s][u].aborted BY <1>0, <1>1 DEF AgInv, AgS3, AgStarted
<1>4. txnSnapshots[s][u].writeSet = AgWK(shardOps[s][u]) BY <1>0, <1>3 DEF AgInv, AgO3
<1>5. PICK j \in DOMAIN shardOps[s][u] : shardOps[s][u][j].op = "write" /\ shardOps[s][u][j].key = k
  BY <1>2, <1>4 DEF AgWK
<1>6. catalog[k] = s BY <1>0, <1>5 DEF AgInv, AgO2
<1>7. PICK i \in DOMAIN ops[u] : ops[u][i] = shardOps[s][u][j] BY <1>0, <1>1, <1>5 DEF AgInv, AgC2
<1>8. ops[u] # <<>> BY <1>7
<1> QED BY <1>0, <1>2, <1>5, <1>6, <1>7, <1>8 DEF PfCT

LEMMA PfFactU == ASSUME AgInv, NEW s1 \in Shard, NEW s2 \in Shard, NEW i1 \in DOMAIN log[s1], NEW i2 \in DOMAIN log[s2],
                        AgIsCE(log[s1][i1]), AgIsCE(log[s2][i2]), log[s1][i1].tid = log[s2][i2].tid,
                        DOMAIN log[s1][i1].data # {}, DOMAIN log[s2][i2].data # {}
  PROVE log[s1][i1].ts = log[s2][i2].ts
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE u == log[s1][i1].tid
<1>0. u \in TxId BY PfLogTyping DEF AgInv
<1>1. PICK r1 \in Router : /\ AgRtr(r1, u) /\ rInCommit[r1][u]
                           /\ IF txnSnapshots[s1][u].prepared
                              THEN /\ AgAllPrep(rParticipants[r1][u], u)
                                   /\ log[s1][i1].ts = AgTwoPCTs(rParticipants[r1][u], u)
                              ELSE AgOnePC(rParticipants[r1][u])
  BY DEF AgInv, AgK6
<1>2. PICK r2 \in Router : /\ AgRtr(r2, u) /\ rInCommit[r2][u]
                           /\ IF txnSnapshots[s2][u].prepared
                              THEN /\ AgAllPrep(rParticipants[r2][u], u)
                                   /\ log[s2][i2].ts = AgTwoPCTs(rParticipants[r2][u], u)
                              ELSE AgOnePC(rParticipants[r2][u])
  BY DEF AgInv, AgK6
<1>3. r1 = r2 BY <1>0, <1>1, <1>2 DEF AgInv, AgR1
<1> DEFINE rp == rParticipants[r1][u]
<1>4. rp \in Seq(Shard \X SUBSET {"read", "write"}) BY <1>0 DEF AgInv, AgTypeOK
<1>5. txnSnapshots[s1][u].committed /\ txnSnapshots[s2][u].committed BY DEF AgInv, AgS4
<1>6. AgStarted(s1, u) /\ AgStarted(s2, u) BY <1>5 DEF AgStarted
<1>7. txnSnapshots[s1][u].writeSet # {} /\ txnSnapshots[s2][u].writeSet # {} BY DEF AgInv, AgS10
<1>8. ASSUME NEW sx \in Shard, AgStarted(sx, u), txnSnapshots[sx][u].writeSet # {}, AgOnePC(rp)
      PROVE Len(rp) = 1 /\ sx = rp[1][1]
  <2>1. PICK r \in Router : AgRtr(r, u) /\ \E i \in DOMAIN rParticipants[r][u] :
                                rParticipants[r][u][i][1] = sx /\ "write" \in rParticipants[r][u][i][2]
    BY <1>0, <1>8 DEF AgInv, AgR4
  <2>2. r = r1 BY <1>0, <1>1, <2>1 DEF AgInv, AgR1
  <2>3. ~(\A i \in DOMAIN rp : rp[i][2] = {"read"}) BY <2>1, <2>2
  <2>4. Len(rp) = 1 BY <2>3, <1>8 DEF AgOnePC
  <2>5. PICK r3 \in Router : AgRtr(r3, u) /\ sx \in AgShardsOf(rParticipants[r3][u])
    BY <1>0, <1>8 DEF AgInv, AgR3
  <2>6. r3 = r1 BY <1>0, <1>1, <2>5 DEF AgInv, AgR1
  <2>7. DOMAIN rp = {1} BY <2>4, <1>4
  <2> QED BY <2>4, <2>5, <2>6, <2>7 DEF AgShardsOf
<1>9. CASE txnSnapshots[s1][u].prepared /\ txnSnapshots[s2][u].prepared
  BY <1>9, <1>1, <1>2, <1>3
<1>10. CASE ~txnSnapshots[s1][u].prepared \/ ~txnSnapshots[s2][u].prepared
  <2>1. AgOnePC(rp) BY <1>10, <1>1, <1>2, <1>3
  <2>2. s1 = s2 BY <2>1, <1>6, <1>7, <1>8
  <2>3. i1 = i2 BY <2>2, <1>0 DEF AgInv, AgS6
  <2> QED BY <2>2, <2>3
<1> QED BY <1>9, <1>10

LEMMA PfFactWTs == ASSUME AgInv, NEW s \in Shard, NEW idx \in DOMAIN log[s], AgIsCE(log[s][idx]),
                          DOMAIN log[s][idx].data # {}
  PROVE PfWTs(log[s][idx].tid) = log[s][idx].ts /\ log[s][idx].ts \in Nat
<1> USE PfTLAPS!SMTT("r30")
<1> DEFINE u == log[s][idx].tid
<1> DEFINE Q(c) == \A s2 \in Shard : \A i \in DOMAIN log[s2] :
               (AgIsCE(log[s2][i]) /\ log[s2][i].tid = u /\ DOMAIN log[s2][i].data # {}) => log[s2][i].ts = c
<1>1. log[s][idx].ts \in Nat BY PfLogTyping DEF AgInv
<1>2. Q(log[s][idx].ts) BY PfFactU
<1>3. Q(PfWTs(u)) /\ PfWTs(u) \in Nat BY <1>1, <1>2 DEF PfWTs
<1> QED BY <1>1, <1>3

LEMMA PfFactOrd == ASSUME AgInv, NEW s \in Shard, NEW k, NEW i \in DOMAIN log[s], NEW j \in DOMAIN log[s], i < j,
                          AgIsCE(log[s][i]), AgIsCE(log[s][j]), k \in DOMAIN log[s][i].data, k \in DOMAIN log[s][j].data
  PROVE log[s][i].ts <= txnSnapshots[s][log[s][j].tid].ts /\ log[s][i].ts < log[s][j].ts
<1> USE PfTLAPS!SMTT("r30")
<1>1. k \in Keys BY PfLogTyping DEF AgInv
<1>2. log[s][i].ts <= txnSnapshots[s][log[s][j].tid].ts BY <1>1 DEF AgInv, AgS14
<1>3. log[s][j].ts > txnSnapshots[s][log[s][j].tid].ts BY DEF AgInv, AgS8
<1>4. log[s][i].ts \in Nat /\ log[s][j].ts \in Nat /\ log[s][j].tid \in TxId BY PfLogTyping DEF AgInv
<1>5. txnSnapshots[s][log[s][j].tid].committed BY DEF AgInv, AgS4
<1>6. txnSnapshots[s][log[s][j].tid].ts \in Nat BY <1>4, <1>5 DEF AgInv, AgTypeOK, AgStarted, AgSRec
<1> QED BY <1>2, <1>3, <1>4, <1>6

PfOrdGood(ord) == PfGoodOrd(SnapshotTransactions, ord, PfKey)

LEMMA PfSTrans == ASSUME AgInv
  PROVE /\ SnapshotTransactions = {PfTx(t) : t \in PfCT}
        /\ \A x \in SnapshotTransactions : x = PfTx(x.id) /\ x.id \in PfCT /\ x.ops = ops[x.id]
<1> USE PfTLAPS!SMTT("r30")
<1>1. DOMAIN ops = TxId BY DEF AgInv, AgTypeOK
<1>2. SnapshotTransactions = {PfTx(t) : t \in PfCT} BY <1>1 DEF SnapshotTransactions, PfTx, PfCT
<1> QED BY <1>2 DEF PfTx

LEMMA PfCTStarted == ASSUME AgInv, NEW t \in PfCT
  PROVE /\ PfRTs(t) \in Nat
        /\ ops[t] \in Seq(AgOpT)
        /\ \A i \in DOMAIN ops[t] : txnSnapshots[catalog[ops[t][i].key]][t].ts = PfRTs(t)
                                    /\ catalog[ops[t][i].key] \in Shard /\ ops[t][i].key \in Keys
<1> USE PfTLAPS!SMTT("r30")
<1>0. ops[t] \in Seq(AgOpT) /\ catalog \in [Keys -> Shard] /\ t \in TxId BY DEF AgInv, AgTypeOK, PfCT
<1>1. \A i \in DOMAIN ops[t] : txnSnapshots[catalog[ops[t][i].key]][t].ts = PfRTs(t) /\ PfRTs(t) \in Nat
                               /\ catalog[ops[t][i].key] \in Shard /\ ops[t][i].key \in Keys
  <2> SUFFICES ASSUME NEW i \in DOMAIN ops[t]
               PROVE txnSnapshots[catalog[ops[t][i].key]][t].ts = PfRTs(t) /\ PfRTs(t) \in Nat
                     /\ catalog[ops[t][i].key] \in Shard /\ ops[t][i].key \in Keys
    OBVIOUS
  <2>1. ops[t][i].key \in Keys /\ catalog[ops[t][i].key] \in Shard BY <1>0 DEF AgOpT
  <2>2. txnSnapshots[catalog[ops[t][i].key]][t].committed BY <1>0 DEF AgInv, AgC1
  <2> QED BY <2>1, <2>2, <1>0, PfFactRts DEF AgStarted
<1>2. DOMAIN ops[t] # {} BY <1>0 DEF PfCT
<1> QED BY <1>0, <1>1, <1>2

LEMMA PfWriterTs == ASSUME AgInv, NEW t \in PfCT, PfIsW(t)
  PROVE PfWTs(t) \in Nat /\ PfWTs(t) > PfRTs(t)
<1> USE PfTLAPS!SMTT("r30")
<1>0. t \in TxId BY DEF PfCT
<1>1. PICK i \in DOMAIN ops[t] : ops[t][i].op = "write" BY DEF PfIsW
<1> DEFINE s == catalog[ops[t][i].key]
<1>2. PICK idx \in DOMAIN log[s] : AgIsCE(log[s][idx]) /\ log[s][idx].tid = t /\ ops[t][i].key \in DOMAIN log[s][idx].data
  BY <1>0, <1>1, PfFactW1
<1>3. s \in Shard /\ txnSnapshots[s][t].ts = PfRTs(t) /\ PfRTs(t) \in Nat BY PfCTStarted
<1>4. PfWTs(t) = log[s][idx].ts /\ log[s][idx].ts \in Nat BY <1>2, <1>3, PfFactWTs
<1>5. log[s][idx].ts > txnSnapshots[s][t].ts BY <1>2, <1>3 DEF AgInv, AgS8
<1> QED BY <1>3, <1>4, <1>5

LEMMA PfKeyNat == ASSUME AgInv PROVE \A x \in SnapshotTransactions : PfKey(x) \in Nat
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME NEW x \in SnapshotTransactions PROVE PfKey(x) \in Nat OBVIOUS
<1>1. x.id \in PfCT BY PfSTrans
<1>2. PfRTs(x.id) \in Nat BY <1>1, PfCTStarted
<1>3. PfIsW(x.id) => PfWTs(x.id) \in Nat BY <1>1, PfWriterTs
<1> QED BY <1>2, <1>3 DEF PfKey

\* a writer u of key k (in the order) has a commit entry on catalog[k] whose ts is PfWTs(u)
LEMMA PfWKFact == ASSUME AgInv, NEW u \in PfCT, NEW k, k \in SI!WriteKeys(ops[u])
  PROVE /\ k \in Keys
        /\ PfIsW(u)
        /\ catalog[k] \in Shard
        /\ \E idx \in DOMAIN log[catalog[k]] : /\ AgIsCE(log[catalog[k]][idx])
                                               /\ log[catalog[k]][idx].tid = u
                                               /\ k \in DOMAIN log[catalog[k]][idx].data
                                               /\ PfWTs(u) = log[catalog[k]][idx].ts
<1> USE PfTLAPS!SMTT("r30")
<1>0. u \in TxId /\ ops[u] \in Seq(AgOpT) /\ catalog \in [Keys -> Shard] BY DEF AgInv, AgTypeOK, PfCT
<1>1. PICK i \in 1..Len(ops[u]) : ops[u][i].op = "write" /\ ops[u][i].key = k BY DEF SI!WriteKeys
<1>2. k \in Keys /\ catalog[k] \in Shard /\ i \in DOMAIN ops[u] BY <1>0, <1>1 DEF AgOpT
<1>3. PICK idx \in DOMAIN log[catalog[k]] : /\ AgIsCE(log[catalog[k]][idx])
                                            /\ log[catalog[k]][idx].tid = u
                                            /\ k \in DOMAIN log[catalog[k]][idx].data
  BY <1>0, <1>1, <1>2, PfFactW1
<1>4. PfWTs(u) = log[catalog[k]][idx].ts BY <1>2, <1>3, PfFactWTs
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF PfIsW

LEMMA PfComplete == ASSUME AgInv, NEW t \in PfCT, NEW st \in [Keys -> AgVals],
                           \A k \in Keys : st[k] = AgSRV(catalog[k], k, PfRTs(t))
  PROVE SI!Complete(st, ops[t])
<1> USE PfTLAPS!SMTT("r30")
<1>0. t \in TxId /\ ops[t] \in Seq(AgOpT) BY DEF AgInv, AgTypeOK, PfCT
<1> SUFFICES ASSUME NEW i \in 1..Len(ops[t]), ops[t][i].op = "read"
             PROVE ops[t][i].value = SI!OperationStates(st, ops[t])[i-1][ops[t][i].key]
  BY DEF SI!Complete
<1> DEFINE k == ops[t][i].key
<1>1. k \in Keys /\ i \in DOMAIN ops[t] BY <1>0 DEF AgOpT
<1>2. \A j \in 1..Len(ops[t]) : ops[t][j].op = "write" => ops[t][j].value = t BY <1>0 DEF AgInv, AgC1
<1>3. i - 1 \in 0..Len(ops[t]) BY <1>0
<1>4. SI!OperationStates(st, ops[t])[i-1][k] =
        IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k THEN t ELSE st[k]
  BY <1>0, <1>1, <1>2, <1>3, PfOpStates DEF AgVals
<1>5. ops[t][i].value =
        IF \E j \in 1..(i-1) : ops[t][j].op = "write" /\ ops[t][j].key = k
        THEN t ELSE AgSRV(catalog[k], k, txnSnapshots[catalog[k]][t].ts)
  BY <1>0, <1>1 DEF AgInv, AgC3
<1>6. txnSnapshots[catalog[k]][t].ts = PfRTs(t) BY <1>1, PfCTStarted
<1> QED BY <1>1, <1>4, <1>5, <1>6



LEMMA PfOrdFacts == ASSUME AgInv, NEW ord, PfOrdGood(ord)
  PROVE /\ ord \in Seq(SnapshotTransactions)
        /\ Len(ord) \in Nat
        /\ \A i \in 1..Len(ord) : /\ ord[i] \in SnapshotTransactions
                                  /\ ord[i] = PfTx(ord[i].id)
                                  /\ ord[i].id \in PfCT
                                  /\ ord[i].ops = ops[ord[i].id]
                                  /\ PfKey(ord[i]) \in Nat
        /\ \A t \in PfCT : \E i \in 1..Len(ord) : ord[i] = PfTx(t)
        /\ \A i, j \in 1..Len(ord) : ord[i].id = ord[j].id => i = j
        /\ \A i, j \in 1..Len(ord) : i < j => PfKey(ord[i]) <= PfKey(ord[j])
<1> USE PfTLAPS!SMTT("r30")
<1>1. ord \in Seq(SnapshotTransactions) BY DEF PfOrdGood, PfGoodOrd
<1>2. \A i \in 1..Len(ord) : /\ ord[i] \in SnapshotTransactions
                             /\ ord[i] = PfTx(ord[i].id)
                             /\ ord[i].id \in PfCT
                             /\ ord[i].ops = ops[ord[i].id]
                             /\ PfKey(ord[i]) \in Nat
  BY <1>1, PfSTrans, PfKeyNat
<1>3. \A t \in PfCT : \E i \in 1..Len(ord) : ord[i] = PfTx(t)
  <2> SUFFICES ASSUME NEW t \in PfCT PROVE \E i \in 1..Len(ord) : ord[i] = PfTx(t) OBVIOUS
  <2>1. PfTx(t) \in SnapshotTransactions BY PfSTrans
  <2> QED BY <2>1 DEF PfOrdGood, PfGoodOrd
<1>4. \A i, j \in 1..Len(ord) : ord[i].id = ord[j].id => i = j
  <2> SUFFICES ASSUME NEW i \in 1..Len(ord), NEW j \in 1..Len(ord), ord[i].id = ord[j].id PROVE i = j OBVIOUS
  <2>1. ord[i] = ord[j] BY <1>2
  <2> QED BY <2>1 DEF PfOrdGood, PfGoodOrd
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF PfOrdGood, PfGoodOrd

LEMMA PfCutExists == ASSUME AgInv, NEW ord, PfOrdGood(ord), NEW j \in 1..Len(ord)
  PROVE \E c \in 0..(j-1) :
          /\ \A i \in 1..Len(ord) : PfIsW(ord[i].id) => (i <= c <=> PfWTs(ord[i].id) <= PfRTs(ord[j].id))
          /\ PfIsW(ord[j].id) => \A i \in (c+1)..Len(ord) : PfKey(ord[i]) > 2 * PfRTs(ord[j].id) + 1
<1> USE PfTLAPS!SMTT("r30")
<1>0. /\ Len(ord) \in Nat
      /\ \A i \in 1..Len(ord) : ord[i].id \in PfCT /\ PfKey(ord[i]) \in Nat
      /\ \A i, i2 \in 1..Len(ord) : i < i2 => PfKey(ord[i]) <= PfKey(ord[i2])
  BY PfOrdFacts
<1> DEFINE t == ord[j].id
<1> DEFINE R == PfRTs(t)
<1>1. t \in PfCT /\ R \in Nat BY <1>0, PfCTStarted
<1>2. \A i \in 1..Len(ord) : PfIsW(ord[i].id) => PfWTs(ord[i].id) \in Nat /\ PfKey(ord[i]) = 2 * PfWTs(ord[i].id)
  BY <1>0, PfWriterTs DEF PfKey
<1>3. CASE PfIsW(t)
  <2> DEFINE G(i) == PfKey(ord[i])
  <2>1. /\ \A i \in 1..Len(ord) : G(i) \in Int
        /\ \A i, i2 \in 1..Len(ord) : i < i2 => G(i) <= G(i2)
    BY <1>0
  <2>1a. Len(ord) \in Nat /\ 2 * R + 1 \in Int BY <1>0, <1>1
  <2> HIDE DEF G
  <2>2. \E c \in 0..Len(ord) : /\ \A i \in 1..c : G(i) <= 2 * R + 1
                               /\ \A i \in (c+1)..Len(ord) : G(i) > 2 * R + 1
    BY <2>1, <2>1a, PfSplit, PfTLAPS!IsaT(200)
  <2>3. PICK c \in 0..Len(ord) : /\ \A i \in 1..c : G(i) <= 2 * R + 1
                                 /\ \A i \in (c+1)..Len(ord) : G(i) > 2 * R + 1
    BY <2>2
  <2>4. PfWTs(t) > R /\ PfWTs(t) \in Nat BY <1>1, <1>3, PfWriterTs
  <2>5. G(j) > 2 * R + 1 BY <2>4, <1>1, <1>2, <1>3 DEF G
  <2>6. c \in 0..(j-1) BY <2>3, <2>5, <1>0, <1>1, <2>4 DEF G
  <2>7. \A i \in 1..Len(ord) : PfIsW(ord[i].id) => (i <= c <=> PfWTs(ord[i].id) <= R)
    <3> SUFFICES ASSUME NEW i \in 1..Len(ord), PfIsW(ord[i].id) PROVE i <= c <=> PfWTs(ord[i].id) <= R
      OBVIOUS
    <3>1. G(i) = 2 * PfWTs(ord[i].id) /\ PfWTs(ord[i].id) \in Nat BY <1>2 DEF G
    <3>2. i <= c => G(i) <= 2 * R + 1 BY <2>3
    <3>3. i > c => G(i) > 2 * R + 1 BY <2>3, <1>0
    <3> QED BY <3>1, <3>2, <3>3, <1>1
  <2> QED BY <2>3, <2>6, <2>7 DEF G
<1>4. CASE ~PfIsW(t)
  <2>1. PfKey(ord[j]) = 2 * R + 1 BY <1>4 DEF PfKey
  <2>2. \A i \in 1..Len(ord) : PfIsW(ord[i].id) => (i <= j - 1 <=> PfWTs(ord[i].id) <= R)
    <3> SUFFICES ASSUME NEW i \in 1..Len(ord), PfIsW(ord[i].id) PROVE i <= j - 1 <=> PfWTs(ord[i].id) <= R
      OBVIOUS
    <3>1. PfKey(ord[i]) = 2 * PfWTs(ord[i].id) /\ PfWTs(ord[i].id) \in Nat BY <1>2
    <3>2. i # j BY <1>4
    <3>3. i < j => PfKey(ord[i]) <= PfKey(ord[j]) BY <1>0
    <3>4. i > j => PfKey(ord[j]) <= PfKey(ord[i]) BY <1>0
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>1, <1>1
  <2>3. j - 1 \in 0..(j-1) BY <1>0
  <2> QED BY <2>2, <2>3, <1>4
<1> QED BY <1>3, <1>4

LEMMA PfVisState == ASSUME AgInv, NEW ord, PfOrdGood(ord), NEW c \in 0..Len(ord), NEW R \in Nat,
                           \A i \in 1..Len(ord) : PfIsW(ord[i].id) => (i <= c <=> PfWTs(ord[i].id) <= R)
  PROVE \A k \in Keys : SI!ExecutionStates(InitialState, ord)[c][k] = AgSRV(catalog[k], k, R)
<1> USE PfTLAPS!SMTT("r30")
<1>0. /\ ord \in Seq(SnapshotTransactions)
      /\ Len(ord) \in Nat
      /\ \A i \in 1..Len(ord) : /\ ord[i] = PfTx(ord[i].id)
                                /\ ord[i].id \in PfCT
                                /\ ord[i].ops = ops[ord[i].id]
                                /\ PfKey(ord[i]) \in Nat
      /\ \A t \in PfCT : \E i \in 1..Len(ord) : ord[i] = PfTx(t)
      /\ \A i, j \in 1..Len(ord) : ord[i].id = ord[j].id => i = j
      /\ \A i, j \in 1..Len(ord) : i < j => PfKey(ord[i]) <= PfKey(ord[j])
  BY PfOrdFacts
<1> SUFFICES ASSUME NEW k \in Keys PROVE SI!ExecutionStates(InitialState, ord)[c][k] = AgSRV(catalog[k], k, R)
  OBVIOUS
<1> DEFINE E == SI!ExecutionStates(InitialState, ord)
<1> DEFINE s == catalog[k]
<1> DEFINE SR == AgSRSet(s, k, R)
<1>1. s \in Shard BY DEF AgInv, AgTypeOK
<1>2. InitialState \in [Keys -> AgVals] BY DEF InitialState, AgVals
<1>3. \A i \in 1..Len(ord) : PfTxOK(ord[i])
  <2> SUFFICES ASSUME NEW i \in 1..Len(ord) PROVE PfTxOK(ord[i]) OBVIOUS
  <2>1. ord[i].id \in PfCT /\ ord[i].ops = ops[ord[i].id] BY <1>0
  <2>2. ops[ord[i].id] \in Seq(AgOpT) /\ ord[i].id \in TxId BY <2>1 DEF AgInv, AgTypeOK, PfCT
  <2>3. \A j \in 1..Len(ops[ord[i].id]) : ops[ord[i].id][j].op = "write" => ops[ord[i].id][j].value = ord[i].id
    BY <2>2 DEF AgInv, AgC1
  <2> QED BY <2>1, <2>2, <2>3 DEF PfTxOK, AgVals
<1>4. /\ (\A i \in 1..c : k \notin SI!WriteKeys(ord[i].ops)) => E[c][k] = InitialState[k]
      /\ \A i \in 1..c : (k \in SI!WriteKeys(ord[i].ops) /\ \A i2 \in (i+1)..c : k \notin SI!WriteKeys(ord[i2].ops))
                         => E[c][k] = ord[i].id
  BY <1>0, <1>2, <1>3, PfExecStates
<1>5. ASSUME NEW i \in 1..Len(ord), k \in SI!WriteKeys(ord[i].ops)
      PROVE /\ PfIsW(ord[i].id)
            /\ \E idx \in DOMAIN log[s] : /\ AgIsCE(log[s][idx])
                                          /\ log[s][idx].tid = ord[i].id
                                          /\ k \in DOMAIN log[s][idx].data
                                          /\ PfWTs(ord[i].id) = log[s][idx].ts
  BY <1>0, <1>5, PfWKFact
<1>6. CASE SR = {}
  <2>1. \A i \in 1..c : k \notin SI!WriteKeys(ord[i].ops)
    <3> SUFFICES ASSUME NEW i \in 1..c, k \in SI!WriteKeys(ord[i].ops) PROVE FALSE OBVIOUS
    <3>1. i \in 1..Len(ord) BY <1>0
    <3>2. PICK idx \in DOMAIN log[s] : /\ AgIsCE(log[s][idx])
                                       /\ log[s][idx].tid = ord[i].id
                                       /\ k \in DOMAIN log[s][idx].data
                                       /\ PfWTs(ord[i].id) = log[s][idx].ts
      BY <3>1, <1>5
    <3>3. PfIsW(ord[i].id) BY <3>1, <1>5
    <3>4. PfWTs(ord[i].id) <= R BY <3>1, <3>3
    <3>5. idx \in SR BY <3>2, <3>4 DEF AgSRSet
    <3> QED BY <3>5, <1>6
  <2>2. AgSRV(s, k, R) = NoValue BY <1>6 DEF AgSRV
  <2> QED BY <2>1, <2>2, <1>4 DEF InitialState
<1>7. CASE SR # {}
  <2>1. AgMax(SR) \in SR /\ \A y \in SR : AgMax(SR) >= y BY <1>1, <1>7, PfSRSetMax DEF AgInv
  <2> DEFINE m == AgMax(SR)
  <2> DEFINE w == log[s][m].tid
  <2>2. m \in DOMAIN log[s] /\ AgIsCE(log[s][m]) /\ k \in DOMAIN log[s][m].data /\ log[s][m].ts <= R
    BY <2>1 DEF AgSRSet
  <2>3. AgSRV(s, k, R) = log[s][m].data[k] BY <1>7 DEF AgSRV
  <2>4. w \in PfCT /\ log[s][m].data[k] = w /\ \E i \in DOMAIN ops[w] : ops[w][i].op = "write" /\ ops[w][i].key = k
    BY <1>1, <2>2, PfFactW2
  <2>5. PfWTs(w) = log[s][m].ts BY <1>1, <2>2, PfFactWTs
  <2>6. PICK iw \in 1..Len(ord) : ord[iw] = PfTx(w) BY <2>4, <1>0
  <2>7. ord[iw].id = w /\ ord[iw].ops = ops[w] BY <2>6 DEF PfTx
  <2>8. ops[w] \in Seq(AgOpT) BY <2>4 DEF AgInv, AgTypeOK, PfCT
  <2>9. k \in SI!WriteKeys(ord[iw].ops) BY <2>4, <2>7, <2>8 DEF SI!WriteKeys
  <2>10. PfIsW(w) /\ iw <= c BY <2>2, <2>5, <2>7, <2>9, <1>5
  <2>11. \A i2 \in (iw+1)..c : k \notin SI!WriteKeys(ord[i2].ops)
    <3> SUFFICES ASSUME NEW i2 \in (iw+1)..c, k \in SI!WriteKeys(ord[i2].ops) PROVE FALSE OBVIOUS
    <3> DEFINE u == ord[i2].id
    <3>1. i2 \in 1..Len(ord) BY <1>0
    <3>2. PICK idx \in DOMAIN log[s] : /\ AgIsCE(log[s][idx])
                                       /\ log[s][idx].tid = u
                                       /\ k \in DOMAIN log[s][idx].data
                                       /\ PfWTs(u) = log[s][idx].ts
      BY <3>1, <1>5
    <3>3. PfIsW(u) BY <3>1, <1>5
    <3>4. PfWTs(u) <= R BY <3>1, <3>3
    <3>5. idx \in SR BY <3>2, <3>4 DEF AgSRSet
    <3>6. idx <= m BY <3>5, <2>1
    <3>7. u # w BY <3>1, <2>7, <1>0
    <3>8. idx # m BY <3>2, <3>7
    <3>9. log[s][idx].ts < log[s][m].ts BY <3>2, <3>6, <3>8, <2>2, <1>1, PfFactOrd
    <3>10. PfKey(ord[iw]) <= PfKey(ord[i2]) BY <3>1, <1>0
    <3>11. PfKey(ord[iw]) = 2 * PfWTs(w) /\ PfKey(ord[i2]) = 2 * PfWTs(u) BY <2>7, <2>10, <3>3 DEF PfKey
    <3>12. PfWTs(u) \in Nat /\ PfWTs(w) \in Nat BY <3>1, <3>3, <2>4, <2>10, <1>0, PfWriterTs
    <3> QED BY <3>2, <2>5, <3>9, <3>10, <3>11, <3>12
  <2> QED BY <1>4, <2>3, <2>4, <2>7, <2>9, <2>10, <2>11
<1> QED BY <1>6, <1>7

LEMMA PfNoConfW == ASSUME AgInv, NEW ord, PfOrdGood(ord), NEW j \in 1..Len(ord), PfIsW(ord[j].id),
                          NEW c \in 0..(j-1),
                          \A i \in (c+1)..Len(ord) : PfKey(ord[i]) > 2 * PfRTs(ord[j].id) + 1
  PROVE SI!NoConf(ord, j, c)
<1> USE PfTLAPS!SMTT("r30")
<1>0. /\ Len(ord) \in Nat
      /\ \A i \in 1..Len(ord) : /\ ord[i] = PfTx(ord[i].id)
                                /\ ord[i].id \in PfCT
                                /\ ord[i].ops = ops[ord[i].id]
                                /\ PfKey(ord[i]) \in Nat
      /\ \A i, i2 \in 1..Len(ord) : ord[i].id = ord[i2].id => i = i2
      /\ \A i, i2 \in 1..Len(ord) : i < i2 => PfKey(ord[i]) <= PfKey(ord[i2])
  BY PfOrdFacts
<1> SUFFICES ASSUME NEW j2 \in (c+1)..(j-1), NEW k, k \in SI!WriteKeys(ord[j2].ops), k \in SI!WriteKeys(ord[j].ops)
             PROVE FALSE
  BY DEF SI!NoConf
<1> DEFINE t == ord[j].id
<1> DEFINE u == ord[j2].id
<1> DEFINE R == PfRTs(t)
<1>1. j2 \in 1..Len(ord) BY <1>0
<1>2. t \in PfCT /\ u \in PfCT /\ ord[j].ops = ops[t] /\ ord[j2].ops = ops[u] BY <1>0, <1>1
<1>3. k \in Keys /\ catalog[k] \in Shard BY <1>2, PfWKFact
<1> DEFINE s == catalog[k]
<1>4. PICK it \in DOMAIN log[s] : /\ AgIsCE(log[s][it]) /\ log[s][it].tid = t
                                  /\ k \in DOMAIN log[s][it].data /\ PfWTs(t) = log[s][it].ts
  BY <1>2, PfWKFact
<1>5. PICK iu \in DOMAIN log[s] : /\ AgIsCE(log[s][iu]) /\ log[s][iu].tid = u
                                  /\ k \in DOMAIN log[s][iu].data /\ PfWTs(u) = log[s][iu].ts
  BY <1>2, PfWKFact
<1>6. PfIsW(u) BY <1>2, PfWKFact
<1>7. PfWTs(u) \in Nat /\ PfWTs(t) \in Nat /\ R \in Nat BY <1>2, <1>6, PfWriterTs, PfCTStarted
<1>8. PfKey(ord[j2]) = 2 * PfWTs(u) /\ PfKey(ord[j]) = 2 * PfWTs(t) BY <1>6 DEF PfKey
<1>9. PfWTs(u) > R BY <1>1, <1>7, <1>8
<1>10a. PfKey(ord[j2]) <= PfKey(ord[j]) BY <1>0, <1>1
<1>10. PfWTs(u) <= PfWTs(t) BY <1>10a, <1>7, <1>8
<1>11. u # t BY <1>0, <1>1
<1>12. iu # it BY <1>4, <1>5, <1>11
<1>13a. txnSnapshots[s][t].committed BY <1>3, <1>4 DEF AgInv, AgS4
<1>13. txnSnapshots[s][t].ts = R BY <1>13a, <1>3, <1>2, PfFactRts DEF AgStarted, PfCT
<1>13b. DOMAIN log[s] = 1..Len(log[s]) BY <1>3, PfLogTyping DEF AgInv
<1>14. CASE iu < it
  <2>1. log[s][iu].ts <= txnSnapshots[s][t].ts BY <1>3, <1>4, <1>5, <1>14, PfFactOrd
  <2> QED BY <2>1, <1>13, <1>5, <1>9, <1>7
<1>15. CASE it < iu
  <2>1. log[s][it].ts < log[s][iu].ts BY <1>3, <1>4, <1>5, <1>15, PfFactOrd
  <2> QED BY <2>1, <1>4, <1>5, <1>10, <1>7
<1> QED BY <1>12, <1>14, <1>15, <1>13b



LEMMA PfOrdTxOK == ASSUME AgInv, NEW ord, PfOrdGood(ord)
  PROVE /\ \A i \in 1..Len(ord) : PfTxOK(ord[i])
        /\ InitialState \in [Keys -> AgVals]
        /\ Len(ord) \in Nat
<1> USE PfTLAPS!SMTT("r30")
<1>0. /\ Len(ord) \in Nat
      /\ \A i \in 1..Len(ord) : ord[i].id \in PfCT /\ ord[i].ops = ops[ord[i].id]
  BY PfOrdFacts
<1>1. \A i \in 1..Len(ord) : PfTxOK(ord[i])
  <2> SUFFICES ASSUME NEW i \in 1..Len(ord) PROVE PfTxOK(ord[i]) OBVIOUS
  <2>1. ord[i].id \in PfCT /\ ord[i].ops = ops[ord[i].id] BY <1>0
  <2>2. ops[ord[i].id] \in Seq(AgOpT) /\ ord[i].id \in TxId BY <2>1 DEF AgInv, AgTypeOK, PfCT
  <2>3. \A j \in 1..Len(ops[ord[i].id]) : ops[ord[i].id][j].op = "write" => ops[ord[i].id][j].value = ord[i].id
    BY <2>2 DEF AgInv, AgC1
  <2> QED BY <2>1, <2>2, <2>3 DEF PfTxOK, AgVals
<1>2. InitialState \in [Keys -> AgVals] BY DEF InitialState, AgVals
<1> QED BY <1>0, <1>1, <1>2

LEMMA PfSIMain == AgInv => SnapshotIsolation
<1> USE PfTLAPS!SMTT("r30")
<1> SUFFICES ASSUME AgInv PROVE SnapshotIsolation OBVIOUS
<1> DEFINE S == SnapshotTransactions
<1>1. IsFiniteSet(S)
  <2>1. IsFiniteSet(PfCT) BY DEF AgInv, AgC4, PfCT
  <2>2. S = {PfTx(t) : t \in PfCT} BY PfSTrans
  <2> QED BY <2>1, <2>2, PfFinImage, PfTLAPS!IsaT(200)
<1>2. SI!WellFormed(InitialState, S)
  <2>1. InitialState \in [Keys -> TxId \cup {NoValue}] BY DEF InitialState
  <2>2. \A x \in S : x.ops \in Seq(SI!Operation)
    <3> SUFFICES ASSUME NEW x \in S PROVE x.ops \in Seq(SI!Operation) OBVIOUS
    <3>1. x.id \in PfCT /\ x.ops = ops[x.id] BY PfSTrans
    <3>2. ops[x.id] \in Seq(AgOpT) BY <3>1 DEF AgInv, AgTypeOK, PfCT
    <3>3. AgOpT = SI!Operation BY DEF AgOpT, SI!Operation, AgVals
    <3> QED BY <3>1, <3>2, <3>3
  <2>3. \A x, y \in S : x.id = y.id => x = y BY PfSTrans
  <2>4. SI!IsFiniteSet(S) BY <1>1 DEF SI!IsFiniteSet, IsFiniteSet
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF SI!WellFormed
<1>3. PICK ord \in PermSeqs(S) : PfGoodOrd(S, ord, PfKey)
  <2>1. \A x \in S : PfKey(x) \in Nat BY PfKeyNat
  <2> QED BY <1>1, <2>1, PfSortedPerm, PfTLAPS!IsaT(200)
<1>4. SI!ExecutionSatisfiesSI(InitialState, ord)
  <2> DEFINE E == SI!ExecutionStates(InitialState, ord)
  <2> SUFFICES ASSUME NEW j \in 1..Len(ord) PROVE \E cut \in 0..(j-1) : SI!SnapshotAt(E, ord, j, cut)
    BY DEF SI!ExecutionSatisfiesSI
  <2>0. PfOrdGood(ord) BY <1>3 DEF PfOrdGood
  <2>1. PICK c \in 0..(j-1) :
          /\ \A i \in 1..Len(ord) : PfIsW(ord[i].id) => (i <= c <=> PfWTs(ord[i].id) <= PfRTs(ord[j].id))
          /\ PfIsW(ord[j].id) => \A i \in (c+1)..Len(ord) : PfKey(ord[i]) > 2 * PfRTs(ord[j].id) + 1
    BY <2>0, PfCutExists
  <2> DEFINE t == ord[j].id
  <2>2. t \in PfCT /\ ord[j].ops = ops[t] /\ Len(ord) \in Nat BY <2>0, PfOrdFacts
  <2>3. PfRTs(t) \in Nat BY <2>2, PfCTStarted
  <2>4. c \in 0..Len(ord) BY <2>2
  <2>5. \A k \in Keys : E[c][k] = AgSRV(catalog[k], k, PfRTs(t)) BY <2>0, <2>1, <2>3, <2>4, PfVisState
  <2>6. E[c] \in [Keys -> AgVals]
    <3>1. /\ \A i \in 1..Len(ord) : PfTxOK(ord[i])
          /\ InitialState \in [Keys -> AgVals]
          /\ Len(ord) \in Nat
      BY <2>0, PfOrdTxOK
    <3> QED BY <3>1, <2>4, PfExecStates
  <2>7. SI!Complete(E[c], ord[j].ops) BY <2>2, <2>5, <2>6, PfComplete
  <2>8. SI!NoConf(ord, j, c)
    <3>1. CASE PfIsW(t) BY <2>0, <2>1, <3>1, PfNoConfW
    <3>2. CASE ~PfIsW(t)
      <4>1. ops[t] \in Seq(AgOpT) BY <2>2 DEF AgInv, AgTypeOK, PfCT
      <4>2. SI!WriteKeys(ord[j].ops) = {} BY <3>2, <2>2, <4>1 DEF SI!WriteKeys, PfIsW
      <4> QED BY <4>2 DEF SI!NoConf
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>7, <2>8 DEF SI!SnapshotAt
<1>5. SI!Orders(S) = PermSeqs(S) BY PfTLAPS!ZenonT(60) DEF SI!Orders, SI!PermSeqs, PermSeqs
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF SnapshotIsolation, SI!SnapshotIsolation
\* END AGENT HELPERS

THEOREM SnapshotIsolationCorrect == /\ ((Spec /\ []SingleWritePerKey) => []SnapshotIsolation)
    /\ (GivenInvariant => SnapshotIsolation)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
<1> USE PfTLAPS!SMTT("r30")
<1>1. GivenInvariant => SnapshotIsolation BY PfSIMain DEF GivenInvariant
<1>2. Init => GivenInvariant BY PfInitInv DEF GivenInvariant
<1>3. GivenInvariant /\ Next => GivenInvariant' BY PfNext DEF GivenInvariant
<1>4. [][GivenInvariant /\ Next => GivenInvariant']_vars BY <1>3, PfTLAPS!LS4T(120)
<1>5. GivenInvariant /\ [Next]_vars => GivenInvariant' BY <1>3, PfStutter DEF GivenInvariant
<1>6. Spec => []GivenInvariant BY <1>2, <1>5, PfTLAPS!LS4T(120) DEF Spec
<1>7. (Spec /\ []SingleWritePerKey) => []SnapshotIsolation BY <1>6, <1>1, PfTLAPS!LS4T(120)
<1> QED BY <1>1, <1>2, <1>4, <1>7
\* END AGENT PROOF MongoDB/MultiShardTxnSnapshot_SnapshotIsolationCorrect.tla
====
