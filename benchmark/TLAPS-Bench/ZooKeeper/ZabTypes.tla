---- MODULE ZabTypes ----
EXTENDS ZabDefs

\* Domain and field sorts implicit in the Veil state. The source leaves
\* sequence reads outside their domain unspecified, so no index/length
\* relationship is asserted here.
ZabZxid == Int \X Int
ZabTxn(t) ==
    /\ DOMAIN t = {"zxid", "value", "ackSid", "epoch"}
    /\ t.zxid \in ZabZxid
    /\ t.ackSid \subseteq Server
    /\ t.epoch \in Int
ZabAckSidsUnique(S) == \A r, q \in S: r.sid = q.sid => r = q
ZabStateTypes ==
    /\ state \in [Server -> {LOOKING, FOLLOWING, LEADING}]
    /\ zabState \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}]
    /\ acceptedEpoch \in [Server -> Int]
    /\ currentEpoch \in [Server -> Int]
    /\ sendCounter \in [Server -> Int]
    /\ lastCommitted \in [Server -> [index: Int, zxid: ZabZxid]]
    /\ learners \in [Server -> SUBSET Server]
    /\ connectInfo \in [Server -> Server \cup {NullPoint}]
    /\ leaderOracle \in Server \cup {NullPoint}
    /\ epochLeader \in [1..MAXEPOCH -> SUBSET Server]
    /\ \A s \in Server:
        /\ \A k \in DOMAIN history[s]: ZabTxn(history[s][k])
        /\ cepochRecv[s] \subseteq [sid: Server, connected: BOOLEAN, epoch: Int]
        /\ ackldRecv[s] \subseteq [sid: Server, connected: BOOLEAN]
        /\ ZabAckSidsUnique(cepochRecv[s])
        /\ ZabAckSidsUnique(ackeRecv[s])
        /\ ZabAckSidsUnique(ackldRecv[s])

====
