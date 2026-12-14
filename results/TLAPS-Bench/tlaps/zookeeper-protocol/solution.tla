---- MODULE Zab ----
EXTENDS ZabDefs

\* BEGIN AGENT HELPERS
LOCAL ZFS == INSTANCE FiniteSetTheorems
LOCAL ZST == INSTANCE SequenceTheorems
LOCAL ZFSE == INSTANCE FiniteSetsExtTheorems

LEMMA ZBridgeFS == \A S : (ZFS!IsFiniteSet(S) <=> IsFiniteSet(S)) /\ ZFS!Cardinality(S) = Cardinality(S)
  BY DEF ZFS!IsFiniteSet, ZFS!Cardinality, IsFiniteSet, Cardinality

(***************************************************************************)
(* Quorum lemmas                                                           *)
(***************************************************************************)
LEMMA ZQuorumInter == \A Q1, Q2 \in Quorums : Q1 \cap Q2 /= {}
<1> SUFFICES ASSUME NEW Q1 \in Quorums, NEW Q2 \in Quorums PROVE Q1 \cap Q2 /= {}
  OBVIOUS
<1>1. Q1 \subseteq Server /\ Q2 \subseteq Server BY DEF Quorums
<1>2. Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat /\ Cardinality(Server) \in Nat
  BY <1>1, ServerFinite, ZFS!FS_Subset, ZFS!FS_CardinalityType, ZBridgeFS
<1>3. Cardinality(Q1) + Cardinality(Q2) > Cardinality(Server)
  BY <1>2 DEF Quorums
<1> QED BY <1>1, <1>3, ServerFinite, ZFS!FS_MajoritiesIntersect, ZBridgeFS

LEMMA ZQuorumSuperset == ASSUME NEW Q \in Quorums, NEW P \in SUBSET Server, Q \subseteq P
                         PROVE P \in Quorums
<1>1. Q \subseteq Server BY DEF Quorums
<1>2. Cardinality(Q) <= Cardinality(P) /\ Cardinality(P) \in Nat /\ Cardinality(Q) \in Nat
  BY <1>1, ServerFinite, ZFS!FS_Subset, ZFS!FS_CardinalityType, ZBridgeFS
<1>3. Cardinality(Server) \in Nat BY ServerFinite, ZFS!FS_CardinalityType, ZBridgeFS
<1> QED BY <1>2, <1>3 DEF Quorums

LEMMA ZQuorumNotSingleton == ASSUME NEW a \in Server, NEW b \in Server, a /= b
                             PROVE {a} \notin Quorums
<1> SUFFICES ASSUME {a} \in Quorums PROVE FALSE OBVIOUS
<1>1. Cardinality({a}) = 1 /\ Cardinality({b}) = 1 BY ZFS!FS_Singleton, ZBridgeFS
<1>2. {b} \in Quorums BY <1>1 DEF Quorums
<1> QED BY <1>2, ZQuorumInter

LEMMA ZQuorumNonEmpty == \A Q \in Quorums : Q /= {}
<1> SUFFICES ASSUME NEW Q \in Quorums PROVE Q /= {} OBVIOUS
<1> QED BY ZQuorumInter

(***************************************************************************)
(* Discovery-phase definitions                                             *)
(***************************************************************************)
ZSids(S) == {c.sid : c \in S}
ZDet(L) == IsQuorum(ZSids(cepochRecv[L]))
ZEstab(L) == IsLeader(L) /\ zabState[L] \in {SYNCHRONIZATION, BROADCAST}
ZPotAck(L) == learners[L] \cup ZSids(ackeRecv[L])
ZTouched(L) == learners[L] \cup ZSids(cepochRecv[L]) \cup ZSids(ackeRecv[L]) \cup {L}
ZOlder(O, N) == /\ leaderOracle /= O
                /\ O \notin ZTouched(N)
                /\ learners[O] \cap ZTouched(N) = {}
                /\ (ZDet(O) /\ ZDet(N) /\ acceptedEpoch[O] = acceptedEpoch[N])
                      => ~IsQuorum(ZPotAck(O))
ZNoConn(L, f) == /\ \A c \in cepochRecv[L] : c.sid = f => c.connected = FALSE
                 /\ \A c \in ackeRecv[L] : c.sid = f => c.connected = FALSE
                 /\ \A c \in ackldRecv[L] : c.sid = f => c.connected = FALSE

ZCRec == [sid : Server, connected : BOOLEAN, epoch : Nat]
ZLRec == [sid : Server, connected : BOOLEAN]

ZMsgTyp == /\ DOMAIN msgs = Server
           /\ \A a \in Server : DOMAIN msgs[a] = Server
           /\ \A a, b \in Server : \E S : msgs[a][b] \in Seq(S)

ZTypeD ==
  /\ state \in [Server -> {LOOKING, FOLLOWING, LEADING}]
  /\ zabState \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}]
  /\ acceptedEpoch \in [Server -> Nat]
  /\ currentEpoch \in [Server -> Nat]
  /\ learners \in [Server -> SUBSET Server]
  /\ cepochRecv \in [Server -> SUBSET ZCRec]
  /\ DOMAIN ackeRecv = Server
  /\ \A L \in Server : \A a \in ackeRecv[L] : a.sid \in Server /\ a.connected \in BOOLEAN
  /\ ackldRecv \in [Server -> SUBSET ZLRec]
  /\ connectInfo \in [Server -> Server \cup {NullPoint}]
  /\ leaderOracle \in Server \cup {NullPoint}
  /\ ZMsgTyp
  /\ epochLeader \in [1..MAXEPOCH -> SUBSET Server]

\* Structural facts
ZUniq(S) == \A c1, c2 \in S : c1.sid = c2.sid => c1 = c2

ZS1 == \A L \in Server : IsLeader(L) => L \in learners[L]
ZS2 == \A L \in Server : ~IsLeader(L) => learners[L] = {}
ZS3 == \A L, f \in Server : (f \in learners[L] /\ f /= L) => (IsFollower(f) /\ connectInfo[f] = L)
ZS4 == \A f \in Server : connectInfo[f] /= NullPoint =>
          (IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]])
ZS5 == \A L \in Server : IsLeader(L) => (ZUniq(cepochRecv[L]) /\ ZUniq(ackeRecv[L]) /\ ZUniq(ackldRecv[L]))
ZS6 == \A L \in Server : IsLeader(L) => L \in ZSids(cepochRecv[L])
ZS7 == \A L \in Server : IsLeader(L) =>
          /\ \A c \in cepochRecv[L] : (c.connected = TRUE /\ c.sid /= L) => c.sid \in learners[L]
          /\ \A c \in ackeRecv[L] : (c.connected = TRUE /\ c.sid /= L) => c.sid \in learners[L]
          /\ \A c \in ackldRecv[L] : (c.connected = TRUE /\ c.sid /= L) => c.sid \in learners[L]
ZStructD == ZS1 /\ ZS2 /\ ZS3 /\ ZS4 /\ ZS5 /\ ZS6 /\ ZS7

\* Nonempty channels only between a leader and one of its learners
ZConnOK == \A a, b \in Server : msgs[a][b] /= << >> =>
              \/ (IsLeader(a) /\ b \in learners[a] /\ b /= a)
              \/ (IsLeader(b) /\ a \in learners[b] /\ a /= b)

\* Facts about messages, for a message in channel msgs[a][b] (from a to b)
ZCepOK(a, b, m) == /\ IsLeader(b) /\ a \in learners[b] /\ a /= b
                   /\ m.mepoch = acceptedEpoch[a]
                   /\ Len(msgs[a][b]) = 1
                   /\ msgs[b][a] = << >>
                   /\ ZNoConn(b, a)
ZMC == \A a, b \in Server : \A k \in 1..Len(msgs[a][b]) :
          msgs[a][b][k].mtype = CEPOCH => ZCepOK(a, b, msgs[a][b][k])
ZMN == \A a, b \in Server : \A k \in 1..Len(msgs[a][b]) :
          msgs[a][b][k].mtype = NEWEPOCH =>
             (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])
ZMA == \A a, b \in Server : \A k \in 1..Len(msgs[a][b]) :
          msgs[a][b][k].mtype = ACKEPOCH =>
             (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])
ZML == \A a, b \in Server : \A k \in 1..Len(msgs[a][b]) :
          msgs[a][b][k].mtype = NEWLEADER => ZEstab(a)
ZMD == \A a, b \in Server : \A k \in 1..Len(msgs[a][b]) :
          msgs[a][b][k].mtype = ACKLD => ZEstab(b)
ZMsgsOK == ZMC /\ ZMN /\ ZMA /\ ZML /\ ZMD

\* Epoch facts
ZE1 == \A L \in Server : ZEstab(L) =>
          (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])
ZE2 == \A L \in Server : (IsLeader(L) /\ ~ZEstab(L) /\ IsQuorum(ZSids(ackeRecv[L])))
          => ZSids(ackeRecv[L]) \subseteq {L}
ZE3 == \A L \in Server : IsLeader(L) =>
          \A a \in ackeRecv[L] : acceptedEpoch[a.sid] >= acceptedEpoch[L]
ZE4 == \A L \in Server : (IsLeader(L) /\ ~ZDet(L)) =>
          /\ ZSids(ackeRecv[L]) \subseteq {L}
          /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid]
ZE5 == \A L \in Server : (IsLeader(L) /\ ~ZDet(L) /\ ~(ZSids(cepochRecv[L]) \subseteq learners[L]))
          => IsQuorum(learners[L])
ZE6 == \A A, B \in Server : (IsLeader(A) /\ IsLeader(B) /\ A /= B) => (ZOlder(A, B) \/ ZOlder(B, A))
ZE7 == \A e \in 1..MAXEPOCH : epochLeader[e] /= {} =>
          IsQuorum({s \in Server : acceptedEpoch[s] >= e})
ZE8 == \A e \in 1..MAXEPOCH : \A A \in epochLeader[e] : \A B \in Server :
          (IsLeader(B) /\ B /= A /\ ZDet(B) /\ acceptedEpoch[B] = e)
             => (leaderOracle /= B /\ ~IsQuorum(ZPotAck(B)))
ZE9 == \A e \in 1..MAXEPOCH : \A A, B \in epochLeader[e] : A = B
ZEpochD == ZE1 /\ ZE2 /\ ZE3 /\ ZE4 /\ ZE5 /\ ZE6 /\ ZE7 /\ ZE8 /\ ZE9

ZInvD == ZTypeD /\ ZStructD /\ ZConnOK /\ ZMsgsOK /\ ZEpochD

(***************************************************************************)
(* Lemmas about the record-set update operators                            *)
(***************************************************************************)

LEMMA ZUpdC == ASSUME NEW S, NEW j, NEW e, ZUniq(S)
  PROVE LET R == UpdateCepochRecv(S, j, e) IN
        /\ ZSids(R) = ZSids(S) \cup {j}
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> e]
        /\ [sid |-> j, connected |-> TRUE, epoch |-> e] \in R
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1> DEFINE nw == [sid |-> j, connected |-> TRUE, epoch |-> e]
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE info \in S : info.sid = j
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. UpdateCepochRecv(S, j, e) = (S \ {old}) \cup {nw} BY <1>1 DEF UpdateCepochRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. UpdateCepochRecv(S, j, e) = S \cup {nw} BY <1>2 DEF UpdateCepochRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

LEMMA ZUpdA == ASSUME NEW S, NEW j, NEW e, NEW h, ZUniq(S)
  PROVE LET R == UpdateAckeRecv(S, j, e, h) IN
        /\ ZSids(R) = ZSids(S) \cup {j}
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/
                        c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> e, peerHistory |-> h]
        /\ [sid |-> j, connected |-> TRUE, peerLastEpoch |-> e, peerHistory |-> h] \in R
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1> DEFINE nw == [sid |-> j, connected |-> TRUE, peerLastEpoch |-> e, peerHistory |-> h]
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE info \in S : info.sid = j
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. UpdateAckeRecv(S, j, e, h) = (S \ {old}) \cup {nw} BY <1>1 DEF UpdateAckeRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. UpdateAckeRecv(S, j, e, h) = S \cup {nw} BY <1>2 DEF UpdateAckeRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

LEMMA ZUpdL == ASSUME NEW S, NEW j, ZUniq(S)
  PROVE LET R == UpdateAckldRecv(S, j) IN
        /\ ZSids(R) = ZSids(S) \cup {j}
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE]
        /\ [sid |-> j, connected |-> TRUE] \in R
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1> DEFINE nw == [sid |-> j, connected |-> TRUE]
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE info \in S : info.sid = j
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. UpdateAckldRecv(S, j) = (S \ {old}) \cup {nw} BY <1>1 DEF UpdateAckldRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. UpdateAckldRecv(S, j) = S \cup {nw} BY <1>2 DEF UpdateAckldRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

LEMMA ZRemC == ASSUME NEW S, NEW j, ZUniq(S)
  PROVE LET R == RemoveCepochRecv(S, j) IN
        /\ ZSids(R) = ZSids(S)
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/
                        (\E c0 \in S : c0.sid = j /\ c = [sid |-> j, connected |-> FALSE, epoch |-> c0.epoch])
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE s \in S : s.sid = j
  <2> DEFINE nw == [sid |-> j, connected |-> FALSE, epoch |-> old.epoch]
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. RemoveCepochRecv(S, j) = (S \ {old}) \cup {nw} BY <1>1 DEF RemoveCepochRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. RemoveCepochRecv(S, j) = S BY <1>2 DEF RemoveCepochRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

LEMMA ZRemA == ASSUME NEW S, NEW j, ZUniq(S)
  PROVE LET R == RemoveAckeRecv(S, j) IN
        /\ ZSids(R) = ZSids(S)
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/
                        (\E c0 \in S : c0.sid = j /\ c = [sid |-> j, connected |-> FALSE,
                                       peerLastEpoch |-> c0.peerLastEpoch, peerHistory |-> c0.peerHistory])
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE s \in S : s.sid = j
  <2> DEFINE nw == [sid |-> j, connected |-> FALSE, peerLastEpoch |-> old.peerLastEpoch, peerHistory |-> old.peerHistory]
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. RemoveAckeRecv(S, j) = (S \ {old}) \cup {nw} BY <1>1 DEF RemoveAckeRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. RemoveAckeRecv(S, j) = S BY <1>2 DEF RemoveAckeRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

LEMMA ZRemL == ASSUME NEW S, NEW j, ZUniq(S)
  PROVE LET R == RemoveAckldRecv(S, j) IN
        /\ ZSids(R) = ZSids(S)
        /\ \A c \in R : (c \in S /\ c.sid /= j) \/ c = [sid |-> j, connected |-> FALSE]
        /\ \A c \in S : c.sid /= j => c \in R
        /\ ZUniq(R)
<1>1. CASE j \in ZSids(S)
  <2> DEFINE old == CHOOSE s \in S : s.sid = j
  <2> DEFINE nw == [sid |-> j, connected |-> FALSE]
  <2>1. old \in S /\ old.sid = j BY <1>1 DEF ZSids
  <2>2. RemoveAckldRecv(S, j) = (S \ {old}) \cup {nw} BY <1>1 DEF RemoveAckldRecv, ZSids
  <2>3. \A c \in S : c.sid = j => c = old BY <2>1 DEF ZUniq
  <2> QED BY <2>1, <2>2, <2>3 DEF ZSids, ZUniq
<1>2. CASE j \notin ZSids(S)
  <2>2. RemoveAckldRecv(S, j) = S BY <1>2 DEF RemoveAckldRecv, ZSids
  <2>3. \A c \in S : c.sid /= j BY <1>2 DEF ZSids
  <2> QED BY <2>2, <2>3 DEF ZSids, ZUniq
<1> QED BY <1>1, <1>2

(***************************************************************************)
(* Maximum of a finite nonempty set of naturals                            *)
(***************************************************************************)
LEMMA ZBridgeFSE == \A S : ZFSE!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF ZFSE!IsFiniteSet, IsFiniteSet

LEMMA ZMaximum == ASSUME NEW S, IsFiniteSet(S), S \subseteq Nat, S /= {}
                  PROVE Maximum(S) \in S /\ \A m \in S : Maximum(S) >= m
<1>1. ZFSE!Max(S) \in S /\ \A y \in S : ZFSE!Max(S) >= y BY ZFSE!MaxIntFinite, ZBridgeFSE
<1>2. Maximum(S) = ZFSE!Max(S) BY DEF Maximum, ZFSE!Max
<1> QED BY <1>1, <1>2

(***************************************************************************)
(* Channel operation lemmas                                                *)
(***************************************************************************)
LEMMA ZSeqApp == ASSUME NEW S, NEW s \in Seq(S), NEW m
                 PROVE /\ Append(s, m) \in Seq(S \cup {m})
                       /\ Len(Append(s, m)) = Len(s) + 1
                       /\ \A k \in 1..Len(s) : Append(s, m)[k] = s[k]
                       /\ Append(s, m)[Len(s) + 1] = m
<1>1. s \in Seq(S \cup {m}) BY ZST!SeqMonotonic
<1> QED BY <1>1, ZST!AppendProperties

LEMMA ZSeqTail == ASSUME NEW S, NEW s \in Seq(S), s /= << >>
                  PROVE /\ Tail(s) \in Seq(S)
                        /\ Len(Tail(s)) = Len(s) - 1
                        /\ Len(s) \in Nat \ {0}
                        /\ \A k \in 1..Len(Tail(s)) : Tail(s)[k] = s[k+1]
BY ZST!HeadTailProperties, ZST!EmptySeq

LEMMA ZSeqLen == ASSUME NEW S, NEW s \in Seq(S) PROVE Len(s) \in Nat /\ (Len(s) = 0 <=> s = << >>)
BY ZST!EmptySeq, ZST!LenProperties

ZRcpt(X, i) == {v \in Server : /\ v \in {c.sid : c \in {c \in X : c.connected = TRUE}}
                               /\ v \in learners[i]
                               /\ v /= i}

LEMMA ZOpSend == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, NEW m, Send(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = i /\ b = j THEN Append(msgs[i][j], m) ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF a = i /\ b = j THEN Append(msgs[i][j], m) ELSE msgs[a][b]
  BY DEF Send, ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF Send, ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. CASE a = i /\ b = j BY <2>1, <2>2, <1>1, ZSeqApp
  <2>3. CASE ~(a = i /\ b = j) BY <1>1, <2>1, <2>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpDiscard == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, msgs[i][j] /= << >>, Discard(i, j)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = i /\ b = j THEN Tail(msgs[i][j]) ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF a = i /\ b = j THEN Tail(msgs[i][j]) ELSE msgs[a][b]
  BY DEF Discard, ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF Discard, ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. CASE a = i /\ b = j BY <2>1, <2>2, <1>1, ZSeqTail
  <2>3. CASE ~(a = i /\ b = j) BY <1>1, <2>1, <2>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpReply == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>,
                         NEW m, Reply(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b = j THEN Append(msgs[i][j], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                         ELSE IF a = i /\ b = j THEN Append(msgs[i][j], m)
                                         ELSE msgs[a][b]
  BY DEF Reply, ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF Reply, ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. CASE a = j /\ b = i BY <2>1, <2>2, <1>1, ZSeqTail
  <2>3. CASE a = i /\ b = j BY <2>1, <2>3, <1>1, ZSeqApp
  <2>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b = j) BY <1>1, <2>1, <2>4
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpClean == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, Clean(i, j)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF (a = j /\ b = i) \/ (a = i /\ b = j) THEN << >> ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF (a = j /\ b = i) \/ (a = i /\ b = j) THEN << >> ELSE msgs[a][b]
  BY DEF Clean, ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF Clean, ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. << >> \in Seq(S) OBVIOUS
  <2> QED BY <2>1, <2>2, <1>1
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpCleanIB == ASSUME ZMsgTyp, NEW T, CleanInputBuffer(T)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF b \in T THEN << >> ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF b \in T THEN << >> ELSE msgs[a][b]
  BY DEF CleanInputBuffer, ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF CleanInputBuffer, ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. << >> \in Seq(S) OBVIOUS
  <2> QED BY <2>1, <2>2, <1>1
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

\* Generic broadcast from i to recipients R, optionally discarding the head of msgs[j][i]
LEMMA ZOpBcastGen == ASSUME ZMsgTyp, NEW i \in Server, NEW R, NEW m,
                            msgs' = [msgs EXCEPT ![i] = [v \in Server |-> IF v \in R THEN Append(msgs[i][v], m)
                                                                                 ELSE msgs[i][v]]]
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in R THEN Append(msgs[i][b], m) ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in R THEN Append(msgs[i][b], m) ELSE msgs[a][b]
  BY DEF ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. CASE a = i /\ b \in R BY <2>1, <2>2, <1>1, ZSeqApp
  <2>3. CASE ~(a = i /\ b \in R) BY <1>1, <2>1, <2>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpDBcastGen == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>,
                             NEW R, NEW m,
                             msgs' = [msgs EXCEPT ![j][i] = Tail(msgs[j][i]),
                                                  ![i] = [v \in Server |-> IF v \in R THEN Append(msgs[i][v], m)
                                                                           ELSE msgs[i][v]]]
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b \in R THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                         ELSE IF a = i /\ b \in R THEN Append(msgs[i][b], m)
                                         ELSE msgs[a][b]
  BY DEF ZMsgTyp
<1>2. DOMAIN msgs' = Server /\ \A a \in Server : DOMAIN msgs'[a] = Server BY DEF ZMsgTyp
<1>3. \A a, b \in Server : \E S : msgs'[a][b] \in Seq(S)
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs'[a][b] \in Seq(S) OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
  <2>2. CASE a = j /\ b = i BY <2>1, <2>2, <1>1, ZSeqTail
  <2>3. CASE a = i /\ b \in R BY <2>1, <2>3, <1>1, ZSeqApp
  <2>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b \in R) BY <1>1, <2>1, <2>4
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>2, <1>3 DEF ZMsgTyp

LEMMA ZOpBroadcast == ASSUME ZMsgTyp, NEW i \in Server, NEW m, Broadcast(i, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in ZRcpt(ackeRecv[i], i) THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. msgs' = [msgs EXCEPT ![i] = [v \in Server |-> IF v \in ZRcpt(ackeRecv[i], i) THEN Append(msgs[i][v], m)
                                                    ELSE msgs[i][v]]]
  BY DEF Broadcast, ZRcpt
<1> QED BY <1>1, ZOpBcastGen

LEMMA ZOpDAB == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>, NEW m,
                       DiscardAndBroadcast(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b \in ZRcpt(ackldRecv[i], i) THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. msgs' = [msgs EXCEPT ![j][i] = Tail(msgs[j][i]),
                           ![i] = [v \in Server |-> IF v \in ZRcpt(ackldRecv[i], i) THEN Append(msgs[i][v], m)
                                                    ELSE msgs[i][v]]]
  BY DEF DiscardAndBroadcast, ZRcpt
<1> QED BY <1>1, ZOpDBcastGen

LEMMA ZOpDABNE == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>, NEW m,
                         DiscardAndBroadcastNEWEPOCH(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b \in ZRcpt(cepochRecv'[i], i) THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. msgs' = [msgs EXCEPT ![j][i] = Tail(msgs[j][i]),
                           ![i] = [v \in Server |-> IF v \in ZRcpt(cepochRecv'[i], i) THEN Append(msgs[i][v], m)
                                                    ELSE msgs[i][v]]]
  BY DEF DiscardAndBroadcastNEWEPOCH, ZRcpt
<1> QED BY <1>1, ZOpDBcastGen

LEMMA ZOpDABNL == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>, NEW m,
                         DiscardAndBroadcastNEWLEADER(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b \in ZRcpt(ackeRecv'[i], i) THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. msgs' = [msgs EXCEPT ![j][i] = Tail(msgs[j][i]),
                           ![i] = [v \in Server |-> IF v \in ZRcpt(ackeRecv'[i], i) THEN Append(msgs[i][v], m)
                                                    ELSE msgs[i][v]]]
  BY DEF DiscardAndBroadcastNEWLEADER, ZRcpt
<1> QED BY <1>1, ZOpDBcastGen

LEMMA ZOpDABCL == ASSUME ZMsgTyp, NEW i \in Server, NEW j \in Server, i /= j, msgs[j][i] /= << >>, NEW m,
                         DiscardAndBroadcastCOMMITLD(i, j, m)
  PROVE /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                              ELSE IF a = i /\ b \in ZRcpt(ackldRecv'[i], i) THEN Append(msgs[i][b], m)
                                              ELSE msgs[a][b]
        /\ ZMsgTyp'
<1>1. msgs' = [msgs EXCEPT ![j][i] = Tail(msgs[j][i]),
                           ![i] = [v \in Server |-> IF v \in ZRcpt(ackldRecv'[i], i) THEN Append(msgs[i][v], m)
                                                    ELSE msgs[i][v]]]
  BY DEF DiscardAndBroadcastCOMMITLD, ZRcpt
<1> QED BY <1>1, ZOpDBcastGen

(***************************************************************************)
(* Frame lemma for channel invariants                                      *)
(***************************************************************************)
ZChanFrame(a, b) ==
  \/ msgs'[a][b] = msgs[a][b]
  \/ /\ msgs[a][b] /= << >>
     /\ msgs[a][b][1].mtype /= CEPOCH
     /\ msgs'[a][b] = Tail(msgs[a][b])
  \/ \E m : /\ m.mtype \in {PROPOSE, ACK, COMMIT, COMMITLD}
            /\ msgs'[a][b] = Append(msgs[a][b], m)
            /\ \/ (IsLeader(a) /\ b \in learners[a] /\ b /= a)
               \/ (IsLeader(b) /\ a \in learners[b] /\ a /= b)
            /\ ~(msgs[a][b] /= << >> /\ msgs[a][b][1].mtype = CEPOCH)
            /\ ~(msgs[b][a] /= << >> /\ msgs[b][a][1].mtype = CEPOCH)

LEMMA ZMsgFrame ==
  ASSUME ZInvD, ZMsgTyp',
         state' = state, learners' = learners, acceptedEpoch' = acceptedEpoch,
         cepochRecv' = cepochRecv,
         \A L \in Server : ZEstab(L) => ZEstab(L)',
         \A L, f \in Server : (msgs[f][L] /= << >> /\ msgs[f][L][1].mtype = CEPOCH /\ ZNoConn(L, f))
                                 => ZNoConn(L, f)',
         \A a, b \in Server : ZChanFrame(a, b)
  PROVE ZConnOK' /\ ZMsgsOK'
<1> USE DEF ZInvD, ZTypeD, CEPOCH, NEWEPOCH, ACKEPOCH, NEWLEADER, ACKLD, COMMITLD, PROPOSE, ACK, COMMIT
<1>0. \A a, b \in Server : \E S : msgs[a][b] \in Seq(S) BY DEF ZMsgTyp
<1>1. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a) /\ b \in learners[a] /\ b /= a)
                     \/ (IsLeader(b) /\ a \in learners[b] /\ a /= b)
    BY DEF ZConnOK, IsLeader
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY <1>0
  <2>2. CASE msgs'[a][b] = msgs[a][b] BY <2>2 DEF ZConnOK
  <2>3. CASE /\ msgs[a][b] /= << >>
             /\ msgs'[a][b] = Tail(msgs[a][b])
     BY <2>3 DEF ZConnOK
  <2>4. CASE \E m : /\ msgs'[a][b] = Append(msgs[a][b], m)
                    /\ \/ (IsLeader(a) /\ b \in learners[a] /\ b /= a)
                       \/ (IsLeader(b) /\ a \in learners[b] /\ a /= b)
     BY <2>4
  <2> QED BY <2>2, <2>3, <2>4 DEF ZChanFrame
<1>2. ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b])
      PROVE \/ msgs'[a][b][k].mtype \in {PROPOSE, ACK, COMMIT, COMMITLD}
            \/ /\ k \in 1..Len(msgs[a][b])
               /\ msgs'[a][b][k] = msgs[a][b][k]
               /\ msgs'[a][b] = msgs[a][b]
            \/ /\ k \in 1..Len(msgs[a][b])
               /\ msgs'[a][b][k] = msgs[a][b][k]
               /\ msgs[a][b][k].mtype /= CEPOCH
            \/ /\ k + 1 \in 1..Len(msgs[a][b])
               /\ msgs'[a][b][k] = msgs[a][b][k+1]
               /\ msgs[a][b][k+1].mtype /= CEPOCH
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY <1>0
  <2>2. CASE msgs'[a][b] = msgs[a][b] BY <2>2
  <2>3. CASE /\ msgs[a][b] /= << >>
             /\ msgs[a][b][1].mtype /= CEPOCH
             /\ msgs'[a][b] = Tail(msgs[a][b])
    <3>1. Len(msgs'[a][b]) = Len(msgs[a][b]) - 1 /\ msgs'[a][b][k] = msgs[a][b][k+1]
          /\ Len(msgs[a][b]) \in Nat
      BY <2>1, <2>3, ZSeqTail
    <3>2. k + 1 \in 1..Len(msgs[a][b]) BY <3>1
    <3>3. msgs[a][b][k+1].mtype /= CEPOCH
      <4> SUFFICES ASSUME msgs[a][b][k+1].mtype = CEPOCH PROVE FALSE OBVIOUS
      <4>1. Len(msgs[a][b]) = 1 BY <3>2 DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>1, <3>2
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. CASE \E m : /\ m.mtype \in {PROPOSE, ACK, COMMIT, COMMITLD}
                    /\ msgs'[a][b] = Append(msgs[a][b], m)
                    /\ ~(msgs[a][b] /= << >> /\ msgs[a][b][1].mtype = CEPOCH)
    <3>1. PICK m : /\ m.mtype \in {PROPOSE, ACK, COMMIT, COMMITLD}
                   /\ msgs'[a][b] = Append(msgs[a][b], m)
                   /\ ~(msgs[a][b] /= << >> /\ msgs[a][b][1].mtype = CEPOCH)
      BY <2>4
    <3>2. Len(msgs'[a][b]) = Len(msgs[a][b]) + 1 /\ Len(msgs[a][b]) \in Nat
          /\ \A kk \in 1..Len(msgs[a][b]) : msgs'[a][b][kk] = msgs[a][b][kk]
          /\ msgs'[a][b][Len(msgs[a][b]) + 1] = m
      BY <2>1, <3>1, ZSeqApp, ZSeqLen
    <3>3. CASE k = Len(msgs[a][b]) + 1 BY <3>1, <3>2, <3>3
    <3>4. CASE k \in 1..Len(msgs[a][b])
      <4>1. msgs[a][b][k].mtype /= CEPOCH
        <5> SUFFICES ASSUME msgs[a][b][k].mtype = CEPOCH PROVE FALSE OBVIOUS
        <5>1. Len(msgs[a][b]) = 1 BY <3>4 DEF ZMsgsOK, ZMC, ZCepOK
        <5>2. k = 1 BY <5>1, <3>4
        <5>3. msgs[a][b] /= << >> BY <3>4, <2>1, ZSeqLen
        <5> QED BY <5>2, <5>3, <3>1
      <4> QED BY <4>1, <3>2, <3>4
    <3> QED BY <3>2, <3>3, <3>4
  <2> QED BY <2>2, <2>3, <2>4 DEF ZChanFrame
<1>3. ZMC'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                      msgs'[a][b][k].mtype = CEPOCH
               PROVE ZCepOK(a, b, msgs[a][b][k])'
    BY DEF ZMC
  <2>1. /\ k \in 1..Len(msgs[a][b])
        /\ msgs'[a][b][k] = msgs[a][b][k]
        /\ msgs'[a][b] = msgs[a][b]
    BY <1>2
  <2>2. ZCepOK(a, b, msgs[a][b][k]) BY <2>1 DEF ZMsgsOK, ZMC
  <2>3. msgs[a][b] /= << >> /\ msgs[a][b][1].mtype = CEPOCH
    <3>1. PICK S : msgs[a][b] \in Seq(S) BY <1>0
    <3> QED BY <2>1, <2>2, <3>1, ZSeqLen DEF ZCepOK
  <2>4. msgs'[b][a] = << >>
    <3>1. msgs[b][a] = << >> BY <2>2 DEF ZCepOK
    <3> QED BY <3>1, <2>3 DEF ZChanFrame
  <2>5. ZNoConn(b, a)' BY <2>2, <2>3 DEF ZCepOK
  <2> QED BY <2>1, <2>2, <2>4, <2>5 DEF ZCepOK, IsLeader
<1>4. ZMN'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                      msgs'[a][b][k].mtype = NEWEPOCH
               PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
    BY DEF ZMN
  <2>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>2
  <2> QED BY <2>1 DEF ZMsgsOK, ZMN, IsLeader, ZDet
<1>5. ZMA'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                      msgs'[a][b][k].mtype = ACKEPOCH
               PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
    BY DEF ZMA
  <2>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>2
  <2> QED BY <2>1 DEF ZMsgsOK, ZMA, IsLeader, ZDet
<1>6. ZML'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                      msgs'[a][b][k].mtype = NEWLEADER
               PROVE ZEstab(a)'
    BY DEF ZML
  <2>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>2
  <2> QED BY <2>1 DEF ZMsgsOK, ZML
<1>7. ZMD'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                      msgs'[a][b][k].mtype = ACKLD
               PROVE ZEstab(b)'
    BY DEF ZMD
  <2>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>2
  <2> QED BY <2>1 DEF ZMsgsOK, ZMD
<1> QED BY <1>1, <1>3, <1>4, <1>5, <1>6, <1>7 DEF ZMsgsOK

LEMMA ZUnchD == ASSUME ZInvD,
                      UNCHANGED <<state, zabState, acceptedEpoch, currentEpoch, learners, cepochRecv,
                                  ackeRecv, ackldRecv, connectInfo, leaderOracle, msgs, epochLeader>>
                PROVE ZInvD'
<1> USE DEF ZInvD
<1>1. ZTypeD' BY DEF ZTypeD, ZMsgTyp, ZCRec, ZLRec
<1>2. ZStructD' BY DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS5, ZS6, ZS7, ZUniq, ZSids, IsLeader, IsFollower
<1>3. ZConnOK' BY DEF ZConnOK, IsLeader
<1>4. ZMsgsOK' BY DEF ZMsgsOK, ZMC, ZMN, ZMA, ZML, ZMD, ZCepOK, ZNoConn, IsLeader, ZDet, ZSids, ZEstab
<1>5. ZEpochD'
  <2>1. ZE1' BY DEF ZEpochD, ZE1, ZEstab, ZDet, ZSids, IsLeader
  <2>2. ZE2' BY DEF ZEpochD, ZE2, ZEstab, ZSids, IsLeader
  <2>3. ZE3' BY DEF ZEpochD, ZE3, IsLeader
  <2>4. ZE4' BY DEF ZEpochD, ZE4, ZDet, ZSids, IsLeader
  <2>5. ZE5' BY DEF ZEpochD, ZE5, ZDet, ZSids, IsLeader
  <2>6. ZE6' BY DEF ZEpochD, ZE6, ZOlder, ZDet, ZSids, IsLeader, ZTouched, ZPotAck
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8' BY DEF ZEpochD, ZE8, ZDet, ZSids, IsLeader, ZPotAck
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5

ZCepHead(a, b) == msgs[a][b] /= << >> /\ msgs[a][b][1].mtype = CEPOCH

LEMMA ZFrameAct ==
  ASSUME ZInvD, ZMsgTyp',
         UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                     connectInfo, leaderOracle, epochLeader>>,
         zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}],
         \A L \in Server : ZEstab(L)' <=> ZEstab(L),
         \/ ackldRecv' = ackldRecv
         \/ \E L, j \in Server : /\ IsLeader(L) /\ j \in learners[L] /\ j /= L
                                 /\ ackldRecv' = [ackldRecv EXCEPT ![L] = UpdateAckldRecv(@, j)]
                                 /\ ~ZCepHead(j, L),
         \A a, b \in Server : ZChanFrame(a, b)
  PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ ackldRecv' \in [Server -> SUBSET ZLRec]
      /\ \A L \in Server : IsLeader(L) => ZUniq(ackldRecv'[L])
      /\ \A L \in Server : IsLeader(L) =>
            \A c \in ackldRecv'[L] : (c.connected = TRUE /\ c.sid /= L) => c.sid \in learners[L]
      /\ \A L, f \in Server : (ZCepHead(f, L) /\ ZNoConn(L, f)) => ZNoConn(L, f)'
  <2>1. CASE ackldRecv' = ackldRecv
    BY <2>1 DEF ZTypeD, ZStructD, ZS5, ZS7, ZNoConn
  <2>2. CASE \E L, j \in Server : /\ IsLeader(L) /\ j \in learners[L] /\ j /= L
                                  /\ ackldRecv' = [ackldRecv EXCEPT ![L] = UpdateAckldRecv(@, j)]
                                  /\ ~ZCepHead(j, L)
    <3>1. PICK L0 \in Server, j \in Server : /\ IsLeader(L0) /\ j \in learners[L0] /\ j /= L0
                                  /\ ackldRecv' = [ackldRecv EXCEPT ![L0] = UpdateAckldRecv(@, j)]
                                  /\ ~ZCepHead(j, L0)
      BY <2>2
    <3>2. ZUniq(ackldRecv[L0]) BY <3>1 DEF ZStructD, ZS5
    <3>3. LET R == UpdateAckldRecv(ackldRecv[L0], j) IN
          /\ ZSids(R) = ZSids(ackldRecv[L0]) \cup {j}
          /\ \A c \in R : (c \in ackldRecv[L0] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE]
          /\ ZUniq(R)
      BY <3>2, ZUpdL
    <3>4. ackldRecv'[L0] = UpdateAckldRecv(ackldRecv[L0], j) /\
          \A L \in Server : L /= L0 => ackldRecv'[L] = ackldRecv[L]
      BY <3>1 DEF ZTypeD
    <3>5. ackldRecv' \in [Server -> SUBSET ZLRec]
      <4>1. j \in Server OBVIOUS
      <4>2. UpdateAckldRecv(ackldRecv[L0], j) \in SUBSET ZLRec BY <3>3, <4>1 DEF ZTypeD, ZLRec
      <4> QED BY <3>1, <4>2 DEF ZTypeD
    <3>6. \A L \in Server : IsLeader(L) => ZUniq(ackldRecv'[L])
      BY <3>3, <3>4 DEF ZStructD, ZS5
    <3>7. \A L \in Server : IsLeader(L) =>
            \A c \in ackldRecv'[L] : (c.connected = TRUE /\ c.sid /= L) => c.sid \in learners[L]
      BY <3>1, <3>3, <3>4 DEF ZStructD, ZS7
    <3>8. \A L, f \in Server : (ZCepHead(f, L) /\ ZNoConn(L, f)) => ZNoConn(L, f)'
      <4> SUFFICES ASSUME NEW L \in Server, NEW f \in Server, ZCepHead(f, L), ZNoConn(L, f)
                   PROVE ZNoConn(L, f)'
        OBVIOUS
      <4>1. CASE L = L0 /\ f = j BY <4>1, <3>1
      <4>2. CASE ~(L = L0 /\ f = j)
        <5>1. \A c \in ackldRecv'[L] : c.sid = f => c.connected = FALSE
          BY <4>2, <3>3, <3>4 DEF ZNoConn
        <5> QED BY <5>1 DEF ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>5, <3>6, <3>7, <3>8
  <2> QED BY <2>1, <2>2
<1>1. ZTypeD' BY <1>0 DEF ZTypeD, ZCRec
<1>2. ZStructD' BY <1>0 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS5, ZS6, ZS7, ZUniq, ZSids, IsLeader, IsFollower
<1>3. ZConnOK' /\ ZMsgsOK'
  <2>1. \A L, f \in Server : (msgs[f][L] /= << >> /\ msgs[f][L][1].mtype = CEPOCH /\ ZNoConn(L, f))
                                 => ZNoConn(L, f)'
    BY <1>0 DEF ZCepHead
  <2>2. \A L \in Server : ZEstab(L) => ZEstab(L)' OBVIOUS
  <2> QED BY <2>1, <2>2, ZMsgFrame
<1>5. ZEpochD'
  <2>1. ZE1' BY DEF ZEpochD, ZE1, ZDet, ZSids, IsLeader
  <2>2. ZE2' BY DEF ZEpochD, ZE2, ZSids, IsLeader
  <2>3. ZE3' BY DEF ZEpochD, ZE3, IsLeader
  <2>4. ZE4' BY DEF ZEpochD, ZE4, ZDet, ZSids, IsLeader
  <2>5. ZE5' BY DEF ZEpochD, ZE5, ZDet, ZSids, IsLeader
  <2>6. ZE6' BY DEF ZEpochD, ZE6, ZOlder, ZDet, ZSids, IsLeader, ZTouched, ZPotAck
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8' BY DEF ZEpochD, ZE8, ZDet, ZSids, IsLeader, ZPotAck
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>1, <1>2, <1>3, <1>5

(***************************************************************************)
(* Helpers to establish ZChanFrame for common channel operations           *)
(***************************************************************************)
ZFrameType(m) == m.mtype \in {PROPOSE, ACK, COMMIT, COMMITLD}

LEMMA ZCFDiscard == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, msgs[j][i] /= << >>,
                           msgs[j][i][1].mtype /= CEPOCH, Discard(j, i)
                    PROVE ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b)
<1>1. ZMsgTyp /\ ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i]) ELSE msgs[a][b]
  BY ZOpDiscard DEF ZInvD, ZTypeD
<1> QED BY <1>1 DEF ZChanFrame

LEMMA ZCFReply == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, msgs[j][i] /= << >>,
                         msgs[j][i][1].mtype /= CEPOCH, NEW m, ZFrameType(m), Reply(i, j, m),
                         \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
                         \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
                  PROVE ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b)
<1>0. i /= j OBVIOUS
<1>1. ZMsgTyp /\ ZMsgTyp' /\
      \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                         ELSE IF a = i /\ b = j THEN Append(msgs[i][j], m)
                                         ELSE msgs[a][b]
  BY <1>0, ZOpReply DEF ZInvD, ZTypeD
<1>2. ~(msgs[i][j] /= << >> /\ msgs[i][j][1].mtype = CEPOCH)
  <2> SUFFICES ASSUME msgs[i][j] /= << >>, msgs[i][j][1].mtype = CEPOCH PROVE FALSE OBVIOUS
  <2>1. PICK S : msgs[i][j] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[i][j]) BY <2>1, ZSeqLen
  <2>3. msgs[j][i] = << >> BY <2>2 DEF ZInvD, ZMsgsOK, ZMC, ZCepOK
  <2> QED BY <2>3
<1> QED BY <1>0, <1>1, <1>2 DEF ZChanFrame, ZFrameType

LEMMA ZCFDBcast == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, IsLeader(i), j \in learners[i], j /= i,
                          msgs[j][i] /= << >>, msgs[j][i][1].mtype /= CEPOCH,
                          NEW m, ZFrameType(m), NEW R,
                          \A b \in R : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i),
                          \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                           ELSE IF a = i /\ b \in R THEN Append(msgs[i][b], m)
                                                           ELSE msgs[a][b]
                   PROVE \A a, b \in Server : ZChanFrame(a, b)
<1>1. \A b \in R : ~(msgs[i][b] /= << >> /\ msgs[i][b][1].mtype = CEPOCH)
  <2> SUFFICES ASSUME NEW b \in R, msgs[i][b] /= << >>, msgs[i][b][1].mtype = CEPOCH PROVE FALSE OBVIOUS
  <2>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[i][b]) BY <2>1, ZSeqLen
  <2>3. IsLeader(b) BY <2>2 DEF ZInvD, ZMsgsOK, ZMC, ZCepOK
  <2>4. IsFollower(b) BY DEF ZInvD, ZStructD, ZS3
  <2> QED BY <2>3, <2>4 DEF IsLeader, IsFollower, LEADING, FOLLOWING
<1> QED BY <1>1 DEF ZChanFrame, ZFrameType, ZCepHead

LEMMA ZCFBcast == ASSUME ZInvD, NEW i \in Server, IsLeader(i),
                         NEW m, ZFrameType(m), NEW R,
                         \A b \in R : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i),
                         \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in R THEN Append(msgs[i][b], m)
                                                          ELSE msgs[a][b]
                  PROVE \A a, b \in Server : ZChanFrame(a, b)
<1>1. \A b \in R : ~(msgs[i][b] /= << >> /\ msgs[i][b][1].mtype = CEPOCH)
  <2> SUFFICES ASSUME NEW b \in R, msgs[i][b] /= << >>, msgs[i][b][1].mtype = CEPOCH PROVE FALSE OBVIOUS
  <2>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[i][b]) BY <2>1, ZSeqLen
  <2>3. IsLeader(b) BY <2>2 DEF ZInvD, ZMsgsOK, ZMC, ZCepOK
  <2>4. IsFollower(b) BY DEF ZInvD, ZStructD, ZS3
  <2> QED BY <2>3, <2>4 DEF IsLeader, IsFollower, LEADING, FOLLOWING
<1> QED BY <1>1 DEF ZChanFrame, ZFrameType, ZCepHead

\* Recipients of a broadcast over a recv set with only disconnected entries for CEPOCH-pending servers
LEMMA ZRcptOK == ASSUME ZInvD, NEW i \in Server, IsLeader(i), NEW X,
                        \A b \in Server : ZCepHead(b, i) => \A c \in X : c.sid = b => c.connected = FALSE
                 PROVE \A b \in ZRcpt(X, i) : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
BY DEF ZRcpt

LEMMA ZCepNoConn == ASSUME ZInvD, NEW i \in Server, NEW b \in Server, ZCepHead(b, i)
                    PROVE ZNoConn(i, b)
<1>1. PICK S : msgs[b][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
<1>2. 1 \in 1..Len(msgs[b][i]) BY <1>1, ZSeqLen DEF ZCepHead
<1> QED BY <1>2 DEF ZInvD, ZMsgsOK, ZMC, ZCepOK, ZCepHead

(***************************************************************************)
(* Actions that do not affect the discovery state                          *)
(***************************************************************************)
LEMMA ZActRequest == ASSUME ZInvD, NEW i \in Server, LeaderProcessRequest(i) PROVE ZInvD'
BY ZUnchD DEF LeaderProcessRequest, leaderVars, followerVars, electionVars, msgVars, verifyVars

LEMMA ZActCOMMIT == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessCOMMIT(i, j) PROVE ZInvD'
<1>1. msgs[j][i] /= << >> /\ msgs[j][i][1].mtype /= CEPOCH /\ Discard(j, i)
  BY DEF FollowerProcessCOMMIT, PendingCOMMIT, COMMIT, CEPOCH
<1>2. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b) BY <1>1, ZCFDiscard
<1>3. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF FollowerProcessCOMMIT, leaderVars, followerVars, electionVars
<1>4. zabState' = zabState /\ ackldRecv' = ackldRecv BY DEF FollowerProcessCOMMIT, leaderVars
<1>5. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>4 DEF ZInvD, ZTypeD
<1>6. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <1>3, <1>4 DEF ZEstab, IsLeader
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, ZFrameAct

LEMMA ZActCOMMITLD == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessCOMMITLD(i, j) PROVE ZInvD'
<1>1. msgs[j][i] /= << >> /\ msgs[j][i][1].mtype /= CEPOCH /\ Discard(j, i)
  BY DEF FollowerProcessCOMMITLD, PendingCOMMITLD, COMMITLD, CEPOCH
<1>2. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b) BY <1>1, ZCFDiscard
<1>3. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF FollowerProcessCOMMITLD, leaderVars, followerVars, electionVars
<1>4. IsFollower(i) /\ zabState' = [zabState EXCEPT ![i] = BROADCAST] /\ ackldRecv' = ackldRecv
  BY DEF FollowerProcessCOMMITLD, leaderVars
<1>5. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>4 DEF ZInvD, ZTypeD
<1>6. \A L \in Server : ZEstab(L)' <=> ZEstab(L)
  BY <1>3, <1>4 DEF ZEstab, IsLeader, IsFollower, ZInvD, ZTypeD, LEADING, FOLLOWING
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, ZFrameAct

LEMMA ZActPROPOSE == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessPROPOSE(i, j) PROVE ZInvD'
<1>1. msgs[j][i] /= << >> /\ msgs[j][i][1].mtype /= CEPOCH /\ IsFollower(i) /\ connectInfo[i] = j
  BY DEF FollowerProcessPROPOSE, PendingPROPOSE, IsMyLeader, PROPOSE, CEPOCH
<1>2. IsLeader(j) /\ i \in learners[j] /\ i /= j
  BY <1>1, NullPointNotServer DEF ZInvD, ZStructD, ZS4, IsLeader, IsFollower, LEADING, FOLLOWING
<1>3. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b)
  <2> DEFINE ma == [mtype |-> ACK, mzxid |-> msgs[j][i][1].mzxid]
  <2>0. ZFrameType(ma) BY DEF ZFrameType, ACK, PROPOSE, COMMIT, COMMITLD
  <2>1. CASE Reply(i, j, ma)
    <3>1. \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
          \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
      BY <1>2
    <3> QED BY <2>1, <1>1, <2>0, <3>1, ZCFReply
  <2>2. CASE Discard(j, i) BY <2>2, <1>1, ZCFDiscard
  <2> QED BY <2>1, <2>2 DEF FollowerProcessPROPOSE
<1>4. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF FollowerProcessPROPOSE, leaderVars, followerVars, electionVars
<1>5. zabState' = zabState /\ ackldRecv' = ackldRecv BY DEF FollowerProcessPROPOSE, leaderVars
<1>6. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>5 DEF ZInvD, ZTypeD
<1>7. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <1>4, <1>5 DEF ZEstab, IsLeader
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, ZFrameAct

LEMMA ZActBcastPROPOSE == ASSUME ZInvD, NEW i \in Server, LeaderBroadcastPROPOSE(i) PROVE ZInvD'
<1>1. IsLeader(i) BY DEF LeaderBroadcastPROPOSE
<1> DEFINE mp == [mtype |-> PROPOSE,
                  mzxid |-> history[i][ZxidToIndex(history[i], <<currentEpoch[i], sendCounter[i] + 1>>)].zxid,
                  mdata |-> history[i][ZxidToIndex(history[i], <<currentEpoch[i], sendCounter[i] + 1>>)].value]
<1> DEFINE RR == ZRcpt(ackeRecv[i], i)
<1>2. Broadcast(i, mp) BY DEF LeaderBroadcastPROPOSE
<1>3. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in RR
                                                    THEN Append(msgs[i][b], mp) ELSE msgs[a][b]
  BY <1>2, ZOpBroadcast DEF ZInvD, ZTypeD
<1>4. \A b \in RR : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
  <2>1. \A b \in Server : ZCepHead(b, i) => \A c \in ackeRecv[i] : c.sid = b => c.connected = FALSE
    BY ZCepNoConn DEF ZNoConn
  <2> QED BY <2>1, <1>1, ZRcptOK
<1>5. ZFrameType(mp) BY DEF ZFrameType, ACK, PROPOSE, COMMIT, COMMITLD
<1>6. \A a, b \in Server : msgs'[a][b] = IF a = i /\ b \in RR THEN Append(msgs[i][b], mp) ELSE msgs[a][b]
  BY <1>3
<1>7. \A a, b \in Server : ZChanFrame(a, b)
  BY <1>1, <1>4, <1>5, <1>6, ZCFBcast
<1>8. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF LeaderBroadcastPROPOSE, serverVars, followerVars, electionVars
<1>9. zabState' = zabState /\ ackldRecv' = ackldRecv BY DEF LeaderBroadcastPROPOSE, serverVars
<1>10. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>9 DEF ZInvD, ZTypeD
<1>11. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <1>8, <1>9 DEF ZEstab, IsLeader
<1>12. ZMsgTyp' BY <1>3
<1> QED BY <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, ZFrameAct

LEMMA ZActACK == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACK(i, j) PROVE ZInvD'
<1>1. msgs[j][i] /= << >> /\ msgs[j][i][1].mtype /= CEPOCH /\ IsLeader(i) /\ j \in learners[i]
  BY DEF LeaderProcessACK, PendingACK, IsMyLearner, ACK, CEPOCH
<1>2. j /= i
  <2>1. \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
        \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
    BY <1>1 DEF ZInvD, ZConnOK
  <2> QED BY <2>1
<1> DEFINE mc == [mtype |-> COMMIT, mzxid |-> msgs[j][i][1].mzxid]
<1> DEFINE RR == ZRcpt(ackldRecv[i], i)
<1>3. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b)
  <2>1. CASE Discard(j, i) BY <2>1, <1>1, ZCFDiscard
  <2>2. CASE DiscardAndBroadcast(i, j, mc)
    <3>1. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mc)
                                    ELSE msgs[a][b]
      BY <2>2, <1>1, <1>2, ZOpDAB DEF ZInvD, ZTypeD
    <3>2. \A b \in RR : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
      <4>1. \A b \in Server : ZCepHead(b, i) => \A c \in ackldRecv[i] : c.sid = b => c.connected = FALSE
        BY ZCepNoConn DEF ZNoConn
      <4> QED BY <4>1, <1>1, ZRcptOK
    <3>3. ZFrameType(mc) BY DEF ZFrameType, ACK, PROPOSE, COMMIT, COMMITLD
    <3>4. \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mc)
                                    ELSE msgs[a][b]
      BY <3>1
    <3>5. \A a, b \in Server : ZChanFrame(a, b)
      BY <3>2, <3>3, <3>4, <1>1, <1>2, ZCFDBcast
    <3> QED BY <3>1, <3>5
  <2>3. Discard(j, i) \/ DiscardAndBroadcast(i, j, mc)
    BY DEF LeaderProcessACK, LeaderTryToCommit
  <2> QED BY <2>1, <2>2, <2>3
<1>4. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF LeaderProcessACK, leaderVars, followerVars, electionVars
<1>5. zabState' = zabState /\ ackldRecv' = ackldRecv BY DEF LeaderProcessACK, leaderVars
<1>6. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>5 DEF ZInvD, ZTypeD
<1>7. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <1>4, <1>5 DEF ZEstab, IsLeader
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, ZFrameAct

LEMMA ZActACKLD == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKLD(i, j) PROVE ZInvD'
<1>1. msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKLD /\ IsLeader(i) /\ j \in learners[i]
  BY DEF LeaderProcessACKLD, PendingACKLD, IsMyLearner
<1>2. j /= i
  <2>1. \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
        \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
    BY <1>1 DEF ZInvD, ZConnOK
  <2> QED BY <2>1
<1>3. ZEstab(i)
  <2>1. PICK S : msgs[j][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[j][i]) BY <2>1, <1>1, ZSeqLen
  <2> QED BY <2>2, <1>1 DEF ZInvD, ZMsgsOK, ZMD
<1>4. ~ZCepHead(j, i) /\ msgs[j][i][1].mtype /= CEPOCH BY <1>1 DEF ZCepHead, ACKLD, CEPOCH
<1>5. ackldRecv' = [ackldRecv EXCEPT ![i] = UpdateAckldRecv(@, j)] BY DEF LeaderProcessACKLD
<1>6. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                  connectInfo, leaderOracle, epochLeader>>
  BY DEF LeaderProcessACKLD, followerVars, electionVars
<1>7. zabState' = zabState \/ zabState' = [zabState EXCEPT ![i] = BROADCAST] BY DEF LeaderProcessACKLD
<1>8. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>7 DEF ZInvD, ZTypeD
<1>9. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <1>3, <1>6, <1>7 DEF ZEstab, IsLeader, ZInvD, ZTypeD
<1>10. \/ ackldRecv' = ackldRecv
       \/ \E L, jj \in Server : /\ IsLeader(L) /\ jj \in learners[L] /\ jj /= L
                                /\ ackldRecv' = [ackldRecv EXCEPT ![L] = UpdateAckldRecv(@, jj)]
                                /\ ~ZCepHead(jj, L)
  BY <1>1, <1>2, <1>4, <1>5
<1> DEFINE mcl == [mtype |-> COMMITLD, mzxid |-> LastZxid(i)]
<1> DEFINE mcr == [mtype |-> COMMITLD, mzxid |-> lastCommitted[i].zxid]
<1> DEFINE RR == ZRcpt(ackldRecv'[i], i)
<1>11. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b)
  <2>1. CASE DiscardAndBroadcastCOMMITLD(i, j, mcl)
    <3>1. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mcl)
                                    ELSE msgs[a][b]
      BY <2>1, <1>1, <1>2, ZOpDABCL DEF ZInvD, ZTypeD
    <3>2. \A b \in RR : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
      <4>1. ZUniq(ackldRecv[i]) BY <1>1 DEF ZInvD, ZStructD, ZS5
      <4>2. \A c \in UpdateAckldRecv(ackldRecv[i], j) :
               (c \in ackldRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE]
        BY <4>1, ZUpdL
      <4>3. ackldRecv'[i] = UpdateAckldRecv(ackldRecv[i], j) BY <1>5 DEF ZInvD, ZTypeD
      <4>4. \A b \in Server : ZCepHead(b, i) => \A c \in ackldRecv'[i] : c.sid = b => c.connected = FALSE
        <5> SUFFICES ASSUME NEW b \in Server, ZCepHead(b, i), NEW c \in ackldRecv'[i], c.sid = b
                     PROVE c.connected = FALSE
          OBVIOUS
        <5>1. ZNoConn(i, b) BY ZCepNoConn
        <5>2. b /= j BY <1>4
        <5> QED BY <5>1, <5>2, <4>2, <4>3 DEF ZNoConn
      <4> QED BY <4>4, <1>1, ZRcptOK
    <3>3. ZFrameType(mcl) BY DEF ZFrameType, ACK, PROPOSE, COMMIT, COMMITLD
    <3>4. \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mcl)
                                    ELSE msgs[a][b]
      BY <3>1
    <3>5. \A a, b \in Server : ZChanFrame(a, b)
      BY <3>2, <3>3, <3>4, <1>1, <1>2, <1>4, ZCFDBcast
    <3> QED BY <3>1, <3>5
  <2>2. CASE Discard(j, i) BY <2>2, <1>1, <1>4, ZCFDiscard
  <2>3. CASE Reply(i, j, mcr)
    <3>1. ZFrameType(mcr) BY DEF ZFrameType, ACK, PROPOSE, COMMIT, COMMITLD
    <3>2. \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
          \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
      BY <1>1, <1>2
    <3> QED BY <2>3, <1>1, <1>4, <3>1, <3>2, ZCFReply
  <2> QED BY <2>1, <2>2, <2>3 DEF LeaderProcessACKLD
<1> QED BY <1>6, <1>8, <1>9, <1>10, <1>11, ZFrameAct

(***************************************************************************)
(* Facts about a LOOKING server                                            *)
(***************************************************************************)
LEMMA ZLookingFacts == ASSUME ZInvD, NEW i \in Server, IsLooking(i)
  PROVE /\ ~IsLeader(i) /\ ~IsFollower(i)
        /\ learners[i] = {}
        /\ \A L \in Server : i \notin learners[L]
        /\ connectInfo[i] = NullPoint
        /\ \A a \in Server : msgs[a][i] = << >> /\ msgs[i][a] = << >>
<1>1. ~IsLeader(i) /\ ~IsFollower(i) BY DEF IsLooking, IsLeader, IsFollower, LOOKING, LEADING, FOLLOWING
<1>2. learners[i] = {} BY <1>1 DEF ZInvD, ZStructD, ZS2
<1>3. \A L \in Server : i \notin learners[L] BY <1>1, <1>2 DEF ZInvD, ZStructD, ZS3
<1>4. connectInfo[i] = NullPoint BY <1>1 DEF ZInvD, ZStructD, ZS4
<1>5. \A a \in Server : msgs[a][i] = << >> /\ msgs[i][a] = << >> BY <1>1, <1>3 DEF ZInvD, ZConnOK
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5

(***************************************************************************)
(* A LOOKING server becomes a leader (UpdateLeader or FollowLeader)        *)
(***************************************************************************)
LEMMA ZSwitchLeader == ASSUME ZInvD, NEW i \in Server, IsLooking(i), SwitchToLeader(i),
                              leaderOracle' = i,
                              UNCHANGED <<acceptedEpoch, currentEpoch, connectInfo, msgs, epochLeader>>
                       PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ ~IsLeader(i) /\ ~IsFollower(i)
      /\ learners[i] = {}
      /\ \A L \in Server : i \notin learners[L]
      /\ connectInfo[i] = NullPoint
      /\ \A a \in Server : msgs[a][i] = << >> /\ msgs[i][a] = << >>
  BY ZLookingFacts
<1> DEFINE ce == [sid |-> i, connected |-> TRUE, epoch |-> acceptedEpoch[i]]
<1> DEFINE ae == [sid |-> i, connected |-> TRUE, peerLastEpoch |-> currentEpoch[i], peerHistory |-> history[i]]
<1> DEFINE le == [sid |-> i, connected |-> TRUE]
<1>1. /\ state' = [state EXCEPT ![i] = LEADING]
      /\ zabState' = [zabState EXCEPT ![i] = DISCOVERY]
      /\ learners' = [learners EXCEPT ![i] = {i}]
      /\ cepochRecv' = [cepochRecv EXCEPT ![i] = {ce}]
      /\ ackeRecv' = [ackeRecv EXCEPT ![i] = {ae}]
      /\ ackldRecv' = [ackldRecv EXCEPT ![i] = {le}]
  BY DEF SwitchToLeader
<1>2. /\ \A L \in Server : IsLeader(L)' <=> (L = i \/ IsLeader(L))
      /\ \A L \in Server : IsFollower(L)' <=> (L /= i /\ IsFollower(L))
      /\ \A L \in Server : learners'[L] = IF L = i THEN {i} ELSE learners[L]
      /\ \A L \in Server : cepochRecv'[L] = IF L = i THEN {ce} ELSE cepochRecv[L]
      /\ \A L \in Server : ackeRecv'[L] = IF L = i THEN {ae} ELSE ackeRecv[L]
      /\ \A L \in Server : ackldRecv'[L] = IF L = i THEN {le} ELSE ackldRecv[L]
      /\ \A L \in Server : zabState'[L] = IF L = i THEN DISCOVERY ELSE zabState[L]
      /\ ZSids({ce}) = {i} /\ ZSids({ae}) = {i} /\ ZSids({le}) = {i}
  BY <1>1 DEF ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING, ZSids
<1>3. \A L \in Server : ZEstab(L)' <=> (L /= i /\ ZEstab(L))
  BY <1>2 DEF ZEstab, IsLeader, DISCOVERY, SYNCHRONIZATION, BROADCAST
<1>4. \A L \in Server : L /= i => (ZDet(L)' <=> ZDet(L)) BY <1>2 DEF ZDet
<1>5. \A L \in Server : L /= i => ZPotAck(L)' = ZPotAck(L) BY <1>2 DEF ZPotAck
<1>6. \A L \in Server : L /= i => ZTouched(L)' = ZTouched(L) BY <1>2 DEF ZTouched
<1>7. \A A \in Server : A /= i => ~ZDet(i)'
  <2>1. ZDet(i)' <=> IsQuorum({i}) BY <1>2 DEF ZDet
  <2> QED BY <2>1, ZQuorumNotSingleton DEF IsQuorum
<1>8. ZTypeD'
  <2>1. ce \in ZCRec /\ le \in ZLRec BY DEF ZTypeD, ZCRec, ZLRec
  <2>2. state' \in [Server -> {LOOKING, FOLLOWING, LEADING}] BY <1>1 DEF ZTypeD
  <2>3. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>1 DEF ZTypeD
  <2>4. learners' \in [Server -> SUBSET Server] BY <1>1 DEF ZTypeD
  <2>5. cepochRecv' \in [Server -> SUBSET ZCRec] BY <1>1, <2>1 DEF ZTypeD
  <2>6. DOMAIN ackeRecv' = Server /\ \A L \in Server : \A a \in ackeRecv'[L] : a.sid \in Server /\ a.connected \in BOOLEAN
    BY <1>1, <1>2 DEF ZTypeD
  <2>7. ackldRecv' \in [Server -> SUBSET ZLRec] BY <1>1, <2>1 DEF ZTypeD
  <2>8. leaderOracle' \in Server \cup {NullPoint} OBVIOUS
  <2>9. ZMsgTyp' BY DEF ZTypeD, ZMsgTyp
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZTypeD
<1>9. ZStructD'
  <2>1. ZS1' BY <1>2 DEF ZStructD, ZS1
  <2>2. ZS2' BY <1>2 DEF ZStructD, ZS2
  <2>3. ZS3' BY <1>0, <1>2 DEF ZStructD, ZS3
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW f \in Server, connectInfo[f] /= NullPoint
                 PROVE IsFollower(f)' /\ IsLeader(connectInfo[f])' /\ f \in learners'[connectInfo[f]]
      BY DEF ZS4
    <3>1. IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]] /\ connectInfo[f] \in Server
      BY DEF ZStructD, ZS4, ZTypeD
    <3>2. f /= i /\ connectInfo[f] /= i BY <1>0, <3>1
    <3> QED BY <3>1, <3>2, <1>2
  <2>5. ZS5' BY <1>2 DEF ZStructD, ZS5, ZUniq
  <2>6. ZS6' BY <1>2 DEF ZStructD, ZS6
  <2>7. ZS7' BY <1>2 DEF ZStructD, ZS7
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>10. ZConnOK' BY <1>0, <1>2 DEF ZConnOK
<1>11. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs[a][b]),
                        msgs[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. msgs[a][b] /= << >> BY DEF ZTypeD, ZMsgTyp
    <3>2. a /= i /\ b /= i BY <3>1, <1>0
    <3>3. ZCepOK(a, b, msgs[a][b][k]) BY DEF ZMsgsOK, ZMC
    <3> QED BY <3>2, <3>3, <1>2 DEF ZCepOK, ZNoConn
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs[a][b]),
                        msgs[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. msgs[a][b] /= << >> BY DEF ZTypeD, ZMsgTyp
    <3>2. a /= i BY <3>1, <1>0
    <3> QED BY <3>2, <1>2, <1>4 DEF ZMsgsOK, ZMN
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs[a][b]),
                        msgs[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. msgs[a][b] /= << >> BY DEF ZTypeD, ZMsgTyp
    <3>2. b /= i BY <3>1, <1>0
    <3> QED BY <3>2, <1>2, <1>4 DEF ZMsgsOK, ZMA
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs[a][b]),
                        msgs[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. msgs[a][b] /= << >> BY DEF ZTypeD, ZMsgTyp
    <3>2. a /= i BY <3>1, <1>0
    <3> QED BY <3>2, <1>3 DEF ZMsgsOK, ZML
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs[a][b]),
                        msgs[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. msgs[a][b] /= << >> BY DEF ZTypeD, ZMsgTyp
    <3>2. b /= i BY <3>1, <1>0
    <3> QED BY <3>2, <1>3 DEF ZMsgsOK, ZMD
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>12. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. L /= i /\ ZEstab(L) BY <1>3
    <3> QED BY <3>1, <1>2, <1>4 DEF ZEpochD, ZE1
  <2>2. ZE2' BY <1>2, <1>3 DEF ZEpochD, ZE2
  <2>3. ZE3' BY <1>2 DEF ZEpochD, ZE3, ZTypeD
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. CASE L = i BY <3>1, <1>2
    <3>2. CASE L /= i BY <3>2, <1>2, <1>4 DEF ZEpochD, ZE4
    <3> QED BY <3>1, <3>2
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)',
                        ~(ZSids(cepochRecv[L]) \subseteq learners[L])'
                 PROVE IsQuorum(learners'[L])
      BY DEF ZE5
    <3>1. CASE L = i BY <3>1, <1>2
    <3>2. CASE L /= i BY <3>2, <1>2, <1>4 DEF ZEpochD, ZE5
    <3> QED BY <3>1, <3>2
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. ASSUME NEW X \in Server, X /= i, IsLeader(X) PROVE ZOlder(X, i)'
      <4>1. leaderOracle' /= X BY <3>1
      <4>2. ZTouched(i)' = {i} BY <1>2 DEF ZTouched
      <4>3. X \notin ZTouched(i)' BY <4>2, <3>1
      <4>4. learners'[X] \cap ZTouched(i)' = {} BY <4>2, <1>2, <1>0, <3>1
      <4>5. ~ZDet(i)' BY <1>7, <3>1
      <4> QED BY <4>1, <4>3, <4>4, <4>5 DEF ZOlder
    <3>2. CASE A = i BY <3>2, <3>1, <1>2
    <3>3. CASE B = i BY <3>3, <3>1, <1>2
    <3>4. CASE A /= i /\ B /= i
      <4>1. IsLeader(A) /\ IsLeader(B) BY <3>4, <1>2
      <4>2. ZOlder(A, B) \/ ZOlder(B, A) BY <4>1 DEF ZEpochD, ZE6
      <4>3. ZOlder(A, B) => ZOlder(A, B)' BY <3>4, <1>2, <1>4, <1>5, <1>6, <1>0 DEF ZOlder
      <4>4. ZOlder(B, A) => ZOlder(B, A)' BY <3>4, <1>2, <1>4, <1>5, <1>6, <1>0 DEF ZOlder
      <4> QED BY <4>2, <4>3, <4>4
    <3> QED BY <3>2, <3>3, <3>4
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY DEF ZE8
    <3>1. A \in Server BY DEF ZTypeD
    <3>2. B /= i
      <4> SUFFICES ASSUME B = i PROVE FALSE OBVIOUS
      <4> QED BY <1>7, <3>1
    <3>3. IsLeader(B) /\ ZDet(B) BY <3>2, <1>2, <1>4
    <3>4. ~IsQuorum(ZPotAck(B)) BY <3>3 DEF ZEpochD, ZE8
    <3> QED BY <3>2, <3>4, <1>5
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12

(***************************************************************************)
(* A LOOKING server becomes a follower                                     *)
(***************************************************************************)
LEMMA ZSwitchFollower == ASSUME ZInvD, NEW i \in Server, IsLooking(i), SwitchToFollower(i),
                                UNCHANGED <<acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                                            ackldRecv, connectInfo, leaderOracle, msgs, epochLeader>>
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ ~IsLeader(i) /\ ~IsFollower(i)
      /\ learners[i] = {}
      /\ \A L \in Server : i \notin learners[L]
      /\ connectInfo[i] = NullPoint
      /\ \A a \in Server : msgs[a][i] = << >> /\ msgs[i][a] = << >>
  BY ZLookingFacts
<1>1. state' = [state EXCEPT ![i] = FOLLOWING] /\ zabState' = [zabState EXCEPT ![i] = DISCOVERY]
  BY DEF SwitchToFollower
<1>2. /\ \A L \in Server : IsLeader(L)' <=> IsLeader(L)
      /\ \A L \in Server : IsFollower(L)' <=> (L = i \/ IsFollower(L))
      /\ \A L \in Server : ZEstab(L)' <=> ZEstab(L)
  BY <1>0, <1>1 DEF ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING, ZEstab
<1>3. ZTypeD' BY <1>1 DEF ZTypeD, ZMsgTyp
<1>4. ZStructD'
  <2>1. ZS1' BY <1>2 DEF ZStructD, ZS1
  <2>2. ZS2' BY <1>2 DEF ZStructD, ZS2
  <2>3. ZS3'
    <3> SUFFICES ASSUME NEW L \in Server, NEW f \in Server, f \in learners[L], f /= L
                 PROVE IsFollower(f)' /\ connectInfo[f] = L
      BY DEF ZS3
    <3>1. IsFollower(f) /\ connectInfo[f] = L BY DEF ZStructD, ZS3
    <3> QED BY <3>1, <1>2
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW f \in Server, connectInfo[f] /= NullPoint
                 PROVE (IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]])'
      BY DEF ZS4
    <3>1. IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]] /\ connectInfo[f] \in Server
      BY DEF ZStructD, ZS4, ZTypeD
    <3> QED BY <3>1, <1>2
  <2>5. ZS5' BY <1>2 DEF ZStructD, ZS5
  <2>6. ZS6' BY <1>2 DEF ZStructD, ZS6
  <2>7. ZS7' BY <1>2 DEF ZStructD, ZS7
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>5. ZConnOK' BY <1>2 DEF ZConnOK
<1>6. ZMsgsOK' BY <1>2 DEF ZMsgsOK, ZMC, ZMN, ZMA, ZML, ZMD, ZCepOK, ZNoConn, ZDet
<1>7. ZEpochD'
  <2>1. ZE1' BY <1>2 DEF ZEpochD, ZE1, ZDet
  <2>2. ZE2' BY <1>2 DEF ZEpochD, ZE2
  <2>3. ZE3' BY <1>2 DEF ZEpochD, ZE3
  <2>4. ZE4' BY <1>2 DEF ZEpochD, ZE4, ZDet
  <2>5. ZE5' BY <1>2 DEF ZEpochD, ZE5, ZDet
  <2>6. ZE6' BY <1>2 DEF ZEpochD, ZE6, ZOlder, ZDet, ZPotAck, ZTouched
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>2 DEF ZEpochD, ZE8, ZDet, ZPotAck
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7

(***************************************************************************)
(* A leader shuts down together with its learners                          *)
(***************************************************************************)
LEMMA ZLeaderShutdown == ASSUME ZInvD, NEW L \in Server, IsLeader(L), LeaderShutdown(L),
                                UNCHANGED <<acceptedEpoch, currentEpoch, cepochRecv, ackeRecv, ackldRecv,
                                            leaderOracle, epochLeader>>
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1> DEFINE S == learners[L]
<1>1. /\ state' = [s \in Server |-> IF s \in S THEN LOOKING ELSE state[s]]
      /\ zabState' = [s \in Server |-> IF s \in S THEN ELECTION ELSE zabState[s]]
      /\ connectInfo' = [s \in Server |-> IF s \in S THEN NullPoint ELSE connectInfo[s]]
      /\ CleanInputBuffer(S)
      /\ learners' = [learners EXCEPT ![L] = {}]
  BY DEF LeaderShutdown
<1>2. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF b \in S THEN << >> ELSE msgs[a][b]
  BY <1>1, ZOpCleanIB DEF ZTypeD
<1>3. L \in S /\ S \subseteq Server BY DEF ZStructD, ZS1, ZTypeD
<1>4. \A f \in S : f /= L => (IsFollower(f) /\ connectInfo[f] = L) BY DEF ZStructD, ZS3, ZTypeD
<1>5. \A A \in Server : (IsLeader(A) /\ A /= L) => A \notin S
  BY <1>4 DEF IsLeader, IsFollower, LEADING, FOLLOWING
<1>6. /\ \A A \in Server : IsLeader(A)' <=> (IsLeader(A) /\ A /= L)
      /\ \A A \in Server : (IsLeader(A) /\ A /= L) => learners'[A] = learners[A]
      /\ \A A \in Server : (IsLeader(A) /\ A /= L) => (ZEstab(A)' <=> ZEstab(A))
      /\ \A A \in Server : ZEstab(A)' => (ZEstab(A) /\ A /= L)
      /\ \A A \in Server : (IsLeader(A) /\ A /= L) => (ZDet(A)' <=> ZDet(A))
      /\ \A A \in Server : (IsLeader(A) /\ A /= L) => ZPotAck(A)' = ZPotAck(A)
      /\ \A A \in Server : (IsLeader(A) /\ A /= L) => ZTouched(A)' = ZTouched(A)
  BY <1>1, <1>3, <1>5 DEF ZTypeD, IsLeader, LEADING, LOOKING, ZEstab, ZDet, ZPotAck, ZTouched
<1>7. ZTypeD'
  <2>1. state' \in [Server -> {LOOKING, FOLLOWING, LEADING}] BY <1>1 DEF ZTypeD
  <2>2. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>1 DEF ZTypeD
  <2>3. learners' \in [Server -> SUBSET Server] BY <1>1 DEF ZTypeD
  <2>4. connectInfo' \in [Server -> Server \cup {NullPoint}] BY <1>1 DEF ZTypeD
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>2 DEF ZTypeD
<1>8. ZStructD'
  <2>1. ZS1' BY <1>6 DEF ZStructD, ZS1
  <2>2. ZS2'
    <3> SUFFICES ASSUME NEW A \in Server, ~IsLeader(A)' PROVE learners'[A] = {} BY DEF ZS2
    <3>1. CASE A = L BY <1>1, <3>1 DEF ZTypeD
    <3>2. CASE A /= L BY <3>2, <1>6, <1>1 DEF ZStructD, ZS2, ZTypeD
    <3> QED BY <3>1, <3>2
  <2>3. ZS3'
    <3> SUFFICES ASSUME NEW A \in Server, NEW f \in Server, f \in learners'[A], f /= A
                 PROVE IsFollower(f)' /\ connectInfo'[f] = A
      BY DEF ZS3
    <3>1. A /= L BY <1>1 DEF ZTypeD
    <3>2. f \in learners[A] BY <3>1, <1>1 DEF ZTypeD
    <3>3. IsFollower(f) /\ connectInfo[f] = A BY <3>2 DEF ZStructD, ZS3
    <3>4. f \notin S BY <3>1, <3>3, <1>4 DEF IsLeader, IsFollower, LEADING, FOLLOWING
    <3> QED BY <3>3, <3>4, <1>1 DEF IsFollower
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW f \in Server, connectInfo'[f] /= NullPoint
                 PROVE (IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]])'
      BY DEF ZS4
    <3>1. f \notin S /\ connectInfo'[f] = connectInfo[f] BY <1>1
    <3>2. IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]] /\ connectInfo[f] \in Server
      BY <3>1 DEF ZStructD, ZS4, ZTypeD
    <3>3. connectInfo[f] /= L BY <3>1, <3>2, <1>3
    <3> QED BY <3>1, <3>2, <3>3, <1>6, <1>1 DEF IsFollower
  <2>5. ZS5' BY <1>6 DEF ZStructD, ZS5
  <2>6. ZS6' BY <1>6 DEF ZStructD, ZS6
  <2>7. ZS7' BY <1>6 DEF ZStructD, ZS7
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>9. \A a, b \in Server : msgs[a][b] /= << >> /\ b \notin S =>
         \/ (IsLeader(a) /\ a /= L /\ b \in learners[a] /\ b /= a)
         \/ (IsLeader(b) /\ b /= L /\ a \in learners[b] /\ a /= b)
  BY <1>3 DEF ZConnOK
<1>10. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a)' /\ b \in learners'[a] /\ b /= a)
                     \/ (IsLeader(b)' /\ a \in learners'[b] /\ a /= b)
    BY DEF ZConnOK
  <2>1. b \notin S /\ msgs[a][b] /= << >> BY <1>2
  <2> QED BY <2>1, <1>9, <1>6
<1>11. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. b \notin S /\ msgs'[a][b] = msgs[a][b] BY <1>2, ZSeqLen
    <3>2. ZCepOK(a, b, msgs[a][b][k]) BY <3>1 DEF ZMsgsOK, ZMC
    <3>3. IsLeader(b) /\ b /= L /\ a \in learners[b] /\ a /= b BY <3>1, <3>2, <1>3 DEF ZCepOK
    <3>4. msgs'[b][a] = << >> BY <3>2, <1>2 DEF ZCepOK
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>6 DEF ZCepOK, ZNoConn
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. b \notin S /\ msgs'[a][b] = msgs[a][b] /\ msgs[a][b] /= << >> BY <1>2, ZSeqLen
    <3>2. IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a] BY <3>1 DEF ZMsgsOK, ZMN
    <3>3. a /= L
      <4>1. \/ (IsLeader(a) /\ a /= L /\ b \in learners[a] /\ b /= a)
            \/ (IsLeader(b) /\ b /= L /\ a \in learners[b] /\ a /= b)
        BY <3>1, <1>9
      <4>2. ~(a \in learners[b] /\ a /= b) BY <3>2 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>3, <1>6
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. b \notin S /\ msgs'[a][b] = msgs[a][b] BY <1>2, ZSeqLen
    <3>2. IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b] BY <3>1 DEF ZMsgsOK, ZMA
    <3> QED BY <3>1, <3>2, <1>3, <1>6
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. b \notin S /\ msgs'[a][b] = msgs[a][b] /\ msgs[a][b] /= << >> BY <1>2, ZSeqLen
    <3>2. ZEstab(a) BY <3>1 DEF ZMsgsOK, ZML
    <3>3. a /= L
      <4>1. \/ (IsLeader(a) /\ a /= L /\ b \in learners[a] /\ b /= a)
            \/ (IsLeader(b) /\ b /= L /\ a \in learners[b] /\ a /= b)
        BY <3>1, <1>9
      <4>2. ~(a \in learners[b] /\ a /= b) BY <3>2 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING, ZEstab
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>3, <1>6 DEF ZEstab
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. b \notin S /\ msgs'[a][b] = msgs[a][b] BY <1>2, ZSeqLen
    <3>2. ZEstab(b) BY <3>1 DEF ZMsgsOK, ZMD
    <3> QED BY <3>1, <3>2, <1>3, <1>6 DEF ZEstab
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>12. ZEpochD'
  <2>1. ZE1' BY <1>6 DEF ZEpochD, ZE1, ZEstab, ZDet
  <2>2. ZE2' BY <1>6 DEF ZEpochD, ZE2, ZEstab
  <2>3. ZE3' BY <1>6 DEF ZEpochD, ZE3
  <2>4. ZE4' BY <1>6 DEF ZEpochD, ZE4
  <2>5. ZE5' BY <1>6 DEF ZEpochD, ZE5, ZDet
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ A /= L /\ IsLeader(B) /\ B /= L BY <1>6
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3> QED BY <3>1, <3>2, <1>6 DEF ZOlder
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>6 DEF ZEpochD, ZE8
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>7, <1>8, <1>10, <1>11, <1>12

(***************************************************************************)
(* A follower is removed from its leader                                   *)
(***************************************************************************)
LEMMA ZRemoveFollower == ASSUME ZInvD, NEW L \in Server, NEW f \in Server, IsLeader(L), f \in learners[L], f /= L,
                                RemoveLearner(L, f), FollowerShutdown(f), Clean(L, f) \/ Clean(f, L),
                                UNCHANGED <<acceptedEpoch, currentEpoch, leaderOracle, epochLeader>>,
                                IsQuorum(learners[L] \ {f}) \/ ZDet(L)
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. IsFollower(f) /\ connectInfo[f] = L BY DEF ZStructD, ZS3
<1>1. \A x \in Server : x /= L => msgs[f][x] = << >> /\ msgs[x][f] = << >>
  <2> SUFFICES ASSUME NEW x \in Server, x /= L PROVE msgs[f][x] = << >> /\ msgs[x][f] = << >> OBVIOUS
  <2>1. ~IsLeader(f) BY <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
  <2>2. f \in learners[x] /\ f /= x => connectInfo[f] = x BY DEF ZStructD, ZS3
  <2> QED BY <2>1, <2>2, <1>0 DEF ZConnOK
<1>2. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF (a = f /\ b = L) \/ (a = L /\ b = f) THEN << >> ELSE msgs[a][b]
  <2>1. CASE Clean(L, f) BY <2>1, ZOpClean DEF ZTypeD
  <2>2. CASE Clean(f, L) BY <2>2, ZOpClean DEF ZTypeD
  <2> QED BY <2>1, <2>2
<1>3. \A a, b \in Server : msgs'[a][b] /= << >> => (a /= f /\ b /= f /\ msgs'[a][b] = msgs[a][b])
  BY <1>1, <1>2
<1>4. /\ learners' = [learners EXCEPT ![L] = @ \ {f}]
      /\ cepochRecv' = [cepochRecv EXCEPT ![L] = RemoveCepochRecv(@, f)]
      /\ ackeRecv' = [ackeRecv EXCEPT ![L] = RemoveAckeRecv(@, f)]
      /\ ackldRecv' = [ackldRecv EXCEPT ![L] = RemoveAckldRecv(@, f)]
      /\ state' = [state EXCEPT ![f] = LOOKING]
      /\ zabState' = [zabState EXCEPT ![f] = ELECTION]
      /\ connectInfo' = [connectInfo EXCEPT ![f] = NullPoint]
  BY DEF RemoveLearner, FollowerShutdown
<1>5. ZUniq(cepochRecv[L]) /\ ZUniq(ackeRecv[L]) /\ ZUniq(ackldRecv[L]) BY DEF ZStructD, ZS5
<1> DEFINE RC == RemoveCepochRecv(cepochRecv[L], f)
<1> DEFINE RA == RemoveAckeRecv(ackeRecv[L], f)
<1> DEFINE RL == RemoveAckldRecv(ackldRecv[L], f)
<1>6. /\ ZSids(RC) = ZSids(cepochRecv[L])
      /\ \A c \in RC : (c \in cepochRecv[L] /\ c.sid /= f) \/
                       (\E c0 \in cepochRecv[L] : c0.sid = f /\ c = [sid |-> f, connected |-> FALSE, epoch |-> c0.epoch])
      /\ \A c \in cepochRecv[L] : c.sid /= f => c \in RC
      /\ ZUniq(RC)
  BY <1>5, ZRemC
<1>7. /\ ZSids(RA) = ZSids(ackeRecv[L])
      /\ \A c \in RA : (c \in ackeRecv[L] /\ c.sid /= f) \/
                       (\E c0 \in ackeRecv[L] : c0.sid = f /\ c = [sid |-> f, connected |-> FALSE,
                                       peerLastEpoch |-> c0.peerLastEpoch, peerHistory |-> c0.peerHistory])
      /\ \A c \in ackeRecv[L] : c.sid /= f => c \in RA
      /\ ZUniq(RA)
  BY <1>5, ZRemA
<1>8. /\ ZSids(RL) = ZSids(ackldRecv[L])
      /\ \A c \in RL : (c \in ackldRecv[L] /\ c.sid /= f) \/ c = [sid |-> f, connected |-> FALSE]
      /\ \A c \in ackldRecv[L] : c.sid /= f => c \in RL
      /\ ZUniq(RL)
  BY <1>5, ZRemL
<1>9. /\ \A A \in Server : learners'[A] = IF A = L THEN learners[L] \ {f} ELSE learners[A]
      /\ \A A \in Server : cepochRecv'[A] = IF A = L THEN RC ELSE cepochRecv[A]
      /\ \A A \in Server : ackeRecv'[A] = IF A = L THEN RA ELSE ackeRecv[A]
      /\ \A A \in Server : ackldRecv'[A] = IF A = L THEN RL ELSE ackldRecv[A]
      /\ \A A \in Server : IsLeader(A)' <=> IsLeader(A)
      /\ \A A \in Server : IsFollower(A)' <=> (A /= f /\ IsFollower(A))
      /\ \A A \in Server : connectInfo'[A] = IF A = f THEN NullPoint ELSE connectInfo[A]
      /\ \A A \in Server : ZEstab(A)' <=> ZEstab(A)
  BY <1>0, <1>4 DEF ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING, LOOKING, ZEstab
<1>10. /\ \A A \in Server : ZDet(A)' <=> ZDet(A)
       /\ \A A \in Server : ZSids(ackeRecv'[A]) = ZSids(ackeRecv[A])
       /\ \A A \in Server : ZSids(cepochRecv'[A]) = ZSids(cepochRecv[A])
       /\ \A A \in Server : ZPotAck(A)' \subseteq ZPotAck(A)
       /\ \A A \in Server : ZTouched(A)' \subseteq ZTouched(A)
       /\ \A A \in Server : learners'[A] \subseteq learners[A]
  BY <1>6, <1>7, <1>9 DEF ZDet, ZPotAck, ZTouched
<1>11. \A P, Q \in SUBSET Server : (P \subseteq Q /\ ~IsQuorum(Q)) => ~IsQuorum(P)
  BY ZQuorumSuperset DEF IsQuorum
<1>20. ZTypeD'
  <2>1. RC \in SUBSET ZCRec BY <1>6 DEF ZTypeD, ZCRec
  <2>2. RL \in SUBSET ZLRec BY <1>8 DEF ZTypeD, ZLRec
  <2>3. \A a \in RA : a.sid \in Server /\ a.connected \in BOOLEAN BY <1>7 DEF ZTypeD
  <2>4. state' \in [Server -> {LOOKING, FOLLOWING, LEADING}] BY <1>4 DEF ZTypeD
  <2>5. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <1>4 DEF ZTypeD
  <2>6. learners' \in [Server -> SUBSET Server] BY <1>4 DEF ZTypeD
  <2>7. connectInfo' \in [Server -> Server \cup {NullPoint}] BY <1>4 DEF ZTypeD
  <2>8. cepochRecv' \in [Server -> SUBSET ZCRec] BY <1>4, <2>1 DEF ZTypeD
  <2>9. ackldRecv' \in [Server -> SUBSET ZLRec] BY <1>4, <2>2 DEF ZTypeD
  <2>10. DOMAIN ackeRecv' = Server /\ \A A \in Server : \A a \in ackeRecv'[A] : a.sid \in Server /\ a.connected \in BOOLEAN
    BY <1>4, <1>9, <2>3 DEF ZTypeD
  <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <1>2 DEF ZTypeD
<1>21. ZStructD'
  <2>1. ZS1' BY <1>9 DEF ZStructD, ZS1
  <2>2. ZS2' BY <1>9 DEF ZStructD, ZS2
  <2>3. ZS3'
    <3> SUFFICES ASSUME NEW A \in Server, NEW x \in Server, x \in learners'[A], x /= A
                 PROVE IsFollower(x)' /\ connectInfo'[x] = A
      BY DEF ZS3
    <3>1. x \in learners[A] /\ IsFollower(x) /\ connectInfo[x] = A BY <1>9 DEF ZStructD, ZS3
    <3>2. x /= f BY <3>1, <1>0, <1>9
    <3> QED BY <3>1, <3>2, <1>9
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW x \in Server, connectInfo'[x] /= NullPoint
                 PROVE (IsFollower(x) /\ IsLeader(connectInfo[x]) /\ x \in learners[connectInfo[x]])'
      BY DEF ZS4
    <3>1. x /= f /\ connectInfo'[x] = connectInfo[x] BY <1>9
    <3>2. IsFollower(x) /\ IsLeader(connectInfo[x]) /\ x \in learners[connectInfo[x]] /\ connectInfo[x] \in Server
      BY <3>1 DEF ZStructD, ZS4, ZTypeD
    <3> QED BY <3>1, <3>2, <1>9
  <2>5. ZS5' BY <1>6, <1>7, <1>8, <1>9 DEF ZStructD, ZS5
  <2>6. ZS6' BY <1>9, <1>10 DEF ZStructD, ZS6
  <2>7. ZS7'
    <3> SUFFICES ASSUME NEW A \in Server, IsLeader(A)'
                 PROVE /\ \A c \in cepochRecv'[A] : (c.connected = TRUE /\ c.sid /= A) => c.sid \in learners'[A]
                       /\ \A c \in ackeRecv'[A] : (c.connected = TRUE /\ c.sid /= A) => c.sid \in learners'[A]
                       /\ \A c \in ackldRecv'[A] : (c.connected = TRUE /\ c.sid /= A) => c.sid \in learners'[A]
      BY DEF ZS7
    <3>1. IsLeader(A) BY <1>9
    <3>2. CASE A = L BY <3>1, <3>2, <1>6, <1>7, <1>8, <1>9 DEF ZStructD, ZS7
    <3>3. CASE A /= L BY <3>1, <3>3, <1>9 DEF ZStructD, ZS7
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>22. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a)' /\ b \in learners'[a] /\ b /= a)
                     \/ (IsLeader(b)' /\ a \in learners'[b] /\ a /= b)
    BY DEF ZConnOK
  <2>1. a /= f /\ b /= f /\ msgs[a][b] /= << >> BY <1>3
  <2> QED BY <2>1, <1>9 DEF ZConnOK
<1>23. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. msgs'[a][b] /= << >> BY ZSeqLen
    <3>2. a /= f /\ b /= f /\ msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3>3. ZCepOK(a, b, msgs[a][b][k]) BY <3>2 DEF ZMsgsOK, ZMC
    <3>4. msgs'[b][a] = << >> BY <3>2, <3>3, <1>2 DEF ZCepOK
    <3>5. ZNoConn(b, a)'
      <4>1. ZNoConn(b, a) BY <3>3 DEF ZCepOK
      <4>2. CASE b = L BY <4>1, <4>2, <3>2, <1>6, <1>7, <1>8, <1>9 DEF ZNoConn
      <4>3. CASE b /= L BY <4>1, <4>3, <1>9 DEF ZNoConn
      <4> QED BY <4>2, <4>3
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <1>9 DEF ZCepOK
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. msgs'[a][b] /= << >> BY ZSeqLen
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>9, <1>10 DEF ZMsgsOK, ZMN
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. msgs'[a][b] /= << >> BY ZSeqLen
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>9, <1>10 DEF ZMsgsOK, ZMA
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. msgs'[a][b] /= << >> BY ZSeqLen
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>9 DEF ZMsgsOK, ZML
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. msgs'[a][b] /= << >> BY ZSeqLen
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>9 DEF ZMsgsOK, ZMD
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>24. ZEpochD'
  <2>1. ZE1' BY <1>9, <1>10 DEF ZEpochD, ZE1
  <2>2. ZE2' BY <1>9, <1>10 DEF ZEpochD, ZE2
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW A \in Server, IsLeader(A)', NEW c \in ackeRecv'[A]
                 PROVE acceptedEpoch[c.sid] >= acceptedEpoch[A]
      BY DEF ZE3
    <3>1. IsLeader(A) BY <1>9
    <3>2. CASE A = L
      <4>1. (c \in ackeRecv[L] /\ c.sid /= f) \/ (\E c0 \in ackeRecv[L] : c0.sid = f /\ c.sid = f)
        BY <3>2, <1>7, <1>9
      <4> QED BY <4>1, <3>1, <3>2 DEF ZEpochD, ZE3
    <3>3. CASE A /= L BY <3>1, <3>3, <1>9 DEF ZEpochD, ZE3
    <3> QED BY <3>2, <3>3
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW A \in Server, IsLeader(A)', ~ZDet(A)'
                 PROVE /\ ZSids(ackeRecv'[A]) \subseteq {A}
                       /\ \A c \in cepochRecv'[A] : c.epoch = acceptedEpoch[c.sid]
      BY DEF ZE4
    <3>1. IsLeader(A) /\ ~ZDet(A) BY <1>9, <1>10
    <3>2. ZSids(ackeRecv[A]) \subseteq {A} /\ \A c \in cepochRecv[A] : c.epoch = acceptedEpoch[c.sid]
      BY <3>1 DEF ZEpochD, ZE4
    <3>3. CASE A = L
      <4>1. \A c \in RC : c.epoch = acceptedEpoch[c.sid] BY <3>2, <3>3, <1>6
      <4> QED BY <4>1, <3>2, <3>3, <1>9, <1>10
    <3>4. CASE A /= L BY <3>2, <3>4, <1>9, <1>10
    <3> QED BY <3>3, <3>4
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW A \in Server, IsLeader(A)', ~ZDet(A)',
                        ~(ZSids(cepochRecv'[A]) \subseteq learners'[A])
                 PROVE IsQuorum(learners'[A])
      BY DEF ZE5
    <3>1. IsLeader(A) /\ ~ZDet(A) BY <1>9, <1>10
    <3>2. CASE A = L BY <3>1, <3>2, <1>9
    <3>3. CASE A /= L BY <3>1, <3>3, <1>9, <1>10 DEF ZEpochD, ZE5
    <3> QED BY <3>2, <3>3
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>9
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. \A X, Y \in Server : ZOlder(X, Y) => ZOlder(X, Y)'
      <4> SUFFICES ASSUME NEW X \in Server, NEW Y \in Server, ZOlder(X, Y) PROVE ZOlder(X, Y)' OBVIOUS
      <4>1. ZPotAck(X) \subseteq Server /\ ZPotAck(X)' \subseteq ZPotAck(X)
        BY <1>10 DEF ZPotAck, ZTypeD, ZSids
      <4>2. ~IsQuorum(ZPotAck(X)) => ~IsQuorum(ZPotAck(X)')
        BY <4>1, <1>11
      <4> QED BY <4>2, <1>10 DEF ZOlder
    <3> QED BY <3>2, <3>3
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY DEF ZE8
    <3>1. IsLeader(B) /\ ZDet(B) BY <1>9, <1>10
    <3>2. leaderOracle /= B /\ ~IsQuorum(ZPotAck(B)) BY <3>1 DEF ZEpochD, ZE8
    <3>3. ZPotAck(B) \subseteq Server /\ ZPotAck(B)' \subseteq ZPotAck(B)
      BY <1>10 DEF ZPotAck, ZTypeD, ZSids
    <3> QED BY <3>2, <3>3, <1>11
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>20, <1>21, <1>22, <1>23, <1>24

(***************************************************************************)
(* An unconnected follower restarts                                        *)
(***************************************************************************)
LEMMA ZRestartNoLeader == ASSUME ZInvD, NEW i \in Server, IsFollower(i), connectInfo[i] = NullPoint,
                                 FollowerShutdown(i), CleanInputBuffer({i}),
                                 UNCHANGED <<acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                                             ackldRecv, leaderOracle, epochLeader>>
                          PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. \A L \in Server : i \notin learners[L]
  BY NullPointNotServer DEF ZStructD, ZS2, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
<1>1. \A a \in Server : msgs[a][i] = << >> /\ msgs[i][a] = << >>
  <2>1. ~IsLeader(i) BY DEF IsLeader, IsFollower, LEADING, FOLLOWING
  <2> QED BY <2>1, <1>0 DEF ZConnOK
<1>2. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = msgs[a][b]
  <2>1. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF b \in {i} THEN << >> ELSE msgs[a][b]
    BY ZOpCleanIB DEF ZTypeD
  <2> QED BY <2>1, <1>1
<1>3. \A a, b \in Server : msgs'[a][b] = msgs[a][b] BY <1>2
<1>4. /\ state' = [state EXCEPT ![i] = LOOKING]
      /\ zabState' = [zabState EXCEPT ![i] = ELECTION]
      /\ connectInfo' = [connectInfo EXCEPT ![i] = NullPoint]
  BY DEF FollowerShutdown
<1>5. /\ \A A \in Server : IsLeader(A)' <=> IsLeader(A)
      /\ \A A \in Server : IsFollower(A)' <=> (A /= i /\ IsFollower(A))
      /\ connectInfo' = connectInfo
      /\ \A A \in Server : ZEstab(A)' <=> ZEstab(A)
  BY <1>4 DEF ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING, LOOKING, ZEstab
<1>6. ZTypeD' BY <1>2, <1>4, <1>5 DEF ZTypeD
<1>7. ZStructD'
  <2>1. ZS1' BY <1>5 DEF ZStructD, ZS1
  <2>2. ZS2' BY <1>5 DEF ZStructD, ZS2
  <2>3. ZS3'
    <3> SUFFICES ASSUME NEW A \in Server, NEW x \in Server, x \in learners[A], x /= A
                 PROVE IsFollower(x)' /\ connectInfo[x] = A
      BY <1>5 DEF ZS3
    <3>1. IsFollower(x) /\ connectInfo[x] = A /\ x /= i BY <1>0 DEF ZStructD, ZS3
    <3> QED BY <3>1, <1>5
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW x \in Server, connectInfo[x] /= NullPoint
                 PROVE (IsFollower(x) /\ IsLeader(connectInfo[x]) /\ x \in learners[connectInfo[x]])'
      BY <1>5 DEF ZS4
    <3>1. IsFollower(x) /\ IsLeader(connectInfo[x]) /\ x \in learners[connectInfo[x]] /\ connectInfo[x] \in Server
      BY DEF ZStructD, ZS4, ZTypeD
    <3>2. x /= i OBVIOUS
    <3> QED BY <3>1, <3>2, <1>5
  <2>5. ZS5' BY <1>5 DEF ZStructD, ZS5
  <2>6. ZS6' BY <1>5 DEF ZStructD, ZS6
  <2>7. ZS7' BY <1>5 DEF ZStructD, ZS7
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>8. ZConnOK' BY <1>3, <1>5 DEF ZConnOK
<1>9. ZMsgsOK' BY <1>3, <1>5 DEF ZMsgsOK, ZMC, ZMN, ZMA, ZML, ZMD, ZCepOK, ZNoConn, ZDet
<1>10. ZEpochD'
  <2>1. ZE1' BY <1>5 DEF ZEpochD, ZE1, ZDet
  <2>2. ZE2' BY <1>5 DEF ZEpochD, ZE2
  <2>3. ZE3' BY <1>5 DEF ZEpochD, ZE3
  <2>4. ZE4' BY <1>5 DEF ZEpochD, ZE4, ZDet
  <2>5. ZE5' BY <1>5 DEF ZEpochD, ZE5, ZDet
  <2>6. ZE6' BY <1>5 DEF ZEpochD, ZE6, ZOlder, ZDet, ZPotAck, ZTouched
  <2>7. ZE7' BY DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>5 DEF ZEpochD, ZE8, ZDet, ZPotAck
  <2>9. ZE9' BY DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>6, <1>7, <1>8, <1>9, <1>10

(***************************************************************************)
(* A follower connects to the leader oracle                                *)
(***************************************************************************)
LEMMA ZActConnect == ASSUME ZInvD, NEW i \in Server, NEW j \in Server,
                            ConnectAndFollowerSendCEPOCH(i, j)
                     PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \notin learners[i] /\ IsFollower(j) /\ connectInfo[j] = NullPoint
      /\ leaderOracle = i
      /\ learners' = [learners EXCEPT ![i] = @ \cup {j}]
      /\ connectInfo' = [connectInfo EXCEPT ![j] = i]
      /\ Send(j, i, [mtype |-> CEPOCH, mepoch |-> acceptedEpoch[j]])
      /\ UNCHANGED <<state, zabState, acceptedEpoch, currentEpoch, cepochRecv, ackeRecv, ackldRecv,
                     leaderOracle, epochLeader>>
  BY DEF ConnectAndFollowerSendCEPOCH, IsMyLearner, HasNoLeader, serverVars, electionVars, verifyVars
<1>1. j /= i BY <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
<1>2. \A L \in Server : j \notin learners[L]
  BY <1>0, NullPointNotServer DEF ZStructD, ZS2, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
<1>3. \A a \in Server : msgs[a][j] = << >> /\ msgs[j][a] = << >>
  <2>1. ~IsLeader(j) BY <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
  <2> QED BY <2>1, <1>2 DEF ZConnOK
<1> DEFINE mce == [mtype |-> CEPOCH, mepoch |-> acceptedEpoch[j]]
<1>4. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Append(msgs[j][i], mce) ELSE msgs[a][b]
  BY <1>0, ZOpSend DEF ZTypeD
<1>5. Len(msgs'[j][i]) = 1 /\ msgs'[j][i][1] = mce
  <2>1. msgs[j][i] = << >> BY <1>3
  <2>2. << >> \in Seq({}) OBVIOUS
  <2>3. Len(Append(<< >>, mce)) = 1 /\ Append(<< >>, mce)[1] = mce BY <2>2, ZSeqApp
  <2> QED BY <1>4, <2>1, <2>3
<1>6. /\ \A L \in Server : learners'[L] = IF L = i THEN learners[i] \cup {j} ELSE learners[L]
      /\ \A L \in Server : connectInfo'[L] = IF L = j THEN i ELSE connectInfo[L]
  BY <1>0 DEF ZTypeD
<1>7. \A L \in Server : learners[L] \subseteq learners'[L] BY <1>6
<1>8. ZNoConn(i, j)
  <2>1. \A c \in cepochRecv[i] : c.sid = j => c.connected = FALSE
    BY <1>0, <1>1 DEF ZStructD, ZS7, ZTypeD, ZCRec
  <2>2. \A c \in ackeRecv[i] : c.sid = j => c.connected = FALSE
    BY <1>0, <1>1 DEF ZStructD, ZS7, ZTypeD
  <2>3. \A c \in ackldRecv[i] : c.sid = j => c.connected = FALSE
    BY <1>0, <1>1 DEF ZStructD, ZS7, ZTypeD, ZLRec
  <2> QED BY <2>1, <2>2, <2>3 DEF ZNoConn
<1>10. ZTypeD'
  <2>1. learners' \in [Server -> SUBSET Server] BY <1>0 DEF ZTypeD
  <2>2. connectInfo' \in [Server -> Server \cup {NullPoint}] BY <1>0 DEF ZTypeD
  <2> QED BY <2>1, <2>2, <1>0, <1>4 DEF ZTypeD
<1>11. ZStructD'
  <2>1. ZS1' BY <1>0, <1>6 DEF ZStructD, ZS1, IsLeader
  <2>2. ZS2' BY <1>0, <1>6 DEF ZStructD, ZS2, IsLeader
  <2>3. ZS3'
    <3> SUFFICES ASSUME NEW L \in Server, NEW f \in Server, f \in learners'[L], f /= L
                 PROVE IsFollower(f)' /\ connectInfo'[f] = L
      BY DEF ZS3
    <3>1. CASE f = j BY <3>1, <1>0, <1>2, <1>6 DEF IsFollower
    <3>2. CASE f /= j
      <4>1. f \in learners[L] BY <3>2, <1>6
      <4> QED BY <4>1, <3>2, <1>0, <1>6 DEF ZStructD, ZS3, IsFollower
    <3> QED BY <3>1, <3>2
  <2>4. ZS4'
    <3> SUFFICES ASSUME NEW f \in Server, connectInfo'[f] /= NullPoint
                 PROVE (IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]])'
      BY DEF ZS4
    <3>1. CASE f = j BY <3>1, <1>0, <1>6 DEF IsFollower, IsLeader
    <3>2. CASE f /= j
      <4>1. IsFollower(f) /\ IsLeader(connectInfo[f]) /\ f \in learners[connectInfo[f]] /\ connectInfo[f] \in Server
        BY <3>2, <1>6 DEF ZStructD, ZS4, ZTypeD
      <4> QED BY <4>1, <3>2, <1>0, <1>6, <1>7 DEF IsFollower, IsLeader
    <3> QED BY <3>1, <3>2
  <2>5. ZS5' BY <1>0 DEF ZStructD, ZS5, IsLeader
  <2>6. ZS6' BY <1>0 DEF ZStructD, ZS6, IsLeader
  <2>7. ZS7' BY <1>0, <1>7 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ZStructD
<1>12. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a)' /\ b \in learners'[a] /\ b /= a)
                     \/ (IsLeader(b)' /\ a \in learners'[b] /\ a /= b)
    BY DEF ZConnOK
  <2>1. CASE a = j /\ b = i BY <2>1, <1>0, <1>1, <1>6 DEF IsLeader
  <2>2. CASE ~(a = j /\ b = i)
    <3>1. msgs[a][b] /= << >> BY <2>2, <1>4
    <3> QED BY <3>1, <1>0, <1>7 DEF ZConnOK, IsLeader
  <2> QED BY <2>1, <2>2
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. CASE a = j /\ b = i
      <4>1. k = 1 BY <3>1, <1>5
      <4>2. msgs'[i][j] = << >> BY <1>1, <1>3, <1>4
      <4>3. ZNoConn(i, j)' BY <1>8, <1>0 DEF ZNoConn
      <4> QED BY <3>1, <4>1, <4>2, <4>3, <1>0, <1>1, <1>5, <1>6 DEF ZCepOK, IsLeader
    <3>2. CASE ~(a = j /\ b = i)
      <4>1. msgs'[a][b] = msgs[a][b] BY <3>2, <1>4
      <4>2. ZCepOK(a, b, msgs[a][b][k]) BY <4>1 DEF ZMsgsOK, ZMC
      <4>3. ~(b = j /\ a = i)
        <5> SUFFICES ASSUME b = j, a = i PROVE FALSE OBVIOUS
        <5> QED BY <4>2, <1>0 DEF ZCepOK, IsLeader, IsFollower, LEADING, FOLLOWING
      <4>4. msgs'[b][a] = msgs[b][a] BY <4>3, <1>4
      <4> QED BY <4>1, <4>2, <4>4, <1>0, <1>7 DEF ZCepOK, ZNoConn, IsLeader
    <3> QED BY <3>1, <3>2
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. ~(a = j /\ b = i) BY <1>5 DEF CEPOCH, NEWEPOCH
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>4
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZMN, IsLeader, ZDet
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. ~(a = j /\ b = i) BY <1>5 DEF CEPOCH, ACKEPOCH
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>4
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZMA, IsLeader, ZDet
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. ~(a = j /\ b = i) BY <1>5 DEF CEPOCH, NEWLEADER
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>4
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZML, ZEstab, IsLeader
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. ~(a = j /\ b = i) BY <1>5 DEF CEPOCH, ACKLD
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>4
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1' BY <1>0 DEF ZEpochD, ZE1, ZEstab, ZDet, IsLeader
  <2>2. ZE2' BY <1>0 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3' BY <1>0 DEF ZEpochD, ZE3, IsLeader
  <2>4. ZE4' BY <1>0 DEF ZEpochD, ZE4, ZDet, IsLeader
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)',
                        ~(ZSids(cepochRecv[L]) \subseteq learners[L])'
                 PROVE IsQuorum(learners'[L])
      BY DEF ZE5
    <3>1. IsLeader(L) /\ ~ZDet(L) BY <1>0 DEF IsLeader, ZDet
    <3>2. ~(ZSids(cepochRecv[L]) \subseteq learners[L]) BY <1>0, <1>7
    <3>3. IsQuorum(learners[L]) BY <3>1, <3>2 DEF ZEpochD, ZE5
    <3>4. learners'[L] \subseteq Server BY <1>6 DEF ZTypeD
    <3> QED BY <3>3, <3>4, <1>7, ZQuorumSuperset DEF IsQuorum
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>0 DEF IsLeader
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. ASSUME NEW X \in Server, NEW Y \in Server, ZOlder(X, Y), IsLeader(X), IsLeader(Y), X /= Y
          PROVE ZOlder(X, Y)'
      <4>1. X /= i BY <3>3, <1>0 DEF ZOlder
      <4>2. learners'[X] = learners[X] BY <4>1, <1>6
      <4>3. ZPotAck(X)' = ZPotAck(X) BY <4>2, <1>0 DEF ZPotAck
      <4>4. ZTouched(Y)' = ZTouched(Y) \/ (Y = i /\ ZTouched(Y)' = ZTouched(Y) \cup {j})
        BY <1>0, <1>6 DEF ZTouched
      <4>5. j /= X /\ j \notin learners[X] BY <1>0, <1>2, <3>3 DEF IsLeader, IsFollower, LEADING, FOLLOWING
      <4> QED BY <3>3, <4>2, <4>3, <4>4, <4>5, <1>0 DEF ZOlder, ZDet
    <3> QED BY <3>1, <3>2, <3>3
  <2>7. ZE7' BY <1>0 DEF ZEpochD, ZE7
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY <1>0 DEF ZE8
    <3>1. IsLeader(B) /\ ZDet(B) BY <1>0 DEF IsLeader, ZDet
    <3>2. leaderOracle /= B /\ ~IsQuorum(ZPotAck(B)) BY <3>1 DEF ZEpochD, ZE8
    <3>3. B /= i BY <3>2, <1>0
    <3>4. ZPotAck(B)' = ZPotAck(B) BY <3>3, <1>6, <1>0 DEF ZPotAck
    <3> QED BY <3>2, <3>4, <1>0
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

(***************************************************************************)
(* Leader processes a CEPOCH                                               *)
(***************************************************************************)
LEMMA ZFreshMax == ASSUME NEW NC, NC \subseteq ZCRec, \A c \in NC : c.epoch = acceptedEpoch[c.sid],
                          acceptedEpoch \in [Server -> Nat], NC /= {}
                   PROVE /\ Maximum({c.epoch : c \in NC}) \in Nat
                         /\ \A cc \in NC : cc.epoch <= Maximum({c.epoch : c \in NC})
<1> DEFINE E == {c.epoch : c \in NC}
<1>1. E \subseteq {acceptedEpoch[s] : s \in Server} BY DEF ZCRec
<1>2. IsFiniteSet({acceptedEpoch[s] : s \in Server})
  <2> DEFINE fae == [s \in Server |-> acceptedEpoch[s]]
  <2> DEFINE Tae == {acceptedEpoch[s] : s \in Server}
  <2>1. fae \in ZFS!Surjection(Server, Tae) BY DEF ZFS!Surjection
  <2>2. ZFS!IsFiniteSet(Server) BY ServerFinite, ZBridgeFS
  <2>3. ZFS!IsFiniteSet(Tae) BY <2>1, <2>2, ZFS!FS_Surjection
  <2> QED BY <2>3, ZBridgeFS
<1>3. IsFiniteSet(E) BY <1>1, <1>2, ZFS!FS_Subset, ZBridgeFS
<1>4. E \subseteq Nat /\ E /= {} BY DEF ZCRec
<1>5. Maximum(E) \in E /\ \A m \in E : Maximum(E) >= m BY <1>3, <1>4, ZMaximum
<1> QED BY <1>4, <1>5

\* Common facts when leader i processes a CEPOCH from j
LEMMA ZCepCommon == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessCEPOCH(i, j)
  PROVE /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
        /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = CEPOCH
        /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
        /\ Len(msgs[j][i]) = 1 /\ Tail(msgs[j][i]) = << >>
        /\ msgs[i][j] = << >>
        /\ ZNoConn(i, j)
        /\ cepochRecv' = [cepochRecv EXCEPT ![i] = UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])]
        /\ UNCHANGED <<state, zabState, currentEpoch, learners, ackeRecv, ackldRecv, connectInfo,
                       leaderOracle, epochLeader>>
<1>1. IsLeader(i) /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = CEPOCH /\ j \in learners[i]
  BY DEF LeaderProcessCEPOCH, PendingCEPOCH, IsMyLearner
<1>2. PICK S : msgs[j][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
<1>3. 1 \in 1..Len(msgs[j][i]) BY <1>1, <1>2, ZSeqLen
<1>4. ZCepOK(j, i, msgs[j][i][1]) BY <1>1, <1>3 DEF ZInvD, ZMsgsOK, ZMC
<1>5. Tail(msgs[j][i]) = << >>
  <2>1. Len(Tail(msgs[j][i])) = 0 /\ Tail(msgs[j][i]) \in Seq(S) BY <1>1, <1>2, <1>4, ZSeqTail DEF ZCepOK
  <2> QED BY <2>1, ZSeqLen
<1>6. cepochRecv' = [cepochRecv EXCEPT ![i] = UpdateCepochRecv(cepochRecv[i], j, msgs[j][i][1].mepoch)]
  BY DEF LeaderProcessCEPOCH
<1>7. UNCHANGED <<state, zabState, currentEpoch, learners, ackeRecv, ackldRecv, connectInfo,
                  leaderOracle, epochLeader>>
  BY DEF LeaderProcessCEPOCH, followerVars, electionVars
<1> QED BY <1>1, <1>4, <1>5, <1>6, <1>7 DEF ZCepOK

\* Facts about the updated cepochRecv set
LEMMA ZCepNC == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, IsLeader(i), j \in learners[i], j /= i
  PROVE LET NC == UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j]) IN
        /\ ZSids(NC) = ZSids(cepochRecv[i]) \cup {j}
        /\ \A c \in NC : (c \in cepochRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]]
        /\ \A c \in cepochRecv[i] : c.sid /= j => c \in NC
        /\ ZUniq(NC)
        /\ NC \subseteq ZCRec
        /\ ZSids(NC) \subseteq ZTouched(i)
        /\ i \in ZSids(NC)
        /\ NC /= {}
<1>1. ZUniq(cepochRecv[i]) BY DEF ZInvD, ZStructD, ZS5
<1> DEFINE NC == UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])
<1>2. /\ ZSids(NC) = ZSids(cepochRecv[i]) \cup {j}
      /\ \A c \in NC : (c \in cepochRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]]
      /\ [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]] \in NC
      /\ \A c \in cepochRecv[i] : c.sid /= j => c \in NC
      /\ ZUniq(NC)
  BY <1>1, ZUpdC
<1>3. NC \subseteq ZCRec BY <1>2 DEF ZInvD, ZTypeD, ZCRec
<1>4. ZSids(NC) \subseteq ZTouched(i) BY <1>2 DEF ZTouched
<1>5. i \in ZSids(NC) BY <1>2 DEF ZInvD, ZStructD, ZS6
<1> QED BY <1>2, <1>3, <1>4, <1>5

LEMMA ZActCEPOCH_B == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessCEPOCH(i, j),
                             ~ZDet(i), ~ZDet(i)', Discard(j, i), UNCHANGED acceptedEpoch
                      PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = CEPOCH
      /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
      /\ Len(msgs[j][i]) = 1 /\ Tail(msgs[j][i]) = << >>
      /\ msgs[i][j] = << >>
      /\ ZNoConn(i, j)
      /\ cepochRecv' = [cepochRecv EXCEPT ![i] = UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])]
      /\ UNCHANGED <<state, zabState, currentEpoch, learners, ackeRecv, ackldRecv, connectInfo,
                     leaderOracle, epochLeader>>
  BY ZCepCommon
<1> DEFINE NC == UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])
<1>1. /\ ZSids(NC) = ZSids(cepochRecv[i]) \cup {j}
      /\ \A c \in NC : (c \in cepochRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]]
      /\ \A c \in cepochRecv[i] : c.sid /= j => c \in NC
      /\ ZUniq(NC)
      /\ NC \subseteq ZCRec
      /\ ZSids(NC) \subseteq ZTouched(i)
  BY <1>0, ZCepNC
<1>2. \A L \in Server : cepochRecv'[L] = IF L = i THEN NC ELSE cepochRecv[L] BY <1>0 DEF ZTypeD
<1>3. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN << >> ELSE msgs[a][b]
  BY <1>0, ZOpDiscard DEF ZTypeD
<1>4. /\ \A L \in Server : L /= i => (ZDet(L)' <=> ZDet(L))
      /\ ZTouched(i)' = ZTouched(i)
      /\ \A L \in Server : L /= i => ZTouched(L)' = ZTouched(L)
      /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
  BY <1>0, <1>1, <1>2 DEF ZDet, ZTouched, ZPotAck
<1>10. ZTypeD' BY <1>0, <1>1, <1>2, <1>3 DEF ZTypeD
<1>11. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS6' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS6, IsLeader
  <2>3. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <1>0 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, IsLeader, IsFollower
<1>12. ZConnOK' BY <1>0, <1>3 DEF ZConnOK, IsLeader
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. ~(a = j /\ b = i) BY <1>3
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3>3. ZCepOK(a, b, msgs[a][b][k]) BY <3>2 DEF ZMsgsOK, ZMC
    <3>4. msgs'[b][a] = msgs[b][a] BY <3>3, <1>3 DEF ZCepOK
    <3>5. ZNoConn(b, a)'
      <4>1. CASE b = i BY <4>1, <3>1, <3>3, <1>1, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4>2. CASE b /= i BY <4>2, <3>3, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <1>0 DEF ZCepOK, IsLeader
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. msgs'[a][b] = msgs[a][b] BY <1>3
    <3>2. IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a] BY <3>1 DEF ZMsgsOK, ZMN
    <3>3. a /= i BY <3>2, <1>0
    <3> QED BY <3>1, <3>2, <3>3, <1>4, <1>0 DEF IsLeader
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. msgs'[a][b] = msgs[a][b] BY <1>3
    <3>2. IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b] BY <3>1 DEF ZMsgsOK, ZMA
    <3>3. b /= i BY <3>2, <1>0
    <3> QED BY <3>1, <3>2, <3>3, <1>4, <1>0 DEF IsLeader
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. msgs'[a][b] = msgs[a][b] BY <1>3
    <3> QED BY <3>1, <1>0 DEF ZMsgsOK, ZML, ZEstab, IsLeader
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. msgs'[a][b] = msgs[a][b] BY <1>3
    <3> QED BY <3>1, <1>0 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. ZEstab(L) BY <1>0 DEF ZEstab, IsLeader
    <3>2. ZDet(L) BY <3>1 DEF ZEpochD, ZE1
    <3>3. L /= i BY <3>2
    <3> QED BY <3>1, <3>3, <1>0, <1>4 DEF ZEpochD, ZE1
  <2>2. ZE2' BY <1>0 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3' BY <1>0 DEF ZEpochD, ZE3, IsLeader
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. CASE L = i
      <4>1. ZSids(ackeRecv[i]) \subseteq {i} /\ \A c \in cepochRecv[i] : c.epoch = acceptedEpoch[c.sid]
        BY <1>0 DEF ZEpochD, ZE4
      <4>2. \A c \in NC : c.epoch = acceptedEpoch[c.sid] BY <4>1, <1>1
      <4> QED BY <3>1, <4>1, <4>2, <1>0, <1>2
    <3>2. CASE L /= i BY <3>2, <1>0, <1>2, <1>4 DEF ZEpochD, ZE4, IsLeader
    <3> QED BY <3>1, <3>2
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)',
                        ~(ZSids(cepochRecv[L]) \subseteq learners[L])'
                 PROVE IsQuorum(learners'[L])
      BY DEF ZE5
    <3>1. CASE L = i
      <4>1. ~(ZSids(cepochRecv[i]) \subseteq learners[i]) BY <3>1, <1>0, <1>1, <1>2
      <4> QED BY <4>1, <3>1, <1>0 DEF ZEpochD, ZE5
    <3>2. CASE L /= i BY <3>2, <1>0, <1>2, <1>4 DEF ZEpochD, ZE5, IsLeader
    <3> QED BY <3>1, <3>2
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>0 DEF IsLeader
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. \A X, Y \in Server : ZOlder(X, Y) => ZOlder(X, Y)'
      <4> SUFFICES ASSUME NEW X \in Server, NEW Y \in Server, ZOlder(X, Y) PROVE ZOlder(X, Y)' OBVIOUS
      <4>1. ZDet(X)' => ZDet(X) BY <1>4
      <4>2. ZDet(Y)' => ZDet(Y) BY <1>4
      <4>3. ZTouched(Y)' = ZTouched(Y) BY <1>4
      <4> QED BY <4>1, <4>2, <4>3, <1>0, <1>4 DEF ZOlder
    <3> QED BY <3>2, <3>3
  <2>7. ZE7' BY <1>0 DEF ZEpochD, ZE7
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch'[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY <1>0 DEF ZE8
    <3>1. B /= i BY <1>0
    <3>2. IsLeader(B) /\ ZDet(B) BY <3>1, <1>0, <1>4 DEF IsLeader
    <3> QED BY <3>2, <1>0, <1>4 DEF ZEpochD, ZE8
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA ZActCEPOCH_C == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessCEPOCH(i, j),
                             ZDet(i), Reply(i, j, [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch[i]]),
                             UNCHANGED acceptedEpoch
                      PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = CEPOCH
      /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
      /\ Len(msgs[j][i]) = 1 /\ Tail(msgs[j][i]) = << >>
      /\ msgs[i][j] = << >>
      /\ ZNoConn(i, j)
      /\ cepochRecv' = [cepochRecv EXCEPT ![i] = UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])]
      /\ UNCHANGED <<state, zabState, currentEpoch, learners, ackeRecv, ackldRecv, connectInfo,
                     leaderOracle, epochLeader>>
  BY ZCepCommon
<1> DEFINE NC == UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])
<1> DEFINE mne == [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch[i]]
<1>1. /\ ZSids(NC) = ZSids(cepochRecv[i]) \cup {j}
      /\ \A c \in NC : (c \in cepochRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]]
      /\ \A c \in cepochRecv[i] : c.sid /= j => c \in NC
      /\ ZUniq(NC)
      /\ NC \subseteq ZCRec
      /\ ZSids(NC) \subseteq ZTouched(i)
  BY <1>0, ZCepNC
<1>2. \A L \in Server : cepochRecv'[L] = IF L = i THEN NC ELSE cepochRecv[L] BY <1>0 DEF ZTypeD
<1>3. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN << >>
                                                    ELSE IF a = i /\ b = j THEN Append(msgs[i][j], mne)
                                                    ELSE msgs[a][b]
  BY <1>0, ZOpReply DEF ZTypeD
<1>3a. Len(msgs'[i][j]) = 1 /\ msgs'[i][j][1] = mne
  <2>1. msgs'[i][j] = Append(<< >>, mne) BY <1>0, <1>3
  <2>2. << >> \in Seq({}) OBVIOUS
  <2>3. Len(Append(<< >>, mne)) = 1 /\ Append(<< >>, mne)[1] = mne BY <2>2, ZSeqApp
  <2> QED BY <2>1, <2>3
<1>4. /\ \A L \in Server : ZDet(L)' <=> ZDet(L)
      /\ ZTouched(i)' = ZTouched(i)
      /\ \A L \in Server : L /= i => ZTouched(L)' = ZTouched(L)
      /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
  <2>1. ZDet(i)'
    <3>1. ZSids(cepochRecv[i]) \subseteq ZSids(NC) BY <1>1
    <3>2. ZSids(NC) \subseteq Server BY <1>1 DEF ZCRec, ZSids
    <3> QED BY <3>1, <3>2, <1>2, ZQuorumSuperset DEF ZDet, IsQuorum
  <2> QED BY <2>1, <1>0, <1>1, <1>2 DEF ZDet, ZTouched, ZPotAck
<1>10. ZTypeD' BY <1>0, <1>1, <1>2, <1>3 DEF ZTypeD
<1>11. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS6' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS6, IsLeader
  <2>3. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <1>0 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, IsLeader, IsFollower
<1>12. ZConnOK' BY <1>0, <1>3 DEF ZConnOK, IsLeader
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. ~(a = j /\ b = i) /\ ~(a = i /\ b = j) BY <1>3, <1>3a DEF CEPOCH, NEWEPOCH
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3>3. ZCepOK(a, b, msgs[a][b][k]) BY <3>2 DEF ZMsgsOK, ZMC
    <3>4. msgs'[b][a] = msgs[b][a] BY <3>1, <1>3
    <3>5. ZNoConn(b, a)'
      <4>1. CASE b = i BY <4>1, <3>1, <3>3, <1>1, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4>2. CASE b /= i BY <4>2, <3>3, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <1>0 DEF ZCepOK, IsLeader
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. CASE a = i /\ b = j BY <3>1, <1>3a, <1>0, <1>4 DEF IsLeader
    <3>2. CASE ~(a = i /\ b = j)
      <4>1. msgs'[a][b] = msgs[a][b] BY <3>2, <1>3
      <4> QED BY <4>1, <1>0, <1>4 DEF ZMsgsOK, ZMN, IsLeader
    <3> QED BY <3>1, <3>2
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. ~(a = i /\ b = j) BY <1>3a DEF NEWEPOCH, ACKEPOCH
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>0, <1>4 DEF ZMsgsOK, ZMA, IsLeader
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. ~(a = i /\ b = j) BY <1>3a DEF NEWEPOCH, NEWLEADER
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZML, ZEstab, IsLeader
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. ~(a = i /\ b = j) BY <1>3a DEF NEWEPOCH, ACKLD
    <3>2. msgs'[a][b] = msgs[a][b] BY <3>1, <1>3
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1' BY <1>0, <1>4 DEF ZEpochD, ZE1, ZEstab, IsLeader
  <2>2. ZE2' BY <1>0 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3' BY <1>0 DEF ZEpochD, ZE3, IsLeader
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. L /= i BY <1>4
    <3> QED BY <3>1, <1>0, <1>2, <1>4 DEF ZEpochD, ZE4, IsLeader
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)',
                        ~(ZSids(cepochRecv[L]) \subseteq learners[L])'
                 PROVE IsQuorum(learners'[L])
      BY DEF ZE5
    <3>1. L /= i BY <1>4
    <3> QED BY <3>1, <1>0, <1>2, <1>4 DEF ZEpochD, ZE5, IsLeader
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>0 DEF IsLeader
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. \A X, Y \in Server : ZOlder(X, Y) => ZOlder(X, Y)'
      <4> SUFFICES ASSUME NEW X \in Server, NEW Y \in Server, ZOlder(X, Y) PROVE ZOlder(X, Y)' OBVIOUS
      <4>1. ZTouched(Y)' = ZTouched(Y) BY <1>4
      <4> QED BY <4>1, <1>0, <1>4 DEF ZOlder
    <3> QED BY <3>2, <3>3
  <2>7. ZE7' BY <1>0 DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>0, <1>4 DEF ZEpochD, ZE8, IsLeader
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA ZActCEPOCH_A == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessCEPOCH(i, j),
                             ~ZDet(i), ZDet(i)',
                             acceptedEpoch' = [acceptedEpoch EXCEPT ![i] = DetermineNewEpoch(i)],
                             DiscardAndBroadcastNEWEPOCH(i, j, [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch'[i]])
                      PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = CEPOCH
      /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
      /\ Len(msgs[j][i]) = 1 /\ Tail(msgs[j][i]) = << >>
      /\ msgs[i][j] = << >>
      /\ ZNoConn(i, j)
      /\ cepochRecv' = [cepochRecv EXCEPT ![i] = UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])]
      /\ UNCHANGED <<state, zabState, currentEpoch, learners, ackeRecv, ackldRecv, connectInfo,
                     leaderOracle, epochLeader>>
  BY ZCepCommon
<1> DEFINE NC == UpdateCepochRecv(cepochRecv[i], j, acceptedEpoch[j])
<1> DEFINE Mx == Maximum({c.epoch : c \in NC})
<1>1. /\ ZSids(NC) = ZSids(cepochRecv[i]) \cup {j}
      /\ \A c \in NC : (c \in cepochRecv[i] /\ c.sid /= j) \/ c = [sid |-> j, connected |-> TRUE, epoch |-> acceptedEpoch[j]]
      /\ \A c \in cepochRecv[i] : c.sid /= j => c \in NC
      /\ ZUniq(NC)
      /\ NC \subseteq ZCRec
      /\ ZSids(NC) \subseteq ZTouched(i)
      /\ i \in ZSids(NC)
      /\ NC /= {}
  BY <1>0, ZCepNC
<1>2. \A L \in Server : cepochRecv'[L] = IF L = i THEN NC ELSE cepochRecv[L] BY <1>0 DEF ZTypeD
<1>3. \A c \in NC : c.epoch = acceptedEpoch[c.sid]
  <2>1. \A c \in cepochRecv[i] : c.epoch = acceptedEpoch[c.sid] BY <1>0 DEF ZEpochD, ZE4
  <2> QED BY <2>1, <1>1
<1>4. Mx \in Nat /\ \A c \in NC : c.epoch <= Mx
  BY <1>1, <1>3, ZFreshMax DEF ZTypeD
<1>5. acceptedEpoch'[i] = Mx + 1
  <2>1. DetermineNewEpoch(i) = Mx + 1 BY <1>2 DEF DetermineNewEpoch
  <2> QED BY <2>1, <1>0 DEF ZTypeD
<1>6. \A s \in ZSids(NC) : acceptedEpoch[s] <= Mx /\ s \in Server
  BY <1>3, <1>4, <1>1 DEF ZSids, ZCRec
<1>7. /\ acceptedEpoch[i] <= Mx
      /\ \A s \in Server : s /= i => acceptedEpoch'[s] = acceptedEpoch[s]
      /\ acceptedEpoch' \in [Server -> Nat]
      /\ \A s \in Server : acceptedEpoch'[s] >= acceptedEpoch[s]
  BY <1>1, <1>4, <1>5, <1>6, <1>0 DEF ZTypeD
<1> DEFINE mne == [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch'[i]]
<1> DEFINE RR == ZRcpt(cepochRecv'[i], i)
<1>8. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN << >>
                                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mne)
                                                    ELSE msgs[a][b]
  <2>1. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mne)
                                                    ELSE msgs[a][b]
    BY <1>0, ZOpDABNE DEF ZTypeD
  <2> QED BY <2>1, <1>0
<1>9. \A b \in RR : b \in Server /\ b \in learners[i] /\ b /= i /\ (b /= j => ~ZCepHead(b, i))
  <2> SUFFICES ASSUME NEW b \in RR PROVE b \in Server /\ b \in learners[i] /\ b /= i /\ (b /= j => ~ZCepHead(b, i))
    OBVIOUS
  <2>1. b \in Server /\ b \in learners[i] /\ b /= i /\ \E c \in NC : c.connected = TRUE /\ c.sid = b
    BY <1>2 DEF ZRcpt
  <2>2. ASSUME b /= j, ZCepHead(b, i) PROVE FALSE
    <3>1. ZNoConn(i, b) BY <2>1, <2>2, ZCepNoConn
    <3> QED BY <3>1, <2>1, <2>2, <1>1 DEF ZNoConn
  <2> QED BY <2>1, <2>2
<1>10. /\ \A L \in Server : L /= i => (ZDet(L)' <=> ZDet(L))
       /\ ZTouched(i)' = ZTouched(i)
       /\ \A L \in Server : L /= i => ZTouched(L)' = ZTouched(L)
       /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
       /\ ZSids(cepochRecv'[i]) = ZSids(NC)
       /\ IsQuorum(ZSids(NC))
  BY <1>0, <1>1, <1>2 DEF ZDet, ZTouched, ZPotAck
<1>11. ~ZEstab(i) BY <1>0 DEF ZEpochD, ZE1
<1>12. ZSids(ackeRecv[i]) \subseteq {i} BY <1>0 DEF ZEpochD, ZE4
<1>20. ZTypeD' BY <1>0, <1>1, <1>2, <1>7, <1>8 DEF ZTypeD
<1>21. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS6' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS6, IsLeader
  <2>3. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <1>0 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, IsLeader, IsFollower
<1>22. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a)' /\ b \in learners'[a] /\ b /= a)
                     \/ (IsLeader(b)' /\ a \in learners'[b] /\ a /= b)
    BY DEF ZConnOK
  <2>1. CASE a = i /\ b \in RR BY <2>1, <1>9, <1>0 DEF IsLeader
  <2>2. CASE ~(a = i /\ b \in RR) BY <2>2, <1>8, <1>0 DEF ZConnOK, IsLeader
  <2> QED BY <2>1, <2>2
<1>23. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. ~(a = j /\ b = i) BY <1>8
    <3>2. ~(a = i /\ b \in RR)
      <4> SUFFICES ASSUME a = i, b \in RR PROVE FALSE OBVIOUS
      <4>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
      <4>2. msgs'[i][b] = Append(msgs[i][b], mne) BY <1>8, <3>1
      <4>3. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mne
            /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
        BY <4>1, <4>2, ZSeqApp, ZSeqLen
      <4>4. CASE k = Len(msgs[i][b]) + 1 BY <4>3, <4>4 DEF CEPOCH, NEWEPOCH
      <4>5. CASE k \in 1..Len(msgs[i][b])
        <5>1. msgs[i][b][k].mtype = CEPOCH BY <4>3, <4>5
        <5>2. IsLeader(b) /\ i \in learners[b] /\ i /= b BY <5>1, <4>5 DEF ZMsgsOK, ZMC, ZCepOK
        <5> QED BY <5>2, <1>0 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
      <4>6. k \in 1..Len(msgs'[i][b]) OBVIOUS
      <4>6a. k \in 1..(Len(msgs[i][b]) + 1) BY <4>3, <4>6
      <4>7. k = Len(msgs[i][b]) + 1 \/ k \in 1..Len(msgs[i][b]) BY <4>3, <4>6a
      <4> QED BY <4>4, <4>5, <4>7
    <3>3. msgs'[a][b] = msgs[a][b] BY <3>1, <3>2, <1>8
    <3>4. ZCepOK(a, b, msgs[a][b][k]) BY <3>3 DEF ZMsgsOK, ZMC
    <3>5. a /= i /\ a \in Server BY <3>4, <1>0 DEF ZCepOK, ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
    <3>6. msgs'[b][a] = msgs[b][a]
      <4>1. ~(b = j /\ a = i) BY <3>5
      <4>2. ~(b = i /\ a \in RR)
        <5> SUFFICES ASSUME b = i, a \in RR PROVE FALSE OBVIOUS
        <5>1. a /= j BY <3>1
        <5>2. ~ZCepHead(a, i) BY <5>1, <1>9
        <5>3. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>4. Len(msgs[a][b]) = 1 BY <3>4 DEF ZCepOK
        <5>5. k = 1 /\ msgs[a][b] /= << >> BY <5>3, <5>4, <3>3, ZSeqLen
        <5> QED BY <5>2, <5>5, <3>3 DEF ZCepHead
      <4> QED BY <4>1, <4>2, <1>8
    <3>7. ZNoConn(b, a)'
      <4>1. CASE b = i BY <4>1, <3>1, <3>4, <1>1, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4>2. CASE b /= i BY <4>2, <3>4, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <3>7, <1>7, <1>0 DEF ZCepOK, IsLeader
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. ~(a = j /\ b = i) BY <1>8
    <3>2. CASE a = i /\ b \in RR
      <4>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
      <4>2. msgs'[i][b] = Append(msgs[i][b], mne) BY <1>8, <3>1, <3>2
      <4>3. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mne
            /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
        BY <4>1, <4>2, ZSeqApp, ZSeqLen
      <4>4. CASE k = Len(msgs[i][b]) + 1 BY <4>3, <4>4, <3>2, <1>0 DEF IsLeader
      <4>5. CASE k \in 1..Len(msgs[i][b])
        <5>1. msgs[i][b][k].mtype = NEWEPOCH BY <4>3, <4>5, <3>2
        <5>2. ZDet(i) BY <5>1, <4>5, <3>2 DEF ZMsgsOK, ZMN
        <5> QED BY <5>2, <1>0
      <4>6. k \in 1..Len(msgs'[i][b]) BY <3>2
      <4>6a. k \in 1..(Len(msgs[i][b]) + 1) BY <4>3, <4>6
      <4>7. k = Len(msgs[i][b]) + 1 \/ k \in 1..Len(msgs[i][b]) BY <4>3, <4>6a
      <4> QED BY <4>4, <4>5, <4>7
    <3>3. CASE ~(a = i /\ b \in RR)
      <4>1. msgs'[a][b] = msgs[a][b] BY <3>1, <3>3, <1>8
      <4>2. IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a] BY <4>1 DEF ZMsgsOK, ZMN
      <4>3. a /= i BY <4>2, <1>0
      <4> QED BY <4>1, <4>2, <4>3, <1>7, <1>10, <1>0 DEF IsLeader
    <3> QED BY <3>2, <3>3
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. ~(a = j /\ b = i) BY <1>8
    <3>2. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      <4>1. CASE a = i /\ b \in RR
        <5>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>2. msgs'[i][b] = Append(msgs[i][b], mne) BY <1>8, <3>1, <4>1
        <5>3. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mne
              /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
          BY <5>1, <5>2, ZSeqApp, ZSeqLen
        <5>4. k \in 1..(Len(msgs[i][b]) + 1) BY <4>1, <5>3
        <5>5. k /= Len(msgs[i][b]) + 1 BY <5>3, <4>1 DEF NEWEPOCH, ACKEPOCH
        <5>6. k \in 1..Len(msgs[i][b]) BY <5>3, <5>4, <5>5
        <5> QED BY <5>3, <5>6, <4>1
      <4>2. CASE ~(a = i /\ b \in RR) BY <3>1, <4>2, <1>8
      <4> QED BY <4>1, <4>2
    <3>3. PICK k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <3>2
    <3>4. IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b] BY <3>3 DEF ZMsgsOK, ZMA
    <3>5. b /= i BY <3>4, <1>0
    <3>6. a /= i
      <4>1. msgs[a][b] /= << >> BY <3>3 DEF ZTypeD, ZMsgTyp
      <4>2. \/ (IsLeader(a) /\ b \in learners[a] /\ b /= a)
            \/ (IsLeader(b) /\ a \in learners[b] /\ a /= b)
        BY <4>1 DEF ZConnOK
      <4> QED BY <4>2, <3>4, <1>0 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
    <3> QED BY <3>4, <3>5, <3>6, <1>7, <1>10, <1>0 DEF IsLeader
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. ~(a = j /\ b = i) BY <1>8
    <3>2. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      <4>1. CASE a = i /\ b \in RR
        <5>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>2. msgs'[i][b] = Append(msgs[i][b], mne) BY <1>8, <3>1, <4>1
        <5>3. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mne
              /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
          BY <5>1, <5>2, ZSeqApp, ZSeqLen
        <5>4. k \in 1..(Len(msgs[i][b]) + 1) BY <4>1, <5>3
        <5>5. k /= Len(msgs[i][b]) + 1 BY <5>3, <4>1 DEF NEWEPOCH, NEWLEADER
        <5>6. k \in 1..Len(msgs[i][b]) BY <5>3, <5>4, <5>5
        <5> QED BY <5>3, <5>6, <4>1
      <4>2. CASE ~(a = i /\ b \in RR) BY <3>1, <4>2, <1>8
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZML, ZEstab, IsLeader
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. ~(a = j /\ b = i) BY <1>8
    <3>2. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      <4>1. CASE a = i /\ b \in RR
        <5>1. PICK S : msgs[i][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>2. msgs'[i][b] = Append(msgs[i][b], mne) BY <1>8, <3>1, <4>1
        <5>3. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mne
              /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
          BY <5>1, <5>2, ZSeqApp, ZSeqLen
        <5>4. k \in 1..(Len(msgs[i][b]) + 1) BY <4>1, <5>3
        <5>5. k /= Len(msgs[i][b]) + 1 BY <5>3, <4>1 DEF NEWEPOCH, ACKLD
        <5>6. k \in 1..Len(msgs[i][b]) BY <5>3, <5>4, <5>5
        <5> QED BY <5>3, <5>6, <4>1
      <4>2. CASE ~(a = i /\ b \in RR) BY <3>1, <4>2, <1>8
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <1>0 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>24. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. ZEstab(L) BY <1>0 DEF ZEstab, IsLeader
    <3>2. L /= i BY <3>1, <1>11
    <3> QED BY <3>1, <3>2, <1>0, <1>7, <1>10 DEF ZEpochD, ZE1
  <2>2. ZE2' BY <1>0 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', NEW c \in ackeRecv[L]
                 PROVE acceptedEpoch'[c.sid] >= acceptedEpoch'[L]
      BY <1>0 DEF ZE3
    <3>1. CASE L = i
      <4>1. c.sid = i BY <3>1, <1>12 DEF ZSids
      <4> QED BY <4>1, <3>1, <1>7
    <3>2. CASE L /= i
      <4>1. acceptedEpoch[c.sid] >= acceptedEpoch[L] /\ c.sid \in Server BY <1>0 DEF ZEpochD, ZE3, IsLeader, ZTypeD
      <4>2. acceptedEpoch'[L] = acceptedEpoch[L] /\ acceptedEpoch'[c.sid] >= acceptedEpoch[c.sid] BY <4>1, <3>2, <1>7
      <4>3. acceptedEpoch[L] \in Nat /\ acceptedEpoch[c.sid] \in Nat /\ acceptedEpoch'[c.sid] \in Nat BY <4>1, <1>7 DEF ZTypeD
      <4> QED BY <4>1, <4>2, <4>3
    <3> QED BY <3>1, <3>2
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. L /= i BY <1>10
    <3>2. IsLeader(L) /\ ~ZDet(L) BY <3>1, <1>0, <1>10 DEF IsLeader
    <3>3. ZSids(ackeRecv[L]) \subseteq {L} /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid]
      BY <3>2 DEF ZEpochD, ZE4
    <3>4. \A c \in cepochRecv[L] : c.sid /= i
      <4> SUFFICES ASSUME NEW c \in cepochRecv[L], c.sid = i PROVE FALSE OBVIOUS
      <4>1. i \in ZSids(cepochRecv[L]) BY DEF ZSids
      <4>2. i \notin learners[L] BY <3>1, <1>0 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
      <4>3. IsQuorum(learners[L]) BY <4>1, <4>2, <3>2 DEF ZEpochD, ZE5
      <4>4. ~ZOlder(i, L) BY <4>1 DEF ZOlder, ZTouched
      <4>5. ZOlder(L, i) BY <4>4, <3>1, <3>2, <1>0 DEF ZEpochD, ZE6
      <4>6. learners[L] \cap ZSids(NC) = {} BY <4>5, <1>1 DEF ZOlder
      <4> QED BY <4>3, <4>6, <1>10, ZQuorumInter DEF IsQuorum
    <3> QED BY <3>3, <3>4, <1>0, <1>2, <1>7, <3>1 DEF ZTypeD, ZCRec
  <2>5. ZE5'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)',
                        ~(ZSids(cepochRecv[L]) \subseteq learners[L])'
                 PROVE IsQuorum(learners'[L])
      BY DEF ZE5
    <3>1. L /= i BY <1>10
    <3> QED BY <3>1, <1>0, <1>2, <1>10 DEF ZEpochD, ZE5, IsLeader
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>0 DEF IsLeader
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. ASSUME NEW X \in Server, NEW Y \in Server, IsLeader(X), IsLeader(Y), X /= Y, ZOlder(X, Y)
          PROVE ZOlder(X, Y)'
      <4>1. leaderOracle' /= X /\ X \notin ZTouched(Y)' /\ learners'[X] \cap ZTouched(Y)' = {}
        BY <3>3, <1>0, <1>10 DEF ZOlder
      <4>2. ZPotAck(X)' = ZPotAck(X) /\ ZPotAck(X) \subseteq Server BY <1>10 DEF ZPotAck, ZTypeD, ZSids
      <4>3. (ZDet(X) /\ ZDet(Y) /\ acceptedEpoch[X] = acceptedEpoch[Y])' => ~IsQuorum(ZPotAck(X))
        <5> SUFFICES ASSUME ZDet(X)', ZDet(Y)', acceptedEpoch'[X] = acceptedEpoch'[Y]
                     PROVE ~IsQuorum(ZPotAck(X))
          OBVIOUS
        <5>1. CASE X /= i /\ Y /= i BY <5>1, <3>3, <1>7, <1>10 DEF ZOlder
        <5>2. CASE Y = i
          \* X older than the newly determined i
          <6>1. X /= i BY <5>2, <3>3
          <6>2. learners[X] \cap ZSids(NC) = {} BY <3>3, <5>2, <1>1 DEF ZOlder
          <6>3. ZSids(ackeRecv[X]) \cap ZSids(NC) = {}
            <7> SUFFICES ASSUME NEW s \in ZSids(ackeRecv[X]), s \in ZSids(NC) PROVE FALSE OBVIOUS
            <7>1. acceptedEpoch[s] >= acceptedEpoch[X] BY <3>3 DEF ZEpochD, ZE3, ZSids
            <7>2. acceptedEpoch[X] = Mx + 1 BY <5>2, <6>1, <1>5, <1>7
            <7>3. acceptedEpoch[s] <= Mx /\ s \in Server BY <1>6
            <7> QED BY <7>1, <7>2, <7>3, <1>4 DEF ZTypeD
          <6>4. ZPotAck(X) \cap ZSids(NC) = {} BY <6>2, <6>3 DEF ZPotAck
          <6> QED BY <6>4, <4>2, <1>10, ZQuorumInter DEF IsQuorum
        <5>3. CASE X = i
          \* the newly determined i is older than Y
          <6>1. Y /= i /\ ZDet(Y) BY <5>3, <3>3, <1>10
          <6>2. ZPotAck(i) \subseteq learners[i] BY <1>12, <1>0 DEF ZPotAck, ZStructD, ZS1
          <6>3. ({i} \cup learners[i]) \cap ZTouched(Y) = {} BY <3>3, <5>3 DEF ZOlder
          <6>4. ZSids(cepochRecv[Y]) \subseteq ZTouched(Y) BY DEF ZTouched
          <6>5. ZPotAck(i) \cap ZSids(cepochRecv[Y]) = {} BY <6>2, <6>3, <6>4
          <6> QED BY <6>1, <6>5, <5>3, <4>2, ZQuorumInter DEF IsQuorum, ZDet
        <5> QED BY <5>1, <5>2, <5>3
      <4> QED BY <4>1, <4>2, <4>3 DEF ZOlder
    <3> QED BY <3>1, <3>2, <3>3
  <2>7. ZE7'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, epochLeader[e] /= {}
                 PROVE IsQuorum({s \in Server : acceptedEpoch'[s] >= e})
      BY <1>0 DEF ZE7
    <3>1. IsQuorum({s \in Server : acceptedEpoch[s] >= e}) BY DEF ZEpochD, ZE7
    <3>2. {s \in Server : acceptedEpoch[s] >= e} \subseteq {s \in Server : acceptedEpoch'[s] >= e}
      BY <1>7 DEF ZTypeD
    <3> QED BY <3>1, <3>2, ZQuorumSuperset DEF IsQuorum
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch'[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY <1>0 DEF ZE8
    <3>1. CASE B = i
      <4>1. IsQuorum({s \in Server : acceptedEpoch[s] >= e}) BY DEF ZEpochD, ZE7
      <4>2. e = Mx + 1 BY <3>1, <1>5
      <4>3. {s \in Server : acceptedEpoch[s] >= e} \cap ZSids(NC) = {} BY <4>2, <1>6, <1>4 DEF ZTypeD
      <4> QED BY <4>1, <4>3, <1>10, ZQuorumInter DEF IsQuorum
    <3>2. CASE B /= i
      <4>1. IsLeader(B) /\ ZDet(B) /\ acceptedEpoch[B] = e BY <3>2, <1>0, <1>7, <1>10 DEF IsLeader
      <4> QED BY <4>1, <1>0, <1>10 DEF ZEpochD, ZE8
    <3> QED BY <3>1, <3>2
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>20, <1>21, <1>22, <1>23, <1>24

LEMMA ZActCEPOCH == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessCEPOCH(i, j)
                    PROVE ZInvD'
<1>0. msgs[j][i][1].mepoch = acceptedEpoch[j] BY ZCepCommon
<1>1. CASE ~ZDet(i) /\ ZDet(i)'
  <2>1. acceptedEpoch' = [acceptedEpoch EXCEPT ![i] = DetermineNewEpoch(i)]
        /\ DiscardAndBroadcastNEWEPOCH(i, j, [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch'[i]])
    BY <1>1 DEF LeaderProcessCEPOCH, CepochRecvQuorumFormed, CepochRecvBecomeQuorum, ZDet, ZSids
  <2> QED BY <1>1, <2>1, ZActCEPOCH_A
<1>2. CASE ~ZDet(i) /\ ~ZDet(i)'
  <2>1. Discard(j, i) /\ UNCHANGED acceptedEpoch
    BY <1>2 DEF LeaderProcessCEPOCH, CepochRecvQuorumFormed, CepochRecvBecomeQuorum, ZDet, ZSids
  <2> QED BY <1>2, <2>1, ZActCEPOCH_B
<1>3. CASE ZDet(i)
  <2>1. Reply(i, j, [mtype |-> NEWEPOCH, mepoch |-> acceptedEpoch[i]]) /\ UNCHANGED acceptedEpoch
    BY <1>3 DEF LeaderProcessCEPOCH, CepochRecvQuorumFormed, CepochRecvBecomeQuorum, ZDet, ZSids
  <2> QED BY <1>3, <2>1, ZActCEPOCH_C
<1> QED BY <1>1, <1>2, <1>3

(***************************************************************************)
(* Initial state                                                           *)
(***************************************************************************)
LEMMA ZInitD == Init => ZInvD
<1> SUFFICES ASSUME Init PROVE ZInvD OBVIOUS
<1> USE DEF Init, InitServerVars, InitLeaderVars, InitFollowerVars, InitElectionVars,
            InitVerifyVars, InitMsgVars
<1>1. ZTypeD
  <2>1. \A a, b \in Server : \E S : msgs[a][b] \in Seq(S)
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server PROVE \E S : msgs[a][b] \in Seq(S)
      OBVIOUS
    <3>1. msgs[a][b] = << >> OBVIOUS
    <3>2. << >> \in Seq({}) OBVIOUS
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, NullPointNotServer DEF ZTypeD, ZMsgTyp
<1>2. ZStructD BY NullPointNotServer DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS5, ZS6, ZS7,
                  IsLeader, IsFollower, ZSids, LOOKING, LEADING, FOLLOWING
<1>3. ZConnOK BY DEF ZConnOK
<1>4. ZMsgsOK BY DEF ZMsgsOK, ZMC, ZMN, ZMA, ZML, ZMD
<1>5. ZEpochD BY DEF ZEpochD, ZE1, ZE2, ZE3, ZE4, ZE5, ZE6, ZE7, ZE8, ZE9, ZEstab, IsLeader, LOOKING, LEADING
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF ZInvD
(***************************************************************************)
(* Follower processes NEWEPOCH                                             *)
(***************************************************************************)
LEMMA ZNepCommon == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessNEWEPOCH(i, j)
  PROVE /\ IsFollower(i) /\ connectInfo[i] = j
        /\ IsLeader(j) /\ i \in learners[j] /\ i /= j
        /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = NEWEPOCH
        /\ ZDet(j) /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
<1>1. IsFollower(i) /\ connectInfo[i] = j /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = NEWEPOCH
  BY DEF FollowerProcessNEWEPOCH, PendingNEWEPOCH, IsMyLeader
<1>2. IsLeader(j) /\ i \in learners[j] /\ i /= j
  BY <1>1, NullPointNotServer DEF ZInvD, ZStructD, ZS4, IsLeader, IsFollower, LEADING, FOLLOWING
<1>3. PICK S : msgs[j][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
<1>4. 1 \in 1..Len(msgs[j][i]) BY <1>1, <1>3, ZSeqLen
<1>5. ZDet(j) /\ msgs[j][i][1].mepoch = acceptedEpoch[j] BY <1>1, <1>4 DEF ZInvD, ZMsgsOK, ZMN
<1> QED BY <1>1, <1>2, <1>5

LEMMA ZActNEWEPOCH_1a == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessNEWEPOCH(i, j),
                                acceptedEpoch' = [acceptedEpoch EXCEPT ![i] = acceptedEpoch[j]],
                                acceptedEpoch[j] >= acceptedEpoch[i],
                                zabState' = [zabState EXCEPT ![i] = SYNCHRONIZATION],
                                Reply(i, j, [mtype |-> ACKEPOCH, mepoch |-> currentEpoch[i], mhistory |-> history[i]]),
                                UNCHANGED <<state, currentEpoch, learners, cepochRecv, ackeRecv, ackldRecv,
                                            connectInfo, leaderOracle, epochLeader>>
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsFollower(i) /\ connectInfo[i] = j
      /\ IsLeader(j) /\ i \in learners[j] /\ i /= j
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = NEWEPOCH
      /\ ZDet(j) /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
  BY ZNepCommon
<1> DEFINE mae == [mtype |-> ACKEPOCH, mepoch |-> currentEpoch[i], mhistory |-> history[i]]
<1>1. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                    ELSE IF a = i /\ b = j THEN Append(msgs[i][j], mae)
                                                    ELSE msgs[a][b]
  BY <1>0, ZOpReply DEF ZTypeD
<1>2. /\ \A s \in Server : s /= i => acceptedEpoch'[s] = acceptedEpoch[s]
      /\ acceptedEpoch'[i] = acceptedEpoch[j]
      /\ acceptedEpoch' \in [Server -> Nat]
      /\ \A s \in Server : acceptedEpoch'[s] >= acceptedEpoch[s]
      /\ \A L \in Server : IsLeader(L) => acceptedEpoch'[L] = acceptedEpoch[L]
  BY <1>0 DEF ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING
<1>3. \A L \in Server : ZEstab(L)' <=> ZEstab(L)
  BY <1>0 DEF ZEstab, ZTypeD, IsLeader, IsFollower, LEADING, FOLLOWING
<1>4. ~(msgs[i][j] /= << >> /\ msgs[i][j][1].mtype = CEPOCH)
  <2> SUFFICES ASSUME msgs[i][j] /= << >>, msgs[i][j][1].mtype = CEPOCH PROVE FALSE OBVIOUS
  <2>1. PICK S : msgs[i][j] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[i][j]) BY <2>1, ZSeqLen
  <2>3. msgs[j][i] = << >> BY <2>2 DEF ZMsgsOK, ZMC, ZCepOK
  <2> QED BY <2>3, <1>0
<1>5. \A a, b \in Server : msgs[a][b] /= << >> /\ a = i => b = j
  BY <1>0 DEF ZConnOK, ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
<1>10. ZTypeD' BY <1>0, <1>1, <1>2 DEF ZTypeD
<1>11. ZStructD' BY <1>0 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS5, ZS6, ZS7, IsLeader, IsFollower
<1>12. ZConnOK' BY <1>0, <1>1 DEF ZConnOK, IsLeader
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. ~(a = j /\ b = i)
      <4> SUFFICES ASSUME a = j, b = i PROVE FALSE OBVIOUS
      <4>1. PICK S : msgs[j][i] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
      <4>2. msgs'[j][i] = Tail(msgs[j][i]) BY <1>1
      <4>3. k + 1 \in 1..Len(msgs[j][i]) /\ msgs'[j][i][k] = msgs[j][i][k+1] BY <4>1, <4>2, <1>0, ZSeqTail
      <4>4. IsLeader(i) BY <4>3 DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>4, <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
    <3>2. ~(a = i /\ b = j)
      <4> SUFFICES ASSUME a = i, b = j PROVE FALSE OBVIOUS
      <4>1. PICK S : msgs[i][j] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
      <4>2. msgs'[i][j] = Append(msgs[i][j], mae) BY <1>1, <1>0
      <4>3. Len(msgs'[i][j]) = Len(msgs[i][j]) + 1 /\ msgs'[i][j][Len(msgs[i][j]) + 1] = mae
            /\ Len(msgs[i][j]) \in Nat /\ \A kk \in 1..Len(msgs[i][j]) : msgs'[i][j][kk] = msgs[i][j][kk]
        BY <4>1, <4>2, ZSeqApp, ZSeqLen
      <4>4. CASE k = Len(msgs[i][j]) + 1 BY <4>3, <4>4 DEF ACKEPOCH, CEPOCH
      <4>5. CASE k \in 1..Len(msgs[i][j])
        <5>1. msgs[i][j][k].mtype = CEPOCH BY <4>3, <4>5
        <5>2. Len(msgs[i][j]) = 1 BY <5>1, <4>5 DEF ZMsgsOK, ZMC, ZCepOK
        <5>3. k = 1 /\ msgs[i][j] /= << >> BY <5>2, <4>5, <4>1, ZSeqLen
        <5> QED BY <5>1, <5>3, <1>4
      <4> QED BY <4>3, <4>4, <4>5
    <3>3. msgs'[a][b] = msgs[a][b] BY <3>1, <3>2, <1>1
    <3>4. ZCepOK(a, b, msgs[a][b][k]) BY <3>3 DEF ZMsgsOK, ZMC
    <3>5. a /= i
      <4> SUFFICES ASSUME a = i PROVE FALSE OBVIOUS
      <4>1. msgs[a][b] /= << >> BY <3>3 DEF ZTypeD, ZMsgTyp
      <4> QED BY <4>1, <1>5, <3>2
    <3>6. msgs'[b][a] = msgs[b][a]
      <4>1. ~(b = j /\ a = i) BY <3>5
      <4>2. ~(b = i /\ a = j) BY <3>4, <1>0 DEF ZCepOK, IsLeader, IsFollower, LEADING, FOLLOWING
      <4> QED BY <4>1, <4>2, <1>1
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <1>2, <1>0 DEF ZCepOK, ZNoConn, IsLeader
  <2>2. \A a, b \in Server : \A k \in 1..Len(msgs'[a][b]) :
           \/ (a = i /\ b = j /\ msgs'[a][b][k] = mae)
           \/ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b])
                 PROVE \/ (a = i /\ b = j /\ msgs'[a][b][k] = mae)
                       \/ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      OBVIOUS
    <3>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
    <3>2. CASE a = j /\ b = i
      <4>1. msgs'[j][i] = Tail(msgs[j][i]) BY <1>1
      <4> QED BY <4>1, <3>1, <3>2, <1>0, ZSeqTail
    <3>3. CASE a = i /\ b = j
      <4>1. msgs'[i][j] = Append(msgs[i][j], mae) BY <1>1, <1>0
      <4>2. Len(msgs'[i][j]) = Len(msgs[i][j]) + 1 /\ msgs'[i][j][Len(msgs[i][j]) + 1] = mae
            /\ Len(msgs[i][j]) \in Nat /\ \A kk \in 1..Len(msgs[i][j]) : msgs'[i][j][kk] = msgs[i][j][kk]
        BY <4>1, <3>1, <3>3, ZSeqApp, ZSeqLen
      <4> QED BY <4>2, <3>3
    <3>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b = j) BY <3>4, <1>1
    <3> QED BY <3>2, <3>3, <3>4
  <2>3. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. PICK k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>2 DEF ACKEPOCH, NEWEPOCH
    <3>2. IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k0].mepoch = acceptedEpoch[a] BY <3>1 DEF ZMsgsOK, ZMN
    <3> QED BY <3>1, <3>2, <1>2, <1>0 DEF IsLeader, ZDet
  <2>4. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. CASE a = i /\ b = j /\ msgs'[a][b][k] = mae BY <3>1, <1>0, <1>2 DEF IsLeader, ZDet
    <3>2. CASE \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      <4>1. PICK k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <3>2
      <4>2. IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b] BY <4>1 DEF ZMsgsOK, ZMA
      <4>3. acceptedEpoch'[b] = acceptedEpoch[b] BY <4>2, <1>2
      <4>4. acceptedEpoch'[a] = acceptedEpoch[a]
        <5>1. CASE a = i
          <6>1. b = j BY <5>1, <4>1, <1>5 DEF ZTypeD, ZMsgTyp
          <6> QED BY <5>1, <6>1, <4>2, <1>2
        <5>2. CASE a /= i BY <5>2, <1>2
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>2, <4>3, <4>4, <1>0 DEF IsLeader, ZDet
    <3> QED BY <3>1, <3>2, <2>2
  <2>5. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. PICK k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>2 DEF ACKEPOCH, NEWLEADER
    <3> QED BY <3>1, <1>3 DEF ZMsgsOK, ZML
  <2>6. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. PICK k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>2 DEF ACKEPOCH, ACKLD
    <3> QED BY <3>1, <1>3 DEF ZMsgsOK, ZMD
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1' BY <1>2, <1>3 DEF ZEpochD, ZE1, ZEstab, IsLeader, ZDet
  <2>2. ZE2' BY <1>3 DEF ZEpochD, ZE2, IsLeader
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', NEW c \in ackeRecv[L]
                 PROVE acceptedEpoch'[c.sid] >= acceptedEpoch'[L]
      BY <1>0 DEF ZE3
    <3>1. IsLeader(L) /\ acceptedEpoch[c.sid] >= acceptedEpoch[L] /\ c.sid \in Server
      BY <1>0 DEF ZEpochD, ZE3, IsLeader, ZTypeD
    <3> QED BY <3>1, <1>2 DEF ZTypeD
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. IsLeader(L) /\ ~ZDet(L) BY <1>0 DEF IsLeader, ZDet
    <3>2. ZSids(ackeRecv[L]) \subseteq {L} /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid]
      BY <3>1 DEF ZEpochD, ZE4
    <3>3. \A c \in cepochRecv[L] : c.sid /= i
      <4> SUFFICES ASSUME NEW c \in cepochRecv[L], c.sid = i PROVE FALSE OBVIOUS
      <4>1. L /= j BY <3>1, <1>0
      <4>2. i \notin learners[L] BY <4>1, <1>0, <3>1 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
      <4>3. i \in ZSids(cepochRecv[L]) BY DEF ZSids
      <4>4. IsQuorum(learners[L]) BY <4>2, <4>3, <3>1 DEF ZEpochD, ZE5
      <4>5. ~ZOlder(j, L) BY <4>3, <1>0 DEF ZOlder, ZTouched
      <4>6. ZOlder(L, j) BY <4>5, <4>1, <3>1, <1>0 DEF ZEpochD, ZE6
      <4>7. learners[L] \cap ZSids(cepochRecv[j]) = {} BY <4>6 DEF ZOlder, ZTouched
      <4> QED BY <4>4, <4>7, <1>0, ZQuorumInter DEF IsQuorum, ZDet
    <3> QED BY <3>2, <3>3, <1>2, <1>0 DEF ZTypeD, ZCRec
  <2>5. ZE5' BY <1>0 DEF ZEpochD, ZE5, IsLeader, ZDet
  <2>6. ZE6'
    <3> SUFFICES ASSUME NEW A \in Server, NEW B \in Server, IsLeader(A)', IsLeader(B)', A /= B
                 PROVE ZOlder(A, B)' \/ ZOlder(B, A)'
      BY DEF ZE6
    <3>1. IsLeader(A) /\ IsLeader(B) BY <1>0 DEF IsLeader
    <3>2. ZOlder(A, B) \/ ZOlder(B, A) BY <3>1 DEF ZEpochD, ZE6
    <3>3. acceptedEpoch'[A] = acceptedEpoch[A] /\ acceptedEpoch'[B] = acceptedEpoch[B] BY <3>1, <1>2
    <3> QED BY <3>2, <3>3, <1>0 DEF ZOlder, ZDet, ZTouched, ZPotAck
  <2>7. ZE7'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, epochLeader[e] /= {}
                 PROVE IsQuorum({s \in Server : acceptedEpoch'[s] >= e})
      BY <1>0 DEF ZE7
    <3>1. IsQuorum({s \in Server : acceptedEpoch[s] >= e}) BY DEF ZEpochD, ZE7
    <3>2. {s \in Server : acceptedEpoch[s] >= e} \subseteq {s \in Server : acceptedEpoch'[s] >= e}
      BY <1>2 DEF ZTypeD
    <3> QED BY <3>1, <3>2, ZQuorumSuperset DEF IsQuorum
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch'[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY <1>0 DEF ZE8
    <3>1. IsLeader(B) /\ ZDet(B) /\ acceptedEpoch[B] = e BY <1>0, <1>2 DEF IsLeader, ZDet
    <3> QED BY <3>1, <1>0 DEF ZEpochD, ZE8, ZPotAck
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA ZActNEWEPOCH == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessNEWEPOCH(i, j)
                      PROVE ZInvD'
<1>0. /\ IsFollower(i) /\ connectInfo[i] = j
      /\ IsLeader(j) /\ i \in learners[j] /\ i /= j
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = NEWEPOCH
      /\ ZDet(j) /\ msgs[j][i][1].mepoch = acceptedEpoch[j]
  BY ZNepCommon
<1>1. CASE msgs[j][i][1].mepoch >= acceptedEpoch[i] /\ zabState[i] = DISCOVERY
  <2>1. /\ acceptedEpoch' = [acceptedEpoch EXCEPT ![i] = acceptedEpoch[j]]
        /\ zabState' = [zabState EXCEPT ![i] = SYNCHRONIZATION]
        /\ Reply(i, j, [mtype |-> ACKEPOCH, mepoch |-> currentEpoch[i], mhistory |-> history[i]])
        /\ UNCHANGED <<state, currentEpoch, learners, cepochRecv, ackeRecv, ackldRecv,
                       connectInfo, leaderOracle, epochLeader>>
    BY <1>0, <1>1 DEF FollowerProcessNEWEPOCH, followerVars, electionVars
  <2> QED BY <1>0, <1>1, <2>1, ZActNEWEPOCH_1a
<1>2. CASE msgs[j][i][1].mepoch >= acceptedEpoch[i] /\ zabState[i] /= DISCOVERY
  <2>1. /\ Discard(j, i)
        /\ UNCHANGED <<state, zabState, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                       ackldRecv, connectInfo, leaderOracle, epochLeader>>
    BY <1>0, <1>2 DEF FollowerProcessNEWEPOCH, followerVars, electionVars
  <2>2. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b) BY <1>0, <2>1, ZCFDiscard DEF NEWEPOCH, CEPOCH
  <2>3. UNCHANGED <<state, acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv,
                    connectInfo, leaderOracle, epochLeader>> BY <2>1
  <2>4. zabState' = zabState /\ ackldRecv' = ackldRecv BY <2>1
  <2>5. zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}] BY <2>4 DEF ZInvD, ZTypeD
  <2>6. \A L \in Server : ZEstab(L)' <=> ZEstab(L) BY <2>3, <2>4 DEF ZEstab, IsLeader
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6, ZFrameAct
<1>3. CASE ~(msgs[j][i][1].mepoch >= acceptedEpoch[i])
  <2>1. /\ FollowerShutdown(i) /\ Clean(i, j) /\ RemoveLearner(j, i)
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, leaderOracle, epochLeader>>
    BY <1>0, <1>3 DEF FollowerProcessNEWEPOCH, electionVars
  <2> QED BY <1>0, <2>1, ZRemoveFollower
<1> QED BY <1>1, <1>2, <1>3

(***************************************************************************)
(* Follower processes NEWLEADER                                            *)
(***************************************************************************)
LEMMA ZActNEWLEADER == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, FollowerProcessNEWLEADER(i, j)
                       PROVE ZInvD'
<1>0. /\ IsFollower(i) /\ connectInfo[i] = j /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = NEWLEADER
  BY DEF FollowerProcessNEWLEADER, PendingNEWLEADER, IsMyLeader
<1>1. IsLeader(j) /\ i \in learners[j] /\ i /= j
  BY <1>0, NullPointNotServer DEF ZInvD, ZStructD, ZS4, IsLeader, IsFollower, LEADING, FOLLOWING
<1>2. ZEstab(j) /\ ZDet(j)
  <2>1. PICK S : msgs[j][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
  <2>2. 1 \in 1..Len(msgs[j][i]) BY <1>0, <2>1, ZSeqLen
  <2>3. ZEstab(j) BY <1>0, <2>2 DEF ZInvD, ZMsgsOK, ZML
  <2> QED BY <2>3 DEF ZInvD, ZEpochD, ZE1
<1>3. CASE acceptedEpoch[i] /= msgs[j][i][1].mepoch
  <2>1. /\ FollowerShutdown(i) /\ Clean(i, j) /\ RemoveLearner(j, i)
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, leaderOracle, epochLeader>>
    BY <1>0, <1>3 DEF FollowerProcessNEWLEADER, electionVars
  <2> QED BY <1>0, <1>1, <1>2, <2>1, ZRemoveFollower
<1>4. CASE acceptedEpoch[i] = msgs[j][i][1].mepoch
  <2> DEFINE mal == [mtype |-> ACKLD, mzxid |-> LastZxidOfHistory(history'[i])]
  <2>1. /\ currentEpoch' = [currentEpoch EXCEPT ![i] = acceptedEpoch[i]]
        /\ Reply(i, j, mal)
        /\ UNCHANGED <<state, zabState, acceptedEpoch, learners, cepochRecv, ackeRecv, ackldRecv,
                       connectInfo, leaderOracle, epochLeader>>
    BY <1>0, <1>4 DEF FollowerProcessNEWLEADER, followerVars, electionVars
  <2> USE DEF ZInvD
  <2>2. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                    ELSE IF a = i /\ b = j THEN Append(msgs[i][j], mal)
                                                    ELSE msgs[a][b]
    BY <1>0, <1>1, <2>1, ZOpReply DEF ZTypeD
  <2>3. ~(msgs[i][j] /= << >> /\ msgs[i][j][1].mtype = CEPOCH)
    <3> SUFFICES ASSUME msgs[i][j] /= << >>, msgs[i][j][1].mtype = CEPOCH PROVE FALSE OBVIOUS
    <3>1. PICK S : msgs[i][j] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
    <3>2. 1 \in 1..Len(msgs[i][j]) BY <3>1, ZSeqLen
    <3>3. msgs[j][i] = << >> BY <3>2 DEF ZMsgsOK, ZMC, ZCepOK
    <3> QED BY <3>3, <1>0
  <2>4. \A a, b \in Server : \A k \in 1..Len(msgs'[a][b]) :
           \/ (a = i /\ b = j /\ msgs'[a][b][k] = mal)
           \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
           \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs[a][b][k].mtype /= CEPOCH
           \/ /\ k + 1 \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k+1]
              /\ msgs[a][b][k+1].mtype /= CEPOCH
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b])
                 PROVE \/ (a = i /\ b = j /\ msgs'[a][b][k] = mal)
                       \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
                       \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k]
                          /\ msgs[a][b][k].mtype /= CEPOCH
                       \/ /\ k + 1 \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k+1]
                          /\ msgs[a][b][k+1].mtype /= CEPOCH
      OBVIOUS
    <3>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
    <3>2. CASE a = j /\ b = i
      <4>1. msgs'[j][i] = Tail(msgs[j][i]) BY <2>2
      <4>2. k + 1 \in 1..Len(msgs[j][i]) /\ msgs'[j][i][k] = msgs[j][i][k+1] BY <4>1, <3>1, <3>2, <1>0, ZSeqTail
      <4>3. msgs[j][i][k+1].mtype /= CEPOCH
        <5> SUFFICES ASSUME msgs[j][i][k+1].mtype = CEPOCH PROVE FALSE OBVIOUS
        <5>1. IsLeader(i) BY <4>2 DEF ZMsgsOK, ZMC, ZCepOK
        <5> QED BY <5>1, <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
      <4> QED BY <4>2, <4>3, <3>2
    <3>3. CASE a = i /\ b = j
      <4>1. msgs'[i][j] = Append(msgs[i][j], mal) BY <2>2, <1>1
      <4>2. Len(msgs'[i][j]) = Len(msgs[i][j]) + 1 /\ msgs'[i][j][Len(msgs[i][j]) + 1] = mal
            /\ Len(msgs[i][j]) \in Nat /\ \A kk \in 1..Len(msgs[i][j]) : msgs'[i][j][kk] = msgs[i][j][kk]
        BY <4>1, <3>1, <3>3, ZSeqApp, ZSeqLen
      <4>3. \A kk \in 1..Len(msgs[i][j]) : msgs[i][j][kk].mtype /= CEPOCH
        <5> SUFFICES ASSUME NEW kk \in 1..Len(msgs[i][j]), msgs[i][j][kk].mtype = CEPOCH PROVE FALSE OBVIOUS
        <5>1. Len(msgs[i][j]) = 1 BY DEF ZMsgsOK, ZMC, ZCepOK
        <5>2. kk = 1 /\ msgs[i][j] /= << >> BY <5>1, <3>1, <3>3, ZSeqLen
        <5> QED BY <5>2, <2>3
      <4> QED BY <4>2, <4>3, <3>3
    <3>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b = j) BY <3>4, <2>2
    <3> QED BY <3>2, <3>3, <3>4
  <2>5. ZTypeD' BY <1>0, <2>1, <2>2 DEF ZTypeD
  <2>6. ZStructD' BY <2>1 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS5, ZS6, ZS7, IsLeader, IsFollower
  <2>7. ZConnOK' BY <1>1, <2>1, <2>2 DEF ZConnOK, IsLeader
  <2>8. ZMsgsOK'
    <3>1. ZMC'
      <4> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                          msgs'[a][b][k].mtype = CEPOCH
                   PROVE ZCepOK(a, b, msgs[a][b][k])'
        BY DEF ZMC
      <4>1. /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
        BY <2>4 DEF ACKLD, CEPOCH
      <4>2. ZCepOK(a, b, msgs[a][b][k]) BY <4>1 DEF ZMsgsOK, ZMC
      <4>3. ~(b = j /\ a = i) /\ ~(b = i /\ a = j)
        <5>1. ~(b = i) BY <4>2, <1>0 DEF ZCepOK, IsLeader, IsFollower, LEADING, FOLLOWING
        <5>2. ~(b = j /\ a = i)
          <6> SUFFICES ASSUME b = j, a = i PROVE FALSE OBVIOUS
          <6>1. msgs[j][i] = << >> BY <4>2 DEF ZCepOK
          <6> QED BY <6>1, <1>0
        <5> QED BY <5>1, <5>2
      <4>4. msgs'[b][a] = msgs[b][a] BY <4>3, <2>2
      <4> QED BY <4>1, <4>2, <4>4, <2>1 DEF ZCepOK, ZNoConn, IsLeader
    <3>2. ZMN'
      <4> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                          msgs'[a][b][k].mtype = NEWEPOCH
                   PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
        BY DEF ZMN
      <4>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>4 DEF ACKLD, NEWEPOCH
      <4> QED BY <4>1, <2>1 DEF ZMsgsOK, ZMN, IsLeader, ZDet
    <3>3. ZMA'
      <4> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                          msgs'[a][b][k].mtype = ACKEPOCH
                   PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
        BY DEF ZMA
      <4>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>4 DEF ACKLD, ACKEPOCH
      <4> QED BY <4>1, <2>1 DEF ZMsgsOK, ZMA, IsLeader, ZDet
    <3>4. ZML'
      <4> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                          msgs'[a][b][k].mtype = NEWLEADER
                   PROVE ZEstab(a)'
        BY DEF ZML
      <4>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <2>4 DEF ACKLD, NEWLEADER
      <4> QED BY <4>1, <2>1 DEF ZMsgsOK, ZML, ZEstab, IsLeader
    <3>5. ZMD'
      <4> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                          msgs'[a][b][k].mtype = ACKLD
                   PROVE ZEstab(b)'
        BY DEF ZMD
      <4>1. CASE a = i /\ b = j /\ msgs'[a][b][k] = mal BY <4>1, <1>2, <2>1 DEF ZEstab, IsLeader
      <4>2. CASE \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
        BY <4>2, <2>1 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
      <4> QED BY <4>1, <4>2, <2>4
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5 DEF ZMsgsOK
  <2>9. ZEpochD'
    <3>1. \A L \in Server : ZEstab(L) => L /= i BY <1>0 DEF ZEstab, IsLeader, IsFollower, LEADING, FOLLOWING
    <3>2. ZE1' BY <3>1, <2>1 DEF ZEpochD, ZE1, ZEstab, IsLeader, ZDet, ZTypeD
    <3> QED BY <3>2, <2>1 DEF ZEpochD, ZE2, ZE3, ZE4, ZE5, ZE6, ZE7, ZE8, ZE9, ZOlder, ZDet,
                             ZTouched, ZPotAck, ZEstab, IsLeader
  <2> QED BY <2>5, <2>6, <2>7, <2>8, <2>9
<1> QED BY <1>3, <1>4

(***************************************************************************)
(* Leader processes ACKEPOCH                                               *)
(***************************************************************************)
LEMMA ZAepCommon == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKEPOCH(i, j)
  PROVE /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
        /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKEPOCH /\ msgs[j][i][1].mtype /= CEPOCH
        /\ ZDet(i) /\ acceptedEpoch[j] = acceptedEpoch[i]
        /\ ackeRecv' = [ackeRecv EXCEPT ![i] = UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch,
                                                                msgs[j][i][1].mhistory)]
        /\ UNCHANGED <<state, acceptedEpoch, learners, cepochRecv, ackldRecv, connectInfo, leaderOracle>>
        /\ ~ZCepHead(j, i)
<1>1. IsLeader(i) /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKEPOCH /\ j \in learners[i]
  BY DEF LeaderProcessACKEPOCH, PendingACKEPOCH, IsMyLearner
<1>2. j /= i
  <2>1. \/ (IsLeader(j) /\ i \in learners[j] /\ i /= j)
        \/ (IsLeader(i) /\ j \in learners[i] /\ j /= i)
    BY <1>1 DEF ZInvD, ZConnOK
  <2> QED BY <2>1
<1>3. PICK S : msgs[j][i] \in Seq(S) BY DEF ZInvD, ZTypeD, ZMsgTyp
<1>4. 1 \in 1..Len(msgs[j][i]) BY <1>1, <1>3, ZSeqLen
<1>5. ZDet(i) /\ acceptedEpoch[j] = acceptedEpoch[i] BY <1>1, <1>4 DEF ZInvD, ZMsgsOK, ZMA
<1>6. ackeRecv' = [ackeRecv EXCEPT ![i] = UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch,
                                                           msgs[j][i][1].mhistory)]
  BY DEF LeaderProcessACKEPOCH
<1>7. UNCHANGED <<state, acceptedEpoch, learners, cepochRecv, ackldRecv, connectInfo, leaderOracle>>
  BY DEF LeaderProcessACKEPOCH, followerVars, electionVars
<1> QED BY <1>1, <1>2, <1>5, <1>6, <1>7 DEF ZCepHead, ACKEPOCH, CEPOCH

LEMMA ZAepNA == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, IsLeader(i), j \in learners[i], j /= i,
                       acceptedEpoch[j] = acceptedEpoch[i], NEW e, NEW h
  PROVE LET NA == UpdateAckeRecv(ackeRecv[i], j, e, h) IN
        /\ ZSids(NA) = ZSids(ackeRecv[i]) \cup {j}
        /\ \A c \in NA : (c \in ackeRecv[i] /\ c.sid /= j) \/
                         c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> e, peerHistory |-> h]
        /\ \A c \in ackeRecv[i] : c.sid /= j => c \in NA
        /\ ZUniq(NA)
        /\ \A c \in NA : c.sid \in Server /\ c.connected \in BOOLEAN
        /\ \A c \in NA : (c.connected = TRUE /\ c.sid /= i) => c.sid \in learners[i]
        /\ \A c \in NA : acceptedEpoch[c.sid] >= acceptedEpoch[i]
        /\ ZSids(NA) \subseteq ZPotAck(i)
<1>1. ZUniq(ackeRecv[i]) BY DEF ZInvD, ZStructD, ZS5
<1> DEFINE NA == UpdateAckeRecv(ackeRecv[i], j, e, h)
<1>2. /\ ZSids(NA) = ZSids(ackeRecv[i]) \cup {j}
      /\ \A c \in NA : (c \in ackeRecv[i] /\ c.sid /= j) \/
                       c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> e, peerHistory |-> h]
      /\ \A c \in ackeRecv[i] : c.sid /= j => c \in NA
      /\ ZUniq(NA)
  BY <1>1, ZUpdA
<1>3. \A c \in NA : c.sid \in Server /\ c.connected \in BOOLEAN BY <1>2 DEF ZInvD, ZTypeD
<1>4. \A c \in NA : (c.connected = TRUE /\ c.sid /= i) => c.sid \in learners[i]
  BY <1>2 DEF ZInvD, ZStructD, ZS7
<1>5. \A c \in NA : acceptedEpoch[c.sid] >= acceptedEpoch[i]
  BY <1>2 DEF ZInvD, ZEpochD, ZE3, ZTypeD
<1>6. ZSids(NA) \subseteq ZPotAck(i) BY <1>2 DEF ZPotAck
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA ZActACKEPOCH_2b == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKEPOCH(i, j),
                                ~IsQuorum(ZSids(ackeRecv[i])), ~IsQuorum(ZSids(ackeRecv'[i])),
                                Discard(j, i), UNCHANGED <<currentEpoch, zabState, epochLeader>>
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKEPOCH /\ msgs[j][i][1].mtype /= CEPOCH
      /\ ZDet(i) /\ acceptedEpoch[j] = acceptedEpoch[i]
      /\ ackeRecv' = [ackeRecv EXCEPT ![i] = UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch,
                                                              msgs[j][i][1].mhistory)]
      /\ UNCHANGED <<state, acceptedEpoch, learners, cepochRecv, ackldRecv, connectInfo, leaderOracle>>
      /\ ~ZCepHead(j, i)
  BY ZAepCommon
<1> DEFINE NA == UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch, msgs[j][i][1].mhistory)
<1>1. /\ ZSids(NA) = ZSids(ackeRecv[i]) \cup {j}
      /\ \A c \in NA : (c \in ackeRecv[i] /\ c.sid /= j) \/
                       c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> msgs[j][i][1].mepoch,
                            peerHistory |-> msgs[j][i][1].mhistory]
      /\ ZUniq(NA)
      /\ \A c \in NA : c.sid \in Server /\ c.connected \in BOOLEAN
      /\ \A c \in NA : (c.connected = TRUE /\ c.sid /= i) => c.sid \in learners[i]
      /\ \A c \in NA : acceptedEpoch[c.sid] >= acceptedEpoch[i]
      /\ ZSids(NA) \subseteq ZPotAck(i)
  BY <1>0, ZAepNA
<1>2. \A L \in Server : ackeRecv'[L] = IF L = i THEN NA ELSE ackeRecv[L] BY <1>0 DEF ZTypeD
<1>3. /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
      /\ \A L \in Server : ZTouched(L)' = ZTouched(L)
      /\ \A L \in Server : ZDet(L)' <=> ZDet(L)
  BY <1>0, <1>1, <1>2 DEF ZPotAck, ZTouched, ZDet
<1>4. ~ZEstab(i) BY <1>0 DEF ZEpochD, ZE1
<1>5. ZMsgTyp' /\ \A a, b \in Server : ZChanFrame(a, b) BY <1>0, ZCFDiscard
<1>6. ZConnOK' /\ ZMsgsOK'
  <2>1. \A L, f \in Server : (msgs[f][L] /= << >> /\ msgs[f][L][1].mtype = CEPOCH /\ ZNoConn(L, f))
                                => ZNoConn(L, f)'
    <3> SUFFICES ASSUME NEW L \in Server, NEW f \in Server, msgs[f][L] /= << >>, msgs[f][L][1].mtype = CEPOCH,
                        ZNoConn(L, f)
                 PROVE ZNoConn(L, f)'
      OBVIOUS
    <3>1. CASE L = i /\ f = j BY <3>1, <1>0 DEF ZCepHead
    <3>2. CASE ~(L = i /\ f = j) BY <3>2, <1>0, <1>1, <1>2 DEF ZNoConn
    <3> QED BY <3>1, <3>2
  <2>2. \A L \in Server : ZEstab(L) => ZEstab(L)' BY <1>0 DEF ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <1>0, <1>5, ZMsgFrame
<1>7. ZTypeD' BY <1>0, <1>1, <1>2, <1>5 DEF ZTypeD
<1>8. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <1>0, <1>3 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS6, IsLeader, IsFollower
<1>9. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. ZEstab(L) /\ L /= i BY <1>0, <1>4 DEF ZEstab, IsLeader
    <3> QED BY <3>1, <1>0, <1>2, <1>3 DEF ZEpochD, ZE1
  <2>2. ZE2'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZEstab(L)', IsQuorum(ZSids(ackeRecv'[L]))
                 PROVE ZSids(ackeRecv'[L]) \subseteq {L}
      BY DEF ZE2
    <3>1. L /= i BY <1>2
    <3> QED BY <3>1, <1>0, <1>2 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', NEW c \in ackeRecv'[L]
                 PROVE acceptedEpoch[c.sid] >= acceptedEpoch[L]
      BY <1>0 DEF ZE3
    <3>1. CASE L = i BY <3>1, <1>1, <1>2
    <3>2. CASE L /= i BY <3>2, <1>0, <1>2 DEF ZEpochD, ZE3, IsLeader
    <3> QED BY <3>1, <3>2
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. L /= i BY <1>0, <1>3
    <3> QED BY <3>1, <1>0, <1>2, <1>3 DEF ZEpochD, ZE4, IsLeader
  <2>5. ZE5' BY <1>0, <1>3 DEF ZEpochD, ZE5, IsLeader
  <2>6. ZE6' BY <1>0, <1>3 DEF ZEpochD, ZE6, ZOlder, IsLeader
  <2>7. ZE7' BY <1>0 DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>0, <1>3 DEF ZEpochD, ZE8, IsLeader
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>6, <1>7, <1>8, <1>9

LEMMA ZActACKEPOCH_1 == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKEPOCH(i, j),
                               IsQuorum(ZSids(ackeRecv[i])),
                               Reply(i, j, [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i], mhistory |-> history[i]]),
                               UNCHANGED <<currentEpoch, zabState, epochLeader>>
                        PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKEPOCH /\ msgs[j][i][1].mtype /= CEPOCH
      /\ ZDet(i) /\ acceptedEpoch[j] = acceptedEpoch[i]
      /\ ackeRecv' = [ackeRecv EXCEPT ![i] = UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch,
                                                              msgs[j][i][1].mhistory)]
      /\ UNCHANGED <<state, acceptedEpoch, learners, cepochRecv, ackldRecv, connectInfo, leaderOracle>>
      /\ ~ZCepHead(j, i)
  BY ZAepCommon
<1> DEFINE NA == UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch, msgs[j][i][1].mhistory)
<1> DEFINE mnl == [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i], mhistory |-> history[i]]
<1>1. /\ ZSids(NA) = ZSids(ackeRecv[i]) \cup {j}
      /\ \A c \in NA : (c \in ackeRecv[i] /\ c.sid /= j) \/
                       c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> msgs[j][i][1].mepoch,
                            peerHistory |-> msgs[j][i][1].mhistory]
      /\ ZUniq(NA)
      /\ \A c \in NA : c.sid \in Server /\ c.connected \in BOOLEAN
      /\ \A c \in NA : (c.connected = TRUE /\ c.sid /= i) => c.sid \in learners[i]
      /\ \A c \in NA : acceptedEpoch[c.sid] >= acceptedEpoch[i]
      /\ ZSids(NA) \subseteq ZPotAck(i)
  BY <1>0, ZAepNA
<1>2. \A L \in Server : ackeRecv'[L] = IF L = i THEN NA ELSE ackeRecv[L] BY <1>0 DEF ZTypeD
<1>3. /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
      /\ \A L \in Server : ZTouched(L)' = ZTouched(L)
      /\ \A L \in Server : ZDet(L)' <=> ZDet(L)
  BY <1>0, <1>1, <1>2 DEF ZPotAck, ZTouched, ZDet
<1>4. ZEstab(i)
  <2> SUFFICES ASSUME ~ZEstab(i) PROVE FALSE OBVIOUS
  <2>1. ZSids(ackeRecv[i]) \subseteq {i} BY <1>0 DEF ZEpochD, ZE2
  <2>2. ZSids(ackeRecv[i]) = {i} BY <2>1, ZQuorumNonEmpty DEF IsQuorum
  <2> QED BY <2>2, <1>0, ZQuorumNotSingleton DEF IsQuorum
<1>5. IsQuorum(ZSids(NA))
  BY <1>1, ZQuorumSuperset DEF IsQuorum, ZSids
<1>6. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                    ELSE IF a = i /\ b = j THEN Append(msgs[i][j], mnl)
                                                    ELSE msgs[a][b]
  BY <1>0, ZOpReply DEF ZTypeD
<1>7. \A a, b \in Server : \A k \in 1..Len(msgs'[a][b]) :
         \/ (a = i /\ b = j /\ msgs'[a][b][k] = mnl)
         \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
         \/ /\ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
            /\ msgs'[a][b][k].mtype /= CEPOCH
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b])
               PROVE \/ (a = i /\ b = j /\ msgs'[a][b][k] = mnl)
                     \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
                     \/ /\ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
                        /\ msgs'[a][b][k].mtype /= CEPOCH
    OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
  <2>2. CASE a = j /\ b = i
    <3>1. msgs'[j][i] = Tail(msgs[j][i]) BY <1>6
    <3>2. k + 1 \in 1..Len(msgs[j][i]) /\ msgs'[j][i][k] = msgs[j][i][k+1] BY <3>1, <2>1, <2>2, <1>0, ZSeqTail
    <3>3. msgs[j][i][k+1].mtype /= CEPOCH
      <4> SUFFICES ASSUME msgs[j][i][k+1].mtype = CEPOCH PROVE FALSE OBVIOUS
      <4>1. IsLeader(i) /\ j \in learners[i] /\ Len(msgs[j][i]) = 1 BY <3>2 DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>1, <3>2
    <3> QED BY <3>2, <3>3, <2>2
  <2>3. CASE a = i /\ b = j
    <3>1. msgs'[i][j] = Append(msgs[i][j], mnl) BY <1>6, <1>0
    <3>2. Len(msgs'[i][j]) = Len(msgs[i][j]) + 1 /\ msgs'[i][j][Len(msgs[i][j]) + 1] = mnl
          /\ Len(msgs[i][j]) \in Nat /\ \A kk \in 1..Len(msgs[i][j]) : msgs'[i][j][kk] = msgs[i][j][kk]
      BY <3>1, <2>1, <2>3, ZSeqApp, ZSeqLen
    <3>3. \A kk \in 1..Len(msgs[i][j]) : msgs[i][j][kk].mtype /= CEPOCH
      <4> SUFFICES ASSUME NEW kk \in 1..Len(msgs[i][j]), msgs[i][j][kk].mtype = CEPOCH PROVE FALSE OBVIOUS
      <4>1. IsLeader(j) BY DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>1, <1>0 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
    <3> QED BY <3>2, <3>3, <2>3
  <2>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b = j) BY <2>4, <1>6
  <2> QED BY <2>2, <2>3, <2>4
<1>10. ZTypeD' BY <1>0, <1>1, <1>2, <1>6 DEF ZTypeD
<1>11. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <1>0, <1>3 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS6, IsLeader, IsFollower
<1>12. ZConnOK' BY <1>0, <1>6 DEF ZConnOK, IsLeader
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
      BY <1>7 DEF NEWLEADER, CEPOCH
    <3>2. ZCepOK(a, b, msgs[a][b][k]) BY <3>1 DEF ZMsgsOK, ZMC
    <3>3. ~(b = i /\ a = j) /\ ~(b = j /\ a = i)
      <4>1. ~(b = i /\ a = j)
        <5> SUFFICES ASSUME b = i, a = j PROVE FALSE OBVIOUS
        <5>1. PICK S : msgs[j][i] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>2. Len(msgs[j][i]) = 1 BY <3>2 DEF ZCepOK
        <5>3. k = 1 BY <5>2, <3>1
        <5> QED BY <5>3, <3>1, <1>0, <5>1, ZSeqLen DEF ZCepHead
      <4>2. ~(b = j /\ a = i) BY <3>2, <1>0 DEF ZCepOK, ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
      <4> QED BY <4>1, <4>2
    <3>4. msgs'[b][a] = msgs[b][a] BY <3>3, <1>6
    <3>5. ZNoConn(b, a)'
      <4>1. CASE b = i BY <4>1, <3>3, <3>2, <1>1, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4>2. CASE b /= i BY <4>2, <3>2, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>4, <3>5, <1>0 DEF ZCepOK, IsLeader
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>7 DEF NEWLEADER, NEWEPOCH
    <3> QED BY <3>1, <1>0, <1>3 DEF ZMsgsOK, ZMN, IsLeader
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>7 DEF NEWLEADER, ACKEPOCH
    <3> QED BY <3>1, <1>0, <1>3 DEF ZMsgsOK, ZMA, IsLeader
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. CASE a = i /\ b = j /\ msgs'[a][b][k] = mnl BY <3>1, <1>4, <1>0 DEF ZEstab, IsLeader
    <3>2. CASE \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
      BY <3>2, <1>0 DEF ZMsgsOK, ZML, ZEstab, IsLeader
    <3> QED BY <3>1, <3>2, <1>7
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>7 DEF NEWLEADER, ACKLD
    <3> QED BY <3>1, <1>0 DEF ZMsgsOK, ZMD, ZEstab, IsLeader
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. ZEstab(L) BY <1>0 DEF ZEstab, IsLeader
    <3>2. CASE L = i BY <3>1, <3>2, <1>0, <1>2, <1>3, <1>5 DEF ZEpochD, ZE1
    <3>3. CASE L /= i BY <3>1, <3>3, <1>0, <1>2, <1>3 DEF ZEpochD, ZE1
    <3> QED BY <3>2, <3>3
  <2>2. ZE2'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZEstab(L)', IsQuorum(ZSids(ackeRecv'[L]))
                 PROVE ZSids(ackeRecv'[L]) \subseteq {L}
      BY DEF ZE2
    <3>1. L /= i BY <1>4, <1>0 DEF ZEstab, IsLeader
    <3> QED BY <3>1, <1>0, <1>2 DEF ZEpochD, ZE2, ZEstab, IsLeader
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', NEW c \in ackeRecv'[L]
                 PROVE acceptedEpoch[c.sid] >= acceptedEpoch[L]
      BY <1>0 DEF ZE3
    <3>1. CASE L = i BY <3>1, <1>1, <1>2
    <3>2. CASE L /= i BY <3>2, <1>0, <1>2 DEF ZEpochD, ZE3, IsLeader
    <3> QED BY <3>1, <3>2
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. L /= i BY <1>0, <1>3
    <3> QED BY <3>1, <1>0, <1>2, <1>3 DEF ZEpochD, ZE4, IsLeader
  <2>5. ZE5' BY <1>0, <1>3 DEF ZEpochD, ZE5, IsLeader
  <2>6. ZE6' BY <1>0, <1>3 DEF ZEpochD, ZE6, ZOlder, IsLeader
  <2>7. ZE7' BY <1>0 DEF ZEpochD, ZE7
  <2>8. ZE8' BY <1>0, <1>3 DEF ZEpochD, ZE8, IsLeader
  <2>9. ZE9' BY <1>0 DEF ZEpochD, ZE9
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA ZActACKEPOCH_2a == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKEPOCH(i, j),
                                ~IsQuorum(ZSids(ackeRecv[i])), IsQuorum(ZSids(ackeRecv'[i])),
                                currentEpoch' = [currentEpoch EXCEPT ![i] = acceptedEpoch[i]],
                                epochLeader' = [epochLeader EXCEPT ![acceptedEpoch[i]] = @ \cup {i}],
                                zabState' = [zabState EXCEPT ![i] = SYNCHRONIZATION],
                                DiscardAndBroadcastNEWLEADER(i, j, [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i],
                                                                     mhistory |-> history'[i]])
                         PROVE ZInvD'
<1> USE DEF ZInvD
<1>0. /\ IsLeader(i) /\ j \in learners[i] /\ j /= i
      /\ msgs[j][i] /= << >> /\ msgs[j][i][1].mtype = ACKEPOCH /\ msgs[j][i][1].mtype /= CEPOCH
      /\ ZDet(i) /\ acceptedEpoch[j] = acceptedEpoch[i]
      /\ ackeRecv' = [ackeRecv EXCEPT ![i] = UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch,
                                                              msgs[j][i][1].mhistory)]
      /\ UNCHANGED <<state, acceptedEpoch, learners, cepochRecv, ackldRecv, connectInfo, leaderOracle>>
      /\ ~ZCepHead(j, i)
  BY ZAepCommon
<1> DEFINE NA == UpdateAckeRecv(ackeRecv[i], j, msgs[j][i][1].mepoch, msgs[j][i][1].mhistory)
<1> DEFINE mnl == [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i], mhistory |-> history'[i]]
<1> DEFINE RR == ZRcpt(ackeRecv'[i], i)
<1> DEFINE ei == acceptedEpoch[i]
<1>1. /\ ZSids(NA) = ZSids(ackeRecv[i]) \cup {j}
      /\ \A c \in NA : (c \in ackeRecv[i] /\ c.sid /= j) \/
                       c = [sid |-> j, connected |-> TRUE, peerLastEpoch |-> msgs[j][i][1].mepoch,
                            peerHistory |-> msgs[j][i][1].mhistory]
      /\ ZUniq(NA)
      /\ \A c \in NA : c.sid \in Server /\ c.connected \in BOOLEAN
      /\ \A c \in NA : (c.connected = TRUE /\ c.sid /= i) => c.sid \in learners[i]
      /\ \A c \in NA : acceptedEpoch[c.sid] >= acceptedEpoch[i]
      /\ ZSids(NA) \subseteq ZPotAck(i)
  BY <1>0, ZAepNA
<1>2. \A L \in Server : ackeRecv'[L] = IF L = i THEN NA ELSE ackeRecv[L] BY <1>0 DEF ZTypeD
<1>3. /\ \A L \in Server : ZPotAck(L)' = ZPotAck(L)
      /\ \A L \in Server : ZTouched(L)' = ZTouched(L)
      /\ \A L \in Server : ZDet(L)' <=> ZDet(L)
      /\ IsQuorum(ZSids(NA))
      /\ IsQuorum(ZPotAck(i))
  <2>1. ZPotAck(i) \subseteq Server BY DEF ZPotAck, ZTypeD, ZSids
  <2> QED BY <2>1, <1>0, <1>1, <1>2, ZQuorumSuperset DEF ZPotAck, ZTouched, ZDet, IsQuorum
<1>4. /\ \A L \in Server : ZEstab(L)' <=> (L = i \/ ZEstab(L))
      /\ \A L \in Server : L /= i => currentEpoch'[L] = currentEpoch[L]
      /\ currentEpoch'[i] = acceptedEpoch[i]
      /\ currentEpoch' \in [Server -> Nat]
      /\ zabState' \in [Server -> {ELECTION, DISCOVERY, SYNCHRONIZATION, BROADCAST}]
  BY <1>0 DEF ZEstab, IsLeader, ZTypeD
<1>5. /\ epochLeader' \in [1..MAXEPOCH -> SUBSET Server]
      /\ \A e \in 1..MAXEPOCH : epochLeader'[e] = IF e = ei THEN epochLeader[e] \cup {i} ELSE epochLeader[e]
  BY DEF ZTypeD
<1>6. \A e \in 1..MAXEPOCH : \A A \in epochLeader[e] : e = ei => A = i
  <2> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader[e], e = ei, A /= i PROVE FALSE OBVIOUS
  <2>1. ~IsQuorum(ZPotAck(i)) BY <1>0 DEF ZEpochD, ZE8
  <2> QED BY <2>1, <1>3
<1>7. ZMsgTyp' /\ \A a, b \in Server : msgs'[a][b] = IF a = j /\ b = i THEN Tail(msgs[j][i])
                                                    ELSE IF a = i /\ b \in RR THEN Append(msgs[i][b], mnl)
                                                    ELSE msgs[a][b]
  BY <1>0, ZOpDABNL DEF ZTypeD
<1>8. \A b \in RR : b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
  <2> SUFFICES ASSUME NEW b \in RR PROVE b \in Server /\ b \in learners[i] /\ b /= i /\ ~ZCepHead(b, i)
    OBVIOUS
  <2>1. b \in Server /\ b \in learners[i] /\ b /= i /\ \E c \in NA : c.connected = TRUE /\ c.sid = b
    BY <1>2 DEF ZRcpt
  <2>2. ASSUME ZCepHead(b, i) PROVE FALSE
    <3>1. b /= j BY <2>2, <1>0
    <3>2. ZNoConn(i, b) BY <2>1, <2>2, ZCepNoConn
    <3> QED BY <3>1, <3>2, <2>1, <1>1 DEF ZNoConn
  <2> QED BY <2>1, <2>2
<1>9. \A a, b \in Server : \A k \in 1..Len(msgs'[a][b]) :
         \/ (a = i /\ msgs'[a][b][k] = mnl)
         \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
         \/ /\ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
            /\ msgs'[a][b][k].mtype /= CEPOCH
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b])
               PROVE \/ (a = i /\ msgs'[a][b][k] = mnl)
                     \/ /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
                     \/ /\ \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0]
                        /\ msgs'[a][b][k].mtype /= CEPOCH
    OBVIOUS
  <2>1. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
  <2>2. CASE a = j /\ b = i
    <3>1. msgs'[j][i] = Tail(msgs[j][i]) BY <1>7
    <3>2. k + 1 \in 1..Len(msgs[j][i]) /\ msgs'[j][i][k] = msgs[j][i][k+1] BY <3>1, <2>1, <2>2, <1>0, ZSeqTail
    <3>3. msgs[j][i][k+1].mtype /= CEPOCH
      <4> SUFFICES ASSUME msgs[j][i][k+1].mtype = CEPOCH PROVE FALSE OBVIOUS
      <4>1. Len(msgs[j][i]) = 1 BY <3>2 DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>1, <3>2
    <3> QED BY <3>2, <3>3, <2>2
  <2>3. CASE a = i /\ b \in RR
    <3>1. msgs'[i][b] = Append(msgs[i][b], mnl) BY <1>7, <1>0, <2>3
    <3>2. Len(msgs'[i][b]) = Len(msgs[i][b]) + 1 /\ msgs'[i][b][Len(msgs[i][b]) + 1] = mnl
          /\ Len(msgs[i][b]) \in Nat /\ \A kk \in 1..Len(msgs[i][b]) : msgs'[i][b][kk] = msgs[i][b][kk]
      BY <3>1, <2>1, <2>3, ZSeqApp, ZSeqLen
    <3>3. \A kk \in 1..Len(msgs[i][b]) : msgs[i][b][kk].mtype /= CEPOCH
      <4> SUFFICES ASSUME NEW kk \in 1..Len(msgs[i][b]), msgs[i][b][kk].mtype = CEPOCH PROVE FALSE OBVIOUS
      <4>1. IsLeader(b) BY <2>3 DEF ZMsgsOK, ZMC, ZCepOK
      <4> QED BY <4>1, <1>8, <2>3 DEF ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
    <3> QED BY <3>2, <3>3, <2>3
  <2>4. CASE ~(a = j /\ b = i) /\ ~(a = i /\ b \in RR) BY <2>4, <1>7
  <2> QED BY <2>2, <2>3, <2>4
<1>10. ZTypeD' BY <1>0, <1>1, <1>2, <1>4, <1>5, <1>7 DEF ZTypeD
<1>11. ZStructD'
  <2>1. ZS5' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS5, IsLeader
  <2>2. ZS7' BY <1>0, <1>1, <1>2 DEF ZStructD, ZS7, IsLeader
  <2> QED BY <2>1, <2>2, <1>0, <1>3 DEF ZStructD, ZS1, ZS2, ZS3, ZS4, ZS6, IsLeader, IsFollower
<1>12. ZConnOK'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, msgs'[a][b] /= << >>
               PROVE \/ (IsLeader(a)' /\ b \in learners'[a] /\ b /= a)
                     \/ (IsLeader(b)' /\ a \in learners'[b] /\ a /= b)
    BY DEF ZConnOK
  <2>1. CASE a = i /\ b \in RR BY <2>1, <1>8, <1>0 DEF IsLeader
  <2>2. CASE ~(a = i /\ b \in RR) BY <2>2, <1>7, <1>0 DEF ZConnOK, IsLeader
  <2> QED BY <2>1, <2>2
<1>13. ZMsgsOK'
  <2>1. ZMC'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = CEPOCH
                 PROVE ZCepOK(a, b, msgs[a][b][k])'
      BY DEF ZMC
    <3>1. /\ k \in 1..Len(msgs[a][b]) /\ msgs'[a][b][k] = msgs[a][b][k] /\ msgs'[a][b] = msgs[a][b]
      BY <1>9 DEF NEWLEADER, CEPOCH
    <3>2. ZCepOK(a, b, msgs[a][b][k]) BY <3>1 DEF ZMsgsOK, ZMC
    <3>3. a /= i BY <3>2, <1>0 DEF ZCepOK, ZStructD, ZS3, IsLeader, IsFollower, LEADING, FOLLOWING
    <3>4. msgs'[b][a] = msgs[b][a]
      <4>1. ~(b = j /\ a = i) BY <3>3
      <4>2. ~(b = i /\ a \in RR)
        <5> SUFFICES ASSUME b = i, a \in RR PROVE FALSE OBVIOUS
        <5>1. ~ZCepHead(a, i) BY <1>8
        <5>2. PICK S : msgs[a][b] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
        <5>3. Len(msgs[a][b]) = 1 BY <3>2 DEF ZCepOK
        <5>4. k = 1 /\ msgs[a][b] /= << >> BY <5>2, <5>3, <3>1, ZSeqLen
        <5> QED BY <5>1, <5>4, <3>1 DEF ZCepHead
      <4> QED BY <4>1, <4>2, <1>7
    <3>5. ZNoConn(b, a)'
      <4>1. CASE b = i
        <5>1. a /= j
          <6> SUFFICES ASSUME a = j PROVE FALSE OBVIOUS
          <6>1. PICK S : msgs[j][i] \in Seq(S) BY DEF ZTypeD, ZMsgTyp
          <6>2. Len(msgs[j][i]) = 1 BY <3>2, <4>1 DEF ZCepOK
          <6>3. k = 1 BY <6>2, <3>1, <4>1
          <6> QED BY <6>3, <3>1, <4>1, <1>0, <6>1, ZSeqLen DEF ZCepHead
        <5> QED BY <4>1, <5>1, <3>2, <1>1, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4>2. CASE b /= i BY <4>2, <3>2, <1>2, <1>0 DEF ZCepOK, ZNoConn
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>4, <3>5, <1>0 DEF ZCepOK, IsLeader
  <2>2. ZMN'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWEPOCH
                 PROVE (IsLeader(a) /\ ZDet(a) /\ msgs[a][b][k].mepoch = acceptedEpoch[a])'
      BY DEF ZMN
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>9 DEF NEWLEADER, NEWEPOCH
    <3> QED BY <3>1, <1>0, <1>3 DEF ZMsgsOK, ZMN, IsLeader
  <2>3. ZMA'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKEPOCH
                 PROVE (IsLeader(b) /\ ZDet(b) /\ acceptedEpoch[a] = acceptedEpoch[b])'
      BY DEF ZMA
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>9 DEF NEWLEADER, ACKEPOCH
    <3> QED BY <3>1, <1>0, <1>3 DEF ZMsgsOK, ZMA, IsLeader
  <2>4. ZML'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = NEWLEADER
                 PROVE ZEstab(a)'
      BY DEF ZML
    <3>1. CASE a = i BY <3>1, <1>4
    <3>2. CASE a /= i
      <4>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <3>2, <1>9
      <4> QED BY <4>1, <1>4 DEF ZMsgsOK, ZML
    <3> QED BY <3>1, <3>2
  <2>5. ZMD'
    <3> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Len(msgs'[a][b]),
                        msgs'[a][b][k].mtype = ACKLD
                 PROVE ZEstab(b)'
      BY DEF ZMD
    <3>1. \E k0 \in 1..Len(msgs[a][b]) : msgs'[a][b][k] = msgs[a][b][k0] BY <1>9 DEF NEWLEADER, ACKLD
    <3> QED BY <3>1, <1>4 DEF ZMsgsOK, ZMD
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ZMsgsOK
<1>14. ZEpochD'
  <2>1. ZE1'
    <3> SUFFICES ASSUME NEW L \in Server, ZEstab(L)'
                 PROVE (ZDet(L) /\ IsQuorum(ZSids(ackeRecv[L])) /\ currentEpoch[L] = acceptedEpoch[L])'
      BY DEF ZE1
    <3>1. CASE L = i BY <3>1, <1>0, <1>2, <1>3, <1>4
    <3>2. CASE L /= i
      <4>1. ZEstab(L) BY <3>2, <1>4
      <4> QED BY <4>1, <3>2, <1>0, <1>2, <1>3, <1>4 DEF ZEpochD, ZE1
    <3> QED BY <3>1, <3>2
  <2>2. ZE2'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZEstab(L)', IsQuorum(ZSids(ackeRecv'[L]))
                 PROVE ZSids(ackeRecv'[L]) \subseteq {L}
      BY DEF ZE2
    <3>1. L /= i /\ ~ZEstab(L) BY <1>4
    <3> QED BY <3>1, <1>0, <1>2 DEF ZEpochD, ZE2, IsLeader
  <2>3. ZE3'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', NEW c \in ackeRecv'[L]
                 PROVE acceptedEpoch[c.sid] >= acceptedEpoch[L]
      BY <1>0 DEF ZE3
    <3>1. CASE L = i BY <3>1, <1>1, <1>2
    <3>2. CASE L /= i BY <3>2, <1>0, <1>2 DEF ZEpochD, ZE3, IsLeader
    <3> QED BY <3>1, <3>2
  <2>4. ZE4'
    <3> SUFFICES ASSUME NEW L \in Server, IsLeader(L)', ~ZDet(L)'
                 PROVE (/\ ZSids(ackeRecv[L]) \subseteq {L}
                        /\ \A c \in cepochRecv[L] : c.epoch = acceptedEpoch[c.sid])'
      BY DEF ZE4
    <3>1. L /= i BY <1>0, <1>3
    <3> QED BY <3>1, <1>0, <1>2, <1>3 DEF ZEpochD, ZE4, IsLeader
  <2>5. ZE5' BY <1>0, <1>3 DEF ZEpochD, ZE5, IsLeader
  <2>6. ZE6' BY <1>0, <1>3 DEF ZEpochD, ZE6, ZOlder, IsLeader
  <2>7. ZE7'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, epochLeader'[e] /= {}
                 PROVE IsQuorum({s \in Server : acceptedEpoch[s] >= e})
      BY <1>0 DEF ZE7
    <3>1. CASE e = ei
      <4>1. ZSids(NA) \subseteq {s \in Server : acceptedEpoch[s] >= e} BY <3>1, <1>1 DEF ZSids
      <4> QED BY <4>1, <1>3, ZQuorumSuperset DEF IsQuorum
    <3>2. CASE e /= ei BY <3>2, <1>5 DEF ZEpochD, ZE7
    <3> QED BY <3>1, <3>2
  <2>8. ZE8'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader'[e], NEW B \in Server,
                        IsLeader(B)', B /= A, ZDet(B)', acceptedEpoch'[B] = e
                 PROVE leaderOracle' /= B /\ ~IsQuorum(ZPotAck(B)')
      BY DEF ZE8
    <3>1. IsLeader(B) /\ ZDet(B) /\ acceptedEpoch[B] = e BY <1>0, <1>3 DEF IsLeader
    <3>2. CASE A \in epochLeader[e]
      <4>1. B /= i
        <5> SUFFICES ASSUME B = i PROVE FALSE OBVIOUS
        <5>1. ~IsQuorum(ZPotAck(i)) BY <3>1, <3>2 DEF ZEpochD, ZE8
        <5> QED BY <5>1, <1>3
      <4> QED BY <4>1, <3>1, <3>2, <1>0, <1>3 DEF ZEpochD, ZE8
    <3>3. CASE A \notin epochLeader[e]
      <4>1. A = i /\ e = ei BY <3>3, <1>5
      <4>2. ZOlder(i, B) \/ ZOlder(B, i) BY <4>1, <3>1, <1>0 DEF ZEpochD, ZE6
      <4>3. ~ZOlder(i, B) BY <4>1, <3>1, <1>0, <1>3 DEF ZOlder
      <4>4. ZOlder(B, i) BY <4>2, <4>3
      <4> QED BY <4>4, <4>1, <3>1, <1>0, <1>3 DEF ZOlder
    <3> QED BY <3>2, <3>3
  <2>9. ZE9'
    <3> SUFFICES ASSUME NEW e \in 1..MAXEPOCH, NEW A \in epochLeader'[e], NEW B \in epochLeader'[e]
                 PROVE A = B
      BY DEF ZE9
    <3>1. CASE e = ei
      <4>1. \A X \in epochLeader'[e] : X = i BY <3>1, <1>5, <1>6
      <4> QED BY <4>1
    <3>2. CASE e /= ei BY <3>2, <1>5 DEF ZEpochD, ZE9
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ZEpochD
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14

LEMMA ZActACKEPOCH == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, LeaderProcessACKEPOCH(i, j)
                      PROVE ZInvD'
<1>1. CASE IsQuorum(ZSids(ackeRecv[i]))
  <2>1. /\ Reply(i, j, [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i], mhistory |-> history[i]])
        /\ UNCHANGED <<currentEpoch, zabState, epochLeader>>
    BY <1>1 DEF LeaderProcessACKEPOCH, AckeRecvQuorumFormed, ZSids
  <2> QED BY <1>1, <2>1, ZActACKEPOCH_1
<1>2. CASE ~IsQuorum(ZSids(ackeRecv[i])) /\ IsQuorum(ZSids(ackeRecv'[i]))
  <2>1. /\ currentEpoch' = [currentEpoch EXCEPT ![i] = acceptedEpoch[i]]
        /\ epochLeader' = [epochLeader EXCEPT ![acceptedEpoch[i]] = @ \cup {i}]
        /\ zabState' = [zabState EXCEPT ![i] = SYNCHRONIZATION]
        /\ DiscardAndBroadcastNEWLEADER(i, j, [mtype |-> NEWLEADER, mepoch |-> acceptedEpoch[i],
                                                mhistory |-> history'[i]])
    BY <1>2 DEF LeaderProcessACKEPOCH, AckeRecvQuorumFormed, AckeRecvBecomeQuorum, ZSids
  <2> QED BY <1>2, <2>1, ZActACKEPOCH_2a
<1>3. CASE ~IsQuorum(ZSids(ackeRecv[i])) /\ ~IsQuorum(ZSids(ackeRecv'[i]))
  <2>1. Discard(j, i) /\ UNCHANGED <<currentEpoch, zabState, epochLeader>>
    BY <1>3 DEF LeaderProcessACKEPOCH, AckeRecvQuorumFormed, AckeRecvBecomeQuorum, ZSids
  <2> QED BY <1>3, <2>1, ZActACKEPOCH_2b
<1> QED BY <1>1, <1>2, <1>3

(***************************************************************************)
(* Remaining actions and the inductive step                                *)
(***************************************************************************)
LEMMA ZActUpdateLeader == ASSUME ZInvD, NEW i \in Server, UpdateLeader(i) PROVE ZInvD'
<1>1. IsLooking(i) /\ SwitchToLeader(i) /\ leaderOracle' = i
      /\ UNCHANGED <<acceptedEpoch, currentEpoch, connectInfo, msgs, epochLeader>>
  BY DEF UpdateLeader, followerVars, verifyVars, msgVars
<1> QED BY <1>1, ZSwitchLeader

LEMMA ZActFollowLeader == ASSUME ZInvD, NEW i \in Server, FollowLeader(i) PROVE ZInvD'
<1>1. CASE leaderOracle = i
  <2>1. IsLooking(i) /\ SwitchToLeader(i) /\ leaderOracle' = i
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, connectInfo, msgs, epochLeader>>
    BY <1>1 DEF FollowLeader, electionVars, followerVars, verifyVars, msgVars
  <2> QED BY <2>1, ZSwitchLeader
<1>2. CASE leaderOracle /= i
  <2>1. IsLooking(i) /\ SwitchToFollower(i)
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, learners, cepochRecv, ackeRecv, ackldRecv,
                       connectInfo, leaderOracle, msgs, epochLeader>>
    BY <1>2 DEF FollowLeader, leaderVars, electionVars, followerVars, verifyVars, msgVars
  <2> QED BY <2>1, ZSwitchFollower
<1> QED BY <1>1, <1>2

LEMMA ZActTimeout == ASSUME ZInvD, NEW i \in Server, NEW j \in Server, Timeout(i, j) PROVE ZInvD'
<1>0. IsLeader(i) /\ j \in learners[i] /\ IsFollower(j) /\ connectInfo[j] = i
  BY DEF Timeout, IsMyLearner, IsMyLeader
<1>1. j /= i BY <1>0 DEF IsLeader, IsFollower, LEADING, FOLLOWING
<1>2. CASE IsQuorum(learners[i] \ {j})
  <2>1. RemoveLearner(i, j) /\ FollowerShutdown(j) /\ Clean(i, j)
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, leaderOracle, epochLeader>>
    BY <1>2 DEF Timeout, electionVars, verifyVars
  <2> QED BY <1>0, <1>1, <1>2, <2>1, ZRemoveFollower
<1>3. CASE ~IsQuorum(learners[i] \ {j})
  <2>1. LeaderShutdown(i)
        /\ UNCHANGED <<acceptedEpoch, currentEpoch, cepochRecv, ackeRecv, ackldRecv, leaderOracle, epochLeader>>
    BY <1>3 DEF Timeout, electionVars, verifyVars
  <2> QED BY <1>0, <2>1, ZLeaderShutdown
<1> QED BY <1>2, <1>3

LEMMA ZActRestart == ASSUME ZInvD, NEW i \in Server, Restart(i) PROVE ZInvD'
<1>0. UNCHANGED <<acceptedEpoch, currentEpoch, leaderOracle, epochLeader>> BY DEF Restart, verifyVars
<1>1. CASE IsLooking(i)
  <2>1. UNCHANGED <<state, zabState, learners, connectInfo, msgs, cepochRecv, ackeRecv, ackldRecv>>
    BY <1>1 DEF Restart, followerVars, msgVars, IsLooking, IsFollower, IsLeader, LOOKING, FOLLOWING, LEADING
  <2> QED BY <2>1, <1>0, ZUnchD
<1>2. CASE IsFollower(i) /\ HasLeader(i)
  <2> DEFINE ld == connectInfo[i]
  <2>1. IsLeader(ld) /\ i \in learners[ld] /\ ld \in Server /\ i /= ld
    BY <1>2, NullPointNotServer DEF ZInvD, ZStructD, ZS4, ZTypeD, HasLeader, IsLeader, IsFollower,
                                    LEADING, FOLLOWING
  <2>2. CASE IsQuorum(learners[ld] \ {i})
    <3>1. RemoveLearner(ld, i) /\ FollowerShutdown(i) /\ Clean(ld, i)
      BY <1>2, <2>2 DEF Restart, IsLooking, IsFollower, IsLeader, LOOKING, FOLLOWING, LEADING
    <3> QED BY <3>1, <2>1, <2>2, <1>0, ZRemoveFollower
  <2>3. CASE ~IsQuorum(learners[ld] \ {i})
    <3>1. LeaderShutdown(ld) /\ UNCHANGED <<cepochRecv, ackeRecv, ackldRecv>>
      BY <1>2, <2>3 DEF Restart, IsLooking, IsFollower, IsLeader, LOOKING, FOLLOWING, LEADING
    <3> QED BY <3>1, <2>1, <1>0, ZLeaderShutdown
  <2> QED BY <2>2, <2>3
<1>3. CASE IsFollower(i) /\ ~HasLeader(i)
  <2>1. FollowerShutdown(i) /\ CleanInputBuffer({i}) /\ UNCHANGED <<learners, cepochRecv, ackeRecv, ackldRecv>>
    BY <1>3 DEF Restart, IsLooking, IsFollower, IsLeader, LOOKING, FOLLOWING, LEADING
  <2>2. connectInfo[i] = NullPoint BY <1>3 DEF HasLeader
  <2> QED BY <2>1, <2>2, <1>3, <1>0, ZRestartNoLeader
<1>4. CASE IsLeader(i)
  <2>1. LeaderShutdown(i) /\ UNCHANGED <<cepochRecv, ackeRecv, ackldRecv>>
    BY <1>4 DEF Restart, IsLooking, IsFollower, IsLeader, LOOKING, FOLLOWING, LEADING
  <2> QED BY <2>1, <1>4, <1>0, ZLeaderShutdown
<1>5. state[i] \in {LOOKING, FOLLOWING, LEADING} BY DEF ZInvD, ZTypeD
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IsLooking, IsFollower, IsLeader

THEOREM ZNextD == ZInvD /\ [Next]_vars => ZInvD'
<1> SUFFICES ASSUME ZInvD, [Next]_vars PROVE ZInvD' OBVIOUS
<1>1. CASE UNCHANGED vars
  BY <1>1, ZUnchD DEF vars, serverVars, leaderVars, followerVars, electionVars, msgVars, verifyVars
<1>2. CASE Next
  <2>1. CASE \E i \in Server : UpdateLeader(i) BY <2>1, ZActUpdateLeader
  <2>2. CASE \E i \in Server : FollowLeader(i) BY <2>2, ZActFollowLeader
  <2>3. CASE \E i, j \in Server : Timeout(i, j) BY <2>3, ZActTimeout
  <2>4. CASE \E i \in Server : Restart(i) BY <2>4, ZActRestart
  <2>5. CASE \E i, j \in Server : ConnectAndFollowerSendCEPOCH(i, j) BY <2>5, ZActConnect
  <2>6. CASE \E i, j \in Server : LeaderProcessCEPOCH(i, j) BY <2>6, ZActCEPOCH
  <2>7. CASE \E i, j \in Server : FollowerProcessNEWEPOCH(i, j) BY <2>7, ZActNEWEPOCH
  <2>8. CASE \E i, j \in Server : LeaderProcessACKEPOCH(i, j) BY <2>8, ZActACKEPOCH
  <2>9. CASE \E i, j \in Server : FollowerProcessNEWLEADER(i, j) BY <2>9, ZActNEWLEADER
  <2>10. CASE \E i, j \in Server : LeaderProcessACKLD(i, j) BY <2>10, ZActACKLD
  <2>11. CASE \E i, j \in Server : FollowerProcessCOMMITLD(i, j) BY <2>11, ZActCOMMITLD
  <2>12. CASE \E i \in Server : LeaderProcessRequest(i) BY <2>12, ZActRequest
  <2>13. CASE \E i \in Server : LeaderBroadcastPROPOSE(i) BY <2>13, ZActBcastPROPOSE
  <2>14. CASE \E i, j \in Server : FollowerProcessPROPOSE(i, j) BY <2>14, ZActPROPOSE
  <2>15. CASE \E i, j \in Server : LeaderProcessACK(i, j) BY <2>15, ZActACK
  <2>16. CASE \E i, j \in Server : FollowerProcessCOMMIT(i, j) BY <2>16, ZActCOMMIT
  <2> QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12,
             <2>13, <2>14, <2>15, <2>16 DEF Next
<1> QED BY <1>1, <1>2

THEOREM ZSpecD == Spec => []ZInvD
<1>1. Init => ZInvD BY ZInitD
<1>2. ZInvD /\ [Next]_vars => ZInvD' BY ZNextD
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA ZInvL1 == ZInvD => Leadership1
<1> SUFFICES ASSUME ZInvD, NEW i \in Server, NEW j \in Server,
                    IsLeader(i), zabState[i] \in {SYNCHRONIZATION, BROADCAST},
                    IsLeader(j), zabState[j] \in {SYNCHRONIZATION, BROADCAST},
                    currentEpoch[i] = currentEpoch[j]
             PROVE i = j
  BY DEF Leadership1
<1> SUFFICES ASSUME i /= j PROVE FALSE OBVIOUS
<1>1. ZEstab(i) /\ ZEstab(j) BY DEF ZEstab
<1>2. /\ ZDet(i) /\ ZDet(j)
      /\ IsQuorum(ZSids(ackeRecv[i])) /\ IsQuorum(ZSids(ackeRecv[j]))
      /\ acceptedEpoch[i] = acceptedEpoch[j]
  BY <1>1 DEF ZInvD, ZEpochD, ZE1
<1>3. ZOlder(i, j) \/ ZOlder(j, i) BY DEF ZInvD, ZEpochD, ZE6
<1>4. ZPotAck(i) \subseteq Server /\ ZPotAck(j) \subseteq Server BY DEF ZPotAck, ZInvD, ZTypeD, ZSids
<1>5. IsQuorum(ZPotAck(i)) /\ IsQuorum(ZPotAck(j)) BY <1>2, <1>4, ZQuorumSuperset DEF ZPotAck, IsQuorum
<1> QED BY <1>2, <1>3, <1>5 DEF ZOlder

LEMMA ZInvL2 == ZInvD => Leadership2
<1> SUFFICES ASSUME ZInvD, NEW e \in 1..MAXEPOCH PROVE Cardinality(epochLeader[e]) <= 1
  BY DEF Leadership2
<1>1. epochLeader[e] \subseteq Server /\ \A A, B \in epochLeader[e] : A = B
  BY DEF ZInvD, ZTypeD, ZEpochD, ZE9
<1>2. CASE epochLeader[e] = {} BY <1>2, ZFS!FS_EmptySet, ZBridgeFS
<1>3. CASE epochLeader[e] /= {}
  <2>1. PICK A \in epochLeader[e] : TRUE BY <1>3
  <2>2. epochLeader[e] = {A} BY <1>1, <2>1
  <2> QED BY <2>2, ZFS!FS_Singleton, ZBridgeFS
<1> QED BY <1>2, <1>3
\* END AGENT HELPERS

THEOREM Spec => []Leadership1
\* BEGIN AGENT PROOF ZooKeeper/Zab_Leadership1.tla
BY ZSpecD, ZInvL1, PTL
\* END AGENT PROOF ZooKeeper/Zab_Leadership1.tla

THEOREM Spec => []Leadership2
\* BEGIN AGENT PROOF ZooKeeper/Zab_Leadership2.tla
BY ZSpecD, ZInvL2, PTL
\* END AGENT PROOF ZooKeeper/Zab_Leadership2.tla

THEOREM Spec => []PrefixConsistency
\* BEGIN AGENT PROOF ZooKeeper/Zab_PrefixConsistency.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_PrefixConsistency.tla

THEOREM Spec => []Integrity
\* BEGIN AGENT PROOF ZooKeeper/Zab_Integrity.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_Integrity.tla

THEOREM Spec => []Agreement
\* BEGIN AGENT PROOF ZooKeeper/Zab_Agreement.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_Agreement.tla

THEOREM Spec => []TotalOrder
\* BEGIN AGENT PROOF ZooKeeper/Zab_TotalOrder.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_TotalOrder.tla

THEOREM Spec => []LocalPrimaryOrder
\* BEGIN AGENT PROOF ZooKeeper/Zab_LocalPrimaryOrder.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_LocalPrimaryOrder.tla

THEOREM Spec => []GlobalPrimaryOrder
\* BEGIN AGENT PROOF ZooKeeper/Zab_GlobalPrimaryOrder.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_GlobalPrimaryOrder.tla

THEOREM Spec => []PrimaryIntegrity
\* BEGIN AGENT PROOF ZooKeeper/Zab_PrimaryIntegrity.tla
BY ZSpecD, PTL
\* END AGENT PROOF ZooKeeper/Zab_PrimaryIntegrity.tla
====
