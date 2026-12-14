---- MODULE etcd_raft ----
EXTENDS etcd_raftDefs

HCfg == [jointConfig |-> <<InitServer, {}>>, learners |-> {}]

HEnt(t) == [term |-> t, type |-> ValueEntry, value |-> [val |-> 0]]

HEntSet == {HEnt(t) : t \in Nat}

HDurSet == [currentTerm : Nat, votedFor : Server \cup {Nil}, log : Nat,
            logEntries : Seq(HEntSet), commitIndex : Nat, config : {HCfg}]

HSubtypes == {"app", "heartbeat", "snapshot"}

HRVReq == [mtype : {RequestVoteRequest}, mterm : Nat, mlastLogTerm : Nat,
           mlastLogIndex : Nat, msource : InitServer, mdest : InitServer]

HRVResp == [mtype : {RequestVoteResponse}, mterm : Nat, mvoteGranted : BOOLEAN,
            msource : InitServer, mdest : InitServer]

HAEReq == [mtype : {AppendEntriesRequest}, msubtype : HSubtypes, mterm : Nat,
           mprevLogIndex : Nat, mprevLogTerm : Nat, mentries : Seq(HEntSet),
           mcommitIndex : Nat, msource : InitServer, mdest : InitServer]

HAEResp == [mtype : {AppendEntriesResponse}, msubtype : HSubtypes, mterm : Nat,
            msuccess : BOOLEAN, mmatchIndex : Nat, msource : InitServer,
            mdest : InitServer]

HMsgSet == HRVReq \cup HRVResp \cup HAEReq \cup HAEResp

HBagOK(bg) == IsABag(bg) /\ DOMAIN bg \subseteq HMsgSet

HHistSet == [server : Server, term : Nat, entries : Seq(HEntSet)]

HTypeOK ==
  /\ HBagOK(messages)
  /\ HBagOK(pendingMessages)
  /\ currentTerm \in [Server -> Nat]
  /\ state \in [Server -> {Follower, Candidate, Leader}]
  /\ votedFor \in [Server -> Server \cup {Nil}]
  /\ log \in [Server -> Seq(HEntSet)]
  /\ commitIndex \in [Server -> Nat]
  /\ votesResponded \in [Server -> SUBSET Server]
  /\ votesGranted \in [Server -> SUBSET InitServer]
  /\ matchIndex \in [Server -> [Server -> Nat]]
  /\ config = [i \in Server |-> HCfg]
  /\ durableState \in [Server -> HDurSet]
  /\ electionHistory \subseteq HHistSet

HDV(v, c, t) == \/ durableState[v].currentTerm > t
                \/ /\ durableState[v].currentTerm = t
                   /\ durableState[v].votedFor = c

HVV(v, c, t) == \/ currentTerm[v] > t
                \/ /\ currentTerm[v] = t
                   /\ votedFor[v] = c

HGranted(m) == m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE

HVoteMsg(v, c, t) ==
  \E m \in DOMAIN messages \cup DOMAIN pendingMessages :
     HGranted(m) /\ m.msource = v /\ m.mdest = c /\ m.mterm = t

HVoteVG(v, c, t) == /\ state[c] \in {Candidate, Leader}
                    /\ currentTerm[c] = t
                    /\ v \in votesGranted[c]

HVoteRec(v, c, t) == HVoteMsg(v, c, t) \/ HVoteVG(v, c, t)

HCanVote(v, c, t) ==
  \/ currentTerm[v] < t
  \/ currentTerm[v] = t /\ votedFor[v] \in {Nil, c}
  \/ durableState[v].currentTerm < t
  \/ durableState[v].currentTerm = t /\ durableState[v].votedFor \in {Nil, c}

HPV(c, t) == {v \in Server : HVoteRec(v, c, t) \/ HCanVote(v, c, t)}

HIDur == \A i \in Server :
  /\ durableState[i].log = Len(durableState[i].logEntries)
  /\ durableState[i].currentTerm <= currentTerm[i]
  /\ durableState[i].commitIndex <= commitIndex[i]
  /\ (durableState[i].currentTerm = currentTerm[i] /\ durableState[i].votedFor # Nil)
        => votedFor[i] = durableState[i].votedFor

HIRole == \A i \in Server :
  /\ state[i] \in {Candidate, Leader} => (i \in InitServer /\ votedFor[i] = i)
  /\ (state[i] = Candidate /\ durableState[i].currentTerm = currentTerm[i])
        => (durableState[i].logEntries = log[i] /\ durableState[i].votedFor = i)
  /\ (state[i] \in {Candidate, Leader} /\ votesGranted[i] # {})
        => durableState[i].currentTerm = currentTerm[i]
  /\ state[i] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[i]
  /\ state[i] \in {Candidate, Leader} =>
        \A v \in votesGranted[i] : HDV(v, i, currentTerm[i])

HIPend == \A m \in DOMAIN pendingMessages :
  /\ durableState[m.msource].currentTerm <= m.mterm
  /\ m.mterm <= currentTerm[m.msource]
  /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
  /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)
  /\ (HGranted(m) /\ m.msource # m.mdest) =>
        durableState[m.mdest].currentTerm >= m.mterm

HIMsg == \A m \in DOMAIN messages :
  /\ m.mterm <= durableState[m.msource].currentTerm
  /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
  /\ HGranted(m) => HDV(m.msource, m.mdest, m.mterm)
  /\ HGranted(m) => durableState[m.mdest].currentTerm >= m.mterm

HIUnique == \A v, c1, c2 \in Server : \A t \in Nat :
  (HVoteRec(v, c1, t) /\ HVoteRec(v, c2, t)) => c1 = c2

HIElecRec(e) ==
  /\ durableState[e.server].currentTerm >= e.term
  /\ state[e.server] = Candidate => currentTerm[e.server] > e.term
  /\ \E Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term
  /\ \A c \in Server \ {e.server} :
        ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, e.term)

HIElec ==
  /\ \A e \in electionHistory : HIElecRec(e)
  /\ \A e1, e2 \in electionHistory : e1.term = e2.term => e1 = e2
  /\ \A i \in Server : state[i] = Leader =>
        \E e \in electionHistory : e.server = i /\ e.term = currentTerm[i]

HInvA == HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec

HVE(e, q) == IF q <= Len(e.entries) THEN e.entries[q] ELSE HEnt(e.term)

HVLog(e, n) == [k \in 1..n |-> HVE(e, k)]

HEPAt(L, n) == \E e \in electionHistory :
                  /\ e.term = L[n].term
                  /\ Len(e.entries) < n
                  /\ \A k \in 1..n : L[k] = HVE(e, k)

HEP(L) == \A n \in 1..Len(L) : HEPAt(L, n)

HAllLogs == {log[s] : s \in Server} \cup {durableState[s].logEntries : s \in Server}
              \cup {e.entries : e \in electionHistory}

HAEShaped(m) ==
  \E e \in electionHistory :
     /\ e.term = m.mterm /\ e.server = m.msource
     /\ \A k \in 1..Len(m.mentries) : m.mentries[k] = HVE(e, m.mprevLogIndex + k)
     /\ m.mprevLogIndex >= 1 => m.mprevLogTerm = HVE(e, m.mprevLogIndex).term

HIBEP == \A L \in HAllLogs : HEP(L)

HIBEH == \A e \in electionHistory : \A k \in 1..Len(e.entries) : e.entries[k].term < e.term

HIBTerm == \A s \in Server :
             /\ \A k \in 1..Len(log[s]) : log[s][k].term <= currentTerm[s]
             /\ \A k \in 1..Len(durableState[s].logEntries) :
                   durableState[s].logEntries[k].term <= durableState[s].currentTerm

HIBCand == \A s \in Server : state[s] = Candidate =>
             \A k \in 1..Len(log[s]) : log[s][k].term < currentTerm[s]

HIBLeader == \A s \in Server : state[s] = Leader =>
               \E e \in electionHistory :
                  /\ e.server = s /\ e.term = currentTerm[s]
                  /\ Len(e.entries) <= Len(log[s])
                  /\ \A k \in 1..Len(log[s]) : log[s][k] = HVE(e, k)

HIBMsg == \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
             m.mtype = AppendEntriesRequest => HAEShaped(m)

HIBMax == \A s \in Server : state[s] = Leader =>
             /\ \A L \in HAllLogs : \A n \in 1..Len(L) :
                   L[n].term = currentTerm[s] => n <= Len(log[s])
             /\ \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
                   (m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[s]) =>
                      m.mprevLogIndex + Len(m.mentries) <= Len(log[s])

HInvB == HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax

HCHSet == [server : Server, term : Nat, entries : Seq(HEntSet)]

HPre(A, B) == Len(A) <= Len(B) /\ \A k \in 1..Len(A) : A[k] = B[k]

HLack(et, n, T) == \E e2 \in electionHistory :
                      /\ et.term < e2.term /\ e2.term <= T
                      /\ ~HPre(HVLog(et, n), e2.entries)

HAckMsg(m, v, t, n) == /\ m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE
                       /\ m.msource = v /\ m.mterm = t /\ m.mmatchIndex >= n

HHbMsg(m, v, t, n) == /\ m.mtype = AppendEntriesRequest /\ m.msubtype = "heartbeat"
                      /\ m.mdest = v /\ m.mterm = t /\ m.mcommitIndex >= n

HMIEv(v, t, n) == \E l \in Server : /\ state[l] = Leader /\ currentTerm[l] = t
                                    /\ matchIndex[l][v] >= n

HSentEv(v, t, n) == \/ HMIEv(v, t, n)
                    \/ \E m \in DOMAIN messages : HAckMsg(m, v, t, n)
                    \/ \E m \in DOMAIN messages \cup DOMAIN pendingMessages : HHbMsg(m, v, t, n)

HEv(v, t, n) == \/ HSentEv(v, t, n)
                \/ \E m \in DOMAIN pendingMessages : HAckMsg(m, v, t, n)

HKP(L, T, t, n) == \A et \in electionHistory :
                      et.term = t => (HPre(HVLog(et, n), L) \/ HLack(et, n, T))

HIK == \A v \in Server, t \in Nat, n \in Nat : (HEv(v, t, n) /\ n >= 1) =>
          /\ t <= currentTerm[v]
          /\ \E e \in electionHistory : e.term = t
          /\ HKP(log[v], currentTerm[v], t, n)

HIKD == \A v \in Server, t \in Nat, n \in Nat : (HSentEv(v, t, n) /\ n >= 1) =>
          /\ t <= durableState[v].currentTerm
          /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)

HELOK(e, v) == \A et \in electionHistory, n \in Nat :
                 (et.term < e.term /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                    (HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1))

HIEL == \A e \in electionHistory : \E Q \in Quorum(InitServer) : \A v \in Q :
           durableState[v].currentTerm >= e.term /\ HELOK(e, v)

HHolds(v, c) == /\ state[c] = Candidate
                /\ \/ v \in votesGranted[c]
                   \/ \E m \in DOMAIN messages \cup DOMAIN pendingMessages :
                         /\ HGranted(m) /\ m.msource = v /\ m.mdest = c
                         /\ m.mterm = currentTerm[c]

HIVG == \A c \in Server, v \in Server : HHolds(v, c) =>
          \A et \in electionHistory, n \in Nat :
            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c]))

HIRQ == \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
          (m.mtype = RequestVoteRequest /\ state[m.msource] = Candidate /\
           currentTerm[m.msource] = m.mterm) =>
             (m.mlastLogTerm = LastTerm(log[m.msource]) /\ m.mlastLogIndex = Len(log[m.msource]))

HFull(c) == Len(c.entries) >= 1 /\ c.entries[Len(c.entries)].term = c.term

HICH == commitHistory \subseteq HCHSet

HIC2 == \A c \in commitHistory : \E e \in electionHistory :
          e.term = c.term /\ \A k \in 1..Len(c.entries) : c.entries[k] = HVE(e, k)

HILC == \A c \in commitHistory, e \in electionHistory :
          c.term < e.term => HPre(c.entries, e.entries)

HICov == \A c \in commitHistory : Len(c.entries) >= 1 =>
           \E c2 \in commitHistory : HFull(c2) /\ c2.term <= c.term /\ HPre(c.entries, c2.entries)

HCommitOK(L, ci, T) ==
  /\ ci <= Len(L)
  /\ ci >= 1 => \E c \in commitHistory :
                  /\ HFull(c) /\ c.term <= T /\ ci <= Len(c.entries)
                  /\ \A k \in 1..ci : L[k] = c.entries[k]

HIC4 == \A i \in Server :
          /\ HCommitOK(log[i], commitIndex[i], currentTerm[i])
          /\ HCommitOK(durableState[i].logEntries, durableState[i].commitIndex,
                       durableState[i].currentTerm)

HIAEC == \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
           (m.mtype = AppendEntriesRequest /\ m.mcommitIndex >= 1) =>
              \E c \in commitHistory : HFull(c) /\ c.term <= m.mterm /\ m.mcommitIndex <= Len(c.entries)

HIHb == \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
          (m.mtype = AppendEntriesRequest /\ m.msubtype = "heartbeat") =>
             (m.mprevLogIndex = 0 /\ Len(m.mentries) = 0)

HQCOK(c, k) == /\ durableState[k].currentTerm >= c.term
               /\ HPre(c.entries, log[k]) /\ HPre(c.entries, durableState[k].logEntries)
               /\ \A c2 \in Server : (HHolds(k, c2) /\ currentTerm[c2] > c.term) =>
                     HPre(c.entries, log[c2])

HIQC == \A c \in commitHistory : HFull(c) =>
          \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)

HIAck == \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
           (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE) =>
              \E e \in electionHistory : e.term = m.mterm /\ e.server = m.mdest

HDLen(l) == Len(durableState[l].logEntries)

HIDLAt(l) == state[l] = Leader =>
  /\ durableState[l].currentTerm = currentTerm[l]
  /\ HPre(durableState[l].logEntries, log[l])
  /\ commitIndex[l] <= HDLen(l)
  /\ \A k \in Server : matchIndex[l][k] <= HDLen(l)
  /\ \A c \in commitHistory : c.term = currentTerm[l] => Len(c.entries) <= HDLen(l)
  /\ \A e \in electionHistory : e.term = currentTerm[l] => Len(e.entries) <= HDLen(l)
  /\ \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
       (m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[l] /\ m.msource = l) =>
          m.mcommitIndex <= commitIndex[l]
  /\ \A m \in DOMAIN messages :
       (m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[l] /\ m.msource = l) =>
          m.mprevLogIndex + Len(m.mentries) <= HDLen(l)
  /\ \A m \in DOMAIN messages :
       (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE /\ m.mterm = currentTerm[l]
        /\ m.mdest = l) => m.mmatchIndex <= HDLen(l)
  /\ \A m \in DOMAIN pendingMessages :
       (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE /\ m.mterm = currentTerm[l]
        /\ m.mdest = l) =>
          \/ m.mmatchIndex <= HDLen(l)
          \/ m.msource = l /\ m.mmatchIndex <= Len(log[l])

HIDL == \A l \in Server : HIDLAt(l)

HInvC == /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
         /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL

GivenInvariant == HInvA /\ HInvB /\ HInvC

\* BEGIN AGENT HELPERS
AxQuorumOK == \A Q1, Q2 \in Quorum(InitServer) : Q1 \cap Q2 # {}

AxBagDiffOK == \A X, Y : (IsABag(X) /\ IsABag(Y)) =>
                 /\ IsABag(X (-) Y)
                 /\ DOMAIN (X (-) Y) = {e \in DOMAIN X : e \notin DOMAIN Y \/ X[e] > Y[e]}

AxGrant(i, j, m) ==
  /\ m.mterm = currentTerm[i]
  /\ \/ m.mlastLogTerm > LastTerm(log[i])
     \/ /\ m.mlastLogTerm = LastTerm(log[i])
        /\ m.mlastLogIndex >= Len(log[i])
  /\ votedFor[i] \in {Nil, j}

AxLogOk(i, m) == \/ m.mprevLogIndex = 0
                 \/ /\ m.mprevLogIndex > 0
                    /\ m.mprevLogIndex <= Len(log[i])
                    /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term

AxADPre(m, em, NCI, MI) ==
  /\ NCI \in Nat /\ NCI >= commitIndex[m.mdest]
  /\ commitIndex' = [commitIndex EXCEPT ![m.mdest] = NCI]
  /\ NCI > commitIndex[m.mdest] => (NCI <= m.mcommitIndex /\ NCI <= Len(log[m.mdest]) /\ (\A k \in 1..NCI : log[m.mdest][k] = HVE(em, k)))
  /\ MI \in Nat
  /\ MI >= 1 => (MI <= Len(log[m.mdest]) /\ (\A k \in 1..MI : log[m.mdest][k] = HVE(em, k)))
  /\ \A l \in Server : (state[l] = Leader /\ currentTerm[l] = m.mterm) => MI <= HDLen(l)
  /\ pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
             mterm |-> currentTerm[m.mdest], msuccess |-> TRUE, mmatchIndex |-> MI,
             msource |-> m.mdest, mdest |-> m.msource], pendingMessages)

AxAgree(i, idx) == {k \in GetConfig(i) : matchIndex[i][k] >= idx}

AxAgreeIdx(i) == {idx \in 1..Len(log[i]) : AxAgree(i, idx) \in Quorum(GetConfig(i))}

AxNewCI(i) == IF AxAgreeIdx(i) /= {} /\ log[i][Max(AxAgreeIdx(i))].term = currentTerm[i]
              THEN Max(AxAgreeIdx(i)) ELSE commitIndex[i]

LEMMA LemMain == ASSUME AxQuorumOK, AxBagDiffOK
  PROVE /\ Init => GivenInvariant
        /\ GivenInvariant /\ Next => GivenInvariant'
        /\ GivenInvariant /\ UNCHANGED vars => GivenInvariant'
        /\ GivenInvariant => LogInv
        /\ GivenInvariant => CommittedIsDurableInv
        /\ GivenInvariant => ElectionSafetyInv
        /\ GivenInvariant => LeaderCompletenessInv
        /\ GivenInvariant => LogMatchingInv
        /\ GivenInvariant => MoreThanOneLeaderInv
        /\ GivenInvariant => MoreUpToDateCorrectInv
        /\ GivenInvariant => QuorumLogInv
<1> USE SMTT("r20")
\* step for former lemma LemMaxExists
<1>1.                 ASSUME NEW S \in SUBSET Nat, S # {}, NEW N \in Nat, \A y \in S : y <= N
  PROVE \E x \in S : \A y \in S : x >= y
    <2> USE <1>1
    <2> DEFINE P(n) == \A T \in SUBSET Nat : (T # {} /\ \A y \in T : y <= n) => \E x \in T : \A y \in T : x >= y
    <2>1. P(0) OBVIOUS
    <2>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
      <3> SUFFICES ASSUME NEW T \in SUBSET Nat, T # {}, \A y \in T : y <= n+1 PROVE \E x \in T : \A y \in T : x >= y
        BY SMTT("r5")
      <3>1. CASE n+1 \in T BY <3>1
      <3>2. CASE n+1 \notin T BY <3>2, <2>2
      <3>. QED BY <3>1, <3>2
    <2>   \A n \in Nat : P(n) BY <2>1, <2>2, NatInduction, Isa
    <2>. QED OBVIOUS
\* step for former lemma LemMaxBounded
<1>2.                  ASSUME NEW S \in SUBSET Nat, S # {}, NEW N \in Nat, \A y \in S : y <= N
  PROVE Max(S) \in S /\ \A y \in S : Max(S) >= y
    BY <1>2, <1>1 DEF Max
\* step for former lemma LemMax2
<1>3.            ASSUME NEW a \in Int, NEW b \in Int PROVE Max({a, b}) = IF a >= b THEN a ELSE b
    BY DEF Max
\* step for former lemma LemMin2
<1>4.            ASSUME NEW a \in Int, NEW b \in Int PROVE Min({a, b}) = IF a <= b THEN a ELSE b
    BY DEF Min
\* step for former lemma LemQuorumBasic
<1>5.                   ASSUME AxQuorumOK, NEW Q \in Quorum(InitServer)
  PROVE Q # {} /\ Q \subseteq InitServer /\ Q \subseteq Server
    <2> USE <1>5
    <2>   Q \cap Q # {} BY DEF AxQuorumOK
    <2>   Q \subseteq InitServer BY DEF Quorum
    <2>. QED BY InitServerSubset
\* step for former lemma LemEntEq
<1>6.             ASSUME NEW x \in HEntSet, NEW y \in HEntSet PROVE (x = y) <=> (x.term = y.term)
    BY DEF HEntSet, HEnt
\* step for former lemma LemEntProps
<1>7.                ASSUME NEW x \in HEntSet PROVE x.term \in Nat /\ x = HEnt(x.term)
    BY DEF HEntSet, HEnt
\* step for former lemma LemHEnt
<1>8.            ASSUME NEW t \in Nat PROVE HEnt(t) \in HEntSet /\ HEnt(t).term = t
    BY DEF HEntSet, HEnt
\* step for former lemma LemSeqEnt
<1>9.              ASSUME NEW L \in Seq(HEntSet)
  PROVE /\ Len(L) \in Nat /\ DOMAIN L = 1..Len(L)
        /\ \A k \in 1..Len(L) : L[k] \in HEntSet /\ L[k].term \in Nat
    BY <1>7
\* step for former lemma LemBagAdd
<1>10.             ASSUME NEW B, NEW m, IsABag(B)
  PROVE IsABag(WithMessage(m, B)) /\ DOMAIN WithMessage(m, B) = DOMAIN B \cup {m}
    BY <1>10 DEF WithMessage, IsABag, \oplus, SetToBag
\* step for former lemma LemBagUnion
<1>11.               ASSUME NEW A, NEW B, IsABag(A), IsABag(B)
  PROVE IsABag(A (+) B) /\ DOMAIN (A (+) B) = DOMAIN A \cup DOMAIN B
    BY <1>11 DEF IsABag, \oplus
\* step for former lemma LemBagRem
<1>12.             ASSUME AxBagDiffOK, NEW B, NEW m, IsABag(B)
  PROVE IsABag(WithoutMessage(m, B)) /\ DOMAIN WithoutMessage(m, B) \subseteq DOMAIN B
    <2> USE <1>12
    <2>   IsABag(SetToBag({m})) BY SMTT("r5") DEF IsABag, SetToBag
    <2>. QED BY DEF WithoutMessage, AxBagDiffOK
\* step for former lemma LemBagPM
<1>13.            ASSUME AxBagDiffOK, IsABag(pendingMessages), IsABag(messages), NEW i
  PROVE /\ IsABag(PendingMessages(i))
        /\ DOMAIN PendingMessages(i) = {m \in DOMAIN pendingMessages : m.msource = i}
        /\ IsABag(PendingMessages(i) (+) messages)
        /\ DOMAIN (PendingMessages(i) (+) messages) = DOMAIN messages \cup {m \in DOMAIN pendingMessages : m.msource = i}
        /\ IsABag(pendingMessages (-) PendingMessages(i))
        /\ DOMAIN (pendingMessages (-) PendingMessages(i)) = {m \in DOMAIN pendingMessages : m.msource # i}
    <2> USE <1>13
    <2>1. IsABag(PendingMessages(i)) /\ DOMAIN PendingMessages(i) = {m \in DOMAIN pendingMessages : m.msource = i}
          /\ \A m \in DOMAIN PendingMessages(i) : PendingMessages(i)[m] = pendingMessages[m]
      BY DEF IsABag, PendingMessages
    <2>   IsABag(PendingMessages(i) (+) messages)
          /\ DOMAIN (PendingMessages(i) (+) messages) = DOMAIN messages \cup {m \in DOMAIN pendingMessages : m.msource = i}
      BY <2>1, <1>11
    <2>   IsABag(pendingMessages (-) PendingMessages(i))
          /\ DOMAIN (pendingMessages (-) PendingMessages(i)) = {e \in DOMAIN pendingMessages : e \notin DOMAIN PendingMessages(i) \/ pendingMessages[e] > PendingMessages(i)[e]}
      BY <2>1 DEF AxBagDiffOK
    <2>. QED BY <2>1
\* step for former lemma LemPreTrans
<1>14.               ASSUME NEW A \in Seq(HEntSet), NEW B \in Seq(HEntSet), NEW C \in Seq(HEntSet), HPre(A, B), HPre(B, C)
  PROVE HPre(A, C)
    BY <1>14 DEF HPre
\* step for former lemma LemPreEmpty
<1>15.               ASSUME NEW L \in Seq(HEntSet) PROVE HPre(<<>>, L)
    BY DEF HPre
\* step for former lemma LemPreRefl
<1>16.              ASSUME NEW L \in Seq(HEntSet) PROVE HPre(L, L)
    BY DEF HPre
\* step for former lemma LemPreAppend
<1>17.                ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), NEW x \in HEntSet, HPre(A, L)
  PROVE HPre(A, Append(L, x))
    BY <1>17 DEF HPre
\* step for former lemma LemPreConcat
<1>18.                ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), NEW X \in Seq(HEntSet), HPre(A, L)
  PROVE HPre(A, L \o X)
    BY <1>18 DEF HPre
\* step for former lemma LemPreSub
<1>19.             ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), HPre(A, L), NEW n \in Nat, Len(A) <= n, n <= Len(L)
  PROVE HPre(A, SubSeq(L, 1, n))
    BY <1>19 DEF HPre
\* step for former lemma LemPreIsPrefix
<1>20.                  ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), HPre(A, L)
  PROVE IsPrefix(A, L)
    BY <1>20 DEF HPre, IsPrefix
\* step for former lemma LemHVE
<1>21.          ASSUME NEW e \in HHistSet, NEW q \in Nat, q >= 1
  PROVE /\ HVE(e, q) \in HEntSet
        /\ q <= Len(e.entries) => HVE(e, q) = e.entries[q]
        /\ q > Len(e.entries) => HVE(e, q) = HEnt(e.term)
    BY <1>21, <1>8 DEF HVE, HHistSet
\* step for former lemma LemHVLog
<1>22.            ASSUME NEW e \in HHistSet, NEW n \in Nat
  PROVE /\ HVLog(e, n) \in Seq(HEntSet)
        /\ Len(HVLog(e, n)) = n
        /\ \A k \in 1..n : HVLog(e, n)[k] = HVE(e, k)
    <2>   \A k \in 1..n : HVE(e, k) \in HEntSet BY <1>21, SMTT("r5")
    <2>. QED BY DEF HVLog
\* step for former lemma LemPreHVLog
<1>23.               ASSUME NEW e \in HHistSet, NEW n \in Nat, NEW L \in Seq(HEntSet)
  PROVE HPre(HVLog(e, n), L) <=> (n <= Len(L) /\ \A k \in 1..n : L[k] = HVE(e, k))
    BY <1>22 DEF HPre
\* step for former lemma LemEHType
<1>24.             ASSUME HTypeOK, NEW e \in electionHistory
  PROVE e \in HHistSet /\ e.server \in Server /\ e.term \in Nat /\ e.entries \in Seq(HEntSet)
    BY <1>24 DEF HTypeOK, HHistSet
\* step for former lemma LemCHType
<1>25.             ASSUME HICH, NEW c \in commitHistory
  PROVE c.server \in Server /\ c.term \in Nat /\ c.entries \in Seq(HEntSet)
    BY <1>25 DEF HICH, HCHSet
\* step for former lemma LemAllLogsType
<1>26.                  ASSUME HTypeOK
  PROVE /\ HAllLogs \subseteq Seq(HEntSet)
        /\ \A s \in Server : log[s] \in HAllLogs /\ durableState[s].logEntries \in HAllLogs
        /\ \A e \in electionHistory : e.entries \in HAllLogs
    BY <1>26 DEF HTypeOK, HAllLogs, HDurSet, HHistSet
\* step for former lemma LemMsgFields
<1>27.                ASSUME NEW m \in HMsgSet
  PROVE /\ m.mtype \in {RequestVoteRequest, RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse}
        /\ m.mterm \in Nat /\ m.msource \in InitServer /\ m.mdest \in InitServer
        /\ m.msource \in Server /\ m.mdest \in Server
        /\ m.mtype = RequestVoteRequest => m \in HRVReq
        /\ m.mtype = RequestVoteResponse => m \in HRVResp
        /\ m.mtype = AppendEntriesRequest => m \in HAEReq
        /\ m.mtype = AppendEntriesResponse => m \in HAEResp
    BY InitServerSubset, DistinctMessageTypes, SMTT("r20") DEF HMsgSet, HRVReq, HRVResp, HAEReq, HAEResp
\* step for former lemma LemMsgIn
<1>28.            ASSUME HTypeOK, NEW m \in DOMAIN messages \cup DOMAIN pendingMessages
  PROVE m \in HMsgSet
    BY <1>28 DEF HTypeOK, HBagOK
\* step for former lemma LemElecUniq
<1>29.               ASSUME HIElec, NEW e1 \in electionHistory, NEW e2 \in electionHistory, e1.term = e2.term
  PROVE e1 = e2
    BY <1>29 DEF HIElec
\* step for former lemma LemLeaderUniq
<1>30.                 ASSUME HTypeOK, HIElec, NEW s1 \in Server, NEW s2 \in Server,
        state[s1] = Leader, state[s2] = Leader, currentTerm[s1] = currentTerm[s2]
  PROVE s1 = s2
    <2> USE <1>30
    <2>1. PICK e1 \in electionHistory : e1.server = s1 /\ e1.term = currentTerm[s1] BY DEF HIElec
    <2>2. PICK e2 \in electionHistory : e2.server = s2 /\ e2.term = currentTerm[s2] BY DEF HIElec
    <2>. QED BY <2>1, <2>2, <1>29
\* step for former lemma LemDVtoVV
<1>31.             ASSUME HTypeOK, HIDur, NEW v \in Server, NEW c \in Server, NEW t \in Nat, HDV(v, c, t)
  PROVE HVV(v, c, t)
    BY <1>31, NilNotServer DEF HTypeOK, HIDur, HDV, HVV, HDurSet
\* step for former lemma LemVoteHVV
<1>32.              ASSUME HTypeOK, HIDur, HIRole, HIPend, HIMsg, NEW v \in Server, NEW c \in Server,
        NEW t \in Nat, HVoteRec(v, c, t)
  PROVE HVV(v, c, t)
    <2> USE <1>32
    <2>1. CASE HVoteMsg(v, c, t)
      <3>1. PICK m \in DOMAIN messages \cup DOMAIN pendingMessages :
                HGranted(m) /\ m.msource = v /\ m.mdest = c /\ m.mterm = t
        BY <2>1 DEF HVoteMsg
      <3>2. CASE m \in DOMAIN messages
        <4>   HDV(v, c, t) BY <3>1, <3>2 DEF HIMsg
        <4>. QED BY <1>31
      <3>3. CASE m \in DOMAIN pendingMessages
        BY <3>1, <3>3 DEF HIPend
      <3>. QED BY <3>1, <3>2, <3>3
    <2>2. CASE HVoteVG(v, c, t)
      <3>   HDV(v, c, t) BY <2>2 DEF HVoteVG, HIRole
      <3>. QED BY <1>31
    <2>. QED BY <2>1, <2>2 DEF HVoteRec
\* step for former lemma LemMsgTerm
<1>33.              ASSUME HTypeOK, HIDur, HIPend, HIMsg, NEW m \in DOMAIN messages \cup DOMAIN pendingMessages
  PROVE m.mterm <= currentTerm[m.msource]
    <2> USE <1>33
    <2>1. m \in HMsgSet BY <1>28
    <2>   m.msource \in Server /\ m.mterm \in Nat BY <2>1, <1>27
    <2>. QED BY DEF HIPend, HIMsg, HIDur, HTypeOK, HDurSet
\* step for former lemma LemGrantedTerm
<1>34.                  ASSUME HTypeOK, HIDur, HIPend, HIMsg, NEW m \in DOMAIN messages \cup DOMAIN pendingMessages,
        HGranted(m)
  PROVE m.mterm <= currentTerm[m.mdest]
    <2> USE <1>34
    <2>1. m \in HMsgSet BY <1>28
    <2>   m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat BY <2>1, <1>27
    <2>. QED BY DEF HIPend, HIMsg, HIDur, HTypeOK, HDurSet
\* step for former lemma LemHoldsTerm
<1>35.                ASSUME HTypeOK, HIDur, HIRole, HIPend, HIMsg, NEW v \in Server, NEW c \in Server, HHolds(v, c)
  PROVE /\ HVoteRec(v, c, currentTerm[c])
        /\ currentTerm[c] <= currentTerm[v]
    <2> USE <1>35
    <2>1. HVoteRec(v, c, currentTerm[c]) BY DEF HHolds, HVoteRec, HVoteMsg, HVoteVG
    <2>   HVV(v, c, currentTerm[c]) BY <2>1, <1>32 DEF HTypeOK
    <2>. QED BY <2>1 DEF HVV, HTypeOK
\* step for former lemma LemHVEterm
<1>36.              ASSUME HTypeOK, HIBEH, NEW e \in electionHistory, NEW k \in Nat, k >= 1
  PROVE /\ HVE(e, k) \in HEntSet
        /\ HVE(e, k).term <= e.term
        /\ k > Len(e.entries) => HVE(e, k).term = e.term
        /\ k <= Len(e.entries) => HVE(e, k).term < e.term
    <2> USE <1>36
    <2>1. e \in HHistSet /\ e.term \in Nat /\ e.entries \in Seq(HEntSet) /\ Len(e.entries) \in Nat BY <1>24
    <2>   HVE(e, k) \in HEntSet /\ (k <= Len(e.entries) => HVE(e, k) = e.entries[k]) /\ (k > Len(e.entries) => HVE(e, k) = HEnt(e.term))
      BY <2>1, <1>21
    <2>   HEnt(e.term).term = e.term BY <2>1, <1>8
    <2>   k <= Len(e.entries) => e.entries[k].term < e.term BY DEF HIBEH
    <2>. QED BY <2>1
\* step for former lemma LemVLMg
<1>37.           ASSUME HTypeOK, HIBEP, HIElec, NEW L \in Seq(HEntSet), NEW e \in electionHistory,
        NEW n \in 1..Len(L), HEPAt(L, n), L[n].term = HVE(e, n).term
  PROVE \A k \in 1..n : L[k] = HVE(e, k)
    <2> USE <1>37
    <2>1. PICK e1 \in electionHistory : /\ e1.term = L[n].term /\ Len(e1.entries) < n
                                       /\ \A k \in 1..n : L[k] = HVE(e1, k)
      BY DEF HEPAt
    <2>2. e \in HHistSet /\ e.term \in Nat /\ e.entries \in Seq(HEntSet) BY <1>24
    <2>3. CASE n > Len(e.entries)
      <3>1. HVE(e, n) = HEnt(e.term) BY <2>2, <2>3, <1>21
      <3>2. e.term = e1.term BY <2>1, <2>2, <3>1, <1>8
      <3>   e = e1 BY <3>2, <1>29
      <3>. QED BY <2>1
    <2>4. CASE n <= Len(e.entries)
      <3>1. HVE(e, n) = e.entries[n] BY <2>2, <2>4, <1>21
      <3>2. e.entries \in HAllLogs BY <1>26
      <3>3. HEPAt(e.entries, n) BY <2>4, <3>2 DEF HIBEP, HEP
      <3>4. PICK e2 \in electionHistory : /\ e2.term = e.entries[n].term /\ Len(e2.entries) < n
                                         /\ \A k \in 1..n : e.entries[k] = HVE(e2, k)
        BY <3>3 DEF HEPAt
      <3>   e2 = e1 BY <2>1, <3>1, <3>4, <1>29
      <3>   \A k \in 1..n : HVE(e, k) = e.entries[k] BY <2>2, <2>4, <1>21
      <3>. QED BY <2>1, <3>4
    <2>. QED BY <2>3, <2>4, <2>2
\* step for former lemma LemLogMono
<1>38.              ASSUME HTypeOK, HIBEH, NEW L \in Seq(HEntSet), NEW n \in 1..Len(L), HEPAt(L, n), NEW k \in 1..n
  PROVE L[k].term <= L[n].term
    <2> USE <1>38
    <2>1. PICK e1 \in electionHistory : /\ e1.term = L[n].term /\ Len(e1.entries) < n
                                       /\ \A j \in 1..n : L[j] = HVE(e1, j)
      BY DEF HEPAt
    <2>   HVE(e1, k).term <= e1.term BY <1>36
    <2>. QED BY <2>1
\* step for former lemma LemEPAll
<1>39.            ASSUME HIBEP, NEW L \in HAllLogs, NEW n \in 1..Len(L) PROVE HEPAt(L, n)
    BY <1>39 DEF HIBEP, HEP
\* step for former lemma LemCommitInElec
<1>40.                   ASSUME HTypeOK, HICH, HIC2, HILC, HIElec, NEW c \in commitHistory, NEW e \in electionHistory,
        c.term <= e.term, NEW p \in 1..Len(c.entries)
  PROVE c.entries[p] = HVE(e, p)
    <2> USE <1>40
    <2>1. c.entries \in Seq(HEntSet) /\ c.term \in Nat BY <1>25
    <2>2. e \in HHistSet /\ e.term \in Nat /\ e.entries \in Seq(HEntSet) BY <1>24
    <2>3. CASE c.term < e.term
      <3>1. HPre(c.entries, e.entries) BY <2>3 DEF HILC
      <3>   p <= Len(e.entries) /\ c.entries[p] = e.entries[p] BY <3>1, <2>1, <2>2 DEF HPre
      <3>. QED BY <2>2, <1>21
    <2>4. CASE c.term = e.term
      <3>1. PICK e1 \in electionHistory : e1.term = c.term /\ \A k \in 1..Len(c.entries) : c.entries[k] = HVE(e1, k)
        BY DEF HIC2
      <3>   e1 = e BY <2>4, <3>1, <1>29
      <3>. QED BY <3>1
    <2>. QED BY <2>1, <2>2, <2>3, <2>4
\* step for former lemma LemCommitTerm
<1>41.                 ASSUME HTypeOK, HICH, HIC2, HIBEH, NEW c \in commitHistory, NEW p \in 1..Len(c.entries)
  PROVE c.entries[p].term <= c.term
    <2> USE <1>41
    <2>1. PICK e1 \in electionHistory : e1.term = c.term /\ \A k \in 1..Len(c.entries) : c.entries[k] = HVE(e1, k)
      BY DEF HIC2
    <2>   HVE(e1, p).term <= e1.term BY <1>36
    <2>. QED BY <2>1
\* step for former lemma LemHEvElec
<1>42.              ASSUME HIK, NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n), n >= 1
  PROVE (\E e \in electionHistory : e.term = t) /\ t <= currentTerm[v]
    BY <1>42 DEF HIK
\* step for former lemma LemUpToDate
<1>43.               ASSUME HTypeOK, HIBEH, HIElec, NEW L1 \in Seq(HEntSet), NEW L2 \in Seq(HEntSet),
        \A n \in 1..Len(L1) : HEPAt(L1, n), \A n \in 1..Len(L2) : HEPAt(L2, n),
        \/ LastTerm(L2) > LastTerm(L1)
        \/ LastTerm(L2) = LastTerm(L1) /\ Len(L2) >= Len(L1),
        NEW A \in Seq(HEntSet), Len(A) >= 1, HPre(A, L1)
  PROVE \/ HPre(A, L2)
        \/ \E e \in electionHistory : /\ A[Len(A)].term < e.term /\ e.term = LastTerm(L2)
                                      /\ ~HPre(A, e.entries)
    <2> USE <1>43
    <2> DEFINE n1 == Len(L1)
    <2> DEFINE n2 == Len(L2)
    <2> DEFINE a == Len(A)
    <2> USE DEF n1, n2, a
    <2>1. a \in Nat /\ n1 \in Nat /\ n2 \in Nat /\ 1 <= a /\ a <= n1 BY DEF HPre
    <2>2. L1 # <<>> /\ LastTerm(L1) = L1[n1].term BY <2>1 DEF LastTerm
    <2>3. A[a] = L1[a] BY <2>1 DEF HPre
    <2>4. L1[a].term <= L1[n1].term BY <2>1, <1>38
    <2>5. \A k \in 1..n1 : L1[k] \in HEntSet /\ L1[k].term \in Nat BY <1>9
    <2>6. \A k \in 1..n2 : L2[k] \in HEntSet /\ L2[k].term \in Nat BY <1>9
    <2>7. A[a].term <= LastTerm(L1) /\ A[a].term \in Nat /\ LastTerm(L1) \in Nat BY <2>1, <2>2, <2>3, <2>4, <2>5
    <2>8. CASE LastTerm(L2) > LastTerm(L1)
      <3>1. n2 >= 1 BY <2>8, <2>1, <2>2, <2>5 DEF LastTerm
      <3>2. LastTerm(L2) = L2[n2].term BY <3>1 DEF LastTerm
      <3>3. PICK ej \in electionHistory : /\ ej.term = L2[n2].term /\ Len(ej.entries) < n2
                                         /\ \A k \in 1..n2 : L2[k] = HVE(ej, k)
        BY <3>1 DEF HEPAt
      <3>4. ej \in HHistSet /\ ej.entries \in Seq(HEntSet) /\ ej.term \in Nat BY <1>24
      <3>5. CASE HPre(A, ej.entries)
        <4>1. a <= Len(ej.entries) /\ \A k \in 1..a : A[k] = ej.entries[k] BY <3>5 DEF HPre
        <4>2. \A k \in 1..a : HVE(ej, k) = ej.entries[k] BY <4>1, <3>4, <1>21
        <4>   HPre(A, L2) BY <4>1, <4>2, <3>3, <3>4, <2>1 DEF HPre
        <4>. QED OBVIOUS
      <3>6. CASE ~HPre(A, ej.entries)
        <4>1. ej.term \in Nat /\ ej.term = LastTerm(L2) BY <3>2, <3>3, <3>4
        <4>   A[a].term < ej.term BY <4>1, <2>7, <2>8
        <4>. QED BY <4>1, <3>6
      <3>. QED BY <3>5, <3>6
    <2>9. CASE LastTerm(L2) = LastTerm(L1) /\ n2 >= n1
      <3>1. n2 >= 1 /\ LastTerm(L2) = L2[n2].term BY <2>9, <2>1 DEF LastTerm
      <3>2. PICK e1 \in electionHistory : /\ e1.term = L1[n1].term /\ Len(e1.entries) < n1
                                         /\ \A k \in 1..n1 : L1[k] = HVE(e1, k)
        BY <2>1 DEF HEPAt
      <3>3. PICK e2 \in electionHistory : /\ e2.term = L2[n2].term /\ Len(e2.entries) < n2
                                         /\ \A k \in 1..n2 : L2[k] = HVE(e2, k)
        BY <3>1 DEF HEPAt
      <3>4. e1 = e2 BY <3>1, <3>2, <3>3, <2>2, <2>9, <1>29
      <3>   \A k \in 1..n1 : L2[k] = L1[k] BY <3>2, <3>3, <3>4, <2>9
      <3>. QED BY <2>1, <2>9 DEF HPre
    <2>. QED BY <2>8, <2>9
\* step for former lemma LemNoElecAtTerm
<1>44.                   ASSUME HTypeOK, HIElec, NEW i \in Server, state[i] = Candidate,
        NEW Q \in Quorum(InitServer), Q \subseteq votesGranted[i]
  PROVE \A e \in electionHistory : e.term # currentTerm[i]
    <2> USE <1>44
    <2> SUFFICES ASSUME NEW e \in electionHistory, e.term = currentTerm[i] PROVE FALSE
      BY SMTT("r5")
    <2>1. HIElecRec(e) BY DEF HIElec
    <2>2. CASE e.server = i
      BY <2>1, <2>2 DEF HIElecRec
    <2>3. CASE e.server # i
      <3>1. ~ \E QQ \in Quorum(InitServer) : QQ \subseteq HPV(i, e.term) BY <2>1, <2>3 DEF HIElecRec
      <3>2. Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>3. \A v \in Q : HVoteVG(v, i, e.term) BY DEF HVoteVG
      <3>   Q \subseteq HPV(i, e.term) BY <3>2, <3>3 DEF HPV, HVoteRec
      <3>. QED BY <3>1
    <2>. QED BY <2>2, <2>3
\* step for former lemma LemNoLack
<1>45.             ASSUME HTypeOK, HIEL, AxQuorumOK, NEW et \in electionHistory, NEW n \in Nat, n > Len(et.entries),
        NEW Q \in Quorum(InitServer), \A k \in Q : HEv(k, et.term, n)
  PROVE \A e \in electionHistory : e.term > et.term => HPre(HVLog(et, n), e.entries)
    <2> USE <1>45
    <2> DEFINE P(T) == \A e \in electionHistory : (e.term > et.term /\ e.term <= T) => HPre(HVLog(et, n), e.entries)
    <2>0. et.term \in Nat BY <1>24
    <2>1. P(0) BY <2>0, <1>24
    <2>2. ASSUME NEW T \in Nat, P(T) PROVE P(T+1)
      <3> SUFFICES ASSUME NEW e \in electionHistory, e.term > et.term, e.term <= T+1
                   PROVE HPre(HVLog(et, n), e.entries)
        BY SMTT("r5")
      <3>0. e.term \in Nat BY <1>24
      <3>1. CASE e.term <= T BY <3>1, <2>2, SMTT("r5")
      <3>2. CASE e.term = T + 1
        <4>1. PICK Qe \in Quorum(InitServer) : \A v \in Qe : durableState[v].currentTerm >= e.term /\ HELOK(e, v)
          BY DEF HIEL
        <4>2. PICK v \in Q \cap Qe : TRUE BY DEF AxQuorumOK
        <4>3. HEv(v, et.term, n) /\ HELOK(e, v) BY <4>1, <4>2
        <4>   HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1)
          BY <4>3, <2>0, <3>0 DEF HELOK
        <4>   ~HLack(et, n, e.term - 1)
          <5> SUFFICES ASSUME NEW e2 \in electionHistory, et.term < e2.term, e2.term <= e.term - 1,
                              ~HPre(HVLog(et, n), e2.entries)
                       PROVE FALSE
            BY DEF HLack
          <5>   e2.term \in Nat BY <1>24
          <5>. QED BY <3>0, <3>2, <2>2
        <4>. QED OBVIOUS
      <3>. QED BY <3>0, <3>1, <3>2
    <2>   \A T \in Nat : P(T) BY <2>1, <2>2, NatInduction, Isa
    <2>. QED BY <1>24
\* step for former lemma LemGI
<1>46.         GivenInvariant <=>
      /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
      /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
    BY DEF GivenInvariant, HInvA, HInvB, HInvC
\* step for former lemma LemGIp
<1>47.          GivenInvariant' <=>
      /\ HTypeOK' /\ HIDur' /\ HIRole' /\ HIPend' /\ HIMsg' /\ HIUnique' /\ HIElec'
      /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HIBMsg' /\ HIBMax'
      /\ HICH' /\ HIK' /\ HIKD' /\ HIEL' /\ HIVG' /\ HIRQ' /\ HIC2' /\ HILC' /\ HICov'
      /\ HIC4' /\ HIAEC' /\ HIHb' /\ HIQC' /\ HIAck' /\ HIDL'
    BY DEF GivenInvariant, HInvA, HInvB, HInvC
\* step for former lemma LemFrEH
<1>48.           ASSUME electionHistory' = electionHistory
  PROVE /\ \A L, T, t, n : HKP(L, T, t, n)' <=> HKP(L, T, t, n)
        /\ \A et, n, T : HLack(et, n, T)' <=> HLack(et, n, T)
        /\ \A L, n : HEPAt(L, n)' <=> HEPAt(L, n)
        /\ \A L : HEP(L)' <=> HEP(L)
        /\ \A m : HAEShaped(m)' <=> HAEShaped(m)
    BY <1>48 DEF HKP, HLack, HEPAt, HEP, HAEShaped
\* step for former lemma LemElecPres
<1>49.               ASSUME HTypeOK, HIElec, HIDur, currentTerm' \in [Server -> Nat],
    durableState' \in [Server -> HDurSet],
    electionHistory' = electionHistory,
    \A s \in Server : durableState'[s].currentTerm >= durableState[s].currentTerm,
    \A s \in Server : state'[s] = Candidate =>
        (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])),
    \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t),
    \A s \in Server : state'[s] = Leader => (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
  PROVE HIElec'
    <2> USE <1>49
    <2>   \A e \in electionHistory' : HIElecRec(e)'
      <3> SUFFICES ASSUME NEW e \in electionHistory' PROVE HIElecRec(e)'
        BY SMTT("r5")
      <3>1. e \in electionHistory /\ HIElecRec(e) BY DEF HIElec
      <3>2. e.server \in Server /\ e.term \in Nat BY <3>1, <1>24
      <3>3. durableState[e.server].currentTerm \in Nat /\ durableState'[e.server].currentTerm \in Nat
        BY <3>2 DEF HTypeOK, HDurSet
      <3>   durableState'[e.server].currentTerm >= e.term BY <3>1, <3>2, <3>3 DEF HIElecRec
      <3>   state'[e.server] = Candidate => currentTerm'[e.server] > e.term
        BY <3>1, <3>2, <3>3 DEF HIElecRec, HIDur, HTypeOK
      <3>   \E Q \in Quorum(InitServer) : \A v \in Q : durableState'[v].currentTerm >= e.term
        <4>1. PICK Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term
          BY <3>1 DEF HIElecRec
        <4>2. Q \subseteq Server BY InitServerSubset DEF Quorum
        <4>   \A v \in Q : durableState'[v].currentTerm >= e.term
          BY <4>1, <4>2, <3>2 DEF HTypeOK, HDurSet
        <4>. QED OBVIOUS
      <3>   \A c \in Server \ {e.server} : ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, e.term)'
        BY <3>1, <3>2 DEF HIElecRec
      <3>. QED BY DEF HIElecRec
    <2>   \A e1, e2 \in electionHistory' : e1.term = e2.term => e1 = e2 BY DEF HIElec
    <2>   \A i \in Server : state'[i] = Leader =>
            \E e \in electionHistory' : e.server = i /\ e.term = currentTerm'[i]
      BY DEF HIElec
    <2>. QED BY DEF HIElec
\* step for former lemma LemFrameShrink
<1>50.                  ASSUME GivenInvariant,
    IsABag(messages'), DOMAIN messages' \subseteq DOMAIN messages,
    IsABag(pendingMessages'), DOMAIN pendingMessages' \subseteq DOMAIN pendingMessages,
    currentTerm' = currentTerm, state' = state, votedFor' = votedFor, log' = log,
    commitIndex' = commitIndex, votesResponded' = votesResponded, votesGranted' = votesGranted,
    matchIndex' = matchIndex, config' = config, durableState' = durableState,
    commitHistory' = commitHistory, electionHistory' = electionHistory
  PROVE GivenInvariant'
    <2> USE <1>50
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>a. /\ \A L, T, t, n : HKP(L, T, t, n)' <=> HKP(L, T, t, n)
          /\ \A et, n, T : HLack(et, n, T)' <=> HLack(et, n, T)
          /\ \A L, n : HEPAt(L, n)' <=> HEPAt(L, n)
          /\ \A L : HEP(L)' <=> HEP(L)
          /\ \A m : HAEShaped(m)' <=> HAEShaped(m)
      BY <1>48
    <2>b. \A v, c, t : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v, c, t : HCanVote(v, c, t)' <=> HCanVote(v, c, t)
      BY DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv
    <2>e. \A v, c : HHolds(v, c)' => HHolds(v, c)
      BY DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b, <2>c DEF HPV
    <2>1. HTypeOK' BY <2>0 DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>0 DEF HIDur, HIRole, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HDV
    <2>   HIPend' /\ HIMsg' BY <2>0 DEF HIPend, HIMsg, HDV, HVV
    <2>   HIUnique' BY <2>0, <2>b DEF HIUnique
    <2>   HIElec'
      <3>1. currentTerm' \in [Server -> Nat] /\ durableState' \in [Server -> HDurSet] BY <2>0 DEF HTypeOK
      <3>   \A s \in Server : durableState'[s].currentTerm >= durableState[s].currentTerm BY <3>1 DEF HDurSet
      <3>. QED BY <2>0, <2>f, <3>1, <1>49
    <2>   HIBEP' /\ HIBMsg' /\ HIBMax' BY <2>0, <2>a DEF HIBEP, HIBMsg, HIBMax, HAllLogs
    <2>   HIK' /\ HIKD' BY <2>0, <2>a, <2>d DEF HIK, HIKD
    <2>   HIEL' BY <2>0, <2>a, <2>d DEF HIEL, HELOK
    <2>   HIVG' BY <2>0, <2>a, <2>d, <2>e DEF HIVG
    <2>    HIRQ' /\ HIAEC' /\ HIHb' /\ HIAck' BY <2>0 DEF HIRQ, HIAEC, HIHb, HIAck
    <2>    HIQC' BY <2>0, <2>e DEF HIQC, HQCOK
    <2>    HIDL' BY <2>0 DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>1, <1>47
\* step for former lemma LemRENoChange
<1>51.                 ASSUME RecordEvents, commitIndex \in [Server -> Nat], commitIndex' \in [Server -> Nat],
        \A s \in Server : commitIndex'[s] <= commitIndex[s],
        \A s \in Server : state'[s] = Leader => state[s] = Leader
  PROVE commitHistory' = commitHistory /\ electionHistory' = electionHistory
    <2> USE <1>51
    <2>1. {i \in Server : commitIndex'[i] > commitIndex[i]} = {} OBVIOUS
    <2>2. {i \in Server : state[i] # Leader /\ state'[i] = Leader} = {} OBVIOUS
    <2>3. commitHistory' = commitHistory \cup {[server |-> s, term |-> currentTerm'[s],
             entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {i \in Server : commitIndex'[i] > commitIndex[i]}}
      BY DEF RecordEvents
    <2>4. electionHistory' = electionHistory \cup {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] :
              s \in {i \in Server : state[i] # Leader /\ state'[i] = Leader}}
      BY DEF RecordEvents
    <2>   commitHistory' = commitHistory BY <2>1, <2>3, Zenon
    <2>   electionHistory' = electionHistory BY <2>2, <2>4, Zenon
    <2>. QED OBVIOUS
\* step for former lemma LemActDrop
<1>52.              ASSUME AxBagDiffOK, GivenInvariant, NEW m, DropMessage(m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>52
    <2>1. HTypeOK BY <1>46
    <2>2. IsABag(messages) /\ commitIndex \in [Server -> Nat] BY <2>1 DEF HTypeOK, HBagOK
    <2>3. IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
      BY <2>2, <1>12 DEF DropMessage, Discard, DiscardDirect
    <2>4. UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY DEF DropMessage, serverVars, candidateVars, leaderVars, logVars, configVars
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory BY <2>2, <2>4, <1>51
    <2>. QED BY <2>1, <2>3, <2>4, <1>50 DEF HTypeOK, HBagOK
\* step for former lemma LemActDup
<1>53.             ASSUME GivenInvariant, NEW m \in DOMAIN messages, DuplicateMessage(m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>53
    <2>1. HTypeOK BY <1>46
    <2>2. IsABag(messages) /\ commitIndex \in [Server -> Nat] BY <2>1 DEF HTypeOK, HBagOK
    <2>3. IsABag(messages') /\ DOMAIN messages' = DOMAIN messages \cup {m}
      BY <2>2, <1>10 DEF DuplicateMessage
    <2>4. UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY DEF DuplicateMessage, serverVars, candidateVars, leaderVars, logVars, configVars
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory BY <2>2, <2>4, <1>51
    <2>. QED BY <2>1, <2>3, <2>4, <1>50 DEF HTypeOK, HBagOK
\* step for former lemma LemActDropStale
<1>54.                   ASSUME AxBagDiffOK, GivenInvariant, NEW i, NEW j, NEW m, DropStaleResponse(i, j, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>54
    <2>1. HTypeOK BY <1>46
    <2>2. IsABag(messages) /\ commitIndex \in [Server -> Nat] BY <2>1 DEF HTypeOK, HBagOK
    <2>3. IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
      BY <2>2, <1>12 DEF DropStaleResponse, Discard, DiscardDirect
    <2>4. UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY DEF DropStaleResponse, serverVars, candidateVars, leaderVars, logVars, configVars
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory BY <2>2, <2>4, <1>51
    <2>. QED BY <2>1, <2>3, <2>4, <1>50 DEF HTypeOK, HBagOK
\* step for former lemma LemToFollower
<1>55.                 ASSUME GivenInvariant, NEW i \in Server, state[i] \in {Leader, Candidate},
    state' = [state EXCEPT ![i] = Follower],
    messages' = messages, pendingMessages' = pendingMessages,
    currentTerm' = currentTerm, votedFor' = votedFor, log' = log,
    commitIndex' = commitIndex, votesResponded' = votesResponded, votesGranted' = votesGranted,
    matchIndex' = matchIndex, config' = config, durableState' = durableState,
    commitHistory' = commitHistory, electionHistory' = electionHistory
  PROVE GivenInvariant'
    <2> USE <1>55
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>s. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ \A s \in Server : state'[s] = Leader => state[s] = Leader
          /\ \A s \in Server : state'[s] = Candidate => state[s] = Candidate
          /\ \A s \in Server : state'[s] # Follower => state'[s] = state[s]
      BY <2>0, DistinctRoles DEF HTypeOK
    <2>a. /\ \A L, T, t, n : HKP(L, T, t, n)' <=> HKP(L, T, t, n)
          /\ \A et, n, T : HLack(et, n, T)' <=> HLack(et, n, T)
          /\ \A L, n : HEPAt(L, n)' <=> HEPAt(L, n)
          /\ \A L : HEP(L)' <=> HEP(L)
          /\ \A m : HAEShaped(m)' <=> HAEShaped(m)
      BY <1>48
    <2>b. \A v, t : \A c \in Server : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY <2>0, <2>s, DistinctRoles DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
    <2>c. \A v, c, t : HCanVote(v, c, t)' <=> HCanVote(v, c, t)
      BY DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY <2>s DEF HEv, HSentEv, HMIEv
    <2>e. \A v : \A c \in Server : HHolds(v, c)' => HHolds(v, c)
      BY <2>s, DistinctRoles DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b, <2>c DEF HPV
    <2>1. HTypeOK' BY <2>0, <2>s DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIBEH' /\ HIBTerm' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>0 DEF HIDur, HIBEH, HIBTerm, HICH, HIC2, HILC, HICov, HIC4, HCommitOK
    <2>    HIRole' /\ HIBCand' /\ HIBLeader'
      BY <2>0, <2>s, DistinctRoles DEF HIRole, HIBCand, HIBLeader, HDV
    <2>   HIPend' /\ HIMsg' BY <2>0 DEF HIPend, HIMsg, HDV, HVV
    <2>   HIUnique' BY <2>0, <2>b DEF HIUnique
    <2>   HIElec'
      <3>1. currentTerm' \in [Server -> Nat] /\ durableState' \in [Server -> HDurSet] BY <2>0 DEF HTypeOK
      <3>   \A s \in Server : durableState'[s].currentTerm >= durableState[s].currentTerm BY <3>1 DEF HDurSet
      <3>. QED BY <2>0, <2>f, <2>s, <3>1, <1>49
    <2>   HIBEP' /\ HIBMsg' BY <2>0, <2>a DEF HIBEP, HIBMsg, HAllLogs
    <2>    HIBMax' BY <2>0, <2>a, <2>s DEF HIBMax, HAllLogs
    <2>   HIK' /\ HIKD' BY <2>0, <2>a, <2>d DEF HIK, HIKD
    <2>   HIEL' BY <2>0, <2>a, <2>d DEF HIEL, HELOK
    <2>   HIVG' BY <2>0, <2>a, <2>d, <2>e DEF HIVG
    <2>    HIRQ'
      <3>   \A m \in DOMAIN messages \cup DOMAIN pendingMessages : m.msource \in Server BY <2>0, <1>28, <1>27
      <3>. QED BY <2>0, <2>s DEF HIRQ
    <2>     HIAEC' /\ HIHb' /\ HIAck' BY <2>0 DEF HIAEC, HIHb, HIAck
    <2>    HIQC' BY <2>0, <2>e DEF HIQC, HQCOK
    <2>    HIDL' BY <2>0, <2>s DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>1, <1>47
\* step for former lemma LemActStepDown
<1>56.                  ASSUME GivenInvariant, NEW i \in Server, StepDownToFollower(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>56
    <2>1. HTypeOK BY <1>46
    <2>2. /\ state[i] \in {Leader, Candidate} /\ state' = [state EXCEPT ![i] = Follower]
          /\ currentTerm' = currentTerm /\ votedFor' = votedFor
          /\ UNCHANGED <<messages, pendingMessages, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>1 DEF StepDownToFollower, BecomeFollowerOfTerm, messageVars, candidateVars, leaderVars, logVars, configVars, HTypeOK
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>   \A s \in Server : state'[s] = Leader => state[s] = Leader BY <2>1, <2>2, DistinctRoles DEF HTypeOK
      <3>. QED BY <2>1, <2>2, <1>51 DEF HTypeOK
    <2>. QED BY <2>2, <1>55
\* step for former lemma LemActRTF
<1>57.             ASSUME GivenInvariant, NEW m, ReturnToFollowerState(m.mdest, m),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents, m.mdest \in Server
  PROVE GivenInvariant'
    <2> USE <1>57
    <2> DEFINE i == m.mdest
    <2>1. HTypeOK BY <1>46
    <2>2. /\ state[i] = Candidate /\ state' = [state EXCEPT ![i] = Follower]
          /\ currentTerm' = currentTerm /\ votedFor' = votedFor
          /\ UNCHANGED <<messages, pendingMessages, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY DEF ReturnToFollowerState, messageVars, candidateVars, leaderVars, logVars, configVars, i
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>   \A s \in Server : state'[s] = Leader => state[s] = Leader BY <2>1, <2>2, DistinctRoles DEF HTypeOK
      <3>. QED BY <2>1, <2>2, <1>51 DEF HTypeOK
    <2>. QED BY <2>2, <1>55
\* step for former lemma LemHKPMono
<1>58.              ASSUME HTypeOK, NEW L, NEW T \in Nat, NEW T2 \in Nat, T <= T2, NEW t, NEW n, HKP(L, T, t, n)
  PROVE HKP(L, T2, t, n)
    <2> USE <1>58
    <2>   \A e \in electionHistory : e.term \in Nat BY <1>24
    <2>. QED BY DEF HKP, HLack
\* step for former lemma LemConfig
<1>59.             ASSUME HTypeOK, NEW i \in Server
  PROVE GetConfig(i) = InitServer /\ GetLearners(i) = {}
    BY <1>59 DEF HTypeOK, GetConfig, GetJointConfig, GetLearners, HCfg
\* step for former lemma LemTypes
<1>60.            ASSUME HTypeOK PROVE
  /\ currentTerm \in [Server -> Nat]
  /\ state \in [Server -> {Follower, Candidate, Leader}]
  /\ votedFor \in [Server -> Server \cup {Nil}]
  /\ log \in [Server -> Seq(HEntSet)]
  /\ commitIndex \in [Server -> Nat]
  /\ votesGranted \in [Server -> SUBSET InitServer]
  /\ matchIndex \in [Server -> [Server -> Nat]]
  /\ durableState \in [Server -> HDurSet]
  /\ IsABag(messages) /\ IsABag(pendingMessages)
  /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
  /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                       /\ durableState[s].votedFor \in Server \cup {Nil}
                       /\ durableState[s].log \in Nat
                       /\ durableState[s].logEntries \in Seq(HEntSet)
                       /\ durableState[s].commitIndex \in Nat
                       /\ durableState[s].config = HCfg
                       /\ Len(log[s]) \in Nat
                       /\ Len(durableState[s].logEntries) \in Nat
                       /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                       /\ \A k \in 1..Len(durableState[s].logEntries) :
                             durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
    <2> USE <1>60
    <2>1. \A s \in Server : log[s] \in Seq(HEntSet) /\ durableState[s] \in HDurSet BY DEF HTypeOK
    <2>2. \A s \in Server : durableState[s].logEntries \in Seq(HEntSet) BY <2>1 DEF HDurSet
    <2>   \A s \in Server : /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                           /\ \A k \in 1..Len(durableState[s].logEntries) :
                                durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
                           /\ Len(log[s]) \in Nat /\ Len(durableState[s].logEntries) \in Nat
      BY <2>1, <2>2, <1>9
    <2>. QED BY <2>1, <2>2, SMTT("r20") DEF HTypeOK, HBagOK, HDurSet
\* step for former lemma LemActTimeout
<1>61.                 ASSUME GivenInvariant, NEW i \in Server, Timeout(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>61
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] \in {Follower, Candidate} /\ i \in InitServer
          /\ state' = [state EXCEPT ![i] = Candidate]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
          /\ votedFor' = [votedFor EXCEPT ![i] = i]
          /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
          /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
          /\ UNCHANGED <<messages, pendingMessages, matchIndex, log, commitIndex, config, durableState>>
      BY <2>0, <1>59 DEF Timeout, messageVars, leaderVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>s. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ currentTerm' \in [Server -> Nat]
          /\ \A s \in Server : state'[s] = Leader <=> state[s] = Leader
          /\ \A s \in Server : state'[s] = Leader => s # i
          /\ \A s \in Server \ {i} : state'[s] = state[s] /\ currentTerm'[s] = currentTerm[s]
                                      /\ votedFor'[s] = votedFor[s] /\ votesGranted'[s] = votesGranted[s]
          /\ state'[i] = Candidate /\ currentTerm'[i] = currentTerm[i] + 1 /\ votedFor'[i] = i /\ votesGranted'[i] = {}
          /\ \A s \in Server : currentTerm'[s] >= currentTerm[s]
      BY <2>tl, DistinctRoles
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>   commitIndex' \in [Server -> Nat] /\ \A s \in Server : commitIndex'[s] <= commitIndex[s] BY <2>t
      <3>   \A s \in Server : state'[s] = Leader => state[s] = Leader BY <2>s
      <3>. QED BY <1>51
    <2>a. /\ \A L, T, t, n : HKP(L, T, t, n)' <=> HKP(L, T, t, n)
          /\ \A et, n, T : HLack(et, n, T)' <=> HLack(et, n, T)
          /\ \A L, n : HEPAt(L, n)' <=> HEPAt(L, n)
          /\ \A L : HEP(L)' <=> HEP(L)
          /\ \A m : HAEShaped(m)' <=> HAEShaped(m)
      BY <2>h, <1>48
    <2>m. \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
            m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat /\ m.mterm <= currentTerm[m.msource]
            /\ (HGranted(m) => m.mterm <= currentTerm[m.mdest])
      BY <2>t, <1>28, <1>27, <1>33, <1>34
    <2> USE <2>s, <2>h
    <2>b. \A v, t : \A c \in Server : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v \in Server, c \in Server, t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
      BY <2>t, NilNotServer DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' <=> HEv(v, t, n)) /\ (HSentEv(v, t, n)' <=> HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv
    <2>e. \A v : \A c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
      <3> SUFFICES ASSUME NEW v, NEW c \in Server, HHolds(v, c)' PROVE HHolds(v, c) /\ c # i
        OBVIOUS
      <3>   c # i
        <4> SUFFICES ASSUME c = i PROVE FALSE OBVIOUS
        <4>1. PICK m \in DOMAIN messages \cup DOMAIN pendingMessages :
                 HGranted(m) /\ m.msource = v /\ m.mdest = i /\ m.mterm = currentTerm[i] + 1
          BY DEF HHolds
        <4>. QED BY <4>1, <2>m, <2>t
      <3>. QED BY DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b, <2>c DEF HPV
    <2>2. HTypeOK'
      <3>   votedFor' \in [Server -> Server \cup {Nil}] /\ votesResponded' \in [Server -> SUBSET Server]
            /\ votesGranted' \in [Server -> SUBSET InitServer]
        BY <2>tl
      <3>. QED BY DEF HTypeOK, HBagOK
    <2>   HIDur' BY <2>t DEF HIDur
    <2>   HIRole'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE (/\ state[s] \in {Candidate, Leader} => (s \in InitServer /\ votedFor[s] = s)
                          /\ (state[s] = Candidate /\ durableState[s].currentTerm = currentTerm[s])
                                => (durableState[s].logEntries = log[s] /\ durableState[s].votedFor = s)
                          /\ (state[s] \in {Candidate, Leader} /\ votesGranted[s] # {})
                                => durableState[s].currentTerm = currentTerm[s]
                          /\ state[s] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[s]
                          /\ state[s] \in {Candidate, Leader} =>
                                \A v \in votesGranted[s] : HDV(v, s, currentTerm[s]))'
        BY DEF HIRole
      <3>2. CASE s = i
        BY <3>2, <2>t, DistinctRoles DEF HDV, HIDur
      <3>3. CASE s # i
        BY <3>3 DEF HIRole, HDV
      <3>. QED BY <3>2, <3>3
    <2>   HIPend'
      <3>   \A v \in Server, c \in Server, t \in Nat : HVV(v, c, t) => HVV(v, c, t)'
        BY <2>t DEF HVV
      <3> SUFFICES ASSUME NEW m \in DOMAIN pendingMessages'
                   PROVE (/\ durableState[m.msource].currentTerm <= m.mterm
                          /\ m.mterm <= currentTerm[m.msource]
                          /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
                          /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)
                          /\ (HGranted(m) /\ m.msource # m.mdest) =>
                                durableState[m.mdest].currentTerm >= m.mterm)'
        BY DEF HIPend
      <3>   /\ durableState[m.msource].currentTerm <= m.mterm
            /\ m.mterm <= currentTerm[m.msource]
            /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
            /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)
            /\ (HGranted(m) /\ m.msource # m.mdest) => durableState[m.mdest].currentTerm >= m.mterm
        BY DEF HIPend
      <3>. QED BY <2>m, <2>t
    <2>   HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBMsg' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIAEC' /\ HIHb' /\ HIAck'
      BY <2>a DEF HIMsg, HDV, HIBEP, HIBEH, HIBMsg, HAllLogs, HICH, HIC2, HILC, HICov, HIAEC, HIHb, HIAck
    <2>   HIUnique' BY <2>b DEF HIUnique
    <2>   HIElec'
      <3>   \A s \in Server : state'[s] = Candidate =>
               (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]))
        BY <2>t
      <3>. QED BY <2>f, <2>t, <1>49 DEF HDurSet
    <2>   HIBTerm' /\ HIBCand' BY <2>t DEF HIBTerm, HIBCand
    <2>    HIBLeader' /\ HIBMax' BY <2>a DEF HIBLeader, HIBMax, HAllLogs
    <2>    HIC4'
      <3>   \A c \in commitHistory : c.term \in Nat BY <1>25
      <3>. QED BY <2>t DEF HIC4, HCommitOK
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>2. t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
        BY <2>d DEF HIK
      <3>   HKP(log[v], currentTerm'[v], t, n)
        BY <3>2, <2>t, <1>58
      <3>. QED BY <3>2, <2>a, <2>t
    <2>    HIKD' /\ HIEL' BY <2>a, <2>d DEF HIKD, HIEL, HELOK
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) /\ c # i BY <2>e
      <3>   \A et \in electionHistory, n \in Nat :
                (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                   (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c]))
        BY <3>1 DEF HIVG
      <3>. QED BY <3>1, <2>a, <2>d
    <2>    HIRQ' BY <2>m, <2>t DEF HIRQ
    <2>    HIQC' BY <2>e DEF HIQC, HQCOK
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemActUpdateTerm
<1>62.                    ASSUME GivenInvariant, NEW m \in DOMAIN messages,
        UpdateTerm(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>62
    <2> DEFINE i == m.mdest
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ m.mterm \in Nat /\ m.mterm > currentTerm[i]
          /\ state' = [state EXCEPT ![i] = Follower]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
          /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
          /\ UNCHANGED <<messages, pendingMessages, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>m, <2>tl DEF UpdateTerm, BecomeFollowerOfTerm, messageVars, candidateVars, leaderVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>s. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ currentTerm' \in [Server -> Nat]
          /\ \A s \in Server : state'[s] = Leader => state[s] = Leader /\ s # i
          /\ \A s \in Server : state'[s] = Candidate => state[s] = Candidate /\ s # i
          /\ \A s \in Server \ {i} : state'[s] = state[s] /\ currentTerm'[s] = currentTerm[s]
                                      /\ votedFor'[s] = votedFor[s]
          /\ state'[i] = Follower /\ currentTerm'[i] = m.mterm /\ votedFor'[i] = Nil
          /\ \A s \in Server : currentTerm'[s] >= currentTerm[s]
      BY <2>tl, DistinctRoles
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>   commitIndex' \in [Server -> Nat] /\ \A s \in Server : commitIndex'[s] <= commitIndex[s] BY <2>tl
      <3>   \A s \in Server : state'[s] = Leader => state[s] = Leader BY <2>s
      <3>. QED BY <1>51
    <2>a. /\ \A L, T, t, n : HKP(L, T, t, n)' <=> HKP(L, T, t, n)
          /\ \A et, n, T : HLack(et, n, T)' <=> HLack(et, n, T)
          /\ \A L, n : HEPAt(L, n)' <=> HEPAt(L, n)
          /\ \A L : HEP(L)' <=> HEP(L)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>s, <2>h
    <2>b. \A v, t : \A c \in Server : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v \in Server, c \in Server, t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
      BY <2>t, NilNotServer DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv
    <2>e. \A v : \A c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
      BY DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b, <2>c DEF HPV
    <2>2. HTypeOK'
      <3>   votedFor' \in [Server -> Server \cup {Nil}] BY <2>tl
      <3>. QED BY DEF HTypeOK, HBagOK
    <2>   HIDur' BY <2>t DEF HIDur
    <2>   HIRole' BY DEF HIRole, HDV
    <2>   HIPend'
      <3>   \A v \in Server, c \in Server, t \in Nat : HVV(v, c, t) => HVV(v, c, t)'
        <4> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HVV(v, c, t)
                     PROVE HVV(v, c, t)'
          OBVIOUS
        <4>1. CASE v = i
          <5>   currentTerm[i] \in Nat /\ currentTerm[i] >= t BY <4>1, <2>tl DEF HVV
          <5>   currentTerm'[i] = m.mterm /\ m.mterm > currentTerm[i] OBVIOUS
          <5>. QED BY <4>1 DEF HVV
        <4>2. CASE v # i
          <5>   currentTerm'[v] = currentTerm[v] /\ votedFor'[v] = votedFor[v] BY <4>2
          <5>. QED BY DEF HVV
        <4>. QED BY <4>1, <4>2
      <3> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                   PROVE (/\ durableState[mm.msource].currentTerm <= mm.mterm
                          /\ mm.mterm <= currentTerm[mm.msource]
                          /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                          /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
                          /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                durableState[mm.mdest].currentTerm >= mm.mterm)'
        BY DEF HIPend
      <3>   /\ durableState[mm.msource].currentTerm <= mm.mterm
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
            /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
            /\ (HGranted(mm) /\ mm.msource # mm.mdest) => durableState[mm.mdest].currentTerm >= mm.mterm
        BY DEF HIPend
      <3>. QED BY <2>m, <2>t
    <2>   HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBMsg' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIAEC' /\ HIHb' /\ HIAck'
      BY <2>a DEF HIMsg, HDV, HIBEP, HIBEH, HIBMsg, HAllLogs, HICH, HIC2, HILC, HICov, HIAEC, HIHb, HIAck
    <2>   HIUnique' BY <2>b DEF HIUnique
    <2>   HIElec'
      <3>   \A s \in Server : state'[s] = Candidate =>
               (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]))
        OBVIOUS
      <3>   \A s \in Server : state'[s] = Leader => (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        OBVIOUS
      <3>. QED BY <2>f, <2>t, <1>49 DEF HDurSet
    <2>   HIBTerm' /\ HIBCand' BY <2>t DEF HIBTerm, HIBCand
    <2>    HIBLeader' /\ HIBMax' BY <2>a DEF HIBLeader, HIBMax, HAllLogs
    <2>    HIC4'
      <3>   \A c \in commitHistory : c.term \in Nat BY <1>25
      <3>. QED BY <2>t DEF HIC4, HCommitOK
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>2. t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
        BY <2>d DEF HIK
      <3>   HKP(log[v], currentTerm'[v], t, n)
        BY <3>2, <2>t, <1>58
      <3>. QED BY <3>2, <2>a, <2>t
    <2>    HIKD' /\ HIEL' BY <2>a, <2>d DEF HIKD, HIEL, HELOK
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) /\ c # i BY <2>e
      <3>   \A et \in electionHistory, n \in Nat :
                (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                   (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c]))
        BY <3>1 DEF HIVG
      <3>. QED BY <3>1, <2>a, <2>d
    <2>    HIRQ' BY <2>m, <2>t DEF HIRQ
    <2>    HIQC' BY <2>e DEF HIQC, HQCOK
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemElecPresSimple
<1>63.                     ASSUME HTypeOK, HIElec, HIDur,
    state' = state, currentTerm' = currentTerm, durableState' = durableState, electionHistory' = electionHistory,
    \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
  PROVE HIElec'
    <2> USE <1>63
    <2>1. currentTerm' \in [Server -> Nat] /\ durableState' \in [Server -> HDurSet] BY DEF HTypeOK
    <2>   \A s \in Server : durableState'[s].currentTerm >= durableState[s].currentTerm BY <2>1 DEF HDurSet
    <2>   \A s \in Server : state'[s] = Candidate =>
              (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]))
      BY <2>1
    <2>   \A s \in Server : state'[s] = Leader => (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
      OBVIOUS
    <2>. QED BY <2>1, <1>49
\* step for former lemma LemActHandleRVResp
<1>64.                      ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages,
        m.mtype = RequestVoteResponse, HandleRequestVoteResponse(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>64
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ j \in Server /\ j \in InitServer /\ m.mterm = currentTerm[i]
          /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ votesResponded' = [votesResponded EXCEPT ![i] = votesResponded[i] \cup {j}]
          /\ \/ HGranted(m) /\ votesGranted' = [votesGranted EXCEPT ![i] = votesGranted[i] \cup {j}]
             \/ votesGranted' = votesGranted
          /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, matchIndex, log, commitIndex, config, durableState>>
      <3>   m \in HRVResp BY <2>m, <1>27
      <3>   IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
        BY <2>t, <1>12 DEF HandleRequestVoteResponse, Discard, DiscardDirect
      <3>. QED BY <2>m DEF HandleRequestVoteResponse, HGranted, HRVResp, serverVars, leaderVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>vg. /\ votesGranted' \in [Server -> SUBSET InitServer]
           /\ \A s \in Server, v \in Server : v \in votesGranted'[s] =>
                 (v \in votesGranted[s] \/ (s = i /\ v = j /\ HGranted(m)))
      BY <2>tl
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>b. \A v, t : \A c \in Server : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY <2>vg, <2>tl DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv
    <2>e. \A v : \A c \in Server : HHolds(v, c)' => HHolds(v, c)
      BY <2>vg, <2>tl DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b DEF HPV, HCanVote
    <2>2. HTypeOK'
      <3>   votesResponded' \in [Server -> SUBSET Server] BY <2>tl
      <3>. QED BY <2>vg DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIRole'
      <3>   HGranted(m) => (durableState[i].currentTerm = currentTerm[i] /\ HDV(j, i, currentTerm[i]))
        BY <2>t DEF HIMsg, HIDur
      <3>. QED BY <2>vg DEF HIRole, HDV
    <2>   HIPend' /\ HIMsg' BY DEF HIPend, HVV, HIMsg, HDV
    <2>   HIUnique' BY <2>b DEF HIUnique
    <2>   HIElec' BY <2>f, <1>63
    <2>   HIBMsg' /\ HIBMax' BY <2>a DEF HIBMsg, HIBMax, HAllLogs
    <2>   HIRQ' /\ HIAEC' /\ HIHb' /\ HIAck' BY DEF HIRQ, HIAEC, HIHb, HIAck
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>    HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d DEF HIK, HIKD, HIEL, HELOK
    <2>    HIVG' BY <2>a, <2>d, <2>e DEF HIVG
    <2>    HIQC' BY <2>e DEF HIQC, HQCOK
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemActHandleAEResp
<1>65.                      ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages,
        m.mtype = AppendEntriesResponse, HandleAppendEntriesResponse(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>65
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ j \in Server /\ m.mterm = currentTerm[i]
          /\ m \in HAEResp
          /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ \/ m.msuccess = TRUE /\ matchIndex' = [matchIndex EXCEPT ![i][j] = Max({matchIndex[i][j], m.mmatchIndex})]
             \/ matchIndex' = matchIndex
          /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, log, commitIndex, config, durableState>>
      <3>   m \in HAEResp BY <2>m, <1>27
      <3>   IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
        BY <2>t, <1>12 DEF HandleAppendEntriesResponse, Discard, DiscardDirect
      <3>. QED BY <2>m DEF HandleAppendEntriesResponse, HAEResp, serverVars, leaderVars, candidateVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>mi. /\ matchIndex' \in [Server -> [Server -> Nat]]
           /\ \A l \in Server, k \in Server, n \in Nat : matchIndex'[l][k] >= n =>
                 (matchIndex[l][k] >= n \/ (l = i /\ k = j /\ m.msuccess = TRUE /\ m.mmatchIndex >= n))
           /\ \A l \in Server, k \in Server : matchIndex'[l][k] = matchIndex[l][k] \/
                 (l = i /\ k = j /\ m.msuccess = TRUE /\ matchIndex'[l][k] = m.mmatchIndex)
      <3>1. m.mmatchIndex \in Nat /\ matchIndex[i][j] \in Nat BY <2>tl DEF HAEResp
      <3>   Max({matchIndex[i][j], m.mmatchIndex}) = IF matchIndex[i][j] >= m.mmatchIndex THEN matchIndex[i][j] ELSE m.mmatchIndex
        BY <3>1, <1>3
      <3>. QED BY <3>1, <2>tl
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>d. \A v \in Server, t \in Nat, n \in Nat : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat
                   PROVE (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
        OBVIOUS
      <3>   HMIEv(v, t, n)' => HSentEv(v, t, n)
        <4> SUFFICES ASSUME HMIEv(v, t, n)' PROVE HSentEv(v, t, n) OBVIOUS
        <4>1. PICK l \in Server : state[l] = Leader /\ currentTerm[l] = t /\ matchIndex'[l][v] >= n
          BY DEF HMIEv
        <4>2. matchIndex[l][v] >= n \/ (l = i /\ v = j /\ m.msuccess = TRUE /\ m.mmatchIndex >= n)
          BY <4>1, <2>mi
        <4>3. CASE matchIndex[l][v] >= n BY <4>1, <4>3 DEF HSentEv, HMIEv
        <4>4. CASE l = i /\ v = j /\ m.msuccess = TRUE /\ m.mmatchIndex >= n
          <5>   HAckMsg(m, v, t, n) BY <4>1, <4>4 DEF HAckMsg
          <5>. QED BY DEF HSentEv
        <4>. QED BY <4>2, <4>3, <4>4
      <3>. QED BY DEF HEv, HSentEv
    <2>q. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
    <2>2. HTypeOK' BY <2>mi DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' /\ HIMsg' BY DEF HIPend, HVV, HIMsg, HDV
    <2>   HIUnique' /\ HIElec'
      <3>1. \A v, c, t : HVoteRec(v, c, t)' => HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <3>1 DEF HPV, HCanVote
      <3>   HIUnique' BY <3>1 DEF HIUnique
      <3>. QED BY <1>63
    <2>   HIBMsg' /\ HIBMax' BY <2>a DEF HIBMsg, HIBMax, HAllLogs
    <2>   HIRQ' /\ HIAEC' /\ HIHb' /\ HIAck' BY DEF HIRQ, HIAEC, HIHb, HIAck
    <2>   HIDL'
      <3>   (state[i] = Leader /\ m.msuccess = TRUE) => m.mmatchIndex <= HDLen(i) BY DEF HIDL, HIDLAt
      <3>. QED BY <2>mi DEF HIDL, HIDLAt, HDLen
    <2>   HIK' /\ HIKD' BY <2>a, <2>d DEF HIK, HIKD
    <2>    HIEL'
      <3>   \A e \in electionHistory : e.term \in Nat /\ \A et \in electionHistory : et.term \in Nat BY <1>24
      <3>. QED BY <2>a, <2>d, <2>q DEF HIEL, HELOK
    <2>    HIVG' /\ HIQC'
      <3>   \A v, c : HHolds(v, c)' => HHolds(v, c) BY DEF HHolds
      <3>   \A et \in electionHistory : et.term \in Nat BY <1>24
      <3>. QED BY <2>a, <2>d DEF HIVG, HIQC, HQCOK
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemActRVReqSend
<1>66.                   ASSUME GivenInvariant, NEW i \in Server, NEW j \in Server, i # j, RequestVote(i, j), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>66
    <2> DEFINE msg == [mtype |-> RequestVoteRequest, mterm |-> currentTerm[i], mlastLogTerm |-> LastTerm(log[i]),
                       mlastLogIndex |-> Len(log[i]), msource |-> i, mdest |-> j]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Candidate /\ i \in InitServer /\ j \in InitServer
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>0, <2>t, <1>59 DEF RequestVote, Send, SendDirect, HIRole, serverVars, candidateVars, leaderVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>n. /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ msg \in HMsgSet /\ msg.mtype = RequestVoteRequest /\ ~HGranted(msg)
          /\ msg.mtype # AppendEntriesRequest /\ msg.mtype # AppendEntriesResponse
      <3>1. LastTerm(log[i]) \in Nat
        <4>1. CASE log[i] = <<>> BY <4>1 DEF LastTerm
        <4>2. CASE log[i] # <<>>
          <5>   Len(log[i]) \in 1..Len(log[i]) BY <4>2, <2>t
          <5>. QED BY <4>2, <2>t DEF LastTerm
        <4>. QED BY <4>1, <4>2
      <3>   msg \in HRVReq BY <3>1, <2>t DEF HRVReq
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>n
    <2>b. \A v, c, t : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' <=> HEv(v, t, n)) /\ (HSentEv(v, t, n)' <=> HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' <=> HHolds(v, c) BY DEF HHolds
    <2>2. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIMsg, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' BY <2>t DEF HIPend, HVV, HIDur
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>   HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIAck
    <2>   HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>   HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d DEF HIK, HIKD, HIEL, HELOK
    <2>   HIVG' /\ HIQC' BY <2>a, <2>d, <2>e DEF HIVG, HIQC, HQCOK
    <2>    HIRQ' BY DEF HIRQ
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemActRVSelf
<1>67.                ASSUME GivenInvariant, NEW i \in Server, RequestVote(i, i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>67
    <2> DEFINE msg == [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> TRUE,
                       msource |-> i, mdest |-> i]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Candidate /\ i \in InitServer /\ votedFor[i] = i
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>0, <2>t, <1>59 DEF RequestVote, Send, SendDirect, HIRole, serverVars, candidateVars, leaderVars, logVars, configVars
    <2> USE <2>0, <2>1
    <2>n. /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ msg \in HMsgSet /\ msg.mtype = RequestVoteResponse /\ HGranted(msg)
          /\ msg.mtype # AppendEntriesRequest /\ msg.mtype # AppendEntriesResponse /\ msg.mtype # RequestVoteRequest
      <3>   msg \in HRVResp BY <2>t DEF HRVResp
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>n
    <2>b. \A v, c, t : HVoteRec(v, c, t)' <=> (HVoteRec(v, c, t) \/ (v = i /\ c = i /\ t = currentTerm[i]))
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' <=> HEv(v, t, n)) /\ (HSentEv(v, t, n)' <=> HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' <=> (HHolds(v, c) \/ (v = i /\ c = i))
      BY DEF HHolds
    <2>2. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIMsg, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' BY <2>t DEF HIPend, HVV, HIDur
    <2>   HIUnique'
      <3> SUFFICES ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW t \in Nat,
                          HVoteRec(v, c1, t)', HVoteRec(v, c2, t)'
                   PROVE c1 = c2
        BY DEF HIUnique
      <3>1. CASE HVoteRec(v, c1, t) /\ HVoteRec(v, c2, t) BY <3>1 DEF HIUnique
      <3>2. ASSUME NEW cc \in Server, HVoteRec(i, cc, currentTerm[i]) PROVE cc = i
        <4>   HVV(i, cc, currentTerm[i]) BY <3>2, <2>t, <1>32
        <4>. QED BY <2>t DEF HVV
      <3>. QED BY <3>1, <3>2, <2>b
    <2>   HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <1>63
    <2>   HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIAck
    <2>   HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>   HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d DEF HIK, HIKD, HIEL, HELOK
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. CASE HHolds(v, c) BY <3>1, <2>a, <2>d DEF HIVG
      <3>2. CASE v = i /\ c = i
        <4> SUFFICES ASSUME NEW et \in electionHistory, NEW n \in Nat, et.term < currentTerm[i], n > Len(et.entries),
                            HEv(i, et.term, n)
                     PROVE HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i])
          BY <3>2, <2>a, <2>d
        <4>1. et.term \in Nat /\ Len(et.entries) \in Nat BY <1>24
        <4>   HKP(log[i], currentTerm[i], et.term, n) BY <4>1 DEF HIK
        <4>. QED BY DEF HKP
      <3>. QED BY <3>1, <3>2, <2>e
    <2>    HIQC'
      <3>   \A cc \in commitHistory : \A k : HQCOK(cc, k) => HQCOK(cc, k)'
        BY <2>e DEF HQCOK
      <3>. QED BY DEF HIQC
    <2>    HIRQ' BY DEF HIRQ
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemHEPAtPrefix
<1>68.                  ASSUME NEW L, NEW L2, NEW n \in Nat, n >= 1, \A k \in 1..n : L[k] = L2[k]
  PROVE HEPAt(L, n) <=> HEPAt(L2, n)
    BY <1>68 DEF HEPAt
\* step for former lemma LemHKPExt
<1>69.             ASSUME HTypeOK, NEW L \in Seq(HEntSet), NEW L2 \in Seq(HEntSet), HPre(L, L2),
        NEW T, NEW t, NEW n \in Nat, HKP(L, T, t, n)
  PROVE HKP(L2, T, t, n)
    <2> USE <1>69
    <2>   \A et \in electionHistory : HVLog(et, n) \in Seq(HEntSet) BY <1>24, <1>22
    <2>. QED BY <1>14 DEF HKP
\* step for former lemma LemActClientRequest
<1>70.                       ASSUME GivenInvariant, NEW i \in Server, ClientRequest(i, 0), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>70
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Leader
          /\ log' = [log EXCEPT ![i] = Append(log[i], HEnt(currentTerm[i]))]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config, durableState>>
      BY DEF ClientRequest, Replicate, HEnt, messageVars, serverVars, candidateVars, leaderVars, configVars
    <2>U. /\ state[i] = Leader
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config, durableState>>
      BY <2>1
    <2> USE <2>0, <2>U
    <2>2. PICK ei \in electionHistory : /\ ei.server = i /\ ei.term = currentTerm[i]
                                       /\ Len(ei.entries) <= Len(log[i])
                                       /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ei, k)
      BY DEF HIBLeader
    <2>3. /\ HEnt(currentTerm[i]) \in HEntSet /\ HEnt(currentTerm[i]).term = currentTerm[i]
          /\ ei \in HHistSet /\ ei.entries \in Seq(HEntSet) /\ Len(ei.entries) \in Nat
          /\ HVE(ei, Len(log[i]) + 1) = HEnt(currentTerm[i])
          /\ Len(log[i]) \in Nat /\ log[i] \in Seq(HEntSet)
      BY <2>t, <2>2, <1>8, <1>24, <1>21
    <2>4. /\ Append(log[i], HEnt(currentTerm[i])) \in Seq(HEntSet)
          /\ Len(Append(log[i], HEnt(currentTerm[i]))) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : Append(log[i], HEnt(currentTerm[i]))[k] = log[i][k]
          /\ Append(log[i], HEnt(currentTerm[i]))[Len(log[i]) + 1] = HEnt(currentTerm[i])
      BY <2>3, AppendProperties
    <2>L1. /\ log' \in [Server -> Seq(HEntSet)]
           /\ log'[i] = Append(log[i], HEnt(currentTerm[i]))
           /\ \A s \in Server \ {i} : log'[s] = log[s]
      <3>   log \in [Server -> Seq(HEntSet)] BY DEF HTypeOK
      <3>. QED BY <2>1, <2>4
    <2>L. /\ log' \in [Server -> Seq(HEntSet)]
          /\ \A s \in Server \ {i} : log'[s] = log[s]
          /\ log'[i] \in Seq(HEntSet) /\ Len(log'[i]) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : log'[i][k] = log[i][k]
          /\ log'[i][Len(log[i]) + 1] = HEnt(currentTerm[i])
      BY <2>L1, <2>4
    <2>L2. HPre(log[i], log'[i]) BY <2>L, <2>3 DEF HPre
    <2>L3. \A k \in 1..Len(log'[i]) : log'[i][k] = HVE(ei, k)
      <3> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k] = HVE(ei, k) OBVIOUS
      <3>1. CASE k <= Len(log[i]) BY <3>1, <2>L, <2>2, <2>3
      <3>2. CASE k = Len(log[i]) + 1 BY <3>2, <2>L, <2>3
      <3>. QED BY <3>1, <3>2, <2>L, <2>3
    <2>L4. \A s \in Server : Len(log'[s]) >= Len(log[s]) /\ HPre(log[s], log'[s])
      <3>   \A s \in Server \ {i} : HPre(log[s], log'[s]) BY <2>L, <2>t, <1>16
      <3>. QED BY <2>L, <2>L2, <2>3, <2>t
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>5. HTypeOK' BY <2>L DEF HTypeOK, HBagOK
    <2>5b. HIDur' /\ HIPend' /\ HIMsg' /\ HIUnique' BY DEF HIDur, HIPend, HVV, HIMsg, HDV, HIUnique, HVoteRec, HVoteMsg, HVoteVG
    <2>5c. HIBEH' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIAEC' /\ HIHb' /\ HIAck' /\ HIBMsg'
      BY <2>a DEF HIBEH, HICH, HIC2, HILC, HICov, HIAEC, HIHb, HIAck, HIBMsg
    <2>5d. HIKD' BY <2>a DEF HIKD, HSentEv, HMIEv
    <2>c. \A c \in Server : state[c] = Candidate => log'[c] = log[c] BY <2>L, DistinctRoles
    <2>   HIRole' /\ HIBCand' BY <2>c DEF HIRole, HDV, HIBCand
    <2>    HIRQ'
      <3>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages : mm.msource \in Server BY <2>t, <1>28, <1>27
      <3>. QED BY <2>c DEF HIRQ
    <2>   HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY DEF HPV, HVoteRec, HVoteMsg, HVoteVG, HCanVote
      <3>. QED BY <1>63
    <2>   HIBEP'
      <3>   HEP(log'[i])
        <4> SUFFICES ASSUME NEW n \in 1..Len(log'[i]) PROVE HEPAt(log'[i], n) BY DEF HEP
        <4>1. CASE n <= Len(log[i])
          <5>   HEPAt(log[i], n) BY <4>1, <2>t, <2>3, <1>26, <1>39
          <5>   \A k \in 1..n : log[i][k] = log'[i][k] BY <4>1, <2>L, <2>3
          <5>. QED BY <4>1, <2>3, <1>68
        <4>2. CASE n = Len(log[i]) + 1
          BY <4>2, <2>L, <2>L3, <2>2, <2>3 DEF HEPAt
        <4>. QED BY <4>1, <4>2, <2>L, <2>3
      <3>   \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>. QED BY <2>a DEF HIBEP
    <2>   HIBTerm'
      <3>   \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm[i]
        <4> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k].term <= currentTerm[i] OBVIOUS
        <4>1. CASE k <= Len(log[i]) BY <4>1, <2>L, <2>3 DEF HIBTerm
        <4>2. CASE k = Len(log[i]) + 1 BY <4>2, <2>L, <2>3, <2>t
        <4>. QED BY <4>1, <4>2, <2>L, <2>3
      <3>. QED BY <2>L DEF HIBTerm
    <2>    HIBLeader'
      <3>   Len(ei.entries) <= Len(log'[i]) BY <2>2, <2>3, <2>L
      <3>. QED BY <2>L, <2>L3, <2>2 DEF HIBLeader
    <2>    HIBMax'
      <3> SUFFICES ASSUME NEW s \in Server, state[s] = Leader
                   PROVE (/\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log[s])
                          /\ \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
                                (m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[s]) =>
                                   m.mprevLogIndex + Len(m.mentries) <= Len(log[s]))'
        BY DEF HIBMax
      <3>1. Len(log'[s]) >= Len(log[s]) /\ Len(log[s]) \in Nat /\ Len(log'[s]) \in Nat BY <2>L4, <2>t, <2>L
      <3>2. \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>3. ASSUME NEW n \in 1..Len(log'[i]), log'[i][n].term = currentTerm[s] PROVE n <= Len(log'[s])
        <4>1. CASE n <= Len(log[i])
          <5>   log[i] \in HAllLogs BY <2>t, <1>26
          <5>   log[i][n].term = currentTerm[s] BY <4>1, <3>3, <2>L, <2>3
          <5>. QED BY <4>1, <3>1 DEF HIBMax
        <4>2. CASE n = Len(log[i]) + 1
          <5>   s = i BY <4>2, <3>3, <2>L, <2>3, <2>t, <1>30
          <5>. QED BY <4>2, <2>L
        <4>. QED BY <4>1, <4>2, <2>L, <2>3
      <3>   \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log'[s])
        BY <3>1 DEF HIBMax
      <3>   \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
               (m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[s]) => m.mprevLogIndex + Len(m.mentries) <= Len(log'[s])
        <4>   \A m \in DOMAIN messages \cup DOMAIN pendingMessages : m.mtype = AppendEntriesRequest =>
                 m.mprevLogIndex + Len(m.mentries) \in Nat
          BY <2>t, <1>28, <1>27 DEF HAEReq
        <4>. QED BY <3>1 DEF HIBMax
      <3>. QED BY <3>2, <3>3
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. HEv(v, t, n) BY DEF HEv, HSentEv, HMIEv
      <3>2. t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
        BY <3>1 DEF HIK
      <3>   HKP(log'[v], currentTerm[v], t, n) BY <3>2, <2>L4, <2>L, <2>t, <1>69
      <3>. QED BY <3>2, <2>a
    <2>    HIEL' BY <2>a DEF HIEL, HELOK, HEv, HSentEv, HMIEv
    <2>    HIVG' BY <2>c, <2>a DEF HIVG, HHolds, HEv, HSentEv, HMIEv
    <2>    HIC4'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                         /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY DEF HIC4
      <3>1. commitIndex[s] <= Len(log[s]) /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])
            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)
        BY DEF HIC4, HCommitOK
      <3>2. commitIndex[s] \in Nat /\ Len(log[s]) \in Nat /\ Len(log'[s]) \in Nat /\ Len(log'[s]) >= Len(log[s])
        BY <2>tl, <2>t, <2>L4, <2>L
      <3>   \A k \in 1..commitIndex[s] : log'[s][k] = log[s][k] BY <3>1, <3>2, <2>L4 DEF HPre
      <3>. QED BY <3>1, <3>2 DEF HCommitOK
    <2>    HIQC'
      <3>1. \A c \in commitHistory : c.entries \in Seq(HEntSet) BY <1>25
      <3>2. \A c \in commitHistory, s \in Server : HPre(c.entries, log[s]) => HPre(c.entries, log'[s])
        BY <3>1, <2>L4, <2>L, <2>t, <1>14
      <3>   \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)'
        BY <3>2, <2>c DEF HQCOK, HHolds
      <3>. QED BY DEF HIQC
    <2>    HIDL'
      <3>1. HPre(durableState[i].logEntries, log[i]) BY DEF HIDL, HIDLAt
      <3>2. HPre(durableState[i].logEntries, log'[i]) BY <3>1, <2>L2, <2>L, <2>t, <1>14
      <3>3. \A s \in Server \ {i} : log'[s] = log[s] BY <2>L
      <3>4. Len(log'[i]) >= Len(log[i]) BY <2>L, <2>3
      <3> SUFFICES ASSUME NEW l \in Server PROVE HIDLAt(l)' BY DEF HIDL
      <3>5. HIDLAt(l) BY DEF HIDL
      <3>8. \A mm \in DOMAIN pendingMessages : mm.mtype = AppendEntriesResponse => mm.mmatchIndex \in Nat
        BY <2>t, <1>28, <1>27 DEF HAEResp
      <3>6. CASE l = i
        <4>   \A mm \in DOMAIN pendingMessages :
                 (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE /\ mm.mterm = currentTerm[i] /\ mm.mdest = i) =>
                    \/ mm.mmatchIndex <= HDLen(i)
                    \/ mm.msource = i /\ mm.mmatchIndex <= Len(log'[i])
          BY <3>5, <3>6, <3>4, <3>8, <2>3, <2>L DEF HIDLAt
        <4>. QED BY <3>5, <3>6, <3>2 DEF HIDLAt, HDLen
      <3>7. CASE l # i BY <3>5, <3>7, <3>3 DEF HIDLAt, HDLen
      <3>. QED BY <3>6, <3>7
    <2>. QED BY <2>5, <2>5b, <2>5c, <2>5d, <1>47
\* step for former lemma LemSubSeqEnt
<1>71.                ASSUME NEW L \in Seq(HEntSet), NEW a \in Nat, NEW b \in Nat, b <= Len(L), a >= 1
  PROVE /\ SubSeq(L, a, b) \in Seq(HEntSet) /\ Len(SubSeq(L, a, b)) = (IF a <= b THEN b - a + 1 ELSE 0)
        /\ \A k \in 1..b-a+1 : SubSeq(L, a, b)[k] = L[a + k - 1]
    <2> USE <1>71
    <2>   \A k \in a..b : L[k] \in HEntSet OBVIOUS
    <2>. QED BY SubSeqProperties
\* step for former lemma LemActAESend
<1>72.                ASSUME GivenInvariant, NEW i \in Server, NEW j \in Server, NEW st \in HSubtypes,
        NEW r1 \in Nat, NEW r2 \in Nat, r1 >= 1, r1 <= Len(log[i]) + 1,
        st = "heartbeat" => (r1 = 1 /\ r2 = 1),
        AppendEntriesInRangeToPeer(st, i, j, <<r1, r2>>), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>72
    <2> DEFINE pli == r1 - 1
    <2> DEFINE plt == IF pli > 0 /\ pli <= Len(log[i]) THEN log[i][pli].term ELSE 0
    <2> DEFINE le == Min({Len(log[i]), r2 - 1})
    <2> DEFINE ents == SubSeq(log[i], r1, le)
    <2> DEFINE cmt == IF st = "heartbeat" THEN Min({commitIndex[i], matchIndex[i][j]}) ELSE Min({commitIndex[i], le})
    <2> DEFINE msg == [mtype |-> AppendEntriesRequest, msubtype |-> st, mterm |-> currentTerm[i], mprevLogIndex |-> pli,
                       mprevLogTerm |-> plt, mentries |-> ents, mcommitIndex |-> cmt, msource |-> i, mdest |-> j]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Leader /\ i # j /\ r1 <= r2 /\ j \in InitServer /\ i \in InitServer
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>0, <1>59 DEF AppendEntriesInRangeToPeer, Send, SendDirect, serverVars, candidateVars, leaderVars, logVars, configVars, msg, pli, plt, le, ents, cmt, HIRole
    <2> USE <2>0, <2>1
    <2>2. /\ msg.mtype = AppendEntriesRequest /\ msg.msubtype = st /\ msg.mterm = currentTerm[i]
          /\ msg.mprevLogIndex = pli /\ msg.mprevLogTerm = plt /\ msg.mentries = ents /\ msg.mcommitIndex = cmt
          /\ msg.msource = i /\ msg.mdest = j
      BY DEF msg
    <2>3. /\ Len(log[i]) \in Nat /\ log[i] \in Seq(HEntSet) /\ commitIndex[i] \in Nat /\ matchIndex[i][j] \in Nat
          /\ pli \in Nat /\ le \in Nat /\ le <= Len(log[i])
          /\ ents \in Seq(HEntSet) /\ Len(ents) = (IF r1 <= le THEN le - r1 + 1 ELSE 0)
          /\ \A k \in 1..Len(ents) : ents[k] = log[i][r1 + k - 1]
          /\ pli + Len(ents) <= Len(log[i])
          /\ cmt \in Nat /\ cmt <= commitIndex[i]
          /\ (st = "heartbeat" => (cmt <= matchIndex[i][j] /\ pli = 0 /\ Len(ents) = 0))
          /\ plt \in Nat /\ (pli >= 1 => plt = log[i][pli].term)
      <3>1. Len(log[i]) \in Nat /\ log[i] \in Seq(HEntSet) /\ commitIndex[i] \in Nat /\ matchIndex[i][j] \in Nat
            /\ \A k \in 1..Len(log[i]) : log[i][k] \in HEntSet /\ log[i][k].term \in Nat
        BY <2>t
      <3>2. le = IF Len(log[i]) <= r2 - 1 THEN Len(log[i]) ELSE r2 - 1 BY <3>1, <1>4 DEF le
      <3>3. le \in Nat /\ le <= Len(log[i]) BY <3>1, <3>2, <2>1
      <3>   ents \in Seq(HEntSet) /\ Len(ents) = (IF r1 <= le THEN le - r1 + 1 ELSE 0)
            /\ \A k \in 1..le-r1+1 : ents[k] = log[i][r1 + k - 1]
        BY <3>1, <3>3, <1>71 DEF ents
      <3>   cmt \in Nat /\ cmt <= commitIndex[i] /\ (st = "heartbeat" => cmt <= matchIndex[i][j])
        <4>   Min({commitIndex[i], matchIndex[i][j]}) = IF commitIndex[i] <= matchIndex[i][j] THEN commitIndex[i] ELSE matchIndex[i][j]
          BY <3>1, <1>4
        <4>   Min({commitIndex[i], le}) = IF commitIndex[i] <= le THEN commitIndex[i] ELSE le
          BY <3>1, <3>3, <1>4
        <4>. QED BY <3>1, <3>3 DEF cmt
      <3>   st = "heartbeat" => le = 0 BY <3>2, <3>1
      <3>. QED BY <3>1, <3>3 DEF pli, plt
    <2>4. /\ msg \in HAEReq /\ msg \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ ~HGranted(msg) /\ msg.mtype # RequestVoteRequest /\ msg.mtype # AppendEntriesResponse
      <3>   msg \in HAEReq BY <2>2, <2>3, <2>tl DEF HAEReq, msg
      <3>. QED BY <2>2, <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>5. PICK ei \in electionHistory : /\ ei.server = i /\ ei.term = currentTerm[i]
                                       /\ Len(ei.entries) <= Len(log[i])
                                       /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ei, k)
      BY DEF HIBLeader
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>2, <2>4
    <2>q. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
    <2>b. \A v, c, t : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v \in Server, t, n \in Nat : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      <3> SUFFICES ASSUME NEW v \in Server, NEW t, NEW n \in Nat
                   PROVE (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
        OBVIOUS
      <3>   HHbMsg(msg, v, t, n) => HMIEv(v, t, n) BY <2>3 DEF HHbMsg, HMIEv
      <3>. QED BY DEF HEv, HSentEv, HMIEv, HAckMsg
    <2>e. \A v, c : HHolds(v, c)' <=> HHolds(v, c) BY DEF HHolds
    <2>6. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIMsg, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' BY <2>t DEF HIPend, HVV, HIDur
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>    HIBMsg'
      <3>   HAEShaped(msg)
        <4>   \A k \in 1..Len(ents) : ents[k] = HVE(ei, pli + k) BY <2>3, <2>5
        <4>   pli >= 1 => plt = HVE(ei, pli).term BY <2>3, <2>5
        <4>. QED BY <2>5 DEF HAEShaped
      <3>. QED BY <2>a DEF HIBMsg
    <2>    HIBMax'
      <3>   \A s \in Server : (state[s] = Leader /\ currentTerm[s] = currentTerm[i]) => s = i BY <2>tl, <1>30
      <3>. QED BY <2>3, <2>a DEF HIBMax, HAllLogs
    <2>    HIAEC'
      <3>   cmt >= 1 => \E c \in commitHistory : HFull(c) /\ c.term <= currentTerm[i] /\ cmt <= Len(c.entries)
        <4>   commitIndex[i] >= 1 => \E c \in commitHistory : HFull(c) /\ c.term <= currentTerm[i] /\ commitIndex[i] <= Len(c.entries)
          BY DEF HIC4, HCommitOK
        <4>   \A c \in commitHistory : Len(c.entries) \in Nat BY <1>25
        <4>. QED BY <2>3
      <3>. QED BY DEF HIAEC
    <2>    HIHb' BY <2>3 DEF HIHb
    <2>     HIAck' BY <2>a DEF HIAck
    <2>    HIDL' BY <2>3 DEF HIDL, HIDLAt, HDLen
    <2>    HIK' /\ HIKD' BY <2>a, <2>d DEF HIK, HIKD
    <2>    HIEL'
      <3>   \A et \in electionHistory : et.term \in Nat BY <1>24
      <3>. QED BY <2>a, <2>d, <2>q DEF HIEL, HELOK
    <2>    HIVG' /\ HIQC'
      <3>   \A et \in electionHistory : et.term \in Nat BY <1>24
      <3>. QED BY <2>a, <2>d, <2>e DEF HIVG, HIQC, HQCOK
    <2>    HIRQ' BY DEF HIRQ
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemActAESelf
<1>73.                ASSUME GivenInvariant, NEW i \in Server, AppendEntriesToSelf(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>73
    <2> DEFINE msg == [mtype |-> AppendEntriesResponse, msubtype |-> "app", mterm |-> currentTerm[i], msuccess |-> TRUE,
                       mmatchIndex |-> Len(log[i]), msource |-> i, mdest |-> i]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Leader /\ i \in InitServer
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      BY <2>0 DEF AppendEntriesToSelf, Send, SendDirect, serverVars, candidateVars, leaderVars, logVars, configVars, HIRole
    <2> USE <2>0, <2>1
    <2>2. /\ msg \in HAEResp /\ msg \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ ~HGranted(msg) /\ msg.mtype = AppendEntriesResponse /\ msg.mtype # RequestVoteRequest /\ msg.mtype # AppendEntriesRequest
          /\ msg.msuccess = TRUE /\ msg.mterm = currentTerm[i] /\ msg.msource = i /\ msg.mdest = i /\ msg.mmatchIndex = Len(log[i])
      <3>   msg \in HAEResp BY <2>t DEF HAEResp, HSubtypes
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>5. PICK ei \in electionHistory : /\ ei.server = i /\ ei.term = currentTerm[i]
                                       /\ Len(ei.entries) <= Len(log[i])
                                       /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ei, k)
      BY DEF HIBLeader
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>2
    <2>q. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
    <2>b. \A v, c, t : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' <=> (HEv(v, t, n) \/ (v = i /\ t = currentTerm[i] /\ Len(log[i]) >= n)))
                       /\ (HSentEv(v, t, n)' <=> HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' <=> HHolds(v, c) BY DEF HHolds
    <2>6. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIMsg' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIMsg, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' BY <2>t DEF HIPend, HVV, HIDur
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>    HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIRQ' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIRQ
    <2>    HIAck' BY <2>5 DEF HIAck
    <2>    HIDL' BY <2>t DEF HIDL, HIDLAt, HDLen
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. CASE HEv(v, t, n) BY <3>1, <2>a DEF HIK
      <3>2. CASE v = i /\ t = currentTerm[i] /\ Len(log[i]) >= n
        <4>1. ei \in HHistSet /\ ei.entries \in Seq(HEntSet) BY <1>24
        <4>2. HPre(HVLog(ei, n), log[i]) BY <3>2, <2>5, <4>1, <2>t, <1>23
        <4>3. \A et \in electionHistory : et.term = t => et = ei BY <3>2, <2>5, <1>29
        <4>   HKP(log[i], currentTerm[i], t, n) BY <4>2, <4>3 DEF HKP
        <4>. QED BY <3>2, <2>5, <2>a, <2>t
      <3>. QED BY <3>1, <3>2, <2>d
    <2>    HIKD' BY <2>a, <2>d DEF HIKD
    <2>    HIEL'
      <3> SUFFICES ASSUME NEW e \in electionHistory
                   PROVE \E Q \in Quorum(InitServer) : \A v \in Q :
                           durableState[v].currentTerm >= e.term /\ HELOK(e, v)'
        BY DEF HIEL
      <3>1. PICK Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term /\ HELOK(e, v)
        BY DEF HIEL
      <3>   \A v \in Q : HELOK(e, v)'
        <4> SUFFICES ASSUME NEW v \in Q, NEW et \in electionHistory, NEW n \in Nat,
                            et.term < e.term, n > Len(et.entries), HEv(v, et.term, n)'
                     PROVE HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1)
          BY <2>a DEF HELOK
        <4>1. v \in Server BY <2>q
        <4>2. et.term \in Nat /\ e.term \in Nat BY <1>24
        <4>   HEv(v, et.term, n)
          <5>   ~(v = i /\ et.term = currentTerm[i])
            <6>   durableState[i].currentTerm <= currentTerm[i] /\ durableState[i].currentTerm \in Nat /\ currentTerm[i] \in Nat
              BY <2>t DEF HIDur
            <6>. QED BY <3>1, <4>2
          <5>. QED BY <2>d
        <4>. QED BY <3>1 DEF HELOK
      <3>. QED BY <3>1
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) BY <2>e
      <3>2. currentTerm[c] <= currentTerm[v] BY <3>1, <2>t, <1>35
      <3>   \A et \in electionHistory, n \in Nat : (et.term < currentTerm[c] /\ HEv(v, et.term, n)') => HEv(v, et.term, n)
        BY <3>2, <2>d, <2>t, <1>24
      <3>. QED BY <3>1, <2>a DEF HIVG
    <2>    HIQC' BY <2>e DEF HIQC, HQCOK
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemActReject
<1>74.                ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, NEW lk,
        RejectAppendEntriesRequest(m.mdest, m.msource, m, lk),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>74
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2> DEFINE msg == [mtype |-> AppendEntriesResponse, msubtype |-> "app", mterm |-> currentTerm[i], msuccess |-> FALSE,
                       mmatchIndex |-> 0, msource |-> i, mdest |-> j]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ j \in Server
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      <3>1. messages' = WithoutMessage(m, messages) /\ pendingMessages' = WithMessage(msg, pendingMessages)
        BY DEF RejectAppendEntriesRequest, Reply, ReplyDirect
      <3>   IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages BY <3>1, <2>t, <1>12
      <3>. QED BY <3>1, <2>m DEF RejectAppendEntriesRequest, serverVars, logVars, candidateVars, leaderVars, configVars
    <2> USE <2>0, <2>1
    <2>2. /\ msg \in HAEResp /\ msg \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ ~HGranted(msg) /\ msg.mtype = AppendEntriesResponse /\ msg.msuccess = FALSE
          /\ msg.mtype # RequestVoteRequest /\ msg.mtype # AppendEntriesRequest
          /\ msg.mterm = currentTerm[i] /\ msg.msource = i
      <3>   msg \in HAEResp BY <2>t, <2>m DEF HAEResp, HSubtypes
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>2
    <2>b. \A v, c, t : HVoteRec(v, c, t)' => HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' => HHolds(v, c) BY DEF HHolds
    <2>6. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' /\ HIMsg' BY <2>t DEF HIPend, HVV, HIDur, HIMsg, HDV
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>    HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIRQ' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIRQ, HIAck
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>    HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d DEF HIK, HIKD, HIEL, HELOK
    <2>    HIVG' /\ HIQC' BY <2>a, <2>d, <2>e DEF HIVG, HIQC, HQCOK
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemLastTerm
<1>75.               ASSUME NEW L \in Seq(HEntSet)
  PROVE /\ LastTerm(L) \in Nat
        /\ L = <<>> => (LastTerm(L) = 0 /\ Len(L) = 0)
        /\ L # <<>> => (Len(L) >= 1 /\ Len(L) \in 1..Len(L) /\ LastTerm(L) = L[Len(L)].term)
    <2>   L # <<>> => Len(L) \in Nat \ {0} BY EmptySeq
    <2>. QED BY <1>9 DEF LastTerm
\* step for former lemma LemRVReqUnfold
<1>76.                  ASSUME NEW i, NEW j, NEW m, HandleRequestVoteRequest(i, j, m)
  PROVE /\ m.mterm <= currentTerm[i]
        /\ \/ AxGrant(i, j, m) /\ votedFor' = [votedFor EXCEPT ![i] = j]
           \/ ~AxGrant(i, j, m) /\ votedFor' = votedFor
        /\ pendingMessages' = WithMessage([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                                mvoteGranted |-> AxGrant(i, j, m), msource |-> i, mdest |-> j], pendingMessages)
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<state, currentTerm, votesResponded, votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex, config, reconfigCount, durableState>>
    BY <1>76, SMTT("r20") DEF HandleRequestVoteRequest, AxGrant, Reply, ReplyDirect, candidateVars, leaderVars, logVars, configVars
\* step for former lemma LemActRVReqNo
<1>77.                 ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
        HandleRequestVoteRequest(m.mdest, m.msource, m), ~AxGrant(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>77
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2> DEFINE msg == [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> FALSE, msource |-> i, mdest |-> j]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ j \in Server /\ i \in InitServer /\ j \in InitServer
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      <3>1. /\ pendingMessages' = WithMessage(msg, pendingMessages) /\ messages' = WithoutMessage(m, messages)
            /\ votedFor' = votedFor
            /\ UNCHANGED <<currentTerm, state, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
        <4>1. AxGrant(i, j, m) = FALSE BY DEF AxGrant
        <4>   [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> AxGrant(i, j, m),
               msource |-> i, mdest |-> j] = msg
          BY <4>1 DEF msg
        <4>. QED BY <1>76
      <3>   IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages BY <3>1, <2>t, <1>12
      <3>. QED BY <3>1, <2>m
    <2> USE <2>0, <2>1
    <2>2. /\ msg \in HRVResp /\ msg \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ ~HGranted(msg) /\ msg.mtype = RequestVoteResponse
          /\ msg.mtype # RequestVoteRequest /\ msg.mtype # AppendEntriesRequest /\ msg.mtype # AppendEntriesResponse
          /\ msg.mterm = currentTerm[i] /\ msg.msource = i
      <3>   msg \in HRVResp BY <2>tl DEF HRVResp
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>2
    <2>b. \A v, c, t : HVoteRec(v, c, t)' => HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' => HHolds(v, c) BY DEF HHolds
    <2>6. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIRole' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIDur, HIRole, HDV, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend' /\ HIMsg' BY <2>t DEF HIPend, HVV, HIDur, HIMsg, HDV
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>    HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIRQ' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIRQ, HIAck
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>    HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d DEF HIK, HIKD, HIEL, HELOK
    <2>    HIVG' /\ HIQC' BY <2>a, <2>d, <2>e DEF HIVG, HIQC, HQCOK
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemActRVReqYes
<1>78.                  ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
        HandleRequestVoteRequest(m.mdest, m.msource, m), AxGrant(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>78
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2> DEFINE msg == [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> TRUE, msource |-> i, mdest |-> j]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ j \in Server /\ i \in InitServer /\ j \in InitServer /\ i # j
          /\ m \in HRVReq /\ m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j}
          /\ \/ m.mlastLogTerm > LastTerm(log[i])
             \/ m.mlastLogTerm = LastTerm(log[i]) /\ m.mlastLogIndex >= Len(log[i])
          /\ m.mterm <= durableState[j].currentTerm
          /\ pendingMessages' = WithMessage(msg, pendingMessages)
          /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ votedFor' = [votedFor EXCEPT ![i] = j]
          /\ UNCHANGED <<currentTerm, state, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
      <3>1. /\ pendingMessages' = WithMessage(msg, pendingMessages) /\ messages' = WithoutMessage(m, messages)
            /\ votedFor' = [votedFor EXCEPT ![i] = j]
            /\ UNCHANGED <<currentTerm, state, votesResponded, votesGranted, matchIndex, log, commitIndex, config, durableState>>
        <4>1. AxGrant(i, j, m) = TRUE OBVIOUS
        <4>   [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> AxGrant(i, j, m),
               msource |-> i, mdest |-> j] = msg
          BY <4>1 DEF msg
        <4>. QED BY <1>76
      <3>   IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages BY <3>1, <2>t, <1>12
      <3>   i # j /\ m.mterm <= durableState[j].currentTerm BY <2>0 DEF HIMsg
      <3>. QED BY <3>1, <2>m, <1>27 DEF AxGrant
    <2> USE <2>0, <2>1
    <2>2. /\ msg \in HRVResp /\ msg \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {msg}
          /\ HGranted(msg) /\ msg.mtype = RequestVoteResponse
          /\ msg.mtype # RequestVoteRequest /\ msg.mtype # AppendEntriesRequest /\ msg.mtype # AppendEntriesResponse
          /\ msg.mterm = currentTerm[i] /\ msg.msource = i /\ msg.mdest = j
      <3>   msg \in HRVResp BY <2>tl DEF HRVResp
      <3>. QED BY <2>t, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>vf. /\ votedFor' \in [Server -> Server \cup {Nil}]
           /\ \A s \in Server \ {i} : votedFor'[s] = votedFor[s]
           /\ votedFor'[i] = j
      BY <2>tl
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>2, <2>vf
    <2>nc. ~(state[i] \in {Candidate, Leader}) BY NilNotServer DEF HIRole
    <2>b. \A v, c, t : HVoteRec(v, c, t)' => (HVoteRec(v, c, t) \/ (v = i /\ c = j /\ t = currentTerm[i]))
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v \in Server, c \in Server, t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
      BY <2>t, NilNotServer DEF HCanVote
    <2>c2. HCanVote(i, j, currentTerm[i]) BY DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' => (HHolds(v, c) \/ (v = i /\ c = j /\ state[j] = Candidate /\ currentTerm[j] = currentTerm[i]))
      BY DEF HHolds
    <2>u. (state[j] = Candidate /\ currentTerm[j] = currentTerm[i]) =>
             \/ LastTerm(log[j]) > LastTerm(log[i])
             \/ LastTerm(log[j]) = LastTerm(log[i]) /\ Len(log[j]) >= Len(log[i])
      <3>   (state[j] = Candidate /\ currentTerm[j] = m.mterm) =>
               (m.mlastLogTerm = LastTerm(log[j]) /\ m.mlastLogIndex = Len(log[j]))
        BY DEF HIRQ
      <3>. QED OBVIOUS
    <2>6. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' BY NilNotServer DEF HIDur
    <2>    HIRole' BY <2>nc DEF HIRole, HDV
    <2>    HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIC4'
      BY <2>a DEF HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HICH, HIC2, HILC, HICov, HIC4, HCommitOK, HAllLogs
    <2>   HIPend'
      <3>   \A v \in Server, c \in Server, t \in Nat : HVV(v, c, t) => HVV(v, c, t)'
        BY <2>t, NilNotServer DEF HVV
      <3>   HVV(i, j, currentTerm[i])' BY DEF HVV
      <3>. QED BY <2>m, <2>t DEF HIPend, HIDur
    <2>    HIMsg' BY DEF HIMsg, HDV
    <2>   HIUnique'
      <3> SUFFICES ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW t \in Nat,
                          HVoteRec(v, c1, t)', HVoteRec(v, c2, t)'
                   PROVE c1 = c2
        BY DEF HIUnique
      <3>1. ASSUME NEW cc \in Server, HVoteRec(i, cc, currentTerm[i]) PROVE cc = j
        <4>   HVV(i, cc, currentTerm[i]) BY <3>1, <2>t, <1>32
        <4>. QED BY <2>t, NilNotServer DEF HVV
      <3>. QED BY <3>1, <2>b DEF HIUnique
    <2>    HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b, <2>c, <2>c2 DEF HPV
      <3>. QED BY <1>63
    <2>    HIBMsg' /\ HIBMax' /\ HIAEC' /\ HIHb' /\ HIRQ' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIAEC, HIHb, HIRQ, HIAck
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>    HIK' /\ HIKD' /\ HIEL' BY <2>a, <2>d, SMTT("r30") DEF HIK, HIKD, HIEL, HELOK
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. CASE HHolds(v, c) BY <3>1, <2>a, <2>d DEF HIVG
      <3>2. CASE v = i /\ c = j /\ state[j] = Candidate /\ currentTerm[j] = currentTerm[i]
        <4> SUFFICES ASSUME NEW et \in electionHistory, NEW n \in Nat, et.term < currentTerm[j], n > Len(et.entries),
                            HEv(i, et.term, n)
                     PROVE HPre(HVLog(et, n), log[j]) \/ HLack(et, n, currentTerm[j])
          BY <3>2, <2>a, <2>d
        <4>1. et \in HHistSet /\ et.term \in Nat /\ Len(et.entries) \in Nat BY <1>24
        <4>2. HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i]) BY <4>1 DEF HIK, HKP
        <4>3. CASE HLack(et, n, currentTerm[i]) BY <4>3, <3>2
        <4>4. CASE HPre(HVLog(et, n), log[i])
          <5>1. HVLog(et, n) \in Seq(HEntSet) /\ Len(HVLog(et, n)) = n /\ HVLog(et, n)[n] = HVE(et, n)
            BY <4>1, <1>22
          <5>2. HVE(et, n).term = et.term BY <4>1, <1>36
          <5>3. \A k \in 1..Len(log[i]) : HEPAt(log[i], k) BY <2>t, <1>26, <1>39
          <5>4. \A k \in 1..Len(log[j]) : HEPAt(log[j], k) BY <2>t, <1>26, <1>39
          <5>0a. log \in [Server -> Seq(HEntSet)] BY DEF HTypeOK
          <5>0. Len(HVLog(et, n)) >= 1 /\ log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet) BY <4>1, <5>1, <5>0a
          <5>   HPre(HVLog(et, n), log[j]) \/ \E e \in electionHistory : /\ HVLog(et, n)[Len(HVLog(et, n))].term < e.term
                                                                       /\ e.term = LastTerm(log[j])
                                                                       /\ ~HPre(HVLog(et, n), e.entries)
            <6>   \/ LastTerm(log[j]) > LastTerm(log[i])
                  \/ LastTerm(log[j]) = LastTerm(log[i]) /\ Len(log[j]) >= Len(log[i])
              BY <2>u, <3>2
            <6>. QED BY <5>0, <4>4, <5>1, <5>3, <5>4, <1>43
          <5>   LastTerm(log[j]) <= currentTerm[j]
            <6>1. log[j] \in Seq(HEntSet) /\ currentTerm[j] \in Nat BY <2>t
            <6>   LastTerm(log[j]) \in Nat /\ (log[j] = <<>> => LastTerm(log[j]) = 0)
                  /\ (log[j] # <<>> => (Len(log[j]) \in 1..Len(log[j]) /\ LastTerm(log[j]) = log[j][Len(log[j])].term))
              BY <6>1, <1>75
            <6>. QED BY <6>1 DEF HIBTerm
          <5>   \A e \in electionHistory : e.term \in Nat BY <1>24
          <5>. QED BY <5>1, <5>2, <2>t DEF HLack
        <4>. QED BY <4>2, <4>3, <4>4
      <3>. QED BY <3>1, <3>2, <2>e
    <2>    HIQC'
      <3> SUFFICES ASSUME NEW cc \in commitHistory, HFull(cc)
                   PROVE \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cc, k)'
        BY DEF HIQC
      <3>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cc, k) BY DEF HIQC
      <3>   \A k \in Q : HQCOK(cc, k)'
        <4> SUFFICES ASSUME NEW k \in Q PROVE HQCOK(cc, k)' OBVIOUS
        <4>   HQCOK(cc, k) BY <3>1
        <4>   (state[j] = Candidate /\ currentTerm[j] = currentTerm[i] /\ currentTerm[j] > cc.term /\ HPre(cc.entries, log[i]))
                 => HPre(cc.entries, log[j])
          <5> SUFFICES ASSUME state[j] = Candidate, currentTerm[j] = currentTerm[i], currentTerm[j] > cc.term,
                              HPre(cc.entries, log[i])
                       PROVE HPre(cc.entries, log[j])
            OBVIOUS
          <5>1. cc.entries \in Seq(HEntSet) /\ cc.term \in Nat BY <1>25
          <5>2. Len(cc.entries) >= 1 /\ cc.entries[Len(cc.entries)].term = cc.term BY DEF HFull
          <5>3. \A kk \in 1..Len(log[i]) : HEPAt(log[i], kk) BY <2>t, <1>26, <1>39
          <5>4. \A kk \in 1..Len(log[j]) : HEPAt(log[j], kk) BY <2>t, <1>26, <1>39
          <5>   HPre(cc.entries, log[j]) \/ \E e \in electionHistory : /\ cc.entries[Len(cc.entries)].term < e.term
                                                                      /\ e.term = LastTerm(log[j])
                                                                      /\ ~HPre(cc.entries, e.entries)
            BY <5>1, <5>2, <5>3, <5>4, <2>u, <2>t, <1>43
          <5>   \A e \in electionHistory : cc.term < e.term => HPre(cc.entries, e.entries) BY DEF HILC
          <5>. QED BY <5>2
        <4>. QED BY <2>e DEF HQCOK
      <3>. QED OBVIOUS
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemActReady
<1>79.               ASSUME AxBagDiffOK, GivenInvariant, NEW i \in Server, Ready(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>79
    <2> DEFINE Di == [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i], log |-> Len(log[i]),
                      logEntries |-> log[i], commitIndex |-> commitIndex[i], config |-> config[i]]
    <2> DEFINE Pi == {mm \in DOMAIN pendingMessages : mm.msource = i}
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ durableState' = [durableState EXCEPT ![i] = Di]
          /\ messages' = PendingMessages(i) (+) messages
          /\ pendingMessages' = pendingMessages (-) PendingMessages(i)
          /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config>>
      BY DEF Ready, PersistState, SendPendingMessages, serverVars, leaderVars, candidateVars, logVars, configVars
    <2>2. /\ IsABag(messages') /\ DOMAIN messages' = DOMAIN messages \cup Pi
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = {mm \in DOMAIN pendingMessages : mm.msource # i}
      BY <2>1, <2>t, <1>13
    <2>3. /\ Di \in HDurSet
          /\ durableState' \in [Server -> HDurSet]
          /\ \A s \in Server \ {i} : durableState'[s] = durableState[s]
          /\ durableState'[i] = Di
      <3>1. config[i] = HCfg /\ durableState \in [Server -> HDurSet] BY <2>0 DEF HTypeOK
      <3>   Di \in HDurSet BY <3>1, <2>t DEF HDurSet
      <3>. QED BY <3>1, <2>1
    <2>U. UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, log, commitIndex, config>>
      BY <2>1
    <2> USE <2>0, <2>U, <2>2, <2>3
    <2>4. /\ durableState'[i].currentTerm = currentTerm[i] /\ durableState'[i].votedFor = votedFor[i]
          /\ durableState'[i].log = Len(log[i]) /\ durableState'[i].logEntries = log[i]
          /\ durableState'[i].commitIndex = commitIndex[i]
          /\ \A s \in Server : durableState'[s].currentTerm >= durableState[s].currentTerm
          /\ \A s \in Server : durableState'[s].currentTerm \in Nat
      BY <2>t DEF HIDur
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>4
    <2>mp. DOMAIN messages' \cup DOMAIN pendingMessages' = DOMAIN messages \cup DOMAIN pendingMessages
      OBVIOUS
    <2>dv. \A v \in Server, c \in Server, t \in Nat : HDV(v, c, t) => HDV(v, c, t)'
      BY <2>t, NilNotServer DEF HDV, HIDur
    <2>dvi. \A c \in Server, t \in Nat : HVV(i, c, t) => HDV(i, c, t)'
      BY DEF HDV, HVV
    <2>b. \A v, c, t : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t) BY <2>mp DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v \in Server, c \in Server, t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
      BY <2>t DEF HCanVote
    <2>d. \A v, t, n : (HEv(v, t, n)' <=> HEv(v, t, n))
      BY <2>mp DEF HEv, HSentEv, HMIEv
    <2>d2. \A v, t, n : HSentEv(v, t, n)' => (HSentEv(v, t, n) \/ (v = i /\ HEv(v, t, n)))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg
    <2>e. \A v, c : HHolds(v, c)' <=> HHolds(v, c) BY <2>mp DEF HHolds
    <2>5. HTypeOK' BY <2>t DEF HTypeOK, HBagOK
    <2>   HIDur' BY <2>t DEF HIDur
    <2>   HIRole'
      <3>1. state[i] = Candidate => votedFor[i] = i BY DEF HIRole
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE (/\ state[s] \in {Candidate, Leader} => (s \in InitServer /\ votedFor[s] = s)
                          /\ (state[s] = Candidate /\ durableState[s].currentTerm = currentTerm[s])
                                => (durableState[s].logEntries = log[s] /\ durableState[s].votedFor = s)
                          /\ (state[s] \in {Candidate, Leader} /\ votesGranted[s] # {})
                                => durableState[s].currentTerm = currentTerm[s]
                          /\ state[s] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[s]
                          /\ state[s] \in {Candidate, Leader} =>
                                \A v \in votesGranted[s] : HDV(v, s, currentTerm[s]))'
        BY DEF HIRole
      <3>2. votesGranted[s] \subseteq Server /\ currentTerm[s] \in Nat BY <2>tl, InitServerSubset
      <3>   \A v \in votesGranted[s] : HDV(v, s, currentTerm[s]) => HDV(v, s, currentTerm[s])' BY <3>2, <2>dv
      <3>. QED BY <3>1 DEF HIRole
    <2>   HIPend'
      <3> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                   PROVE (/\ durableState[mm.msource].currentTerm <= mm.mterm
                          /\ mm.mterm <= currentTerm[mm.msource]
                          /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                          /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
                          /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                durableState[mm.mdest].currentTerm >= mm.mterm)'
        BY DEF HIPend
      <3>1. mm \in DOMAIN pendingMessages /\ mm.msource # i OBVIOUS
      <3>2. mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat BY <3>1, <2>m
      <3>   /\ durableState[mm.msource].currentTerm <= mm.mterm
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
            /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
            /\ (HGranted(mm) /\ mm.msource # mm.mdest) => durableState[mm.mdest].currentTerm >= mm.mterm
        BY <3>1 DEF HIPend
      <3>   durableState'[mm.msource] = durableState[mm.msource] BY <3>1, <3>2
      <3>   durableState[mm.mdest].currentTerm \in Nat BY <3>2, <2>t
      <3>. QED BY <3>2 DEF HVV
    <2>   HIMsg'
      <3> SUFFICES ASSUME NEW mm \in DOMAIN messages'
                   PROVE (/\ mm.mterm <= durableState[mm.msource].currentTerm
                          /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                          /\ HGranted(mm) => HDV(mm.msource, mm.mdest, mm.mterm)
                          /\ HGranted(mm) => durableState[mm.mdest].currentTerm >= mm.mterm)'
        BY DEF HIMsg
      <3>0. mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat BY <2>m
      <3>1. CASE mm \in DOMAIN messages
        <4>   /\ mm.mterm <= durableState[mm.msource].currentTerm
              /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
              /\ HGranted(mm) => HDV(mm.msource, mm.mdest, mm.mterm)
              /\ HGranted(mm) => durableState[mm.mdest].currentTerm >= mm.mterm
          BY <3>1 DEF HIMsg
        <4>. QED BY <3>0, <2>dv, <2>t
      <3>2. CASE mm \in Pi
        <4>   /\ durableState[mm.msource].currentTerm <= mm.mterm
              /\ mm.mterm <= currentTerm[mm.msource]
              /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
              /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
              /\ (HGranted(mm) /\ mm.msource # mm.mdest) => durableState[mm.mdest].currentTerm >= mm.mterm
          BY <3>2 DEF HIPend
        <4>   mm.msource = i BY <3>2
        <4>. QED BY <3>0, <2>dvi, <2>t
      <3>. QED BY <3>1, <3>2
    <2>    HIUnique' BY <2>b DEF HIUnique
    <2>    HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b, <2>c DEF HPV
      <3>   \A s \in Server : state'[s] = Candidate =>
               (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]))
        BY <2>t
      <3>. QED BY <2>t, <1>49
    <2>    HIBEP' /\ HIBMax'
      <3>   HAllLogs' \subseteq HAllLogs BY DEF HAllLogs
      <3>. QED BY <2>a, <2>mp DEF HIBEP, HIBMax
    <2>    HIBEH' /\ HIBCand' /\ HIBLeader' /\ HIBMsg' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIRQ' /\ HIAEC' /\ HIHb' /\ HIAck'
      BY <2>a, <2>mp DEF HIBEH, HIBCand, HIBLeader, HIBMsg, HICH, HIC2, HILC, HICov, HIRQ, HIAEC, HIHb, HIAck
    <2>    HIBTerm' BY DEF HIBTerm
    <2>    HIK' BY <2>a, <2>d DEF HIK
    <2>    HIKD'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HSentEv(v, t, n)', n >= 1
                   PROVE (t <= durableState[v].currentTerm /\
                          HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n))'
        BY DEF HIKD
      <3>1. CASE v = i
        <4>1. HEv(i, t, n) BY <3>1, <2>d2 DEF HEv
        <4>   t <= currentTerm[i] /\ HKP(log[i], currentTerm[i], t, n) BY <4>1 DEF HIK
        <4>. QED BY <3>1, <2>a
      <3>2. CASE v # i
        <4>1. HSentEv(v, t, n) BY <3>2, <2>d2
        <4>   t <= durableState[v].currentTerm /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)
          BY <4>1 DEF HIKD
        <4>. QED BY <3>2, <2>a
      <3>. QED BY <3>1, <3>2
    <2>    HIEL'
      <3>   \A e \in electionHistory : e.term \in Nat BY <1>24
      <3>   \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>. QED BY <2>a, <2>d, <2>t DEF HIEL, HELOK
    <2>    HIVG' BY <2>a, <2>d, <2>e DEF HIVG
    <2>    HIC4' BY DEF HIC4, HCommitOK
    <2>    HIQC'
      <3>1. \A c \in commitHistory : c.term \in Nat BY <1>25
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)'
        BY <3>1, <2>e, <2>t DEF HQCOK
      <3>   \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>. QED BY DEF HIQC
    <2>    HIDL'
      <3> SUFFICES ASSUME NEW l \in Server, state[l] = Leader PROVE HIDLAt(l)' BY DEF HIDL, HIDLAt
      <3>1. HIDLAt(l) BY DEF HIDL
      <3>2. HDLen(l)' >= HDLen(l) /\ HDLen(l) \in Nat /\ HDLen(l)' \in Nat
        <4>1. CASE l = i
          <5>   HPre(durableState[i].logEntries, log[i]) BY <4>1, <3>1 DEF HIDLAt
          <5>. QED BY <4>1, <2>t DEF HDLen, HPre
        <4>2. CASE l # i BY <4>2, <2>t DEF HDLen
        <4>. QED BY <4>1, <4>2
      <3>3. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
               (mm.mtype = AppendEntriesRequest => mm.mprevLogIndex + Len(mm.mentries) \in Nat) /\
               (mm.mtype = AppendEntriesResponse => mm.mmatchIndex \in Nat)
        BY <2>m, <1>27 DEF HAEReq, HAEResp
      <3>4. \A mm \in Pi : (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[l] /\ mm.msource = l)
               => mm.mprevLogIndex + Len(mm.mentries) <= HDLen(l)'
        <4>   l = i => HDLen(l)' = Len(log[l]) BY DEF HDLen
        <4>. QED BY DEF HIBMax
      <3>5. \A mm \in Pi : (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE /\ mm.mterm = currentTerm[l] /\ mm.mdest = l)
               => mm.mmatchIndex <= HDLen(l)'
        <4>   l = i => HDLen(l)' = Len(log[l]) BY DEF HDLen
        <4>. QED BY <3>1, <3>2, <3>3 DEF HIDLAt
      <3>   (durableState[l].currentTerm = currentTerm[l])' /\ HPre(durableState[l].logEntries, log[l])'
        <4>1. CASE l = i BY <4>1, <2>t, <1>16
        <4>2. CASE l # i BY <4>2, <3>1 DEF HIDLAt
        <4>. QED BY <4>1, <4>2
      <3>   commitIndex[l] <= HDLen(l)' BY <3>1, <3>2, <2>tl DEF HIDLAt
      <3>   \A k \in Server : matchIndex[l][k] <= HDLen(l)' BY <3>1, <3>2, <2>tl DEF HIDLAt
      <3>   \A c \in commitHistory : c.term = currentTerm[l] => Len(c.entries) <= HDLen(l)'
        <4>   \A c \in commitHistory : Len(c.entries) \in Nat BY <1>25
        <4>. QED BY <3>1, <3>2 DEF HIDLAt
      <3>    \A e \in electionHistory : e.term = currentTerm[l] => Len(e.entries) <= HDLen(l)'
        <4>   \A e \in electionHistory : Len(e.entries) \in Nat BY <1>24
        <4>. QED BY <3>1, <3>2 DEF HIDLAt
      <3>    \A mm \in DOMAIN messages' : (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[l] /\ mm.msource = l)
                => mm.mprevLogIndex + Len(mm.mentries) <= HDLen(l)'
        BY <3>1, <3>2, <3>3, <3>4 DEF HIDLAt
      <3>    \A mm \in DOMAIN messages' : (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE /\ mm.mterm = currentTerm[l]
                /\ mm.mdest = l) => mm.mmatchIndex <= HDLen(l)'
        BY <3>1, <3>2, <3>3, <3>5 DEF HIDLAt
      <3>    \A mm \in DOMAIN pendingMessages' : (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE /\ mm.mterm = currentTerm[l]
                /\ mm.mdest = l) => (mm.mmatchIndex <= HDLen(l)' \/ (mm.msource = l /\ mm.mmatchIndex <= Len(log[l])))
        BY <3>1, <3>2, <3>3 DEF HIDLAt
      <3>    \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[l] /\ mm.msource = l) => mm.mcommitIndex <= commitIndex[l]
        BY <3>1, <2>mp DEF HIDLAt
      <3>. QED BY DEF HIDLAt
    <2>. QED BY <2>5, <1>47
\* step for former lemma LemActRestart
<1>80.                 ASSUME AxBagDiffOK, GivenInvariant, NEW i \in Server, Restart(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>80
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ state' = [state EXCEPT ![i] = Follower]
          /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
          /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
          /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
          /\ pendingMessages' = pendingMessages (-) PendingMessages(i)
          /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
          /\ commitIndex' = [commitIndex EXCEPT ![i] = durableState[i].commitIndex]
          /\ votedFor' = [votedFor EXCEPT ![i] = durableState[i].votedFor]
          /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
          /\ config' = [config EXCEPT ![i] = durableState[i].config]
          /\ UNCHANGED <<messages, durableState>>
      BY DEF Restart, ClearPendingMessages
    <2>2. /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = {mm \in DOMAIN pendingMessages : mm.msource # i}
      BY <2>1, <2>t, <1>13
    <2>3. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ currentTerm' \in [Server -> Nat] /\ commitIndex' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}] /\ log' \in [Server -> Seq(HEntSet)]
          /\ votesResponded' \in [Server -> SUBSET Server] /\ votesGranted' \in [Server -> SUBSET InitServer]
          /\ matchIndex' \in [Server -> [Server -> Nat]] /\ config' = [s \in Server |-> HCfg]
          /\ state'[i] = Follower /\ currentTerm'[i] = durableState[i].currentTerm
          /\ commitIndex'[i] = durableState[i].commitIndex /\ votedFor'[i] = durableState[i].votedFor
          /\ log'[i] = durableState[i].logEntries /\ votesGranted'[i] = {}
          /\ \A s \in Server \ {i} : /\ state'[s] = state[s] /\ currentTerm'[s] = currentTerm[s]
                                      /\ commitIndex'[s] = commitIndex[s] /\ votedFor'[s] = votedFor[s]
                                      /\ log'[s] = log[s] /\ votesGranted'[s] = votesGranted[s]
                                      /\ matchIndex'[s] = matchIndex[s]
      <3>1. config = [s \in Server |-> HCfg] /\ log \in [Server -> Seq(HEntSet)] /\ durableState \in [Server -> HDurSet]
        BY <2>0 DEF HTypeOK
      <3>2. durableState[i].config = HCfg /\ durableState[i].logEntries \in Seq(HEntSet)
            /\ durableState[i].currentTerm \in Nat /\ durableState[i].commitIndex \in Nat
            /\ durableState[i].votedFor \in Server \cup {Nil}
        BY <2>t
      <3>3. /\ state' \in [Server -> {Follower, Candidate, Leader}]
            /\ currentTerm' \in [Server -> Nat] /\ commitIndex' \in [Server -> Nat]
            /\ votedFor' \in [Server -> Server \cup {Nil}]
        BY <2>1, <3>2, <2>tl
      <3>4a. log' \in [Server -> Seq(HEntSet)] BY <2>1, <3>1, <3>2
      <3>4b. votesResponded' \in [Server -> SUBSET Server] /\ votesGranted' \in [Server -> SUBSET InitServer]
        BY <2>1, <2>tl
      <3>4c. matchIndex' \in [Server -> [Server -> Nat]] BY <2>1, <2>tl
      <3>4d. config' = [s \in Server |-> HCfg]
        <4>   config' = [config EXCEPT ![i] = HCfg] BY <2>1, <3>2
        <4>. QED BY <3>1, Zenon
      <3>   /\ log' \in [Server -> Seq(HEntSet)]
            /\ votesResponded' \in [Server -> SUBSET Server] /\ votesGranted' \in [Server -> SUBSET InitServer]
            /\ matchIndex' \in [Server -> [Server -> Nat]] /\ config' = [s \in Server |-> HCfg]
        BY <3>4a, <3>4b, <3>4c, <3>4d
      <3>   /\ state'[i] = Follower /\ currentTerm'[i] = durableState[i].currentTerm
            /\ commitIndex'[i] = durableState[i].commitIndex /\ votedFor'[i] = durableState[i].votedFor
            /\ log'[i] = durableState[i].logEntries /\ votesGranted'[i] = {}
        BY <2>1, <3>1, <2>tl
      <3>   \A s \in Server \ {i} : /\ state'[s] = state[s] /\ currentTerm'[s] = currentTerm[s]
                                      /\ commitIndex'[s] = commitIndex[s] /\ votedFor'[s] = votedFor[s]
                                      /\ log'[s] = log[s] /\ votesGranted'[s] = votesGranted[s]
                                      /\ matchIndex'[s] = matchIndex[s]
        BY <2>1, <3>1, <2>tl
      <3>. QED BY <3>3
    <2> USE <2>0, <2>2, <2>3
    <2>U. UNCHANGED <<messages, durableState>> BY <2>1
    <2> USE <2>U
    <2>s. /\ \A s \in Server : state'[s] = Leader => (state[s] = Leader /\ s # i)
          /\ \A s \in Server : state'[s] = Candidate => (state[s] = Candidate /\ s # i)
      BY <2>tl, DistinctRoles
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>   \A s \in Server : commitIndex'[s] <= commitIndex[s] BY <2>tl, <2>t DEF HIDur
      <3>. QED BY <2>s, <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h, <2>s
    <2>b. \A v, t : \A c \in Server : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>c. \A v \in Server, c \in Server, t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
      BY <2>t DEF HCanVote
    <2>d. \A v \in Server : \A t, n : (HEv(v, t, n)' => (HSentEv(v, t, n) \/ (v # i /\ HEv(v, t, n))))
                                 /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg
    <2>d2. \A v, t, n : (HEv(v, t, n)' => HEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv
    <2>e. \A v : \A c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
      BY DEF HHolds
    <2>f. \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>b, <2>c DEF HPV
    <2>5. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur' BY <2>t DEF HIDur
    <2>   HIRole' BY DEF HIRole, HDV
    <2>   HIPend'
      <3> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                   PROVE (/\ durableState[mm.msource].currentTerm <= mm.mterm
                          /\ mm.mterm <= currentTerm[mm.msource]
                          /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                          /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
                          /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                durableState[mm.mdest].currentTerm >= mm.mterm)'
        BY DEF HIPend
      <3>1. mm \in DOMAIN pendingMessages /\ mm.msource # i OBVIOUS
      <3>   mm.msource \in Server BY <3>1, <2>m
      <3>   /\ durableState[mm.msource].currentTerm <= mm.mterm
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
            /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
            /\ (HGranted(mm) /\ mm.msource # mm.mdest) => durableState[mm.mdest].currentTerm >= mm.mterm
        BY <3>1 DEF HIPend
      <3>. QED BY <3>1 DEF HVV
    <2>   HIMsg' /\ HIBEH' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
      BY <2>a DEF HIMsg, HDV, HIBEH, HICH, HIC2, HILC, HICov
    <2>    HIUnique' BY <2>b DEF HIUnique
    <2>    HIElec'
      <3>   \A s \in Server : state'[s] = Candidate =>
               (currentTerm'[s] >= currentTerm[s] /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]))
        BY <2>tl
      <3>   \A s \in Server : state'[s] = Leader => (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        OBVIOUS
      <3>. QED BY <2>f, <2>t, <1>49
    <2>    HIBEP' /\ HIBMax' /\ HIBMsg'
      <3>   HAllLogs' \subseteq HAllLogs BY DEF HAllLogs
      <3>. QED BY <2>a DEF HIBEP, HIBMax, HIBMsg
    <2>    HIBTerm' BY DEF HIBTerm
    <2>    HIBCand' /\ HIBLeader' BY DEF HIBCand, HIBLeader
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>0. HEv(v, t, n) BY <2>d2
      <3>1. \E e \in electionHistory : e.term = t BY <3>0 DEF HIK
      <3>2. CASE v = i
        <4>1. HSentEv(i, t, n) BY <3>2, <2>d
        <4>   t <= durableState[i].currentTerm /\ HKP(durableState[i].logEntries, durableState[i].currentTerm, t, n)
          BY <4>1 DEF HIKD
        <4>. QED BY <3>1, <3>2, <2>a
      <3>3. CASE v # i
        <4>   t <= currentTerm[v] /\ HKP(log[v], currentTerm[v], t, n) BY <3>0 DEF HIK
        <4>. QED BY <3>1, <3>3, <2>a
      <3>. QED BY <3>2, <3>3
    <2>    HIKD' BY <2>a, <2>d DEF HIKD
    <2>    HIEL'
      <3>   \A e \in electionHistory : e.term \in Nat BY <1>24
      <3>. QED BY <2>a, <2>d2, SMTT("r30") DEF HIEL, HELOK
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) /\ c # i BY <2>e
      <3>   \A et \in electionHistory, n \in Nat :
                (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                   (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c]))
        BY <3>1 DEF HIVG
      <3>   log'[c] = log[c] /\ currentTerm'[c] = currentTerm[c] BY <3>1
      <3>. QED BY <3>1, <2>a, <2>d2
    <2>    HIRQ' BY <2>m DEF HIRQ
    <2>    HIC4' BY DEF HIC4, HCommitOK
    <2>    HIAEC' /\ HIHb' /\ HIAck' BY <2>a DEF HIAEC, HIHb, HIAck
    <2>    HIQC'
      <3>   \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)'
        BY <2>e DEF HQCOK
      <3>. QED BY DEF HIQC
    <2>    HIDL' BY DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>5, <1>47
\* step for former lemma LemActConflict
<1>81.                  ASSUME GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower, AxLogOk(m.mdest, m),
        ConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>81
    <2> DEFINE i == m.mdest
    <2> DEFINE pli == m.mprevLogIndex
    <2> DEFINE ents == m.mentries
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ m \in HAEReq
          /\ pli \in Nat /\ ents \in Seq(HEntSet) /\ ents # <<>>
          /\ pli + 1 > commitIndex[i]
          /\ ~HasNoConflict(i, pli + 1, ents)
          /\ log' = [log EXCEPT ![i] = SubSeq(log[i], 1, Len(log[i]) - 1)]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config>>
      BY <2>m, <1>27 DEF ConflictAppendEntriesRequest, HAEReq, messageVars, serverVars, candidateVars, leaderVars, configVars
    <2>U. /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config, durableState>>
          /\ i \in Server /\ state[i] = Follower /\ m.mterm = currentTerm[i]
      BY <2>1
    <2> USE <2>0, <2>U
    <2>2. PICK em \in electionHistory :
             /\ em.term = m.mterm
             /\ em.server = m.msource
             /\ pli >= 1 => m.mprevLogTerm = HVE(em, pli).term
             /\ \A k \in 1..Len(ents) : ents[k] = HVE(em, pli + k)
      BY DEF HIBMsg, HAEShaped
    <2>3. /\ log[i] \in Seq(HEntSet) /\ Len(log[i]) \in Nat /\ commitIndex[i] \in Nat /\ currentTerm[i] \in Nat
          /\ \A k \in 1..Len(log[i]) : log[i][k] \in HEntSet /\ log[i][k].term \in Nat
          /\ em \in HHistSet /\ em.term \in Nat /\ em.entries \in Seq(HEntSet)
          /\ pli <= Len(log[i])
      BY <2>t, <2>1, <1>24 DEF AxLogOk
    <2>4. PICK p \in 1..Len(log[i]) : /\ p > pli /\ p > commitIndex[i]
                                     /\ log[i][p].term # HVE(em, p).term
      <3>1. PICK k \in 1..Len(ents) : pli + 1 + k - 1 <= Len(log[i]) /\ log[i][pli + 1 + k - 1].term # ents[k].term
        BY <2>1, <2>3 DEF HasNoConflict
      <3>   ents[k] = HVE(em, pli + k) BY <3>1, <2>2
      <3>. QED BY <3>1, <2>1, <2>3
    <2>5. \A x \in HEntSet, q \in Nat : (q >= 1 /\ x.term # HVE(em, q).term) => x # HVE(em, q)
      OBVIOUS
    <2>L. /\ log' \in [Server -> Seq(HEntSet)]
          /\ \A s \in Server \ {i} : log'[s] = log[s]
          /\ log'[i] \in Seq(HEntSet) /\ Len(log'[i]) = Len(log[i]) - 1
          /\ \A k \in 1..Len(log'[i]) : log'[i][k] = log[i][k]
          /\ HPre(log'[i], log[i])
      <3>1. Len(log[i]) - 1 \in Nat /\ Len(log[i]) - 1 <= Len(log[i]) BY <2>3, <2>4
      <3>2. SubSeq(log[i], 1, Len(log[i]) - 1) \in Seq(HEntSet)
            /\ Len(SubSeq(log[i], 1, Len(log[i]) - 1)) = Len(log[i]) - 1
            /\ \A k \in 1..Len(log[i]) - 1 : SubSeq(log[i], 1, Len(log[i]) - 1)[k] = log[i][k]
        BY <3>1, <2>3, <1>71
      <3>3. log \in [Server -> Seq(HEntSet)] BY DEF HTypeOK
      <3>4. /\ log'[i] = SubSeq(log[i], 1, Len(log[i]) - 1)
            /\ \A s \in Server \ {i} : log'[s] = log[s]
            /\ log' \in [Server -> Seq(HEntSet)]
        BY <2>1, <3>2, <3>3
      <3>5. Len(log'[i]) = Len(log[i]) - 1 /\ log'[i] \in Seq(HEntSet) BY <3>2, <3>4
      <3>6. \A k \in 1..Len(log'[i]) : log'[i][k] = log[i][k] BY <3>2, <3>4, <3>5
      <3>   HPre(log'[i], log[i]) BY <3>5, <3>6, <3>1 DEF HPre
      <3>. QED BY <3>4, <3>5, <3>6
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>c. \A c \in Server : state[c] # Follower => log'[c] = log[c] BY <2>L
    <2>6. HTypeOK' BY <2>L DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIPend' /\ HIMsg' /\ HIUnique' /\ HIBEH' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
          /\ HIAEC' /\ HIHb' /\ HIAck' /\ HIBMsg' /\ HIKD'
      BY <2>a DEF HIDur, HIPend, HVV, HIMsg, HDV, HIUnique, HVoteRec, HVoteMsg, HVoteVG, HIBEH, HICH, HIC2, HILC, HICov,
                HIAEC, HIHb, HIAck, HIBMsg, HIKD, HSentEv, HMIEv
    <2>   HIRole' /\ HIBCand' /\ HIBLeader' BY <2>c, DistinctRoles DEF HIRole, HDV, HIBCand, HIBLeader
    <2>   HIRQ'
      <3>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages : mm.msource \in Server BY <2>m
      <3>. QED BY <2>c, DistinctRoles DEF HIRQ
    <2>    HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY DEF HPV, HVoteRec, HVoteMsg, HVoteVG, HCanVote
      <3>. QED BY <1>63
    <2>    HIBEP'
      <3>   HEP(log'[i])
        <4> SUFFICES ASSUME NEW n \in 1..Len(log'[i]) PROVE HEPAt(log'[i], n) BY DEF HEP
        <4>   HEPAt(log[i], n) BY <2>L, <2>3, <2>t, <1>26, <1>39
        <4>   \A k \in 1..n : log[i][k] = log'[i][k] BY <2>L, <2>3
        <4>. QED BY <2>L, <2>3, <1>68
      <3>   \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>. QED BY <2>a DEF HIBEP
    <2>    HIBTerm'
      <3>   \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm[i] BY <2>L, <2>3 DEF HIBTerm
      <3>. QED BY <2>L DEF HIBTerm
    <2>    HIBMax'
      <3>   \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>   \A s \in Server : state[s] = Leader => log'[s] = log[s] BY <2>c, DistinctRoles
      <3>   \A n \in 1..Len(log'[i]) : log'[i][n] = log[i][n] /\ n \in 1..Len(log[i]) BY <2>L, <2>3
      <3>   log[i] \in HAllLogs BY <2>t, <1>26
      <3>. QED BY <2>a DEF HIBMax
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. HEv(v, t, n) BY DEF HEv, HSentEv, HMIEv
      <3>2. t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
        BY <3>1 DEF HIK
      <3>   HKP(log'[v], currentTerm[v], t, n)
        <4>1. CASE v # i BY <4>1, <3>2, <2>L
        <4>2. CASE v = i
          <5> SUFFICES ASSUME NEW et \in electionHistory, et.term = t
                       PROVE HPre(HVLog(et, n), log'[i]) \/ HLack(et, n, currentTerm[i])
            BY <4>2 DEF HKP
          <5>1. HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i]) BY <3>2, <4>2 DEF HKP
          <5>2. et \in HHistSet /\ et.term \in Nat /\ et.entries \in Seq(HEntSet) BY <1>24
          <5>3. CASE HLack(et, n, currentTerm[i]) BY <5>3
          <5>4. CASE HPre(HVLog(et, n), log[i]) /\ n <= Len(log[i]) - 1
            <6>   n <= Len(log'[i]) /\ \A k \in 1..n : log'[i][k] = HVE(et, k)
              BY <5>4, <5>2, <2>L, <2>3, <1>23
            <6>. QED BY <5>2, <2>L, <1>23
          <5>5. CASE HPre(HVLog(et, n), log[i]) /\ ~(n <= Len(log[i]) - 1)
            <6>1. n <= Len(log[i]) /\ \A k \in 1..n : log[i][k] = HVE(et, k) BY <5>5, <5>2, <2>3, <1>23
            <6>2. p <= n BY <6>1, <5>5, <2>3, <2>4
            <6>3. log[i][p] = HVE(et, p) BY <6>1, <6>2, <2>4
            <6>4. log[i][p].term # HVE(em, p).term BY <2>4
            <6>   et.term < em.term
              <7>   et.term <= em.term BY <3>2, <4>2, <2>2
              <7>   et.term # em.term
                <8> SUFFICES ASSUME et.term = em.term PROVE FALSE OBVIOUS
                <8>   et = em BY <1>29
                <8>. QED BY <6>3, <6>4
              <7>. QED BY <5>2, <2>3
            <6>   ~HPre(HVLog(et, n), em.entries)
              <7> SUFFICES ASSUME HPre(HVLog(et, n), em.entries) PROVE FALSE OBVIOUS
              <7>1. n <= Len(em.entries) /\ \A k \in 1..n : em.entries[k] = HVE(et, k) BY <5>2, <2>3, <1>23
              <7>   HVE(em, p) = em.entries[p] BY <7>1, <6>2, <2>3, <2>4, <1>21
              <7>. QED BY <7>1, <6>2, <6>3, <6>4, <2>4
            <6>   em.term <= currentTerm[i] BY <2>2, <2>3
            <6>. QED BY DEF HLack
          <5>. QED BY <5>1, <5>3, <5>4, <5>5
        <4>. QED BY <4>1, <4>2
      <3>. QED BY <3>2, <2>a
    <2>    HIEL' BY <2>a DEF HIEL, HELOK, HEv, HSentEv, HMIEv
    <2>    HIVG' BY <2>c, <2>a, DistinctRoles DEF HIVG, HHolds, HEv, HSentEv, HMIEv
    <2>    HIC4'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                         /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY DEF HIC4
      <3>1. HCommitOK(log[s], commitIndex[s], currentTerm[s])
            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)
        BY DEF HIC4
      <3>2. CASE s # i BY <3>1, <3>2, <2>L DEF HCommitOK
      <3>3. CASE s = i
        <4>1. commitIndex[i] <= Len(log'[i]) BY <2>L, <2>3, <2>4
        <4>   \A k \in 1..commitIndex[i] : log'[i][k] = log[i][k] BY <4>1, <2>L, <2>3
        <4>. QED BY <3>1, <3>3, <4>1 DEF HCommitOK
      <3>. QED BY <3>2, <3>3
    <2>    HIQC'
      <3>1. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>2. \A c \in commitHistory : HQCOK(c, i) => HPre(c.entries, log'[i])
        <4> SUFFICES ASSUME NEW c \in commitHistory, HQCOK(c, i) PROVE HPre(c.entries, log'[i]) OBVIOUS
        <4>1. c.entries \in Seq(HEntSet) /\ c.term \in Nat /\ Len(c.entries) \in Nat BY <1>25
        <4>2. HPre(c.entries, log[i]) /\ durableState[i].currentTerm >= c.term BY DEF HQCOK
        <4>3. c.term <= em.term
          <5>   durableState[i].currentTerm <= currentTerm[i] /\ durableState[i].currentTerm \in Nat BY <2>t DEF HIDur
          <5>. QED BY <4>1, <4>2, <2>2, <2>3
        <4>   Len(c.entries) < p
          <5> SUFFICES ASSUME Len(c.entries) >= p PROVE FALSE BY <4>1, <2>4, <2>3
          <5>   c.entries[p] = HVE(em, p) BY <4>1, <4>3, <2>4, <1>40
          <5>   c.entries[p] = log[i][p] BY <4>2, <2>4 DEF HPre
          <5>. QED BY <2>4
        <4>. QED BY <4>1, <4>2, <2>L, <2>3, <2>4 DEF HPre
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)'
        BY <3>2, <2>L, <2>c, DistinctRoles DEF HQCOK, HHolds
      <3>. QED BY <3>1 DEF HIQC
    <2>    HIDL'
      <3>   \A l \in Server : state[l] = Leader => log'[l] = log[l] BY <2>c, DistinctRoles
      <3>. QED BY DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>6, <1>47
\* step for former lemma LemHEPVirt
<1>82.              ASSUME HTypeOK, HIBEP, NEW e \in electionHistory, NEW L \in Seq(HEntSet),
        NEW n \in 1..Len(L), \A k \in 1..n : L[k] = HVE(e, k)
  PROVE HEPAt(L, n)
    <2> USE <1>82
    <2>1. e \in HHistSet /\ e.entries \in Seq(HEntSet) /\ e.term \in Nat /\ Len(e.entries) \in Nat BY <1>24
    <2>2. CASE n > Len(e.entries)
      <3>1. HVE(e, n) = HEnt(e.term) BY <2>1, <2>2, <1>21
      <3>   L[n].term = e.term BY <3>1, <2>1, <1>8
      <3>. QED BY <2>2 DEF HEPAt
    <2>3. CASE n <= Len(e.entries)
      <3>1. HEPAt(e.entries, n) BY <2>3, <1>26, <1>39
      <3>2. PICK e2 \in electionHistory : /\ e2.term = e.entries[n].term /\ Len(e2.entries) < n
                                         /\ \A k \in 1..n : e.entries[k] = HVE(e2, k)
        BY <3>1 DEF HEPAt
      <3>   \A k \in 1..n : HVE(e, k) = e.entries[k] BY <2>1, <2>3, <1>21
      <3>. QED BY <3>2 DEF HEPAt
    <2>. QED BY <2>1, <2>2, <2>3
\* step for former lemma LemActNoConflictB
<1>83.                     ASSUME GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower, AxLogOk(m.mdest, m),
        NoConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m),
        Len(log[m.mdest]) < m.mprevLogIndex + Len(m.mentries),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>83
    <2> DEFINE i == m.mdest
    <2> DEFINE pli == m.mprevLogIndex
    <2> DEFINE ents == m.mentries
    <2> DEFINE NN == Len(log[i])
    <2> DEFINE sfx == SubSeq(ents, NN - (pli + 1) + 2, Len(ents))
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ i \in Server /\ m \in HAEReq
          /\ pli \in Nat /\ ents \in Seq(HEntSet) /\ ents # <<>>
          /\ pli + 1 > commitIndex[i]
          /\ HasNoConflict(i, pli + 1, ents)
          /\ log' = [log EXCEPT ![i] = log[i] \o sfx]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config>>
      BY <2>m, <1>27 DEF NoConflictAppendEntriesRequest, HAEReq, messageVars, serverVars, candidateVars, leaderVars, configVars
    <2>U. /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config, durableState>>
          /\ i \in Server /\ state[i] = Follower /\ m.mterm = currentTerm[i]
      BY <2>1
    <2> USE <2>0, <2>U
    <2>2. PICK em \in electionHistory :
             /\ em.term = m.mterm
             /\ em.server = m.msource
             /\ pli >= 1 => m.mprevLogTerm = HVE(em, pli).term
             /\ \A k \in 1..Len(ents) : ents[k] = HVE(em, pli + k)
      BY DEF HIBMsg, HAEShaped
    <2>3. /\ log[i] \in Seq(HEntSet) /\ NN \in Nat /\ commitIndex[i] \in Nat /\ currentTerm[i] \in Nat
          /\ \A k \in 1..NN : log[i][k] \in HEntSet /\ log[i][k].term \in Nat
          /\ em \in HHistSet /\ em.term \in Nat /\ em.entries \in Seq(HEntSet) /\ Len(em.entries) \in Nat
          /\ pli <= NN /\ Len(ents) \in Nat /\ NN < pli + Len(ents)
          /\ (pli >= 1 => log[i][pli].term = m.mprevLogTerm)
          /\ pli \in Nat /\ ents \in Seq(HEntSet) /\ ents # <<>>
      BY <2>t, <2>1, <1>24 DEF AxLogOk
    <2>4. /\ sfx \in Seq(HEntSet) /\ Len(sfx) = pli + Len(ents) - NN
          /\ \A k \in 1..Len(sfx) : sfx[k] = ents[NN - pli + k]
      <3>1. NN - (pli + 1) + 2 \in Nat /\ NN - (pli + 1) + 2 >= 1 /\ NN - (pli + 1) + 2 <= Len(ents) BY <2>3
      <3>   /\ sfx \in Seq(HEntSet)
            /\ Len(sfx) = (IF NN - (pli + 1) + 2 <= Len(ents) THEN Len(ents) - (NN - (pli + 1) + 2) + 1 ELSE 0)
            /\ \A k \in 1..Len(ents) - (NN - (pli + 1) + 2) + 1 : sfx[k] = ents[NN - (pli + 1) + 2 + k - 1]
        BY <3>1, <2>1, <2>3, <1>71 DEF sfx
      <3>. QED BY <3>1, <2>3
    <2>5. /\ log[i] \o sfx \in Seq(HEntSet)
          /\ Len(log[i] \o sfx) = pli + Len(ents)
          /\ \A k \in 1..NN : (log[i] \o sfx)[k] = log[i][k]
          /\ \A k \in NN+1..pli + Len(ents) : (log[i] \o sfx)[k] = ents[k - pli]
      <3>   /\ log[i] \o sfx \in Seq(HEntSet) /\ Len(log[i] \o sfx) = NN + Len(sfx)
            /\ \A k \in 1..NN + Len(sfx) : (log[i] \o sfx)[k] = IF k <= NN THEN log[i][k] ELSE sfx[k - NN]
        BY <2>3, <2>4, ConcatProperties
      <3>. QED BY <2>4, <2>3
    <2>6. \A k \in 1..pli + Len(ents) : (log[i] \o sfx)[k] = HVE(em, k)
      <3> SUFFICES ASSUME NEW k \in 1..pli + Len(ents) PROVE (log[i] \o sfx)[k] = HVE(em, k) OBVIOUS
      <3>a. HVE(em, k) \in HEntSet BY <2>3, <1>21
      <3>1. CASE k <= pli
        <4>1. pli \in 1..NN /\ HEPAt(log[i], pli) BY <3>1, <2>3, <2>t, <1>26, <1>39
        <4>2. log[i][pli].term = HVE(em, pli).term BY <3>1, <2>2, <2>3
        <4>   \A kk \in 1..pli : log[i][kk] = HVE(em, kk) BY <4>1, <4>2, <2>3, <1>37
        <4>. QED BY <3>1, <2>5, <2>3
      <3>2. CASE pli < k /\ k <= NN
        <4>1. log[i][k].term = ents[k - pli].term BY <3>2, <2>1, <2>3 DEF HasNoConflict
        <4>2. ents[k - pli] = HVE(em, k) BY <3>2, <2>2, <2>3
        <4>4. log[i][k] \in HEntSet BY <3>2, <2>3
        <4>5. log[i][k].term = HVE(em, k).term BY <4>1, <4>2
        <4>   log[i][k] = HVE(em, k) BY <4>4, <4>5, <3>a, <1>6
        <4>. QED BY <3>2, <2>5
      <3>3. CASE NN < k
        <4>   ents[k - pli] = HVE(em, k) BY <3>3, <2>2, <2>3
        <4>. QED BY <3>3, <2>5, <2>3
      <3>. QED BY <3>1, <3>2, <3>3, <2>3
    <2>L. /\ log' \in [Server -> Seq(HEntSet)]
          /\ \A s \in Server \ {i} : log'[s] = log[s]
          /\ log'[i] \in Seq(HEntSet) /\ Len(log'[i]) = pli + Len(ents)
          /\ \A k \in 1..NN : log'[i][k] = log[i][k]
          /\ \A k \in 1..Len(log'[i]) : log'[i][k] = HVE(em, k)
          /\ HPre(log[i], log'[i])
      <3>1. log \in [Server -> Seq(HEntSet)] BY DEF HTypeOK
      <3>2. /\ log'[i] = log[i] \o sfx
            /\ \A s \in Server \ {i} : log'[s] = log[s]
            /\ log' \in [Server -> Seq(HEntSet)]
        BY <2>1, <2>5, <3>1
      <3>   HPre(log[i], log'[i]) BY <3>2, <2>5, <2>3 DEF HPre
      <3>. QED BY <3>2, <2>5, <2>6
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>tl, <1>51
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>c. \A c \in Server : state[c] # Follower => log'[c] = log[c] BY <2>L
    <2>7. HTypeOK' BY <2>L DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIPend' /\ HIMsg' /\ HIUnique' BY DEF HIDur, HIPend, HVV, HIMsg, HDV, HIUnique, HVoteRec, HVoteMsg, HVoteVG
    <2>    HIBEH' /\ HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIAEC' /\ HIHb' /\ HIAck' /\ HIBMsg'
      BY <2>a DEF HIBEH, HICH, HIC2, HILC, HICov, HIAEC, HIHb, HIAck, HIBMsg
    <2>    HIKD' BY <2>a DEF HIKD, HSentEv, HMIEv
    <2>   HIRole' /\ HIBCand' /\ HIBLeader' BY <2>c, DistinctRoles DEF HIRole, HDV, HIBCand, HIBLeader
    <2>    HIRQ'
      <3>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages : mm.msource \in Server BY <2>m
      <3>. QED BY <2>c, DistinctRoles DEF HIRQ
    <2>    HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY DEF HPV, HVoteRec, HVoteMsg, HVoteVG, HCanVote
      <3>. QED BY <1>63
    <2>    HIBEP'
      <3>   HEP(log'[i])
        <4> SUFFICES ASSUME NEW n \in 1..Len(log'[i]) PROVE HEPAt(log'[i], n) BY DEF HEP
        <4>   \A k \in 1..n : log'[i][k] = HVE(em, k) BY <2>L, <2>3
        <4>. QED BY <2>L, <1>82
      <3>   \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>. QED BY <2>a DEF HIBEP
    <2>    HIBTerm'
      <3>   \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm[i]
        <4> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k].term <= currentTerm[i] OBVIOUS
        <4>   HVE(em, k).term <= em.term BY <2>L, <2>3, <1>36
        <4>. QED BY <2>L, <2>2, <2>3
      <3>. QED BY <2>L DEF HIBTerm
    <2>    HIBMax'
      <3> SUFFICES ASSUME NEW s \in Server, state[s] = Leader
                   PROVE (/\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log[s])
                          /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                                (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[s]) =>
                                   mm.mprevLogIndex + Len(mm.mentries) <= Len(log[s]))'
        BY DEF HIBMax
      <3>1. log'[s] = log[s] BY <2>c, DistinctRoles
      <3>2. \A L \in HAllLogs' : L \in HAllLogs \/ L = log'[i] BY <2>L DEF HAllLogs
      <3>3. ASSUME NEW n \in 1..Len(log'[i]), log'[i][n].term = currentTerm[s] PROVE n <= Len(log[s])
        <4>1. CASE n <= NN
          <5>   log[i] \in HAllLogs BY <2>t, <1>26
          <5>   log[i][n].term = currentTerm[s] BY <4>1, <3>3, <2>L, <2>3
          <5>. QED BY <4>1, <2>3 DEF HIBMax
        <4>2. CASE n > NN
          <5>1. log'[i][n] = HVE(em, n) BY <2>L
          <5>2. CASE n <= Len(em.entries)
            <6>   HVE(em, n) = em.entries[n] BY <5>2, <2>3, <1>21
            <6>   em.entries \in HAllLogs BY <2>t, <1>26
            <6>. QED BY <5>1, <5>2, <3>3, <2>3 DEF HIBMax
          <5>3. CASE n > Len(em.entries)
            <6>1. HVE(em, n).term = em.term BY <5>3, <2>3, <1>36
            <6>2. m.mterm = currentTerm[s] BY <6>1, <5>1, <3>3, <2>2
            <6>   pli + Len(ents) <= Len(log[s]) BY <6>2 DEF HIBMax
            <6>. QED BY <2>L, <2>3
          <5>. QED BY <5>2, <5>3, <2>3
        <4>. QED BY <4>1, <4>2, <2>3
      <3>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
               (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[s]) => mm.mprevLogIndex + Len(mm.mentries) <= Len(log[s])
        BY DEF HIBMax
      <3>. QED BY <3>1, <3>2, <3>3 DEF HIBMax
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. HEv(v, t, n) BY DEF HEv, HSentEv, HMIEv
      <3>2. t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
        BY <3>1 DEF HIK
      <3>   HKP(log'[v], currentTerm[v], t, n)
        <4>1. CASE v # i BY <4>1, <3>2, <2>L
        <4>2. CASE v = i BY <4>2, <3>2, <2>L, <2>3, <1>69
        <4>. QED BY <4>1, <4>2
      <3>. QED BY <3>2, <2>a
    <2>    HIEL' BY <2>a DEF HIEL, HELOK, HEv, HSentEv, HMIEv
    <2>    HIVG' BY <2>c, <2>a, DistinctRoles DEF HIVG, HHolds, HEv, HSentEv, HMIEv
    <2>    HIC4'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                         /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY DEF HIC4
      <3>1. HCommitOK(log[s], commitIndex[s], currentTerm[s])
            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)
        BY DEF HIC4
      <3>2. CASE s # i BY <3>1, <3>2, <2>L DEF HCommitOK
      <3>3. CASE s = i
        <4>1. commitIndex[i] <= NN BY <3>1, <3>3 DEF HCommitOK
        <4>   commitIndex[i] <= Len(log'[i]) BY <4>1, <2>L, <2>3
        <4>   \A k \in 1..commitIndex[i] : log'[i][k] = log[i][k] BY <4>1, <2>L, <2>3
        <4>. QED BY <3>1, <3>3 DEF HCommitOK
      <3>. QED BY <3>2, <3>3
    <2>    HIQC'
      <3>1. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>2. \A c \in commitHistory : HPre(c.entries, log[i]) => HPre(c.entries, log'[i])
        <4>   \A c \in commitHistory : c.entries \in Seq(HEntSet) BY <1>25
        <4>. QED BY <2>L, <2>3, <1>14
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)'
        BY <3>2, <2>L, <2>c, DistinctRoles DEF HQCOK, HHolds
      <3>. QED BY <3>1 DEF HIQC
    <2>    HIDL'
      <3>   \A l \in Server : state[l] = Leader => log'[l] = log[l] BY <2>c, DistinctRoles
      <3>. QED BY DEF HIDL, HIDLAt, HDLen
    <2>. QED BY <2>7, <1>47
\* step for former lemma LemActNoConflictA
<1>84.                     ASSUME GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        AxLogOk(m.mdest, m),
        NoConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m),
        ~(Len(log[m.mdest]) < m.mprevLogIndex + Len(m.mentries)),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>84
    <2> DEFINE i == m.mdest
    <2> DEFINE pli == m.mprevLogIndex
    <2> DEFINE ents == m.mentries
    <2> DEFINE NN == Len(log[i])
    <2>0. HTypeOK BY <1>46
    <2>1. /\ i \in Server /\ m \in HAEReq /\ pli \in Nat /\ ents \in Seq(HEntSet) /\ Len(ents) \in Nat
          /\ log[i] \in Seq(HEntSet) /\ NN \in Nat /\ pli <= NN
          /\ log \in [Server -> Seq(HEntSet)] /\ commitIndex \in [Server -> Nat] /\ IsABag(messages) /\ IsABag(pendingMessages)
      BY <2>0, <1>28, <1>27 DEF HTypeOK, HBagOK, HAEReq, AxLogOk
    <2>2. SubSeq(ents, NN - (pli + 1) + 2, Len(ents)) = <<>> BY <2>1, SubSeqEmpty
    <2>3. log[i] \o SubSeq(ents, NN - (pli + 1) + 2, Len(ents)) = log[i] BY <2>1, <2>2, ConcatEmptySeq
    <2>4. log' = log
      <3>   log' = [log EXCEPT ![i] = log[i] \o SubSeq(ents, NN - (pli + 1) + 2, Len(ents))]
        BY DEF NoConflictAppendEntriesRequest
      <3>. QED BY <2>3, <2>1
    <2>5. UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex, commitIndex, config, durableState>>
      BY DEF NoConflictAppendEntriesRequest, messageVars, serverVars, candidateVars, leaderVars, configVars
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY <2>1, <2>5, <1>51
    <2>. QED BY <2>1, <2>4, <2>5, <1>50
\* step for former lemma LemRECommit
<1>85.               ASSUME RecordEvents, NEW i \in Server, commitIndex \in [Server -> Nat], NEW NCI \in Nat,
        commitIndex' = [commitIndex EXCEPT ![i] = NCI], log' = log, currentTerm' = currentTerm, state' = state
  PROVE /\ commitHistory' = commitHistory \cup
             (IF NCI > commitIndex[i]
              THEN {[server |-> i, term |-> currentTerm[i], entries |-> SubSeq(log[i], 1, NCI)]}
              ELSE {})
        /\ electionHistory' = electionHistory
    <2> USE <1>85
    <2>1. {k \in Server : commitIndex'[k] > commitIndex[k]} = IF NCI > commitIndex[i] THEN {i} ELSE {} OBVIOUS
    <2>2. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {} OBVIOUS
    <2>3. commitHistory' = commitHistory \cup {[server |-> s, term |-> currentTerm'[s],
             entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {k \in Server : commitIndex'[k] > commitIndex[k]}}
      BY DEF RecordEvents
    <2>4. electionHistory' = electionHistory \cup {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] :
              s \in {k \in Server : state[k] # Leader /\ state'[k] = Leader}}
      BY DEF RecordEvents
    <2>5. commitIndex'[i] = NCI OBVIOUS
    <2>6. CASE NCI > commitIndex[i]
      <3>   {[server |-> s, term |-> currentTerm'[s], entries |-> SubSeq(log'[s], 1, commitIndex'[s])] :
               s \in {k \in Server : commitIndex'[k] > commitIndex[k]}}
            = {[server |-> i, term |-> currentTerm[i], entries |-> SubSeq(log[i], 1, NCI)]}
        BY <2>1, <2>5, <2>6
      <3>. QED BY <2>2, <2>3, <2>4, <2>6, Zenon
    <2>7. CASE ~(NCI > commitIndex[i])
      BY <2>1, <2>2, <2>3, <2>4, <2>7, Zenon
    <2>. QED BY <2>6, <2>7
\* step for former lemma LemADGen
<1>86.            ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower,
        NEW em \in electionHistory, em.term = m.mterm, em.server = m.msource,
        NEW NCI, NEW MI, AxADPre(m, em, NCI, MI),
        messages' = WithoutMessage(m, messages),
        UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>,
        RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>86
    <2> DEFINE i == m.mdest
    <2> DEFINE j == m.msource
    <2> DEFINE T == currentTerm[i]
    <2> DEFINE CI == commitIndex[i]
    <2> DEFINE resp == [mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype, mterm |-> T, msuccess |-> TRUE,
                        mmatchIndex |-> MI, msource |-> i, mdest |-> j]
    <2> DEFINE Cn == [server |-> i, term |-> T, entries |-> SubSeq(log[i], 1, NCI)]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>pre. /\ NCI \in Nat /\ NCI >= commitIndex[m.mdest]
            /\ commitIndex' = [commitIndex EXCEPT ![m.mdest] = NCI]
            /\ NCI > commitIndex[m.mdest] => (NCI <= m.mcommitIndex /\ NCI <= Len(log[m.mdest]) /\ (\A k \in 1..NCI : log[m.mdest][k] = HVE(em, k)))
            /\ MI \in Nat
            /\ MI >= 1 => (MI <= Len(log[m.mdest]) /\ (\A k \in 1..MI : log[m.mdest][k] = HVE(em, k)))
            /\ \A l \in Server : (state[l] = Leader /\ currentTerm[l] = m.mterm) => MI <= HDLen(l)
            /\ pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                   mterm |-> currentTerm[m.mdest], msuccess |-> TRUE, mmatchIndex |-> MI,
                   msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
      BY DEF AxADPre
    <2> USE <2>pre
    <2>1. /\ i \in Server /\ j \in Server /\ i \in InitServer /\ j \in InitServer
          /\ m \in HAEReq /\ T \in Nat /\ CI \in Nat
          /\ log[i] \in Seq(HEntSet) /\ Len(log[i]) \in Nat
          /\ \A k \in 1..Len(log[i]) : log[i][k] \in HEntSet
          /\ em \in HHistSet /\ em.term \in Nat /\ em.entries \in Seq(HEntSet)
          /\ m.mcommitIndex \in Nat
      <3>1. i \in Server /\ j \in Server /\ i \in InitServer /\ j \in InitServer /\ m \in HAEReq BY <2>m, <1>27
      <3>   em \in HHistSet /\ em.term \in Nat /\ em.entries \in Seq(HEntSet) BY <2>0, <1>24
      <3>   T \in Nat /\ CI \in Nat /\ log[i] \in Seq(HEntSet) /\ Len(log[i]) \in Nat
            /\ \A k \in 1..Len(log[i]) : log[i][k] \in HEntSet
        BY <3>1, <2>t
      <3>. QED BY <3>1 DEF HAEReq
    <2>2. /\ IsABag(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ resp \in HAEResp /\ resp \in HMsgSet
          /\ IsABag(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {resp}
          /\ ~HGranted(resp) /\ resp.mtype = AppendEntriesResponse /\ resp.msuccess = TRUE
          /\ resp.mtype # RequestVoteRequest /\ resp.mtype # AppendEntriesRequest
          /\ resp.mterm = T /\ resp.msource = i /\ resp.mdest = j /\ resp.mmatchIndex = MI
      <3>   resp \in HAEResp BY <2>1 DEF HAEResp, HAEReq
      <3>. QED BY <2>t, <1>12, <1>10, DistinctMessageTypes DEF HMsgSet, HGranted
    <2>3. /\ commitIndex' \in [Server -> Nat]
          /\ commitIndex'[i] = NCI /\ \A s \in Server \ {i} : commitIndex'[s] = commitIndex[s]
      BY <2>tl, <2>1
    <2>4. commitHistory' = commitHistory \cup (IF NCI > CI THEN {Cn} ELSE {}) /\ electionHistory' = electionHistory
      BY <2>tl, <2>1, <1>85
    <2> USE <2>0, <2>1, <2>2, <2>3
    <2>h. electionHistory' = electionHistory BY <2>4
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2>cp. NCI > CI => /\ Cn \in HCHSet /\ Cn.entries \in Seq(HEntSet) /\ Len(Cn.entries) = NCI
                       /\ \A k \in 1..NCI : Cn.entries[k] = log[i][k] /\ Cn.entries[k] = HVE(em, k)
                       /\ \E c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                                   /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
      <3> SUFFICES ASSUME NCI > CI
                   PROVE /\ Cn \in HCHSet /\ Cn.entries \in Seq(HEntSet) /\ Len(Cn.entries) = NCI
                         /\ \A k \in 1..NCI : Cn.entries[k] = log[i][k] /\ Cn.entries[k] = HVE(em, k)
                         /\ \E c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                                     /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
        OBVIOUS
      <3>1. NCI <= m.mcommitIndex /\ NCI <= Len(log[i]) /\ \A k \in 1..NCI : log[i][k] = HVE(em, k) OBVIOUS
      <3>2. SubSeq(log[i], 1, NCI) \in Seq(HEntSet) /\ Len(SubSeq(log[i], 1, NCI)) = NCI
            /\ \A k \in 1..NCI : SubSeq(log[i], 1, NCI)[k] = log[i][k]
        BY <3>1, <1>71
      <3>3. Cn \in HCHSet BY <3>2 DEF HCHSet
      <3>4. PICK c2 \in commitHistory : HFull(c2) /\ c2.term <= m.mterm /\ m.mcommitIndex <= Len(c2.entries)
        BY <3>1 DEF HIAEC
      <3>5. c2.term \in Nat /\ c2.entries \in Seq(HEntSet) BY <1>25
      <3>   \A k \in 1..NCI : c2.entries[k] = HVE(em, k) BY <3>1, <3>4, <3>5, <1>40
      <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5
    <2>c. \A c \in commitHistory' : c \in commitHistory \/ (NCI > CI /\ c = Cn) BY <2>4
    <2> USE <2>h
    <2>b. \A v, c, t : HVoteRec(v, c, t)' => HVoteRec(v, c, t) BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>d. \A v, t, n : (HEv(v, t, n)' => (HEv(v, t, n) \/ (v = i /\ t = T /\ n <= MI)))
                       /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
      BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg
    <2>e. \A v, c : HHolds(v, c)' => HHolds(v, c) BY DEF HHolds
    <2>5. HTypeOK' BY DEF HTypeOK, HBagOK
    <2>   HIDur'
      <3>   durableState[i].commitIndex \in Nat BY <2>t
      <3>. QED BY DEF HIDur
    <2>   HIRole' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader'
      BY <2>a DEF HIRole, HDV, HIBEP, HIBEH, HIBTerm, HIBCand, HIBLeader, HAllLogs
    <2>   HIPend' /\ HIMsg' BY DEF HIPend, HVV, HIDur, HIMsg, HDV
    <2>   HIUnique' /\ HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY <2>b DEF HPV, HCanVote
      <3>. QED BY <2>b, <1>63 DEF HIUnique
    <2>    HIBMsg' /\ HIBMax' /\ HIHb' /\ HIRQ' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIHb, HIRQ
    <2>    HIAck' BY DEF HIAck
    <2>    HICH' BY <2>c, <2>cp DEF HICH
    <2>    HIC2'
      <3>   NCI > CI => \E e \in electionHistory : e.term = Cn.term /\ \A k \in 1..Len(Cn.entries) : Cn.entries[k] = HVE(e, k)
        BY <2>cp
      <3>. QED BY <2>c DEF HIC2
    <2>    HILC'
      <3>   NCI > CI => \A e \in electionHistory : Cn.term < e.term => HPre(Cn.entries, e.entries)
        <4> SUFFICES ASSUME NCI > CI, NEW e \in electionHistory, Cn.term < e.term PROVE HPre(Cn.entries, e.entries)
          OBVIOUS
        <4>1. PICK c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                         /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
          BY <2>cp
        <4>2. c2.term \in Nat /\ c2.entries \in Seq(HEntSet) /\ e.term \in Nat /\ e.entries \in Seq(HEntSet) BY <1>25, <1>24
        <4>   HPre(c2.entries, e.entries) BY <4>1, <4>2 DEF HILC
        <4>   HPre(Cn.entries, c2.entries) BY <4>1, <4>2, <2>cp DEF HPre
        <4>. QED BY <4>2, <2>cp, <1>14
      <3>. QED BY <2>c, <2>h DEF HILC
    <2>    HICov'
      <3>   NCI > CI => \E c2 \in commitHistory' : HFull(c2) /\ c2.term <= Cn.term /\ HPre(Cn.entries, c2.entries)
        <4> SUFFICES ASSUME NCI > CI PROVE \E c2 \in commitHistory' : HFull(c2) /\ c2.term <= Cn.term /\ HPre(Cn.entries, c2.entries)
          OBVIOUS
        <4>1. PICK c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                         /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
          BY <2>cp
        <4>2. c2.entries \in Seq(HEntSet) BY <1>25
        <4>   HPre(Cn.entries, c2.entries) BY <4>1, <4>2, <2>cp DEF HPre
        <4>. QED BY <4>1, <2>4
      <3>   \A c \in commitHistory : Len(c.entries) >= 1 =>
               \E c2 \in commitHistory' : HFull(c2) /\ c2.term <= c.term /\ HPre(c.entries, c2.entries)
        BY <2>4 DEF HICov
      <3>. QED BY <2>c DEF HICov
    <2>    HIC4'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                         /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY DEF HIC4
      <3>1. HCommitOK(log[s], commitIndex[s], currentTerm[s])
            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)
        BY DEF HIC4
      <3>2. HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY <3>1, <2>4 DEF HCommitOK
      <3>3. CASE s # i \/ ~(NCI > CI) BY <3>1, <3>2, <3>3, <2>4 DEF HCommitOK
      <3>4. CASE s = i /\ NCI > CI
        <4>1. PICK c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                         /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
          BY <3>4, <2>cp
        <4>   NCI <= Len(log[i]) /\ \A k \in 1..NCI : log[i][k] = c2.entries[k] BY <3>4, <4>1, <2>cp
        <4>. QED BY <3>2, <3>4, <4>1, <2>4 DEF HCommitOK
      <3>. QED BY <3>3, <3>4
    <2>    HIAEC'
      <3>   \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
               (mm.mtype = AppendEntriesRequest /\ mm.mcommitIndex >= 1) =>
                  \E c \in commitHistory : HFull(c) /\ c.term <= mm.mterm /\ mm.mcommitIndex <= Len(c.entries)
        BY DEF HIAEC
      <3>. QED BY <2>4 DEF HIAEC
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. CASE HEv(v, t, n) BY <3>1, <2>a DEF HIK
      <3>2. CASE v = i /\ t = T /\ n <= MI
        <4>1. n <= Len(log[i]) /\ \A k \in 1..n : log[i][k] = HVE(em, k) BY <3>2
        <4>2. HPre(HVLog(em, n), log[i]) BY <4>1, <1>23
        <4>3. \A et \in electionHistory : et.term = t => et = em BY <3>2, <1>29
        <4>   HKP(log[i], T, t, n) BY <4>2, <4>3 DEF HKP
        <4>. QED BY <3>2, <2>a
      <3>. QED BY <3>1, <3>2, <2>d
    <2>    HIKD' BY <2>a, <2>d DEF HIKD
    <2>    HIEL'
      <3> SUFFICES ASSUME NEW e \in electionHistory
                   PROVE \E Q \in Quorum(InitServer) : \A v \in Q :
                           durableState[v].currentTerm >= e.term /\ HELOK(e, v)'
        BY DEF HIEL
      <3>1. PICK Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term /\ HELOK(e, v)
        BY DEF HIEL
      <3>   \A v \in Q : HELOK(e, v)'
        <4> SUFFICES ASSUME NEW v \in Q, NEW et \in electionHistory, NEW n \in Nat,
                            et.term < e.term, n > Len(et.entries), HEv(v, et.term, n)'
                     PROVE HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1)
          BY <2>a DEF HELOK
        <4>1. v \in Server BY InitServerSubset DEF Quorum
        <4>2. et.term \in Nat /\ e.term \in Nat BY <1>24
        <4>   HEv(v, et.term, n)
          <5>   ~(v = i /\ et.term = T)
            <6>   durableState[i].currentTerm <= T /\ durableState[i].currentTerm \in Nat BY <2>t DEF HIDur
            <6>. QED BY <3>1, <4>2
          <5>. QED BY <2>d
        <4>. QED BY <3>1 DEF HELOK
      <3>. QED BY <3>1
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) BY <2>e
      <3>2. currentTerm[c] <= currentTerm[v] BY <3>1, <2>t, <1>35
      <3>   \A et \in electionHistory, n \in Nat : (et.term < currentTerm[c] /\ HEv(v, et.term, n)') => HEv(v, et.term, n)
        BY <3>2, <2>d, <2>t, <1>24
      <3>. QED BY <3>1, <2>a DEF HIVG
    <2>    HIQC'
      <3>1. \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)' BY <2>e DEF HQCOK
      <3>2. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>   (NCI > CI /\ HFull(Cn)) => \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(Cn, k)'
        <4> SUFFICES ASSUME NCI > CI, HFull(Cn) PROVE \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(Cn, k)'
          OBVIOUS
        <4>1. PICK c2 \in commitHistory : /\ HFull(c2) /\ c2.term <= T /\ NCI <= Len(c2.entries)
                                         /\ \A k \in 1..NCI : Cn.entries[k] = c2.entries[k]
          BY <2>cp
        <4>2. c2.term \in Nat /\ c2.entries \in Seq(HEntSet) BY <1>25
        <4>3. c2.term = T
          <5>1. Cn.entries[NCI].term = T BY DEF HFull
          <5>   c2.entries[NCI].term = T BY <5>1, <4>1, <2>cp
          <5>   c2.entries[NCI].term <= c2.term BY <4>1, <4>2, <2>cp, <1>41
          <5>. QED BY <4>1, <4>2
        <4>4. HPre(Cn.entries, c2.entries) BY <4>1, <4>2, <2>cp DEF HPre
        <4>5. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c2, k) BY <4>1 DEF HIQC
        <4>   \A k \in Q : HQCOK(Cn, k)'
          <5> SUFFICES ASSUME NEW k \in Q PROVE HQCOK(Cn, k)' OBVIOUS
          <5>1. k \in Server BY <3>2
          <5>2. HQCOK(c2, k) BY <4>5
          <5>3. \A L \in Seq(HEntSet) : HPre(c2.entries, L) => HPre(Cn.entries, L) BY <4>2, <4>4, <2>cp, <1>14
          <5>4. log[k] \in Seq(HEntSet) /\ durableState[k].logEntries \in Seq(HEntSet) BY <5>1, <2>t
          <5>5. \A c3 \in Server : log[c3] \in Seq(HEntSet) BY <2>t
          <5>   \A c3 \in Server : (HHolds(k, c3)' /\ currentTerm[c3] > Cn.term) => HPre(Cn.entries, log[c3])
            BY <5>2, <5>3, <5>5, <4>3, <2>e DEF HQCOK
          <5>. QED BY <5>2, <5>3, <5>4, <4>3 DEF HQCOK
        <4>. QED OBVIOUS
      <3>. QED BY <3>1, <3>2, <2>c DEF HIQC
    <2>    HIDL'
      <3> SUFFICES ASSUME NEW l \in Server, state[l] = Leader PROVE HIDLAt(l)' BY DEF HIDL, HIDLAt
      <3>1. HIDLAt(l) BY DEF HIDL
      <3>2. l # i BY DistinctRoles
      <3>3. currentTerm[l] = T => l = j
        <4> SUFFICES ASSUME currentTerm[l] = T PROVE l = j OBVIOUS
        <4>1. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l] BY DEF HIElec
        <4>   el = em BY <4>1, <1>29
        <4>. QED BY <4>1
      <3>   (NCI > CI /\ currentTerm[l] = T) => NCI <= HDLen(l)
        <4> SUFFICES ASSUME NCI > CI, currentTerm[l] = T PROVE NCI <= HDLen(l) OBVIOUS
        <4>   m.mcommitIndex <= commitIndex[l] BY <3>1, <3>3 DEF HIDLAt
        <4>   commitIndex[l] <= HDLen(l) /\ HDLen(l) \in Nat BY <3>1, <2>t DEF HIDLAt, HDLen
        <4>. QED BY <2>tl
      <3>   currentTerm[l] = T => MI <= HDLen(l) OBVIOUS
      <3>   \A mm \in DOMAIN pendingMessages : mm.mtype = AppendEntriesResponse => mm.mmatchIndex \in Nat
        BY <2>m, <1>27 DEF HAEResp
      <3>. QED BY <3>1, <3>2, <3>3, <2>4 DEF HIDLAt, HDLen
    <2>. QED BY <2>5, <1>47
\* step for former lemma LemAgreeEm
<1>87.              ASSUME HTypeOK, HIBEP, HIElec, NEW L \in Seq(HEntSet), \A n \in 1..Len(L) : HEPAt(L, n),
        NEW em \in electionHistory, NEW P \in Nat, NEW E \in Seq(HEntSet), P <= Len(L),
        P >= 1 => L[P].term = HVE(em, P).term,
        \A k \in 1..Len(E) : E[k] = HVE(em, P + k),
        \A k \in 1..Len(E) : P + k <= Len(L) => L[P + k].term = E[k].term,
        NEW X \in Nat, X <= Len(L), X <= P + Len(E)
  PROVE \A k \in 1..X : L[k] = HVE(em, k)
    <2> USE <1>87
    <2>0. em \in HHistSet /\ Len(L) \in Nat /\ Len(E) \in Nat /\ \A k \in 1..Len(L) : L[k] \in HEntSet BY <1>24, <1>9
    <2> SUFFICES ASSUME NEW k \in 1..X PROVE L[k] = HVE(em, k) OBVIOUS
    <2>a. HVE(em, k) \in HEntSet /\ L[k] \in HEntSet BY <2>0, <1>21
    <2>1. CASE k <= P
      <3>   \A kk \in 1..P : L[kk] = HVE(em, kk) BY <2>1, <2>0, <1>37
      <3>. QED BY <2>1
    <2>2. CASE k > P
      <3>   L[k].term = E[k - P].term BY <2>2, <2>0
      <3>   E[k - P] = HVE(em, k) BY <2>2, <2>0
      <3>. QED BY <2>a, <1>6
    <2>. QED BY <2>1, <2>2
\* step for former lemma LemNoLackTerm
<1>88.                 ASSUME HTypeOK, NEW et \in electionHistory, NEW n, NEW T \in Nat, et.term = T
  PROVE ~HLack(et, n, T)
    BY <1>88, <1>24 DEF HLack
\* step for former lemma LemFuncId
<1>89.             ASSUME NEW f, NEW S, f \in [S -> Nat], NEW i \in S PROVE [f EXCEPT ![i] = f[i]] = f
    BY <1>89, Zenon
\* step for former lemma LemADCommon
<1>90.               ASSUME GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>
  PROVE /\ m.mdest \in Server /\ m.msource \in Server /\ m \in HAEReq
        /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HEntSet) /\ m.mcommitIndex \in Nat /\ m.mterm \in Nat
        /\ Len(m.mentries) \in Nat
        /\ \E em \in electionHistory :
              /\ em.term = m.mterm
              /\ em.server = m.msource
              /\ m.mprevLogIndex >= 1 => m.mprevLogTerm = HVE(em, m.mprevLogIndex).term
              /\ \A k \in 1..Len(m.mentries) : m.mentries[k] = HVE(em, m.mprevLogIndex + k)
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>
    <2> USE <1>90
    <2>0. HTypeOK /\ HIBMsg BY <1>46
    <2>1. m \in HMsgSet BY <2>0, <1>28
    <2>2. m \in HAEReq /\ m.mdest \in Server /\ m.msource \in Server BY <2>1, <1>27
    <2>   m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HEntSet) /\ m.mcommitIndex \in Nat /\ m.mterm \in Nat
          /\ Len(m.mentries) \in Nat
      BY <2>2, <1>9 DEF HAEReq
    <2>   \E em \in electionHistory :
             /\ em.term = m.mterm
             /\ em.server = m.msource
             /\ m.mprevLogIndex >= 1 => m.mprevLogTerm = HVE(em, m.mprevLogIndex).term
             /\ \A k \in 1..Len(m.mentries) : m.mentries[k] = HVE(em, m.mprevLogIndex + k)
      BY <2>0 DEF HIBMsg, HAEShaped
    <2>   messages' = WithoutMessage(m, messages)
          /\ UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>
      BY DEF AppendEntriesAlreadyDone, Reply, ReplyDirect, serverVars, configVars, candidateVars, leaderVars
    <2>. QED BY <2>2
\* step for former lemma LemActAD1
<1>91.             ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower,
        AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m),
        m.mprevLogIndex + 1 <= commitIndex[m.mdest], m.msubtype = "heartbeat",
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>91
    <2> DEFINE i == m.mdest
    <2> DEFINE CI == commitIndex[i]
    <2> DEFINE mci == m.mcommitIndex
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>1. /\ i \in Server /\ m.msource \in Server /\ m \in HAEReq
          /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HEntSet) /\ mci \in Nat /\ m.mterm \in Nat
          /\ messages' = WithoutMessage(m, messages)
          /\ UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>
      BY <1>90
    <2>2. PICK em \in electionHistory : em.term = m.mterm /\ em.server = m.msource BY <1>90
    <2>3. CI \in Nat /\ log[i] \in Seq(HEntSet) /\ currentTerm[i] \in Nat /\ commitIndex \in [Server -> Nat]
      BY <2>0, <2>1 DEF HTypeOK
    <2>4. m.mprevLogIndex = 0 /\ Len(m.mentries) = 0 BY <2>0 DEF HIHb
    <2>5. commitIndex' = [commitIndex EXCEPT ![i] = Max({CI, mci})] BY DEF AppendEntriesAlreadyDone, CommitTo
    <2>6. Max({CI, mci}) = IF CI >= mci THEN CI ELSE mci BY <2>1, <2>3, <1>3
    <2>7. pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE, mmatchIndex |-> 0,
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
      <3>   pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE,
               mmatchIndex |-> IF m.msubtype = "heartbeat" \/ m.mprevLogIndex + 1 > commitIndex[m.mdest]
                               THEN m.mprevLogIndex + Len(m.mentries) ELSE commitIndex[m.mdest],
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
        BY DEF AppendEntriesAlreadyDone, Reply, ReplyDirect
      <3>. QED BY <2>4
    <2>8. Max({CI, mci}) > CI => (Max({CI, mci}) <= mci /\ Max({CI, mci}) <= Len(log[i])
                                 /\ (\A k \in 1..Max({CI, mci}) : log[i][k] = HVE(em, k)))
      <3> SUFFICES ASSUME Max({CI, mci}) > CI
                   PROVE Max({CI, mci}) <= mci /\ Max({CI, mci}) <= Len(log[i])
                         /\ (\A k \in 1..Max({CI, mci}) : log[i][k] = HVE(em, k))
        OBVIOUS
      <3>1. Max({CI, mci}) = mci /\ mci >= 1 BY <2>6, <2>3, <2>1
      <3>2. HHbMsg(m, i, currentTerm[i], mci) BY <2>1 DEF HHbMsg
      <3>3. HEv(i, currentTerm[i], mci) BY <3>2 DEF HEv, HSentEv
      <3>4. HKP(log[i], currentTerm[i], currentTerm[i], mci) BY <3>3, <3>1, <2>3, <2>1, <2>0 DEF HIK
      <3>   HPre(HVLog(em, mci), log[i]) \/ HLack(em, mci, currentTerm[i]) BY <3>4, <2>2 DEF HKP
      <3>   ~HLack(em, mci, currentTerm[i]) BY <2>2, <2>3, <2>0, <1>88
      <3>   em \in HHistSet BY <2>0, <1>24
      <3>. QED BY <3>1, <2>1, <2>3, <1>23
    <2>9. \A l \in Server : 0 <= HDLen(l) BY <2>0, <1>60 DEF HDLen
    <2>    AxADPre(m, em, Max({CI, mci}), 0) BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9 DEF AxADPre
    <2>. QED BY <2>1, <2>2, <1>86
\* step for former lemma LemActAD2
<1>92.             ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower,
        AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m),
        m.mprevLogIndex + 1 <= commitIndex[m.mdest], m.msubtype # "heartbeat",
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>92
    <2> DEFINE i == m.mdest
    <2> DEFINE CI == commitIndex[i]
    <2> DEFINE T == currentTerm[i]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>1. /\ i \in Server /\ m.msource \in Server /\ m \in HAEReq
          /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HEntSet) /\ m.mterm \in Nat
          /\ messages' = WithoutMessage(m, messages)
          /\ UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>
      BY <1>90
    <2>2. PICK em \in electionHistory : em.term = m.mterm /\ em.server = m.msource BY <1>90
    <2>3. CI \in Nat /\ log[i] \in Seq(HEntSet) /\ T \in Nat /\ commitIndex \in [Server -> Nat]
      BY <2>0, <2>1 DEF HTypeOK
    <2>5. commitIndex' = [commitIndex EXCEPT ![i] = CI]
      <3>   commitIndex' = commitIndex BY DEF AppendEntriesAlreadyDone
      <3>. QED BY <2>3, <2>1, <1>89
    <2>7. pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE, mmatchIndex |-> CI,
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
      <3>   pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE,
               mmatchIndex |-> IF m.msubtype = "heartbeat" \/ m.mprevLogIndex + 1 > commitIndex[m.mdest]
                               THEN m.mprevLogIndex + Len(m.mentries) ELSE commitIndex[m.mdest],
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
        BY DEF AppendEntriesAlreadyDone, Reply, ReplyDirect
      <3>. QED BY <2>1, <2>3
    <2>8. CI >= 1 => \E c \in commitHistory : /\ HFull(c) /\ c.term <= T /\ CI <= Len(c.entries)
                                            /\ \A k \in 1..CI : log[i][k] = c.entries[k]
      BY <2>0, <2>1 DEF HIC4, HCommitOK
    <2>9. CI >= 1 => (CI <= Len(log[i]) /\ (\A k \in 1..CI : log[i][k] = HVE(em, k)))
      <3> SUFFICES ASSUME CI >= 1 PROVE CI <= Len(log[i]) /\ (\A k \in 1..CI : log[i][k] = HVE(em, k)) OBVIOUS
      <3>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= T /\ CI <= Len(c.entries)
                                      /\ \A k \in 1..CI : log[i][k] = c.entries[k]
        BY <2>8
      <3>2. c.term \in Nat /\ c.entries \in Seq(HEntSet) BY <2>0, <1>25
      <3>   \A k \in 1..CI : c.entries[k] = HVE(em, k) BY <3>1, <3>2, <2>2, <2>3, <2>0, <1>40
      <3>   CI <= Len(log[i]) BY <2>0, <2>1 DEF HIC4, HCommitOK
      <3>. QED BY <3>1
    <2>10. \A l \in Server : (state[l] = Leader /\ currentTerm[l] = m.mterm) => CI <= HDLen(l)
      <3> SUFFICES ASSUME NEW l \in Server, state[l] = Leader, currentTerm[l] = m.mterm PROVE CI <= HDLen(l) OBVIOUS
      <3>0. HDLen(l) \in Nat BY <2>0, <1>60 DEF HDLen
      <3>1. CASE CI = 0 BY <3>1, <3>0
      <3>2. CASE CI >= 1
        <4>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= T /\ CI <= Len(c.entries)
                                        /\ \A k \in 1..CI : log[i][k] = c.entries[k]
          BY <2>8, <3>2
        <4>2. c.term \in Nat /\ c.entries \in Seq(HEntSet) /\ Len(c.entries) \in Nat BY <2>0, <1>25, <1>9
        <4>3. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l] BY <2>0 DEF HIElec
        <4>4. el.entries \in Seq(HEntSet) /\ Len(el.entries) \in Nat BY <2>0, <1>24, <1>9
        <4>   Len(c.entries) <= HDLen(l)
          <5>1. CASE c.term = T BY <5>1, <2>0 DEF HIDL, HIDLAt
          <5>2. CASE c.term < T
            <6>   HPre(c.entries, el.entries) BY <5>2, <4>3, <2>0 DEF HILC
            <6>   Len(el.entries) <= HDLen(l) BY <4>3, <2>0 DEF HIDL, HIDLAt
            <6>. QED BY <4>2, <4>4, <3>0 DEF HPre
          <5>. QED BY <5>1, <5>2, <4>1, <4>2, <2>3
        <4>. QED BY <4>1, <4>2, <3>0, <2>3
      <3>. QED BY <3>1, <3>2, <2>3
    <2>    AxADPre(m, em, CI, CI) BY <2>1, <2>3, <2>5, <2>7, <2>9, <2>10 DEF AxADPre
    <2>. QED BY <2>1, <2>2, <1>86
\* step for former lemma LemActAD3
<1>93.             ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        m.mterm = currentTerm[m.mdest], state[m.mdest] = Follower, AxLogOk(m.mdest, m),
        AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m),
        ~(m.mprevLogIndex + 1 <= commitIndex[m.mdest]),
        UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>93
    <2> DEFINE i == m.mdest
    <2> DEFINE CI == commitIndex[i]
    <2> DEFINE mci == m.mcommitIndex
    <2> DEFINE pli == m.mprevLogIndex
    <2> DEFINE ents == m.mentries
    <2> DEFINE X == pli + Len(ents)
    <2> DEFINE NCI == Max({CI, Min({mci, X})})
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>1. /\ i \in Server /\ m.msource \in Server /\ m \in HAEReq
          /\ pli \in Nat /\ ents \in Seq(HEntSet) /\ mci \in Nat /\ m.mterm \in Nat /\ Len(ents) \in Nat
          /\ messages' = WithoutMessage(m, messages)
          /\ UNCHANGED <<currentTerm, state, votedFor, log, config, durableState, votesResponded, votesGranted, matchIndex>>
      BY <1>90
    <2>2. PICK em \in electionHistory :
             /\ em.term = m.mterm
             /\ em.server = m.msource
             /\ pli >= 1 => m.mprevLogTerm = HVE(em, pli).term
             /\ \A k \in 1..Len(ents) : ents[k] = HVE(em, pli + k)
      BY <1>90
    <2>3. /\ CI \in Nat /\ log[i] \in Seq(HEntSet) /\ currentTerm[i] \in Nat /\ commitIndex \in [Server -> Nat]
          /\ Len(log[i]) \in Nat /\ pli <= Len(log[i])
          /\ (pli >= 1 => log[i][pli].term = m.mprevLogTerm)
      BY <2>0, <2>1, <1>60 DEF AxLogOk
    <2>4. /\ (ents = <<>> \/ (X <= Len(log[i]) /\ HasNoConflict(i, pli + 1, ents)))
          /\ commitIndex' = [commitIndex EXCEPT ![i] = NCI]
      BY DEF AppendEntriesAlreadyDone, CommitTo
    <2>5. X \in Nat /\ X <= Len(log[i]) /\ \A k \in 1..X : log[i][k] = HVE(em, k)
      <3>1. X <= Len(log[i])
        <4>1. CASE ents = <<>> BY <4>1, <2>3, <2>1
        <4>2. CASE ents # <<>> BY <4>2, <2>4
        <4>. QED BY <4>1, <4>2
      <3>2. \A k \in 1..Len(ents) : pli + k <= Len(log[i]) => log[i][pli + k].term = ents[k].term
        <4>1. CASE ents = <<>> BY <4>1, <2>1
        <4>2. CASE ents # <<>> BY <4>2, <2>4, <2>1, <2>3 DEF HasNoConflict
        <4>. QED BY <4>1, <4>2
      <3>3. \A n \in 1..Len(log[i]) : HEPAt(log[i], n) BY <2>0, <2>1, <2>3, <1>26, <1>39
      <3>4. pli >= 1 => log[i][pli].term = HVE(em, pli).term BY <2>2, <2>3
      <3>   \A k \in 1..X : log[i][k] = HVE(em, k)
        BY <3>1, <3>2, <3>3, <3>4, <2>0, <2>1, <2>2, <2>3, <1>87
      <3>. QED BY <3>1, <2>1, <2>3
    <2>6. NCI \in Nat /\ NCI >= CI /\ (NCI > CI => (NCI = Min({mci, X}) /\ NCI <= mci /\ NCI <= X))
      <3>1. Min({mci, X}) = IF mci <= X THEN mci ELSE X BY <2>1, <2>5, <1>4
      <3>2. Min({mci, X}) \in Nat BY <3>1, <2>1, <2>5
      <3>   NCI = IF CI >= Min({mci, X}) THEN CI ELSE Min({mci, X}) BY <3>2, <2>3, <1>3
      <3>. QED BY <3>1, <3>2, <2>1, <2>3, <2>5
    <2>7. pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE, mmatchIndex |-> X,
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
      <3>   pendingMessages' = WithMessage([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
               mterm |-> currentTerm[m.mdest], msuccess |-> TRUE,
               mmatchIndex |-> IF m.msubtype = "heartbeat" \/ m.mprevLogIndex + 1 > commitIndex[m.mdest]
                               THEN m.mprevLogIndex + Len(m.mentries) ELSE commitIndex[m.mdest],
               msource |-> m.mdest, mdest |-> m.msource], pendingMessages)
        BY DEF AppendEntriesAlreadyDone, Reply, ReplyDirect
      <3>. QED BY <2>1, <2>3
    <2>8. \A l \in Server : (state[l] = Leader /\ currentTerm[l] = m.mterm) => X <= HDLen(l)
      <3> SUFFICES ASSUME NEW l \in Server, state[l] = Leader, currentTerm[l] = m.mterm PROVE X <= HDLen(l) OBVIOUS
      <3>1. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l] BY <2>0 DEF HIElec
      <3>2. el = em BY <3>1, <2>2, <2>0, <1>29
      <3>   l = m.msource BY <3>1, <3>2, <2>2
      <3>. QED BY <2>0 DEF HIDL, HIDLAt
    <2>   AxADPre(m, em, NCI, X) BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF AxADPre
    <2>. QED BY <2>1, <2>2, <1>86
\* step for former lemma LemACIUnfold
<1>94.                ASSUME HTypeOK, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE /\ state[i] = Leader
        /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({commitIndex[i], AxNewCI(i)})]
        /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted,
                       matchIndex, log, config, durableState>>
    <2> USE <1>94
    <2>. QED BY DEF AdvanceCommitIndex, CommitTo, AxNewCI, AxAgreeIdx, AxAgree, messageVars, serverVars,
                         candidateVars, leaderVars, configVars
\* step for former lemma LemACINoChange
<1>95.                  ASSUME GivenInvariant, NEW i \in Server, AdvanceCommitIndex(i), RecordEvents,
        ~(Max({commitIndex[i], AxNewCI(i)}) > commitIndex[i])
  PROVE GivenInvariant'
    <2> USE <1>95
    <2>0. HTypeOK BY <1>46
    <2>1. /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({commitIndex[i], AxNewCI(i)})]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, log, config, durableState>>
      BY <2>0, <1>94
    <2>2a. commitIndex \in [Server -> Nat] /\ IsABag(messages) /\ IsABag(pendingMessages) /\ Len(log[i]) \in Nat
      BY <2>0, <1>60
    <2>2b. AxAgreeIdx(i) \subseteq Nat /\ \A y \in AxAgreeIdx(i) : y <= Len(log[i]) BY <2>2a DEF AxAgreeIdx
    <2>2c. AxAgreeIdx(i) # {} => Max(AxAgreeIdx(i)) \in AxAgreeIdx(i) BY <2>2a, <2>2b, <1>2
    <2>2. commitIndex \in [Server -> Nat] /\ AxNewCI(i) \in Nat /\ IsABag(messages) /\ IsABag(pendingMessages)
      BY <2>2a, <2>2b, <2>2c DEF AxNewCI
    <2>3. Max({commitIndex[i], AxNewCI(i)}) = commitIndex[i] BY <2>2, <1>3
    <2>4. commitIndex' = commitIndex BY <2>1, <2>2, <2>3, <1>89
    <2>   commitHistory' = commitHistory /\ electionHistory' = electionHistory BY <2>1, <2>2, <2>4, <1>51
    <2>. QED BY <2>1, <2>2, <2>4, <1>50
\* step for former lemma LemACIAdv
<1>96.             ASSUME AxQuorumOK, GivenInvariant, NEW i \in Server, AdvanceCommitIndex(i), RecordEvents,
        Max({commitIndex[i], AxNewCI(i)}) > commitIndex[i]
  PROVE GivenInvariant'
    <2> USE <1>96
    <2> DEFINE T == currentTerm[i]
    <2> DEFINE CI == commitIndex[i]
    <2> DEFINE S == AxAgreeIdx(i)
    <2> DEFINE N == Max(S)
    <2> DEFINE Cn == [server |-> i, term |-> T, entries |-> SubSeq(log[i], 1, N)]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>1. /\ state[i] = Leader
          /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({CI, AxNewCI(i)})]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, log, config, durableState>>
      BY <2>0, <1>94
    <2>2. /\ GetConfig(i) = InitServer /\ CI \in Nat /\ T \in Nat /\ log[i] \in Seq(HEntSet) /\ Len(log[i]) \in Nat
      BY <2>0, <2>tl, <2>t, <1>59
    <2>3. /\ S # {} /\ log[i][N].term = T /\ AxNewCI(i) = N
          /\ N \in S /\ N \in 1..Len(log[i]) /\ AxAgree(i, N) \in Quorum(InitServer)
          /\ Max({CI, AxNewCI(i)}) = N /\ N > CI
      <3>1. S \subseteq Nat /\ \A y \in S : y <= Len(log[i]) BY <2>2 DEF AxAgreeIdx
      <3>2. AxNewCI(i) # CI
        <4>1. AxNewCI(i) \in Nat BY <2>2, <3>1, <1>2 DEF AxNewCI
        <4>   Max({CI, AxNewCI(i)}) = IF CI >= AxNewCI(i) THEN CI ELSE AxNewCI(i) BY <4>1, <2>2, <1>3
        <4>. QED BY <4>1, <2>2
      <3>3. S # {} /\ log[i][N].term = T /\ AxNewCI(i) = N BY <3>2 DEF AxNewCI
      <3>4. N \in S BY <3>1, <3>3, <2>2, <1>2
      <3>5. N \in 1..Len(log[i]) /\ AxAgree(i, N) \in Quorum(InitServer) BY <3>4, <2>2 DEF AxAgreeIdx
      <3>   Max({CI, N}) = IF CI >= N THEN CI ELSE N BY <3>5, <2>2, <1>3
      <3>. QED BY <3>3, <3>4, <3>5, <2>2
    <2>4. PICK ei \in electionHistory : /\ ei.server = i /\ ei.term = T
                                       /\ Len(ei.entries) <= Len(log[i])
                                       /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ei, k)
      BY <2>0, <2>1 DEF HIBLeader
    <2>5. ei \in HHistSet /\ ei.entries \in Seq(HEntSet) /\ Len(ei.entries) \in Nat BY <2>0, <1>24
    <2>6. N > Len(ei.entries)
      <3> SUFFICES ASSUME N <= Len(ei.entries) PROVE FALSE BY <2>3, <2>5
      <3>   log[i][N] = ei.entries[N] BY <2>3, <2>4, <2>5, <1>21
      <3>   ei.entries[N].term < ei.term BY <2>3, <2>0 DEF HIBEH
      <3>. QED BY <2>3, <2>4
    <2>7. /\ SubSeq(log[i], 1, N) \in Seq(HEntSet) /\ Len(SubSeq(log[i], 1, N)) = N
          /\ \A k \in 1..N : SubSeq(log[i], 1, N)[k] = log[i][k]
      BY <2>2, <2>3, <1>71
    <2>8. Cn.entries = HVLog(ei, N)
      <3>1. HVLog(ei, N) \in Seq(HEntSet) /\ Len(HVLog(ei, N)) = N /\ \A k \in 1..N : HVLog(ei, N)[k] = HVE(ei, k)
        BY <2>5, <2>3, <1>22
      <3>   \A k \in 1..N : SubSeq(log[i], 1, N)[k] = HVLog(ei, N)[k] BY <2>2, <2>7, <2>4, <2>3, <3>1
      <3>. QED BY <2>7, <3>1, SeqEqual
    <2>9. /\ HFull(Cn) /\ Cn \in HCHSet /\ Cn.term = T /\ Len(Cn.entries) = N
          /\ \A k \in 1..N : Cn.entries[k] = HVE(ei, k)
      <3>   Cn.entries[N] = log[i][N] BY <2>7, <2>3
      <3>. QED BY <2>2, <2>7, <2>3, <2>4 DEF HFull, HCHSet
    <2>q. /\ AxAgree(i, N) \in Quorum(InitServer)
          /\ AxAgree(i, N) \subseteq Server /\ AxAgree(i, N) # {}
          /\ \A k \in AxAgree(i, N) : HEv(k, T, N) /\ HSentEv(k, T, N)
      <3>   AxAgree(i, N) \subseteq Server /\ AxAgree(i, N) # {} BY <2>3, <1>5
      <3>   \A k \in AxAgree(i, N) : HMIEv(k, T, N) BY <2>1, <2>2 DEF AxAgree, HMIEv
      <3>. QED BY <2>3 DEF HEv, HSentEv
    <2>nl. \A e \in electionHistory : e.term > T => HPre(HVLog(ei, N), e.entries)
      BY <2>q, <2>6, <2>3, <2>4, <2>0, <1>45
    <2>c. /\ commitHistory' = commitHistory \cup {Cn}
          /\ electionHistory' = electionHistory
      BY <2>1, <2>3, <2>tl, <1>85
    <2> USE <2>0, <2>1
    <2>h. electionHistory' = electionHistory BY <2>c
    <2>a. /\ \A LL, TT, tt, nn : HKP(LL, TT, tt, nn)' <=> HKP(LL, TT, tt, nn)
          /\ \A et, nn, TT : HLack(et, nn, TT)' <=> HLack(et, nn, TT)
          /\ \A LL, nn : HEPAt(LL, nn)' <=> HEPAt(LL, nn)
          /\ \A LL : HEP(LL)' <=> HEP(LL)
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm)
      BY <2>h, <1>48
    <2> USE <2>h
    <2>cm. /\ commitIndex' \in [Server -> Nat] /\ commitIndex'[i] = N
           /\ \A s \in Server \ {i} : commitIndex'[s] = commitIndex[s]
           /\ \A s \in Server : commitIndex'[s] >= commitIndex[s]
      BY <2>3, <2>tl
    <2>10. HTypeOK' BY <2>cm DEF HTypeOK, HBagOK
    <2>    HIDur'
      <3>   durableState[i].commitIndex <= CI /\ durableState[i].commitIndex \in Nat BY <2>t DEF HIDur
      <3>. QED BY <2>cm, <2>2, <2>3, <2>tl DEF HIDur
    <2>    HIRole' /\ HIPend' /\ HIMsg' /\ HIUnique' /\ HIBEP' /\ HIBEH' /\ HIBTerm' /\ HIBCand' /\ HIBLeader'
      BY <2>a DEF HIRole, HDV, HIPend, HVV, HIMsg, HIUnique, HVoteRec, HVoteMsg, HVoteVG, HIBEP, HIBEH, HIBTerm,
                 HIBCand, HIBLeader, HAllLogs
    <2>    HIElec'
      <3>   \A c \in Server, t \in Nat : HPV(c, t)' \subseteq HPV(c, t) BY DEF HPV, HVoteRec, HVoteMsg, HVoteVG, HCanVote
      <3>. QED BY <1>63
    <2>    HIBMsg' /\ HIBMax' /\ HIRQ' /\ HIHb' /\ HIAck' BY <2>a DEF HIBMsg, HIBMax, HAllLogs, HIRQ, HIHb, HIAck
    <2>    HIK' /\ HIKD' /\ HIEL' /\ HIVG'
      <3>   \A v, t, n : (HEv(v, t, n)' <=> HEv(v, t, n)) /\ (HSentEv(v, t, n)' <=> HSentEv(v, t, n))
        BY DEF HEv, HSentEv, HMIEv
      <3>   \A v, c : HHolds(v, c)' <=> HHolds(v, c) BY DEF HHolds
      <3>. QED BY <2>a DEF HIK, HIKD, HIEL, HELOK, HIVG
    <2>    HICH' BY <2>c, <2>9 DEF HICH
    <2>    HIC2' BY <2>c, <2>9, <2>4 DEF HIC2
    <2>    HILC'
      <3>   \A e \in electionHistory : Cn.term < e.term => HPre(Cn.entries, e.entries) BY <2>nl, <2>8, <2>9
      <3>. QED BY <2>c DEF HILC
    <2>    HICov'
      <3>   HPre(Cn.entries, Cn.entries) BY <2>9, <2>7, <1>16
      <3>   \A c \in commitHistory : Len(c.entries) >= 1 =>
               \E c2 \in commitHistory' : HFull(c2) /\ c2.term <= c.term /\ HPre(c.entries, c2.entries)
        BY <2>c DEF HICov
      <3>. QED BY <2>c, <2>9, <2>2 DEF HICov
    <2>    HIC4'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                         /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY DEF HIC4
      <3>1. HCommitOK(log[s], commitIndex[s], currentTerm[s])
            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)
        BY DEF HIC4
      <3>2. HCommitOK(durableState[s].logEntries, durableState[s].commitIndex, durableState[s].currentTerm)'
        BY <3>1, <2>c DEF HCommitOK
      <3>3. CASE s # i BY <3>1, <3>2, <3>3, <2>c, <2>cm DEF HCommitOK
      <3>4. CASE s = i
        <4>   \A k \in 1..N : log[i][k] = Cn.entries[k] BY <2>7
        <4>. QED BY <3>2, <3>4, <2>c, <2>cm, <2>9, <2>3, <2>2 DEF HCommitOK
      <3>. QED BY <3>3, <3>4
    <2>    HIAEC'
      <3>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
               (mm.mtype = AppendEntriesRequest /\ mm.mcommitIndex >= 1) =>
                  \E c \in commitHistory : HFull(c) /\ c.term <= mm.mterm /\ mm.mcommitIndex <= Len(c.entries)
        BY DEF HIAEC
      <3>. QED BY <2>c DEF HIAEC
    <2>    HIQC'
      <3>1. \A c : \A k \in Server : HQCOK(c, k) => HQCOK(c, k)' BY DEF HQCOK, HHolds
      <3>2. \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>3. ASSUME NEW c, c = Cn, NEW k \in AxAgree(i, N) PROVE HQCOK(c, k)'
        <4>1. k \in Server /\ HEv(k, T, N) /\ HSentEv(k, T, N) BY <2>q
        <4>2. HVLog(ei, N) \in Seq(HEntSet) BY <2>5, <2>3, <1>22
        <4>3. T <= durableState[k].currentTerm /\ HKP(durableState[k].logEntries, durableState[k].currentTerm, T, N)
          BY <4>1, <2>2, <2>3 DEF HIKD
        <4>4. HKP(log[k], currentTerm[k], T, N) BY <4>1, <2>2, <2>3 DEF HIK
        <4>5. \A TT : ~HLack(ei, N, TT)
          BY <2>nl, <2>4 DEF HLack
        <4>6. HPre(HVLog(ei, N), durableState[k].logEntries) BY <4>3, <4>5, <2>4 DEF HKP
        <4>7. HPre(HVLog(ei, N), log[k]) BY <4>4, <4>5, <2>4 DEF HKP
        <4>8. \A c2 \in Server : (HHolds(k, c2) /\ currentTerm[c2] > T) => HPre(HVLog(ei, N), log[c2])
          <5> SUFFICES ASSUME NEW c2 \in Server, HHolds(k, c2), currentTerm[c2] > T PROVE HPre(HVLog(ei, N), log[c2])
            OBVIOUS
          <5>   HPre(HVLog(ei, N), log[c2]) \/ HLack(ei, N, currentTerm[c2])
            BY <4>1, <2>4, <2>6, <2>3 DEF HIVG
          <5>. QED BY <4>5
        <4>9. c.entries = HVLog(ei, N) /\ c.term = T BY <3>3, <2>8, <2>9
        <4>10. durableState[k].currentTerm \in Nat BY <4>1, <2>t
        <4>    HQCOK(c, k) BY <4>3, <4>6, <4>7, <4>8, <4>9, <4>10, <2>2 DEF HQCOK
        <4>. QED BY <4>1, <3>1
      <3> SUFFICES ASSUME NEW c \in commitHistory', HFull(c)
                   PROVE \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
        BY DEF HIQC
      <3>5. CASE c = Cn
        <4>   \A k \in AxAgree(i, N) : HQCOK(c, k)' BY <3>3, <3>5
        <4>. QED BY <2>q
      <3>6. CASE c # Cn
        <4>1. c \in commitHistory BY <3>6, <2>c
        <4>2. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k) BY <4>1 DEF HIQC
        <4>. QED BY <4>1, <4>2, <3>1, <3>2
      <3>. QED BY <3>5, <3>6
    <2>    HIDL'
      <3> SUFFICES ASSUME NEW l \in Server, state[l] = Leader PROVE HIDLAt(l)' BY DEF HIDL, HIDLAt
      <3>1. HIDLAt(l) BY DEF HIDL
      <3>2. CASE l # i
        <4>   currentTerm[l] # T BY <3>2, <2>tl, <1>30
        <4>. QED BY <3>1, <3>2, <2>c, <2>cm, <2>9 DEF HIDLAt, HDLen
      <3>3. CASE l = i
        <4>1. PICK k \in AxAgree(i, N) : TRUE BY <2>q
        <4>2. matchIndex[i][k] >= N /\ k \in Server BY <4>1, <2>q, <2>2 DEF AxAgree
        <4>3. matchIndex[i][k] <= HDLen(i) /\ HDLen(i) \in Nat BY <4>2, <3>1, <3>3, <2>t DEF HIDLAt, HDLen
        <4>   N <= HDLen(i) BY <4>2, <4>3, <2>tl, <2>3
        <4>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                 (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[i] /\ mm.msource = i) => mm.mcommitIndex <= N
          <5>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages : mm.mtype = AppendEntriesRequest => mm.mcommitIndex \in Nat
            BY <1>28, <1>27 DEF HAEReq
          <5>. QED BY <3>1, <3>3, <2>3, <2>tl DEF HIDLAt
        <4>. QED BY <3>1, <3>3, <2>c, <2>cm, <2>9 DEF HIDLAt, HDLen
      <3>. QED BY <3>2, <3>3
    <2>. QED BY <2>10, <1>47
\* step for former lemma LemFrEHGrow
<1>97.               ASSUME NEW en, electionHistory' = electionHistory \cup {en}
  PROVE /\ \A et, n, T0 : HLack(et, n, T0) => HLack(et, n, T0)'
        /\ \A L, n : HEPAt(L, n) => HEPAt(L, n)'
        /\ \A L : HEP(L) => HEP(L)'
        /\ \A m : HAEShaped(m) => HAEShaped(m)'
        /\ \A L, T0, t, n : (HKP(L, T0, t, n) /\ en.term # t) => HKP(L, T0, t, n)'
    BY <1>97 DEF HLack, HEPAt, HEP, HAEShaped, HKP
\* step for former lemma LemBLFacts
<1>98.              ASSUME AxQuorumOK, GivenInvariant, NEW i \in Server, state[i] = Candidate,
        votesGranted[i] \in Quorum(InitServer)
  PROVE /\ \A e \in electionHistory : e.term # currentTerm[i]
        /\ durableState[i].currentTerm = currentTerm[i]
        /\ durableState[i].logEntries = log[i]
        /\ votedFor[i] = i /\ i \in InitServer
        /\ \A v \in votesGranted[i] : HDV(v, i, currentTerm[i]) /\ durableState[v].currentTerm >= currentTerm[i]
        /\ \A k \in 1..Len(log[i]) : log[i][k].term < currentTerm[i]
        /\ \A v \in Server, n \in Nat : n >= 1 => (~HEv(v, currentTerm[i], n) /\ ~HSentEv(v, currentTerm[i], n))
        /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
              /\ mm.mtype = AppendEntriesRequest => mm.mterm # currentTerm[i]
              /\ (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE) => mm.mterm # currentTerm[i]
        /\ \A c \in commitHistory : c.term # currentTerm[i]
        /\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term # currentTerm[i]
        /\ \A l \in Server : state[l] = Leader => currentTerm[l] # currentTerm[i]
    <2> USE <1>98
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. \A e \in electionHistory : e.term # currentTerm[i] BY <1>44
    <2>   /\ durableState[i].currentTerm = currentTerm[i] /\ durableState[i].logEntries = log[i]
          /\ votedFor[i] = i /\ i \in InitServer
      <3>1. votesGranted[i] # {} BY <1>5
      <3>   durableState[i].currentTerm = currentTerm[i] BY <3>1 DEF HIRole
      <3>. QED BY DEF HIRole
    <2>   \A v \in votesGranted[i] : HDV(v, i, currentTerm[i]) /\ durableState[v].currentTerm >= currentTerm[i]
      <3>   \A v \in votesGranted[i] : HDV(v, i, currentTerm[i]) BY DEF HIRole
      <3>   votesGranted[i] \subseteq Server /\ currentTerm[i] \in Nat BY InitServerSubset, <1>60
      <3>   \A v \in Server : durableState[v].currentTerm \in Nat BY <1>60
      <3>. QED BY DEF HDV
    <2>   \A k \in 1..Len(log[i]) : log[i][k].term < currentTerm[i] BY DEF HIBCand
    <2>   \A v \in Server, n \in Nat : n >= 1 => (~HEv(v, currentTerm[i], n) /\ ~HSentEv(v, currentTerm[i], n))
      <3>   currentTerm[i] \in Nat BY <1>60
      <3>. QED BY <2>1 DEF HIK, HEv
    <2>   \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                /\ mm.mtype = AppendEntriesRequest => mm.mterm # currentTerm[i]
                /\ (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE) => mm.mterm # currentTerm[i]
      BY <2>1 DEF HIBMsg, HAEShaped, HIAck
    <2>   \A c \in commitHistory : c.term # currentTerm[i] BY <2>1 DEF HIC2
    <2>   \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term # currentTerm[i] BY <2>1 DEF HIBEP, HEP, HEPAt
    <2>   \A l \in Server : state[l] = Leader => currentTerm[l] # currentTerm[i] BY <2>1 DEF HIElec
    <2>. QED BY <2>1
\* step for former lemma LemActBecomeLeader
<1>99.                      ASSUME AxQuorumOK, GivenInvariant, NEW i \in Server, BecomeLeader(i), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>99
    <2> DEFINE T == currentTerm[i]
    <2> DEFINE en == [server |-> i, term |-> T, entries |-> log[i]]
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2>t. /\ currentTerm \in [Server -> Nat]
          /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ votedFor \in [Server -> Server \cup {Nil}]
          /\ log \in [Server -> Seq(HEntSet)]
          /\ commitIndex \in [Server -> Nat]
          /\ votesGranted \in [Server -> SUBSET InitServer]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ durableState \in [Server -> HDurSet]
          /\ IsABag(messages) /\ IsABag(pendingMessages)
          /\ DOMAIN messages \subseteq HMsgSet /\ DOMAIN pendingMessages \subseteq HMsgSet
          /\ \A s \in Server : /\ durableState[s].currentTerm \in Nat
                               /\ durableState[s].votedFor \in Server \cup {Nil}
                               /\ durableState[s].log \in Nat
                               /\ durableState[s].logEntries \in Seq(HEntSet)
                               /\ durableState[s].commitIndex \in Nat
                               /\ durableState[s].config = HCfg
                               /\ Len(log[s]) \in Nat
                               /\ Len(durableState[s].logEntries) \in Nat
                               /\ \A k \in 1..Len(log[s]) : log[s][k] \in HEntSet /\ log[s][k].term \in Nat
                               /\ \A k \in 1..Len(durableState[s].logEntries) :
                                     durableState[s].logEntries[k] \in HEntSet /\ durableState[s].logEntries[k].term \in Nat
      BY <2>0, <1>60
    <2>tl. /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ commitIndex \in [Server -> Nat]
           /\ votesGranted \in [Server -> SUBSET InitServer] /\ votesResponded \in [Server -> SUBSET Server]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY <2>0 DEF HTypeOK
    <2>m. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
            /\ mm.msource \in InitServer /\ mm.mdest \in InitServer
            /\ mm.mterm <= currentTerm[mm.msource]
            /\ (HGranted(mm) => mm.mterm <= currentTerm[mm.mdest])
      BY <2>0, <2>t, <1>28, <1>27, <1>33, <1>34
    <2>1. /\ state[i] = Candidate /\ votesGranted[i] \in Quorum(InitServer)
          /\ state' = [state EXCEPT ![i] = Leader]
          /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded, votesGranted, log, commitIndex, config, durableState>>
      BY <2>0, <1>59 DEF BecomeLeader, messageVars, candidateVars, logVars, configVars
    <2>F. /\ \A e \in electionHistory : e.term # T
          /\ durableState[i].currentTerm = T
          /\ durableState[i].logEntries = log[i]
          /\ votedFor[i] = i /\ i \in InitServer
          /\ \A v \in votesGranted[i] : HDV(v, i, T) /\ durableState[v].currentTerm >= T
          /\ \A k \in 1..Len(log[i]) : log[i][k].term < T
          /\ \A v \in Server, n \in Nat : n >= 1 => (~HEv(v, T, n) /\ ~HSentEv(v, T, n))
          /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                /\ mm.mtype = AppendEntriesRequest => mm.mterm # T
                /\ (mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE) => mm.mterm # T
          /\ \A c \in commitHistory : c.term # T
          /\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term # T
          /\ \A l \in Server : state[l] = Leader => currentTerm[l] # T
      BY <2>1, <1>98
    <2>s. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ state'[i] = Leader
          /\ \A s \in Server \ {i} : state'[s] = state[s]
          /\ \A s \in Server : state'[s] \in {Candidate, Leader} <=> state[s] \in {Candidate, Leader}
          /\ \A s \in Server : state'[s] = Candidate => (state[s] = Candidate /\ s # i)
          /\ matchIndex' \in [Server -> [Server -> Nat]]
          /\ matchIndex'[i] = [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]
          /\ \A s \in Server \ {i} : matchIndex'[s] = matchIndex[s]
      <3>1. /\ state' \in [Server -> {Follower, Candidate, Leader}]
            /\ state'[i] = Leader
            /\ \A s \in Server \ {i} : state'[s] = state[s]
        BY <2>1, <2>tl
      <3>2. /\ \A s \in Server : state'[s] \in {Candidate, Leader} <=> state[s] \in {Candidate, Leader}
            /\ \A s \in Server : state'[s] = Candidate => (state[s] = Candidate /\ s # i)
        BY <3>1, <2>1, DistinctRoles
      <3>3. Len(log[i]) \in Nat BY <2>t
      <3>   /\ matchIndex' \in [Server -> [Server -> Nat]]
            /\ matchIndex'[i] = [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]
            /\ \A s \in Server \ {i} : matchIndex'[s] = matchIndex[s]
        BY <3>3, <2>1, <2>tl
      <3>. QED BY <3>1, <3>2
    <2>h. commitHistory' = commitHistory /\ electionHistory' = electionHistory \cup {en}
      <3>   {k \in Server : commitIndex'[k] > commitIndex[k]} = {} BY <2>1, <2>tl
      <3>   {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {i} BY <2>1, <2>s, DistinctRoles
      <3>   commitHistory' = commitHistory \cup {[server |-> s, term |-> currentTerm'[s],
               entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {k \in Server : commitIndex'[k] > commitIndex[k]}}
        BY DEF RecordEvents
      <3>   electionHistory' = electionHistory \cup {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] :
                s \in {k \in Server : state[k] # Leader /\ state'[k] = Leader}}
        BY DEF RecordEvents
      <3>   {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] : s \in {i}} = {en} BY <2>1
      <3>. QED BY Zenon
    <2>en. /\ en \in HHistSet /\ en.term = T /\ en.entries = log[i] /\ en.server = i
           /\ T \in Nat /\ log[i] \in Seq(HEntSet) /\ Len(log[i]) \in Nat
      BY <2>t DEF HHistSet
    <2>g. /\ \A et, n, T0 : HLack(et, n, T0) => HLack(et, n, T0)'
          /\ \A L, n : HEPAt(L, n) => HEPAt(L, n)'
          /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm)' <=> HAEShaped(mm) \/ HAEShaped(mm)'
          /\ \A L, T0, t, n : (HKP(L, T0, t, n) /\ en.term # t) => HKP(L, T0, t, n)'
      BY <2>h, <1>97
    <2> USE <2>0, <2>1, <2>s, <2>h, <2>en
    <2>ev. \A v \in Server, t \in Nat, n \in Nat : n >= 1 =>
              /\ (HEv(v, t, n)' <=> (HEv(v, t, n) \/ (v = i /\ t = T /\ n <= Len(log[i]))))
              /\ (HSentEv(v, t, n)' <=> (HSentEv(v, t, n) \/ (v = i /\ t = T /\ n <= Len(log[i]))))
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, n >= 1
                   PROVE /\ (HEv(v, t, n)' <=> (HEv(v, t, n) \/ (v = i /\ t = T /\ n <= Len(log[i]))))
                         /\ (HSentEv(v, t, n)' <=> (HSentEv(v, t, n) \/ (v = i /\ t = T /\ n <= Len(log[i]))))
        OBVIOUS
      <3>   HMIEv(v, t, n)' <=> (HMIEv(v, t, n) \/ (v = i /\ t = T /\ n <= Len(log[i])))
        <4>   ~(state[i] = Leader) BY DistinctRoles
        <4>. QED BY <2>tl DEF HMIEv
      <3>. QED BY DEF HEv, HSentEv
    <2>vr. \A v, t : \A c \in Server : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG
    <2>hold. \A v : \A c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
      BY DistinctRoles DEF HHolds
    <2>pv. \A c \in Server, t \in Nat : HPV(c, t)' = HPV(c, t)
      BY <2>vr DEF HPV, HCanVote
    <2>2. HTypeOK' BY <2>t DEF HTypeOK, HBagOK
    <2>   HIDur' /\ HIPend' /\ HIMsg' /\ HICH' /\ HICov' /\ HIC4' /\ HIAEC' /\ HIHb'
      BY DEF HIDur, HIPend, HVV, HIMsg, HDV, HICH, HICov, HIC4, HCommitOK, HIAEC, HIHb
    <2>   HIRole'
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE (/\ state[s] \in {Candidate, Leader} => (s \in InitServer /\ votedFor[s] = s)
                          /\ (state[s] = Candidate /\ durableState[s].currentTerm = currentTerm[s])
                                => (durableState[s].logEntries = log[s] /\ durableState[s].votedFor = s)
                          /\ (state[s] \in {Candidate, Leader} /\ votesGranted[s] # {})
                                => durableState[s].currentTerm = currentTerm[s]
                          /\ state[s] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[s]
                          /\ state[s] \in {Candidate, Leader} =>
                                \A v \in votesGranted[s] : HDV(v, s, currentTerm[s]))'
        BY DEF HIRole
      <3>1. CASE s = i BY <3>1, <2>F, DistinctRoles DEF HIRole, HDV
      <3>2. CASE s # i BY <3>2 DEF HIRole, HDV
      <3>. QED BY <3>1, <3>2
    <2>   HIUnique' BY <2>vr DEF HIUnique
    <2>   HIElec'
      <3>   \A e \in electionHistory : HIElecRec(e)'
        <4> SUFFICES ASSUME NEW e \in electionHistory PROVE HIElecRec(e)' OBVIOUS
        <4>   HIElecRec(e) BY DEF HIElec
        <4>   e.server \in Server /\ e.term \in Nat BY <1>24
        <4>. QED BY <2>pv DEF HIElecRec
      <3>   HIElecRec(en)'
        <4>   \A c \in Server \ {i} : ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, T)
          <5> SUFFICES ASSUME NEW c \in Server \ {i}, NEW Q \in Quorum(InitServer), Q \subseteq HPV(c, T)
                       PROVE FALSE
            OBVIOUS
          <5>0. Q \cap votesGranted[i] # {} BY <2>1 DEF AxQuorumOK
          <5>1. PICK v \in Q \cap votesGranted[i] : TRUE BY <5>0
          <5>2. v \in Server BY <5>1, InitServerSubset DEF Quorum
          <5>3. HDV(v, i, T) /\ durableState[v].currentTerm >= T BY <5>1, <2>F
          <5>4. HVoteRec(v, c, T) \/ HCanVote(v, c, T) BY <5>1, <5>2 DEF HPV
          <5>5. CASE HVoteRec(v, c, T)
            <6>   HVoteRec(v, i, T) BY <5>1 DEF HVoteRec, HVoteVG
            <6>. QED BY <5>5, <5>2, <2>en DEF HIUnique
          <5>6. CASE HCanVote(v, c, T)
            <6>   durableState[v].currentTerm \in Nat /\ currentTerm[v] \in Nat
                  /\ durableState[v].currentTerm <= currentTerm[v]
                  /\ ((durableState[v].currentTerm = currentTerm[v] /\ durableState[v].votedFor # Nil)
                        => votedFor[v] = durableState[v].votedFor)
              BY <5>2, <2>t DEF HIDur
            <6>. QED BY <5>3, <5>6, NilNotServer DEF HCanVote, HDV
          <5>. QED BY <5>4, <5>5, <5>6
        <4>   \E Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= T
          BY <2>F
        <4>. QED BY <2>F, <2>pv, DistinctRoles DEF HIElecRec
      <3>   \A e1, e2 \in electionHistory' : e1.term = e2.term => e1 = e2 BY <2>F DEF HIElec
      <3>   \A s \in Server : state'[s] = Leader => \E e \in electionHistory' : e.server = s /\ e.term = currentTerm[s]
        BY DEF HIElec
      <3>. QED BY DEF HIElec
    <2>   HIBEP'
      <3>   \A L \in HAllLogs' : L \in HAllLogs
        <4> SUFFICES ASSUME NEW L \in HAllLogs' PROVE L \in HAllLogs OBVIOUS
        <4>   \/ \E s \in Server : L = log[s]
              \/ \E s \in Server : L = durableState[s].logEntries
              \/ \E e \in electionHistory : L = e.entries
              \/ L = log[i]
          BY DEF HAllLogs
        <4>. QED BY DEF HAllLogs
      <3>. QED BY <2>g DEF HIBEP
    <2>   HIBEH' BY <2>F DEF HIBEH
    <2>   HIBTerm' /\ HIBCand' BY DistinctRoles DEF HIBTerm, HIBCand
    <2>    HIBLeader'
      <3>   \A k \in 1..Len(log[i]) : log[i][k] = HVE(en, k) BY <1>21
      <3>. QED BY DistinctRoles DEF HIBLeader
    <2>    HIBMsg' BY <2>g DEF HIBMsg
    <2>    HIBMax'
      <3>   \A L \in HAllLogs' : L \in HAllLogs
        <4> SUFFICES ASSUME NEW L \in HAllLogs' PROVE L \in HAllLogs OBVIOUS
        <4>   \/ \E s \in Server : L = log[s]
              \/ \E s \in Server : L = durableState[s].logEntries
              \/ \E e \in electionHistory : L = e.entries
              \/ L = log[i]
          BY DEF HAllLogs
        <4>. QED BY DEF HAllLogs
      <3>. QED BY <2>F, DistinctRoles DEF HIBMax
    <2>    HIC2' BY DEF HIC2
    <2>    HILC'
      <3>   \A c \in commitHistory : c.term < T => HPre(c.entries, log[i])
        <4> SUFFICES ASSUME NEW c \in commitHistory, c.term < T PROVE HPre(c.entries, log[i]) OBVIOUS
        <4>0. c.entries \in Seq(HEntSet) /\ c.term \in Nat /\ Len(c.entries) \in Nat BY <1>25, <1>9
        <4>1. CASE Len(c.entries) = 0 BY <4>1, <4>0 DEF HPre
        <4>2. CASE Len(c.entries) >= 1
          <5>1. PICK c2 \in commitHistory : HFull(c2) /\ c2.term <= c.term /\ HPre(c.entries, c2.entries)
            BY <4>2 DEF HICov
          <5>2. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c2, k) BY <5>1 DEF HIQC
          <5>3a. Q \cap votesGranted[i] # {} BY <2>1 DEF AxQuorumOK
          <5>3. PICK k \in Q \cap votesGranted[i] : TRUE BY <5>3a
          <5>4. HHolds(k, i) BY <5>3 DEF HHolds
          <5>5. c2.term \in Nat /\ c2.entries \in Seq(HEntSet) BY <1>25
          <5>   HPre(c2.entries, log[i]) BY <5>2, <5>3, <5>4, <5>5, <5>1, <4>0 DEF HQCOK
          <5>. QED BY <5>1, <5>5, <4>0, <1>14
        <4>. QED BY <4>0, <4>1, <4>2
      <3>. QED BY DEF HILC
    <2>    HIK'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                   PROVE (/\ t <= currentTerm[v]
                          /\ \E e \in electionHistory : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n))'
        BY DEF HIK
      <3>1. CASE HEv(v, t, n)
        <4>   t # T BY <3>1, <2>F
        <4>   t <= currentTerm[v] /\ (\E e \in electionHistory : e.term = t) /\ HKP(log[v], currentTerm[v], t, n)
          BY <3>1 DEF HIK
        <4>. QED BY <2>g
      <3>2. CASE v = i /\ t = T /\ n <= Len(log[i])
        <4>1. HPre(HVLog(en, n), log[i]) BY <3>2, <1>23, <1>21
        <4>2. \A et \in electionHistory' : et.term = T => et = en BY <2>F
        <4>   HKP(log[i], T, T, n)' BY <4>1, <4>2 DEF HKP
        <4>. QED BY <3>2
      <3>. QED BY <3>1, <3>2, <2>ev
    <2>    HIKD'
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HSentEv(v, t, n)', n >= 1
                   PROVE (t <= durableState[v].currentTerm /\
                          HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n))'
        BY DEF HIKD
      <3>1. CASE HSentEv(v, t, n)
        <4>   t # T BY <3>1, <2>F
        <4>   t <= durableState[v].currentTerm /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)
          BY <3>1 DEF HIKD
        <4>. QED BY <2>g
      <3>2. CASE v = i /\ t = T /\ n <= Len(log[i])
        <4>1. HPre(HVLog(en, n), log[i]) BY <3>2, <1>23, <1>21
        <4>2. \A et \in electionHistory' : et.term = T => et = en BY <2>F
        <4>   HKP(log[i], T, T, n)' BY <4>1, <4>2 DEF HKP
        <4>. QED BY <3>2, <2>F
      <3>. QED BY <3>1, <3>2, <2>ev
    <2>    HIEL'
      <3>1. \A e \in electionHistory' : e.term \in Nat /\ e.entries \in Seq(HEntSet) /\ Len(e.entries) \in Nat
        BY <1>24, <1>9
      <3>2. ASSUME NEW e \in electionHistory', NEW v \in Server, NEW et \in electionHistory', NEW n \in Nat,
                   n > Len(et.entries), HEv(v, et.term, n)', et.term < e.term \/ et = en
            PROVE et # en /\ et \in electionHistory /\ HEv(v, et.term, n)
        <4>1. n >= 1 BY <3>1, <3>2
        <4>2. CASE et = en
          <5>   HEv(v, T, n) \/ (v = i /\ n <= Len(log[i])) BY <4>1, <4>2, <3>2, <2>ev
          <5>. QED BY <4>1, <4>2, <3>2, <2>F
        <4>3. CASE et # en
          <5>   et \in electionHistory /\ et.term # T BY <4>3, <2>F
          <5>. QED BY <4>1, <3>2, <3>1, <2>ev
        <4>. QED BY <4>2, <4>3
      <3>   \A e \in electionHistory : \E Q \in Quorum(InitServer) : \A v \in Q :
               durableState[v].currentTerm >= e.term /\ HELOK(e, v)'
        <4> SUFFICES ASSUME NEW e \in electionHistory
                     PROVE \E Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term /\ HELOK(e, v)'
          OBVIOUS
        <4>1. PICK Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term /\ HELOK(e, v)
          BY DEF HIEL
        <4>   \A v \in Q : HELOK(e, v)'
          <5> SUFFICES ASSUME NEW v \in Q, NEW et \in electionHistory', NEW n \in Nat,
                              et.term < e.term, n > Len(et.entries), HEv(v, et.term, n)'
                       PROVE HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1)'
            BY DEF HELOK
          <5>1. v \in Server BY InitServerSubset DEF Quorum
          <5>2. et # en /\ et \in electionHistory /\ HEv(v, et.term, n) BY <5>1, <3>2
          <5>   HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1) BY <4>1, <5>2 DEF HELOK
          <5>. QED BY <2>g
        <4>. QED BY <4>1
      <3>   \E Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= en.term /\ HELOK(en, v)'
        <4>   \A v \in votesGranted[i] : HELOK(en, v)'
          <5> SUFFICES ASSUME NEW v \in votesGranted[i], NEW et \in electionHistory', NEW n \in Nat,
                              et.term < T, n > Len(et.entries), HEv(v, et.term, n)'
                       PROVE HPre(HVLog(et, n), log[i]) \/ HLack(et, n, T - 1)'
            BY DEF HELOK
          <5>1. v \in Server BY InitServerSubset, <2>tl
          <5>2. et # en /\ et \in electionHistory /\ HEv(v, et.term, n) BY <5>1, <3>2
          <5>3. HHolds(v, i) BY DEF HHolds
          <5>   HPre(HVLog(et, n), log[i]) \/ HLack(et, n, T) BY <5>1, <5>2, <5>3 DEF HIVG
          <5>   HLack(et, n, T) => HLack(et, n, T - 1)
            <6>   \A e2 \in electionHistory : e2.term \in Nat /\ e2.term # T BY <1>24, <2>F
            <6>. QED BY DEF HLack
          <5>. QED BY <2>g
        <4>. QED BY <2>F
      <3>. QED BY DEF HIEL
    <2>    HIVG'
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)'
                   PROVE (\A et \in electionHistory, n \in Nat :
                            (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                               (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])))'
        BY DEF HIVG
      <3>1. HHolds(v, c) /\ c # i BY <2>hold
      <3>   \A et \in electionHistory', n \in Nat : (n > Len(et.entries) /\ HEv(v, et.term, n)') =>
               (et # en /\ et \in electionHistory /\ HEv(v, et.term, n))
        <4> SUFFICES ASSUME NEW et \in electionHistory', NEW n \in Nat, n > Len(et.entries), HEv(v, et.term, n)'
                     PROVE et # en /\ et \in electionHistory /\ HEv(v, et.term, n)
          OBVIOUS
        <4>1. n >= 1 BY <1>24, <1>9
        <4>2. CASE et = en
          <5>   HEv(v, T, n) \/ (v = i /\ n <= Len(log[i])) BY <4>1, <4>2, <2>ev
          <5>. QED BY <4>1, <4>2, <2>F
        <4>3. CASE et # en
          <5>   et \in electionHistory /\ et.term # T /\ et.term \in Nat BY <4>3, <2>F, <1>24
          <5>. QED BY <4>1, <2>ev
        <4>. QED BY <4>2, <4>3
      <3>   \A et \in electionHistory, n \in Nat :
                (et.term < currentTerm[c] /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                   (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c]))
        BY <3>1 DEF HIVG
      <3>. QED BY <2>g
    <2>    HIRQ' BY <2>m, DistinctRoles DEF HIRQ
    <2>    HIQC'
      <3>   \A c \in commitHistory, k \in Server : HQCOK(c, k) => HQCOK(c, k)' BY <2>hold DEF HQCOK
      <3>   \A Q \in Quorum(InitServer) : Q \subseteq Server BY InitServerSubset DEF Quorum
      <3>. QED BY DEF HIQC
    <2>    HIAck' BY DEF HIAck
    <2>    HIDL'
      <3> SUFFICES ASSUME NEW l \in Server, state'[l] = Leader PROVE HIDLAt(l)' BY DEF HIDL, HIDLAt
      <3>1. CASE l = i
        <4>   HDLen(i) = Len(log[i]) BY <2>F DEF HDLen
        <4>   commitIndex[i] <= Len(log[i]) BY DEF HIC4, HCommitOK
        <4>   \A k \in Server : matchIndex'[i][k] <= Len(log[i]) BY <2>en
        <4>   \A e \in electionHistory' : e.term = T => Len(e.entries) <= Len(log[i]) BY <2>F
        <4>   HPre(log[i], log[i]) BY <1>16
        <4>. QED BY <3>1, <2>F DEF HIDLAt, HDLen
      <3>2. CASE l # i
        <4>1. state[l] = Leader /\ HIDLAt(l) BY <3>2 DEF HIDL
        <4>   currentTerm[l] # T BY <4>1, <2>F
        <4>. QED BY <4>1, <3>2 DEF HIDLAt, HDLen
      <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>2, <1>47
\* step for former lemma LemRecvUnfold
<1>100.                ASSUME NEW m, Receive(m)
  PROVE \/ UpdateTerm(m.mdest, m.msource, m)
        \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
        \/ m.mtype = RequestVoteResponse /\ DropStaleResponse(m.mdest, m.msource, m)
        \/ m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
        \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        \/ m.mtype = AppendEntriesResponse /\ DropStaleResponse(m.mdest, m.msource, m)
        \/ m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
    BY <1>100 DEF Receive, ReceiveDirect
\* step for former lemma LemHAERUnfold
<1>101.                ASSUME NEW m, HandleAppendEntriesRequest(m.mdest, m.msource, m)
  PROVE /\ UNCHANGED <<candidateVars, leaderVars, configVars, durableState>>
        /\ \/ RejectAppendEntriesRequest(m.mdest, m.msource, m, AxLogOk(m.mdest, m))
           \/ ReturnToFollowerState(m.mdest, m)
           \/ /\ m.mterm = currentTerm[m.mdest] /\ state[m.mdest] = Follower /\ AxLogOk(m.mdest, m)
              /\ \/ AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m)
                 \/ ConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m)
                 \/ NoConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m)
    BY <1>101 DEF HandleAppendEntriesRequest, AcceptAppendEntriesRequest, AxLogOk
\* step for former lemma LemNextAER
<1>102.             ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
        HandleAppendEntriesRequest(m.mdest, m.msource, m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>102
    <2>0. HTypeOK BY <1>46
    <2>1. m.mdest \in Server /\ m.msource \in Server BY <2>0, <1>28, <1>27
    <2>2. UNCHANGED <<candidateVars, leaderVars, configVars, durableState>> BY <1>101
    <2>3. CASE RejectAppendEntriesRequest(m.mdest, m.msource, m, AxLogOk(m.mdest, m))
      BY <2>2, <2>3, <1>74
    <2>4. CASE ReturnToFollowerState(m.mdest, m)
      BY <2>1, <2>2, <2>4, <1>57
    <2>5. CASE /\ m.mterm = currentTerm[m.mdest] /\ state[m.mdest] = Follower /\ AxLogOk(m.mdest, m)
               /\ AppendEntriesAlreadyDone(m.mdest, m.msource, m.mprevLogIndex + 1, m)
      <3>1. CASE m.mprevLogIndex + 1 <= commitIndex[m.mdest] /\ m.msubtype = "heartbeat"
        BY <2>2, <2>5, <3>1, <1>91
      <3>2. CASE m.mprevLogIndex + 1 <= commitIndex[m.mdest] /\ m.msubtype # "heartbeat"
        BY <2>2, <2>5, <3>2, <1>92
      <3>3. CASE ~(m.mprevLogIndex + 1 <= commitIndex[m.mdest])
        BY <2>2, <2>5, <3>3, <1>93
      <3>. QED BY <3>1, <3>2, <3>3
    <2>6. CASE /\ m.mterm = currentTerm[m.mdest] /\ state[m.mdest] = Follower /\ AxLogOk(m.mdest, m)
               /\ ConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m)
      BY <2>2, <2>6, <1>81
    <2>7. CASE /\ m.mterm = currentTerm[m.mdest] /\ state[m.mdest] = Follower /\ AxLogOk(m.mdest, m)
               /\ NoConflictAppendEntriesRequest(m.mdest, m.mprevLogIndex + 1, m)
      <3>1. CASE Len(log[m.mdest]) < m.mprevLogIndex + Len(m.mentries) BY <2>2, <2>7, <3>1, <1>83
      <3>2. CASE ~(Len(log[m.mdest]) < m.mprevLogIndex + Len(m.mentries)) BY <2>2, <2>7, <3>2, <1>84
      <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>3, <2>4, <2>5, <2>6, <2>7, <1>101
\* step for former lemma LemNextRecv
<1>103.              ASSUME AxBagDiffOK, GivenInvariant, NEW m \in DOMAIN messages, Receive(m), RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>103
    <2>1. CASE UpdateTerm(m.mdest, m.msource, m) BY <2>1, <1>62
    <2>2. CASE m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
      <3>1. CASE AxGrant(m.mdest, m.msource, m) BY <2>2, <3>1, <1>78
      <3>2. CASE ~AxGrant(m.mdest, m.msource, m) BY <2>2, <3>2, <1>77
      <3>. QED BY <3>1, <3>2
    <2>3. CASE m.mtype = RequestVoteResponse /\ DropStaleResponse(m.mdest, m.msource, m) BY <2>3, <1>54
    <2>4. CASE m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) BY <2>4, <1>64
    <2>5. CASE m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) BY <2>5, <1>102
    <2>6. CASE m.mtype = AppendEntriesResponse /\ DropStaleResponse(m.mdest, m.msource, m) BY <2>6, <1>54
    <2>7. CASE m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m) BY <2>7, <1>65
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <1>100
\* step for former lemma LemNextRepl
<1>104.              ASSUME AxQuorumOK, AxBagDiffOK, GivenInvariant, ReplicationNext, RecordEvents
  PROVE GivenInvariant'
    <2> USE <1>104
    <2>0. HTypeOK BY <1>46
    <2>1. CASE \E i, j \in Server : RequestVote(i, j)
      <3>1. PICK i \in Server, j \in Server : RequestVote(i, j) BY <2>1
      <3>2. CASE i = j BY <3>1, <3>2, <1>67
      <3>3. CASE i # j BY <3>1, <3>3, <1>66
      <3>. QED BY <3>2, <3>3
    <2>2. CASE \E i \in Server : BecomeLeader(i) BY <2>2, <1>99
    <2>3. CASE \E i \in Server : ClientRequest(i, 0) BY <2>3, <1>70
    <2>4. CASE \E i \in Server : AdvanceCommitIndex(i)
      <3>1. PICK i \in Server : AdvanceCommitIndex(i) BY <2>4
      <3>2. CASE Max({commitIndex[i], AxNewCI(i)}) > commitIndex[i] BY <3>1, <3>2, <1>96
      <3>3. CASE ~(Max({commitIndex[i], AxNewCI(i)}) > commitIndex[i]) BY <3>1, <3>3, <1>95
      <3>. QED BY <3>2, <3>3
    <2>5. CASE \E i, j \in Server : \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
      <3>1. PICK i \in Server, j \in Server : \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
        BY <2>5
      <3>2. PICK b \in matchIndex[i][j]+1..Len(log[i])+1, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
        BY <3>1
      <3>3. matchIndex[i][j] \in Nat /\ Len(log[i]) \in Nat BY <2>0, <1>60
      <3>   b \in Nat /\ e \in Nat /\ b >= 1 /\ b <= Len(log[i]) + 1 BY <3>2, <3>3
      <3>   "app" \in HSubtypes BY DEF HSubtypes
      <3>. QED BY <3>2, <1>72 DEF AppendEntries
    <2>6. CASE \E i \in Server : AppendEntriesToSelf(i) BY <2>6, <1>73
    <2>7. CASE \E i, j \in Server : Heartbeat(i, j)
      <3>1. PICK i \in Server, j \in Server : Heartbeat(i, j) BY <2>7
      <3>   "heartbeat" \in HSubtypes /\ Len(log[i]) \in Nat BY <2>0, <1>60 DEF HSubtypes
      <3>. QED BY <3>1, <1>72 DEF Heartbeat
    <2>8. CASE \E i, j \in Server : \E index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
      <3>1. PICK i \in Server, j \in Server : \E index \in 1..commitIndex[i] : SendSnapshot(i, j, index) BY <2>8
      <3>2. PICK index \in 1..commitIndex[i] : SendSnapshot(i, j, index) BY <3>1
      <3>   "snapshot" \in HSubtypes /\ Len(log[i]) \in Nat /\ index + 1 \in Nat /\ "snapshot" # "heartbeat"
        BY <2>0, <1>60 DEF HSubtypes
      <3>. QED BY <3>2, <1>72 DEF SendSnapshot
    <2>9. CASE \E m \in DOMAIN messages : Receive(m) BY <2>9, <1>103
    <2>10. CASE \E i \in Server : Ready(i) BY <2>10, <1>79
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10 DEF ReplicationNext
\* step for former lemma LemNextAll
<1>105.             ASSUME AxQuorumOK, AxBagDiffOK, GivenInvariant, Next
  PROVE GivenInvariant'
    <2> USE <1>105
    <2>0. RecordEvents BY DEF Next
    <2>1. CASE ReplicationNext BY <2>0, <2>1, <1>104
    <2>2. CASE \E i \in Server : Timeout(i) BY <2>0, <2>2, <1>61
    <2>3. CASE \E i \in Server : StepDownToFollower(i) BY <2>0, <2>3, <1>56
    <2>4. CASE \E i \in Server : Restart(i) BY <2>0, <2>4, <1>80
    <2>5. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DuplicateMessage(m) BY <2>0, <2>5, <1>53
    <2>6. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DropMessage(m) BY <2>0, <2>6, <1>52
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next, ProtocolNext, NextAsync, NextCrash, NextUnreliable
\* step for former lemma LemInit
<1>106.          Init => GivenInvariant
    <2> SUFFICES ASSUME Init PROVE GivenInvariant OBVIOUS
    <2>1. /\ messages = EmptyBag /\ pendingMessages = EmptyBag
          /\ currentTerm = [i \in Server |-> 0] /\ state = [i \in Server |-> Follower]
          /\ votedFor = [i \in Server |-> Nil]
          /\ votesResponded = [i \in Server |-> {}] /\ votesGranted = [i \in Server |-> {}]
          /\ matchIndex = [i \in Server |-> [j \in Server |-> 0]]
          /\ log = [i \in Server |-> <<>>] /\ commitIndex = [i \in Server |-> 0]
          /\ config = [i \in Server |-> HCfg]
          /\ durableState = [i \in Server |-> [currentTerm |-> 0, votedFor |-> Nil, log |-> 0, logEntries |-> <<>>,
                                               commitIndex |-> 0, config |-> HCfg]]
          /\ commitHistory = {} /\ electionHistory = {}
      BY DEF Init, ProtocolInit, InitMessageVars, InitServerVars, InitCandidateVars, InitLeaderVars, InitLogVars,
             InitConfigVars, InitDurableState, HCfg
    <2>2. DOMAIN messages = {} /\ DOMAIN pendingMessages = {} /\ IsABag(messages) /\ IsABag(pendingMessages)
      BY <2>1 DEF EmptyBag, SetToBag, IsABag
    <2> USE <2>1, <2>2
    <2>   HTypeOK BY NilNotServer DEF HTypeOK, HBagOK, HDurSet, HCfg, HHistSet
    <2>   HIDur /\ HIRole /\ HIPend /\ HIMsg BY DistinctRoles DEF HIDur, HIRole, HIPend, HIMsg
    <2>   HIUnique BY DistinctRoles DEF HIUnique, HVoteRec, HVoteMsg, HVoteVG
    <2>   HIElec BY DistinctRoles DEF HIElec
    <2>   HIBEP BY DEF HIBEP, HAllLogs, HEP
    <2>   HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DistinctRoles DEF HIBEH, HIBTerm, HIBCand, HIBLeader, HIBMsg, HIBMax
    <2>   HICH /\ HIC2 /\ HILC /\ HICov /\ HIQC BY DEF HICH, HIC2, HILC, HICov, HIQC
    <2>    HIK /\ HIKD /\ HIEL BY DistinctRoles DEF HIK, HIKD, HIEL, HEv, HSentEv, HMIEv
    <2>    HIVG /\ HIRQ /\ HIAEC /\ HIHb /\ HIAck /\ HIDL
      BY DistinctRoles DEF HIVG, HHolds, HIRQ, HIAEC, HIHb, HIAck, HIDL, HIDLAt
    <2>    HIC4 BY DEF HIC4, HCommitOK
    <2>. QED BY <1>46
\* step for former lemma LemPrefixSub2
<1>107.                ASSUME NEW L1 \in Seq(HEntSet), NEW L2 \in Seq(HEntSet), NEW a \in Nat,
        a <= Len(L1), a <= Len(L2), \A k \in 1..a : L1[k] = L2[k]
  PROVE IsPrefix(SubSeq(L1, 1, a), L2)
    <2> USE <1>107
    <2>1. SubSeq(L1, 1, a) \in Seq(HEntSet) /\ Len(SubSeq(L1, 1, a)) = a /\ \A k \in 1..a : SubSeq(L1, 1, a)[k] = L1[k]
      BY <1>71
    <2>2. SubSeq(SubSeq(L1, 1, a), 1, a) \in Seq(HEntSet) /\ Len(SubSeq(SubSeq(L1, 1, a), 1, a)) = a
          /\ \A k \in 1..a : SubSeq(SubSeq(L1, 1, a), 1, a)[k] = SubSeq(L1, 1, a)[k]
      BY <2>1, <1>71
    <2>3. SubSeq(L2, 1, a) \in Seq(HEntSet) /\ Len(SubSeq(L2, 1, a)) = a /\ \A k \in 1..a : SubSeq(L2, 1, a)[k] = L2[k]
      BY <1>71
    <2>   SubSeq(SubSeq(L1, 1, a), 1, a) = SubSeq(L2, 1, a) BY <2>1, <2>2, <2>3, SeqEqual
    <2>. QED BY <2>1 DEF IsPrefix
\* step for former lemma LemPrefixSub
<1>108.               ASSUME NEW L1 \in Seq(HEntSet), NEW L2 \in Seq(HEntSet), NEW a \in Nat, NEW b \in Nat,
        a <= Len(L1), b <= Len(L2), a <= b, \A k \in 1..a : L1[k] = L2[k]
  PROVE IsPrefix(SubSeq(L1, 1, a), SubSeq(L2, 1, b))
    <2> USE <1>108
    <2>1. SubSeq(L2, 1, b) \in Seq(HEntSet) /\ Len(SubSeq(L2, 1, b)) = b /\ \A k \in 1..b : SubSeq(L2, 1, b)[k] = L2[k]
      BY <1>71
    <2>   \A k \in 1..a : L1[k] = SubSeq(L2, 1, b)[k] BY <2>1
    <2>. QED BY <2>1, <1>107
\* step for former lemma LemCommitAgree
<1>109.                 ASSUME GivenInvariant, NEW c1 \in commitHistory, NEW c2 \in commitHistory,
        NEW k \in Nat, k >= 1, k <= Len(c1.entries), k <= Len(c2.entries)
  PROVE c1.entries[k] = c2.entries[k]
    <2> USE <1>109
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. c1.term \in Nat /\ c2.term \in Nat BY <1>25
    <2>2. CASE c1.term <= c2.term
      <3>1. PICK e \in electionHistory : e.term = c2.term /\ \A kk \in 1..Len(c2.entries) : c2.entries[kk] = HVE(e, kk)
        BY DEF HIC2
      <3>   c1.entries[k] = HVE(e, k) BY <3>1, <2>2, <1>40
      <3>. QED BY <3>1
    <2>3. CASE c2.term <= c1.term
      <3>1. PICK e \in electionHistory : e.term = c1.term /\ \A kk \in 1..Len(c1.entries) : c1.entries[kk] = HVE(e, kk)
        BY DEF HIC2
      <3>   c2.entries[k] = HVE(e, k) BY <3>1, <2>3, <1>40
      <3>. QED BY <3>1
    <2>. QED BY <2>1, <2>2, <2>3
\* step for former lemma LemImpCommittedIsDurable
<1>110.                           GivenInvariant => CommittedIsDurableInv
    BY DEF GivenInvariant, HInvA, HInvC, HIDL, HIDLAt, HDLen, HIDur, CommittedIsDurableInv
\* step for former lemma LemImpMoreThanOneLeader
<1>111.                          GivenInvariant => MoreThanOneLeaderInv
    <2> SUFFICES ASSUME GivenInvariant, NEW i \in Server, NEW j \in Server,
                        currentTerm[i] = currentTerm[j], state[i] = Leader, state[j] = Leader
                 PROVE i = j
      BY DEF MoreThanOneLeaderInv
    <2>. QED BY <1>46, <1>30
\* step for former lemma LemImpLeaderCompleteness
<1>112.                           GivenInvariant => LeaderCompletenessInv
    <2> SUFFICES ASSUME GivenInvariant, NEW c \in commitHistory, NEW e \in electionHistory, c.term < e.term
                 PROVE IsPrefix(c.entries, e.entries)
      BY DEF LeaderCompletenessInv
    <2>1. HTypeOK /\ HICH /\ HILC BY <1>46
    <2>   c.entries \in Seq(HEntSet) /\ e.entries \in Seq(HEntSet) BY <2>1, <1>25, <1>24
    <2>   HPre(c.entries, e.entries) BY <2>1 DEF HILC
    <2>. QED BY <1>20
\* step for former lemma LemImpLogMatching
<1>113.                    GivenInvariant => LogMatchingInv
    <2> SUFFICES ASSUME GivenInvariant, NEW i \in Server, NEW j \in Server,
                        NEW n \in (1..Len(log[i])) \cap (1..Len(log[j])), log[i][n].term = log[j][n].term
                 PROVE SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
      BY DEF LogMatchingInv
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet) /\ Len(log[i]) \in Nat /\ Len(log[j]) \in Nat BY <1>60
    <2>2. HEPAt(log[i], n) /\ HEPAt(log[j], n) BY <2>1, <1>26, <1>39
    <2>3. PICK e1 \in electionHistory : e1.term = log[i][n].term /\ \A k \in 1..n : log[i][k] = HVE(e1, k)
      BY <2>2 DEF HEPAt
    <2>4. PICK e2 \in electionHistory : e2.term = log[j][n].term /\ \A k \in 1..n : log[j][k] = HVE(e2, k)
      BY <2>2 DEF HEPAt
    <2>5. e1 = e2 BY <2>3, <2>4, <1>29
    <2>   \A k \in 1..n : log[i][k] = log[j][k] BY <2>3, <2>4, <2>5
    <2>   SubSeq(log[i], 1, n) \in Seq(HEntSet) /\ Len(SubSeq(log[i], 1, n)) = n
          /\ \A k \in 1..n : SubSeq(log[i], 1, n)[k] = log[i][k]
      BY <2>1, <1>71
    <2>   SubSeq(log[j], 1, n) \in Seq(HEntSet) /\ Len(SubSeq(log[j], 1, n)) = n
          /\ \A k \in 1..n : SubSeq(log[j], 1, n)[k] = log[j][k]
      BY <2>1, <1>71
    <2>. QED BY SeqEqual
\* step for former lemma LemImpLogInv
<1>114.               GivenInvariant => LogInv
    <2> SUFFICES ASSUME GivenInvariant, NEW i \in Server, NEW j \in Server
                 PROVE IsPrefix(Committed(i), Committed(j)) \/ IsPrefix(Committed(j), Committed(i))
      BY DEF LogInv
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. /\ log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet)
          /\ commitIndex[i] \in Nat /\ commitIndex[j] \in Nat
          /\ commitIndex[i] <= Len(log[i]) /\ commitIndex[j] <= Len(log[j])
      BY <1>60 DEF HIC4, HCommitOK
    <2>2. \A k \in 1..commitIndex[i] : k <= commitIndex[j] => log[i][k] = log[j][k]
      <3> SUFFICES ASSUME NEW k \in 1..commitIndex[i], k <= commitIndex[j] PROVE log[i][k] = log[j][k] OBVIOUS
      <3>1. PICK ci \in commitHistory : /\ HFull(ci) /\ ci.term <= currentTerm[i] /\ commitIndex[i] <= Len(ci.entries)
                                       /\ \A kk \in 1..commitIndex[i] : log[i][kk] = ci.entries[kk]
        BY <2>1 DEF HIC4, HCommitOK
      <3>2. PICK cj \in commitHistory : /\ HFull(cj) /\ cj.term <= currentTerm[j] /\ commitIndex[j] <= Len(cj.entries)
                                       /\ \A kk \in 1..commitIndex[j] : log[j][kk] = cj.entries[kk]
        BY <2>1 DEF HIC4, HCommitOK
      <3>4. ci.entries \in Seq(HEntSet) /\ cj.entries \in Seq(HEntSet) /\ Len(ci.entries) \in Nat /\ Len(cj.entries) \in Nat
        BY <1>25, <1>9
      <3>   ci.entries[k] = cj.entries[k] BY <3>1, <3>2, <3>4, <2>1, <1>109
      <3>. QED BY <3>1, <3>2
    <2>3. CASE commitIndex[i] <= commitIndex[j]
      BY <2>1, <2>2, <2>3, <1>108 DEF Committed
    <2>4. CASE commitIndex[j] <= commitIndex[i]
      <3>   \A k \in 1..commitIndex[j] : log[j][k] = log[i][k] BY <2>2, <2>4, <2>1
      <3>. QED BY <2>1, <2>4, <1>108 DEF Committed
    <2>. QED BY <2>1, <2>3, <2>4
\* step for former lemma LemImpElectionSafety
<1>115.                       GivenInvariant => ElectionSafetyInv
    <2> SUFFICES ASSUME GivenInvariant, NEW i \in Server, state[i] = Leader, NEW j \in Server
                 PROVE MaxOrZero({n \in DOMAIN log[i] : log[i][n].term = currentTerm[i]}) >=
                       MaxOrZero({n \in DOMAIN log[j] : log[j][n].term = currentTerm[i]})
      BY Zenon DEF ElectionSafetyInv
    <2> DEFINE Si == {n \in DOMAIN log[i] : log[i][n].term = currentTerm[i]}
    <2> DEFINE Sj == {n \in DOMAIN log[j] : log[j][n].term = currentTerm[i]}
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. /\ log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet) /\ Len(log[i]) \in Nat /\ Len(log[j]) \in Nat
          /\ DOMAIN log[i] = 1..Len(log[i]) /\ DOMAIN log[j] = 1..Len(log[j])
      BY <1>60, <1>9
    <2>2. Si \subseteq Nat /\ Sj \subseteq Nat /\ (\A y \in Si : y <= Len(log[i])) /\ (\A y \in Sj : y <= Len(log[j]))
      BY <2>1
    <2>3. MaxOrZero(Si) \in Nat
      <3>1. CASE Si = {} BY <3>1 DEF MaxOrZero
      <3>2. CASE Si # {} BY <3>2, <2>1, <2>2, <1>2 DEF MaxOrZero
      <3>. QED BY <3>1, <3>2
    <2>4. CASE Sj = {} BY <2>3, <2>4 DEF MaxOrZero
    <2>5. CASE Sj # {}
      <3>1. Max(Sj) \in Sj /\ \A y \in Sj : Max(Sj) >= y BY <2>5, <2>1, <2>2, <1>2
      <3>2. Max(Sj) \in 1..Len(log[j]) /\ log[j][Max(Sj)].term = currentTerm[i] BY <3>1, <2>1
      <3>3. log[j] \in HAllLogs BY <1>26
      <3>4. Max(Sj) <= Len(log[i]) BY <3>2, <3>3 DEF HIBMax
      <3>5. PICK ei \in electionHistory : /\ ei.server = i /\ ei.term = currentTerm[i]
                                         /\ Len(ei.entries) <= Len(log[i])
                                         /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ei, k)
        BY DEF HIBLeader
      <3>6. HEPAt(log[j], Max(Sj)) BY <3>2, <3>3, <1>39
      <3>7. PICK e \in electionHistory : /\ e.term = log[j][Max(Sj)].term /\ Len(e.entries) < Max(Sj)
                                        /\ \A k \in 1..Max(Sj) : log[j][k] = HVE(e, k)
        BY <3>6 DEF HEPAt
      <3>8. e = ei BY <3>7, <3>5, <3>2, <1>29
      <3>9. log[i][Max(Sj)] = HEnt(currentTerm[i])
        <4>   ei \in HHistSet /\ Len(ei.entries) \in Nat BY <1>24, <1>9
        <4>. QED BY <3>4, <3>5, <3>7, <3>8, <3>2, <1>21
      <3>10. log[i][Max(Sj)].term = currentTerm[i] BY <3>9, <1>8, <1>60
      <3>11. Max(Sj) \in Si BY <3>4, <3>10, <3>2, <2>1
      <3>    Max(Si) >= Max(Sj) BY <3>11, <2>1, <2>2, <1>2
      <3>. QED BY <3>11, <2>5 DEF MaxOrZero
    <2>. QED BY <2>4, <2>5
\* step for former lemma LemImpQuorumLog
<1>116.                  AxQuorumOK /\ GivenInvariant => QuorumLogInv
    <2> SUFFICES ASSUME AxQuorumOK, GivenInvariant, NEW i \in Server, NEW S \in Quorum(GetConfig(i))
                 PROVE \E j \in S : IsPrefix(Committed(i), log[j])
      BY DEF QuorumLogInv
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. S \in Quorum(InitServer) BY <1>59
    <2>2. S # {} /\ S \subseteq Server BY <2>1, <1>5
    <2>3. /\ log[i] \in Seq(HEntSet) /\ commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
          /\ \A s \in Server : log[s] \in Seq(HEntSet) /\ Len(log[s]) \in Nat
      BY <1>60 DEF HIC4, HCommitOK
    <2>4. CASE commitIndex[i] = 0
      <3>1. PICK j \in S : TRUE BY <2>2
      <3>. QED BY <3>1, <2>2, <2>3, <2>4, <1>107 DEF Committed
    <2>5. CASE commitIndex[i] >= 1
      <3>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= currentTerm[i] /\ commitIndex[i] <= Len(c.entries)
                                      /\ \A kk \in 1..commitIndex[i] : log[i][kk] = c.entries[kk]
        BY <2>5 DEF HIC4, HCommitOK
      <3>2. PICK Qc \in Quorum(InitServer) : \A k \in Qc : HQCOK(c, k) BY <3>1 DEF HIQC
      <3>3. PICK j \in S \cap Qc : TRUE BY <2>1, <3>2 DEF AxQuorumOK
      <3>4. HPre(c.entries, log[j]) BY <3>2, <3>3 DEF HQCOK
      <3>5. c.entries \in Seq(HEntSet) BY <1>25
      <3>   commitIndex[i] <= Len(log[j]) /\ \A kk \in 1..commitIndex[i] : log[i][kk] = log[j][kk]
        BY <3>1, <3>4, <3>5, <3>3, <2>2, <2>3 DEF HPre
      <3>. QED BY <3>3, <2>2, <2>3, <1>107 DEF Committed
    <2>. QED BY <2>3, <2>4, <2>5
\* step for former lemma LemImpMoreUpToDate
<1>117.                     AxQuorumOK /\ GivenInvariant => MoreUpToDateCorrectInv
    <2> SUFFICES ASSUME AxQuorumOK, GivenInvariant, NEW i \in Server,
                        NEW Q \in Quorum(GetConfig(i)),
                        \A j \in Q : \/ LastTerm(log[i]) > LastTerm(log[j])
                                     \/ /\ LastTerm(log[i]) = LastTerm(log[j])
                                        /\ Len(log[i]) >= Len(log[j]),
                        NEW j \in Server
                 PROVE IsPrefix(Committed(j), log[i])
      BY DEF MoreUpToDateCorrectInv
    <2>0. /\ HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
          /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
          /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
      BY <1>46
    <2> USE <2>0
    <2>1. Q \in Quorum(InitServer) /\ Q \subseteq Server BY <1>59, <1>5
    <2>2. /\ log[j] \in Seq(HEntSet) /\ commitIndex[j] \in Nat /\ commitIndex[j] <= Len(log[j])
          /\ \A s \in Server : log[s] \in Seq(HEntSet) /\ Len(log[s]) \in Nat
      BY <1>60 DEF HIC4, HCommitOK
    <2>3. CASE commitIndex[j] = 0 BY <2>2, <2>3, <1>107 DEF Committed
    <2>4. CASE commitIndex[j] >= 1
      <3>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= currentTerm[j] /\ commitIndex[j] <= Len(c.entries)
                                      /\ \A kk \in 1..commitIndex[j] : log[j][kk] = c.entries[kk]
        BY <2>4 DEF HIC4, HCommitOK
      <3>2. PICK Qc \in Quorum(InitServer) : \A k \in Qc : HQCOK(c, k) BY <3>1 DEF HIQC
      <3>3. PICK k \in Q \cap Qc : TRUE BY <2>1, <3>2 DEF AxQuorumOK
      <3>4. k \in Server /\ HPre(c.entries, log[k]) BY <3>2, <3>3, <2>1 DEF HQCOK
      <3>5. c.entries \in Seq(HEntSet) /\ c.term \in Nat /\ Len(c.entries) >= 1 /\ c.entries[Len(c.entries)].term = c.term
        BY <3>1, <1>25 DEF HFull
      <3>6. \A nn \in 1..Len(log[k]) : HEPAt(log[k], nn) BY <3>4, <1>26, <1>39
      <3>7. \A nn \in 1..Len(log[i]) : HEPAt(log[i], nn) BY <1>26, <1>39
      <3>8. \/ LastTerm(log[i]) > LastTerm(log[k])
            \/ LastTerm(log[i]) = LastTerm(log[k]) /\ Len(log[i]) >= Len(log[k])
        BY <3>3
      <3>9. HPre(c.entries, log[i]) \/ \E e \in electionHistory : /\ c.entries[Len(c.entries)].term < e.term
                                                                 /\ e.term = LastTerm(log[i])
                                                                 /\ ~HPre(c.entries, e.entries)
        BY <3>4, <3>5, <3>6, <3>7, <3>8, <2>2, <1>43
      <3>10. HPre(c.entries, log[i]) BY <3>9, <3>5 DEF HILC
      <3>    commitIndex[j] <= Len(log[i]) /\ \A kk \in 1..commitIndex[j] : log[j][kk] = log[i][kk]
        BY <3>1, <3>10, <3>5, <2>2 DEF HPre
      <3>. QED BY <2>2, <1>107 DEF Committed
    <2>. QED BY <2>2, <2>3, <2>4
\* step for former lemma LemStutter
<1>118.             ASSUME GivenInvariant, UNCHANGED vars PROVE GivenInvariant'
    <2> USE <1>118
    <2>   /\ messages' = messages /\ pendingMessages' = pendingMessages
          /\ currentTerm' = currentTerm /\ state' = state /\ votedFor' = votedFor /\ log' = log
          /\ commitIndex' = commitIndex /\ votesResponded' = votesResponded /\ votesGranted' = votesGranted
          /\ matchIndex' = matchIndex /\ config' = config /\ durableState' = durableState
          /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY DEF vars, protocolVars, historyVars, messageVars, serverVars, candidateVars, leaderVars, logVars, configVars
    <2>   HTypeOK BY <1>46
    <2>. QED BY <1>50 DEF HTypeOK, HBagOK
<1>. QED BY <1>106, <1>105, <1>118, <1>114, <1>110, <1>115, <1>112, <1>113, <1>111, <1>117, <1>116

LOCAL AxBT == INSTANCE BagsTheorems

LEMMA LemBrFin == \A S : AxBT!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY SMTT("r10") DEF AxBT!IsFiniteSet, IsFiniteSet

LEMMA LemBrCard == \A S : AxBT!Cardinality(S) = Cardinality(S)
  BY Zenon DEF AxBT!Cardinality, Cardinality

LEMMA LemQuorumInter == ASSUME NEW Q1 \in Quorum(InitServer), NEW Q2 \in Quorum(InitServer) PROVE Q1 \cap Q2 # {}
  <1> USE SMTT("r10")
  <1>1. IsFiniteSet(InitServer) BY FiniteServers
  <1>2. Q1 \subseteq InitServer /\ Q2 \subseteq InitServer BY DEF Quorum
  <1>3. IsFiniteSet(Q1) /\ IsFiniteSet(Q2) BY <1>1, <1>2, AxBT!FS_Subset, LemBrFin
  <1>4. Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat /\ Cardinality(InitServer) \in Nat
    BY <1>1, <1>3, AxBT!FS_CardinalityType, LemBrFin, LemBrCard
  <1>5. Cardinality(Q1) * 2 > Cardinality(InitServer) /\ Cardinality(Q2) * 2 > Cardinality(InitServer)
    BY DEF Quorum
  <1>6. Cardinality(Q1) + Cardinality(Q2) > Cardinality(InitServer) BY <1>4, <1>5
  <1>. QED BY <1>1, <1>2, <1>6, AxBT!FS_MajoritiesIntersect, LemBrFin, LemBrCard

LEMMA LemBrMinus == \A X, Y : AxBT!\ominus(X, Y) = X (-) Y
  BY Zenon DEF AxBT!\ominus, \ominus

LEMMA LemBrIsBag == \A X : AxBT!IsABag(X) <=> IsABag(X)
  BY Zenon DEF AxBT!IsABag, IsABag

LEMMA LemBagDiff == ASSUME NEW X, NEW Y, IsABag(X), IsABag(Y)
  PROVE IsABag(X (-) Y) /\ DOMAIN (X (-) Y) = {e \in DOMAIN X : e \notin DOMAIN Y \/ X[e] > Y[e]}
  BY AxBT!Bags_Difference, LemBrMinus, LemBrIsBag, SMTT("r10")

LEMMA LemQuorumOK == AxQuorumOK
  BY LemQuorumInter, SMTT("r10") DEF AxQuorumOK

LEMMA LemBagDiffOK == AxBagDiffOK
  BY LemBagDiff, SMTT("r10") DEF AxBagDiffOK

LEMMA LemFacts == /\ Init => GivenInvariant
                  /\ GivenInvariant /\ Next => GivenInvariant'
                  /\ GivenInvariant /\ UNCHANGED vars => GivenInvariant'
                  /\ GivenInvariant => LogInv
                  /\ GivenInvariant => CommittedIsDurableInv
                  /\ GivenInvariant => ElectionSafetyInv
                  /\ GivenInvariant => LeaderCompletenessInv
                  /\ GivenInvariant => LogMatchingInv
                  /\ GivenInvariant => MoreThanOneLeaderInv
                  /\ GivenInvariant => MoreUpToDateCorrectInv
                  /\ GivenInvariant => QuorumLogInv
  BY LemMain, LemQuorumOK, LemBagDiffOK, SMTT("r10")

LEMMA LemNextInv == GivenInvariant /\ Next => GivenInvariant'
  BY LemFacts, SMTT("r10")

LEMMA LemSpecInv == Spec => []GivenInvariant
  <1>1. Init => GivenInvariant BY LemFacts, SMTT("r10")
  <1>2. GivenInvariant /\ [Next]_vars => GivenInvariant' BY LemFacts, SMTT("r10")
  <1>. QED BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM /\ (Spec => []LogInv)
    /\ (GivenInvariant => LogInv)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogInv.tla
<1>1. GivenInvariant => LogInv BY LemFacts, SMTT("r5")
<1>2. Spec => []LogInv BY <1>1, LemSpecInv, PTL
<1>3. Init => GivenInvariant BY LemFacts, SMTT("r5")
<1>4. [][GivenInvariant /\ Next => GivenInvariant']_vars BY LemNextInv, PTL
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_LogInv.tla

THEOREM CommittedIsDurable == /\ (Spec => []CommittedIsDurableInv)
    /\ (GivenInvariant => CommittedIsDurableInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla
<1>1. GivenInvariant => CommittedIsDurableInv BY LemFacts, SMTT("r5")
<1>2. Spec => []CommittedIsDurableInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla

THEOREM ElectionSafety == /\ (Spec => []ElectionSafetyInv)
    /\ (GivenInvariant => ElectionSafetyInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla
<1>1. GivenInvariant => ElectionSafetyInv BY LemFacts, SMTT("r5")
<1>2. Spec => []ElectionSafetyInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla

THEOREM LeaderCompleteness == /\ (Spec => []LeaderCompletenessInv)
    /\ (GivenInvariant => LeaderCompletenessInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla
<1>1. GivenInvariant => LeaderCompletenessInv BY LemFacts, SMTT("r5")
<1>2. Spec => []LeaderCompletenessInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla

THEOREM LogMatching == /\ (Spec => []LogMatchingInv)
    /\ (GivenInvariant => LogMatchingInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla
<1>1. GivenInvariant => LogMatchingInv BY LemFacts, SMTT("r5")
<1>2. Spec => []LogMatchingInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla

THEOREM MoreThanOneLeader == /\ (Spec => []MoreThanOneLeaderInv)
    /\ (GivenInvariant => MoreThanOneLeaderInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla
<1>1. GivenInvariant => MoreThanOneLeaderInv BY LemFacts, SMTT("r5")
<1>2. Spec => []MoreThanOneLeaderInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla

THEOREM MoreUpToDate == /\ (Spec => []MoreUpToDateCorrectInv)
    /\ (GivenInvariant => MoreUpToDateCorrectInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla
<1>1. GivenInvariant => MoreUpToDateCorrectInv BY LemFacts, SMTT("r5")
<1>2. Spec => []MoreUpToDateCorrectInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla

THEOREM QuorumLog == /\ (Spec => []QuorumLogInv)
    /\ (GivenInvariant => QuorumLogInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla
<1>1. GivenInvariant => QuorumLogInv BY LemFacts, SMTT("r5")
<1>2. Spec => []QuorumLogInv BY <1>1, LemSpecInv, PTL
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla

====
