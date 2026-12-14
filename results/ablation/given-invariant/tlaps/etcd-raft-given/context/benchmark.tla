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
\* END AGENT HELPERS

THEOREM /\ (Spec => []LogInv)
    /\ (GivenInvariant => LogInv)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogInv.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_LogInv.tla

THEOREM CommittedIsDurable == /\ (Spec => []CommittedIsDurableInv)
    /\ (GivenInvariant => CommittedIsDurableInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla

THEOREM ElectionSafety == /\ (Spec => []ElectionSafetyInv)
    /\ (GivenInvariant => ElectionSafetyInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla

THEOREM LeaderCompleteness == /\ (Spec => []LeaderCompletenessInv)
    /\ (GivenInvariant => LeaderCompletenessInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla

THEOREM LogMatching == /\ (Spec => []LogMatchingInv)
    /\ (GivenInvariant => LogMatchingInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla

THEOREM MoreThanOneLeader == /\ (Spec => []MoreThanOneLeaderInv)
    /\ (GivenInvariant => MoreThanOneLeaderInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla

THEOREM MoreUpToDate == /\ (Spec => []MoreUpToDateCorrectInv)
    /\ (GivenInvariant => MoreUpToDateCorrectInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla

THEOREM QuorumLog == /\ (Spec => []QuorumLogInv)
    /\ (GivenInvariant => QuorumLogInv)
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla
PROOF OMITTED
\* END AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla

====
