---- MODULE HashicorpRaft ----
EXTENDS HashicorpRaftDefs

(***************************************************************************)
(* Inductive invariant.                                                    *)
(***************************************************************************)
HREntry == [term : Nat, type : {ValueEntry, ConfigEntry}, config : SUBSET Server,
            value : Values \cup {Nil}]

HRCfgOf(L) == ConfigAt(L, LastConfigIndex(L))

HRPre(a, b) == Len(a) <= Len(b) /\ \A j \in 1..Len(a) : a[j] = b[j]

HRHasK(L, M, k) == k <= Len(L) /\ \A j \in 1..k : L[j] = M[j]

HRSubtypes == {"replicate", "heartbeat"}

HRMsgRVReq == [mtype : {RequestVoteRequest}, mterm : Nat, mlastLogTerm : Nat,
               mlastLogIndex : Nat, msource : Server, mdest : Server]

HRMsgRVResp == [mtype : {RequestVoteResponse}, mterm : Nat, mvoteGranted : BOOLEAN,
                msource : Server, mdest : Server]

HRMsgAEReq == [mtype : {AppendEntriesRequest}, msubtype : HRSubtypes, mterm : Nat,
               mprevLogIndex : Nat, mprevLogTerm : Nat, mentries : Seq(HREntry),
               mcommitIndex : Nat, msource : Server, mdest : Server]

HRMsgAEResp == [mtype : {AppendEntriesResponse}, msubtype : HRSubtypes, mterm : Nat,
                msuccess : BOOLEAN, mmatchIndex : Nat, msource : Server, mdest : Server]

HRMsg == HRMsgRVReq \cup HRMsgRVResp \cup HRMsgAEReq \cup HRMsgAEResp

HRPending == [candidate : Server, term : Nat]

HRTypeOK ==
  /\ currentTerm \in [Server -> Nat]
  /\ votedFor \in [Server -> Server \cup {Nil}]
  /\ log \in [Server -> Seq(HREntry)]
  /\ state \in [Server -> {Follower, Candidate, Leader}]
  /\ commitIndex \in [Server -> Nat]
  /\ nextIndex \in [Server -> [Server -> Nat \ {0}]]
  /\ matchIndex \in [Server -> [Server -> Nat]]
  /\ votesGranted \in [Server -> SUBSET Server]
  /\ DOMAIN messages \subseteq HRMsg
  /\ leaseContact \in [Server -> SUBSET Server]
  /\ diskBlocked \in [Server -> BOOLEAN]
  /\ latestConfig \in [Server -> SUBSET Server]
  /\ committedConfigIndex \in [Server -> Nat]
  /\ latestConfigIndex \in [Server -> Nat]
  /\ persistedTerm \in [Server -> Nat]
  /\ persistedVoteTerm \in [Server -> Nat]
  /\ persistedVotedFor \in [Server -> Server \cup {Nil}]
  /\ pendingVote \in [Server -> HRPending \cup {Nil}]

HRRec == [server : Server, term : Nat, entries : Seq(HREntry)]

HRLogs == {log[s] : s \in Server} \cup {e.entries : e \in electionHistory}
            \cup {c.entries : c \in commitHistory}

HRInvHist == electionHistory \subseteq HRRec /\ commitHistory \subseteq HRRec

HRAE == {m \in DOMAIN messages : m.mtype = AppendEntriesRequest}

HRInPE(n, x) ==
  \/ \E L \in HRLogs : n \in 1..Len(L) /\ L[n] = x
  \/ \E m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x

HRInvElectU == \A a, b \in electionHistory : a.term = b.term => a = b

HREPAt(L, n) ==
  \E e \in electionHistory :
     /\ e.term = L[n].term
     /\ Len(e.entries) < n
     /\ HRPre(e.entries, L)
     /\ \A j \in (Len(e.entries)+1)..n : L[j].term = L[n].term

HRInvEP == \A L \in HRLogs : \A n \in 1..Len(L) : HREPAt(L, n)

HRInvTU == \A n \in Nat : \A x, y : (HRInPE(n, x) /\ HRInPE(n, y) /\ x.term = y.term) => x = y

HRAnchored(c) == Len(c.entries) > 0 /\ c.entries[Len(c.entries)].term = c.term

HRACH == {c \in commitHistory : HRAnchored(c)}

HRLastTerm(L) == IF Len(L) > 0 THEN L[Len(L)].term ELSE 0

HRAdj(C1, C2) == \E x \in Server : \/ x \notin C1 /\ C2 = C1 \cup {x}
                                   \/ x \in C1 /\ C2 = C1 \ {x}

HRVFSent(v, T, c) ==
  \/ \E m \in DOMAIN messages :
        /\ m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE
        /\ m.msource = v /\ m.mdest = c /\ m.mterm = T
  \/ state[c] # Follower /\ currentTerm[c] = T /\ v \in votesGranted[c]

HRVF(v, T, c) ==
  \/ HRVFSent(v, T, c)
  \/ pendingVote[v] # Nil /\ pendingVote[v] = [candidate |-> c, term |-> T]

HRLocked(v, T, c) ==
  /\ \/ currentTerm[v] > T
     \/ /\ currentTerm[v] = T /\ votedFor[v] = c
        /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
  /\ \A c2 \in Server : HRVF(v, T, c2) => c2 = c

HRElectOK(e) ==
     /\ \E Q \in SUBSET HRCfgOf(e.entries) :
           IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
     /\ e.term >= 1 /\ e.term <= currentTerm[e.server]
     /\ currentTerm[e.server] = e.term => state[e.server] # Candidate

HRInvElectQ == \A e \in electionHistory : HRElectOK(e)

HRImplTerm(e, T, k) == IF k <= Len(e.entries) THEN e.entries[k].term ELSE T

HRMsgRec(m, e) ==
  /\ e.server = m.msource /\ e.term = m.mterm
  /\ \A j \in 1..Len(m.mentries) :
       IF m.mprevLogIndex + j <= Len(e.entries)
       THEN m.mentries[j] = e.entries[m.mprevLogIndex + j]
       ELSE m.mentries[j].term = m.mterm
  /\ m.mprevLogTerm = IF m.mprevLogIndex = 0 THEN 0
                      ELSE HRImplTerm(e, m.mterm, m.mprevLogIndex)
  /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)
  /\ m.mcommitIndex > 0 =>
       \E a \in HRACH : /\ a.term <= m.mterm
                        /\ Len(a.entries) = m.mcommitIndex
                        /\ a.entries[m.mcommitIndex].term = HRImplTerm(e, m.mterm, m.mcommitIndex)

HRInvTermBnd ==
  /\ \A s \in Server : \A j \in 1..Len(log[s]) : log[s][j].term <= currentTerm[s]
  /\ \A s \in Server : state[s] = Candidate => \A j \in 1..Len(log[s]) : log[s][j].term < currentTerm[s]
  /\ \A e \in electionHistory : \A j \in 1..Len(e.entries) : e.entries[j].term < e.term
  /\ \A c \in commitHistory : \A j \in 1..Len(c.entries) : c.entries[j].term <= c.term

HRInvLC == \A a \in HRACH : \A e \in electionHistory : a.term < e.term => HRPre(a.entries, e.entries)

HRCfgEntryOK(x, p) ==
  \E a \in HRACH :
     /\ a.term = x.term
     /\ Len(a.entries) < p
     /\ HRAdj(HRCfgOf(a.entries), x.config)
     /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = x.term /\ Len(a.entries) < r /\ r < p)
                                => z.type # ConfigEntry

HRInvCfgE == \A n \in Nat : \A x : (HRInPE(n, x) /\ x.type = ConfigEntry) => HRCfgEntryOK(x, n)

HRBase == /\ HRTypeOK /\ HRInvHist /\ HRInvEP /\ HRInvTU /\ HRInvElectU /\ HRInvElectQ
          /\ HRInvLC /\ HRInvTermBnd /\ HRInvCfgE

HRTermOK(s) ==
    /\ currentTerm[s] = persistedTerm[s]
    /\ persistedVoteTerm[s] <= currentTerm[s]
    /\ pendingVote[s] # Nil =>
         /\ pendingVote[s].term <= currentTerm[s]
         /\ persistedVoteTerm[s] < pendingVote[s].term
         /\ pendingVote[s].term = currentTerm[s] => votedFor[s] = pendingVote[s].candidate
         /\ pendingVote[s].term < currentTerm[s] => votedFor[s] = Nil
    /\ state[s] # Follower => votedFor[s] = s /\ pendingVote[s] = Nil /\ currentTerm[s] >= 1

HRInvTerm == \A s \in Server : HRTermOK(s)

HRMsgTermOK(m) ==
  /\ m.mterm <= currentTerm[m.msource] /\ m.msource # m.mdest
  /\ (m.mtype = RequestVoteRequest /\ state[m.msource] = Candidate /\ m.mterm = currentTerm[m.msource])
        => m.mlastLogTerm = HRLastTerm(log[m.msource]) /\ m.mlastLogIndex = Len(log[m.msource])
  /\ (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
        => \E e \in electionHistory : e.server = m.mdest /\ e.term = m.mterm

HRInvMsgTerm == \A m \in DOMAIN messages : HRMsgTermOK(m)

HRInvVote ==
  /\ \A v, c \in Server, T \in Nat : HRVFSent(v, T, c) =>
        /\ T <= currentTerm[c]
        /\ \/ currentTerm[v] > T
           \/ /\ currentTerm[v] = T /\ votedFor[v] = c
              /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
  /\ \A v \in Server : pendingVote[v] # Nil =>
        /\ pendingVote[v].candidate # v
        /\ pendingVote[v].term <= currentTerm[pendingVote[v].candidate]
  /\ \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1) /\ HRVF(v, T, c2) => c1 = c2

HRLdrA(s) == \E e \in electionHistory : e.server = s /\ e.term = currentTerm[s]

HRLdrB(s) == \A j \in Server : nextIndex[s][j] <= Len(log[s]) + 1 /\ matchIndex[s][j] <= Len(log[s])

HRLdrC(s) == \A m \in DOMAIN messages :
                (/\ m.mtype = AppendEntriesResponse /\ m.mdest = s /\ m.mterm = currentTerm[s]
                 /\ m.msuccess = TRUE) => m.mmatchIndex <= Len(log[s])

HRLdrD(s) == \A a \in HRACH : a.term = currentTerm[s] => Len(a.entries) <= commitIndex[s]

HRLdrE(s) == \A p \in 1..Len(log[s]) :
                (/\ log[s][p].type = ConfigEntry /\ log[s][p].term = currentTerm[s]
                 /\ p # latestConfigIndex[s]) => p <= commitIndex[s]

HRInvLeader ==
  \A s \in Server : state[s] = Leader => HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)

HRMsgOK(m) == \E e \in electionHistory : HRMsgRec(m, e)

HRInvMsgOK == \A m \in HRAE : HRMsgOK(m)

HRLRefOK(e) ==
     /\ HRPre(e.entries, log[e.server])
     /\ \A j \in (Len(e.entries)+1)..Len(log[e.server]) : log[e.server][j].term = e.term
     /\ \A n \in Nat : \A x : (HRInPE(n, x) /\ x.term = e.term) => n <= Len(log[e.server])
     /\ \A m \in HRAE : m.mterm = e.term => m.mprevLogIndex + Len(m.mentries) <= Len(log[e.server])

HRInvLRef == \A e \in electionHistory : currentTerm[e.server] = e.term => HRLRefOK(e)

HRInvCI ==
  \A s \in Server : commitIndex[s] > 0 =>
     \E a \in HRACH : /\ a.term <= currentTerm[s]
                      /\ Len(a.entries) = commitIndex[s]
                      /\ HRPre(a.entries, log[s])

HRInvCRec ==
  /\ \A c \in commitHistory : \E a \in HRACH : a.term <= c.term /\ a.entries = c.entries
  /\ \A c \in commitHistory : c.term <= currentTerm[c.server]

HRInvCEP == \A c \in commitHistory : HRPre(c.entries, log[c.server])

HRHolds(v, a) == currentTerm[v] >= a.term /\ HRPre(a.entries, log[v])

HRHolderOK(v, a) ==
  /\ HRHolds(v, a)
  /\ \A c \in Server :
        (state[c] = Candidate /\ currentTerm[c] > a.term /\ HRVF(v, currentTerm[c], c))
           => HRPre(a.entries, log[c])

HRCaseB(a, C) ==
  /\ HRAdj(HRCfgOf(a.entries), C)
  /\ \E a2 \in HRACH :
       /\ a2.term = a.term
       /\ HRPre(a2.entries, a.entries)
       /\ Len(a2.entries) < Len(a.entries)
       /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
       /\ \E p \in Nat :
            /\ Len(a.entries) < p
            /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                  /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                  /\ r = p => (z.type = ConfigEntry /\ z.config = C)
            /\ \A e \in electionHistory :
                  (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])

HRCommitCfgOK(a, C) == C = HRCfgOf(a.entries) \/ HRCaseB(a, C)

HRInvHolder ==
  \A a \in HRACH :
     \E Q \in SUBSET Server, C \in SUBSET Server :
        /\ Q \subseteq C /\ IsQuorum(Q, C)
        /\ HRCommitCfgOK(a, C)
        /\ \A v \in Q : HRHolderOK(v, a)

HRAcks(l, k) ==
  {v \in Server : matchIndex[l][v] >= k}
  \cup {v \in Server : \E m \in DOMAIN messages :
          /\ m.mtype = AppendEntriesResponse /\ m.msubtype = "replicate"
          /\ m.msuccess = TRUE /\ m.msource = v /\ m.mdest = l
          /\ m.mterm = currentTerm[l] /\ m.mmatchIndex >= k}

HRTermEntry(l, k) == state[l] = Leader /\ k \in 1..Len(log[l]) /\ log[l][k].term = currentTerm[l]

HRAckLog(l, k) ==
  \A v \in HRAcks(l, k) :
     /\ currentTerm[v] >= currentTerm[l]
     /\ \/ HRHasK(log[v], log[l], k)
        \/ \E e \in electionHistory :
              currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)

HRVoteLog(l, k) ==
  \A c \in Server : (state[c] = Candidate /\ currentTerm[c] > currentTerm[l]) =>
     \A v \in HRAcks(l, k) : HRVF(v, currentTerm[c], c) =>
        \/ HRHasK(log[c], log[l], k)
        \/ \E e \in electionHistory :
              currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k)

HRElecAck(l, k) ==
  \A e \in electionHistory : (e.term > currentTerm[l] /\ ~HRHasK(e.entries, log[l], k)) =>
     \/ \E e2 \in electionHistory :
           currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
     \/ \E Q \in SUBSET HRCfgOf(e.entries) :
           /\ IsQuorum(Q, HRCfgOf(e.entries))
           /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)

HRInvAck ==
  \A l \in Server : \A k \in 1..Len(log[l]) : HRTermEntry(l, k) =>
     HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)

HRInvCfgS ==
  \A s \in Server : /\ latestConfig[s] = HRCfgOf(log[s])
                   /\ latestConfigIndex[s] = LastConfigIndex(log[s])

HRInvCfgL ==
  \A s \in Server : state[s] = Leader /\ committedConfigIndex[s] = latestConfigIndex[s] =>
     \/ latestConfigIndex[s] <= commitIndex[s]
     \/ log[s][latestConfigIndex[s]].term < currentTerm[s]

HRInv ==
  /\ HRInvHist /\ HRInvTerm /\ HRInvMsgTerm /\ HRInvVote /\ HRInvElectQ /\ HRInvElectU
  /\ HRInvLeader /\ HRInvEP /\ HRInvMsgOK /\ HRInvTU /\ HRInvLRef /\ HRInvTermBnd
  /\ HRInvCI /\ HRInvCRec /\ HRInvLC /\ HRInvCEP /\ HRInvHolder /\ HRInvAck
  /\ HRInvCfgS /\ HRInvCfgE /\ HRInvCfgL

HRCfgInv ==
  \A i \in Server :
    /\ committedConfigIndex[i] <= latestConfigIndex[i]
    /\ latestConfigIndex[i] <= Len(log[i])
    /\ \A k \in 1..Len(log[i]) :
         (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
            => k = latestConfigIndex[i]

GivenInvariant == HRTypeOK /\ HRInv /\ HRCfgInv

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM LeaderCompletenessCorrect == /\ (Spec => []LeaderCompleteness)
    /\ (GivenInvariant => LeaderCompleteness)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla

THEOREM StateMachineSafetyCorrect == /\ (Spec => []StateMachineSafety)
    /\ (GivenInvariant => StateMachineSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla

THEOREM CommittedEntriesPreservedCorrect == /\ (Spec => []CommittedEntriesPreserved)
    /\ (GivenInvariant => CommittedEntriesPreserved)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla

THEOREM LogMatchingCorrect == /\ (Spec => []LogMatching)
    /\ (GivenInvariant => LogMatching)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla

THEOREM ElectionSafetyCorrect == /\ (Spec => []ElectionSafety)
    /\ (GivenInvariant => ElectionSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla

THEOREM ConfigurationSafetyCorrect == /\ (Spec => []ConfigurationSafety)
    /\ (GivenInvariant => ConfigurationSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
PROOF OMITTED
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
====
