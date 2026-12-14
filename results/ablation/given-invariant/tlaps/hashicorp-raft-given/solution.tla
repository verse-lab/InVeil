---- MODULE HashicorpRaft ----
EXTENDS HashicorpRaftDefs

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
FSFacts ==
  /\ \A S : IsFiniteSet(S) =>
        \A T \in SUBSET S : IsFiniteSet(T) /\ Cardinality(T) <= Cardinality(S) /\ (Cardinality(S) = Cardinality(T) => S = T)
  /\ \A S : IsFiniteSet(S) => Cardinality(S) \in Nat
  /\ \A U, S, T : (IsFiniteSet(U) /\ S \subseteq U /\ T \subseteq U /\ Cardinality(S) + Cardinality(T) > Cardinality(U))
                    => S \cap T # {}
  /\ \A S, x : IsFiniteSet(S) =>
        (IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1)
  /\ \A S, x : IsFiniteSet(S) =>
        (IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S))
  /\ \A x : IsFiniteSet({x}) /\ Cardinality({x}) = 1
  /\ \A S \in SUBSET Nat : S # {} => \E m \in S : \A s \in S : m <= s


























AHAgree(i, idx) == {i} \cup {s \in Server : matchIndex[i][s] >= idx}

AHAgreeIdxs(i) == {idx \in (commitIndex[i]+1)..LastLogIndex(i) :
                     /\ IsQuorum(AHAgree(i, idx) \cap latestConfig[i], latestConfig[i])
                     /\ log[i][idx].term = currentTerm[i]}

AHNewLog(i, m) == MergeEntries(log[i], m.mprevLogIndex, m.mentries)

AHNewCI(i, m) == IF m.mcommitIndex > commitIndex[i]
                 THEN Min(m.mcommitIndex, Len(AHNewLog(i, m)))
                 ELSE commitIndex[i]

AHLogOk(i, m) == \/ m.mprevLogIndex = 0
                 \/ /\ m.mprevLogIndex > 0
                    /\ m.mprevLogIndex <= LastLogIndex(i)
                    /\ LogTerm(i, m.mprevLogIndex) = m.mprevLogTerm

AHCanGrant(i, m) == /\ LogUpToDate(m.mlastLogTerm, m.mlastLogIndex, LastLogTerm(i), LastLogIndex(i))
                    /\ \/ m.mterm > currentTerm[i]
                       \/ /\ m.mterm = currentTerm[i]
                          /\ votedFor[i] \in {Nil, m.msource}

AHRepEntries(i, j) == IF nextIndex[i][j] > LastLogIndex(i) THEN << >>
                      ELSE SubSeq(log[i], nextIndex[i][j], LastLogIndex(i))

AHRepMsg(i, j) == [mtype        |-> AppendEntriesRequest,
                   msubtype     |-> "replicate",
                   mterm        |-> currentTerm[i],
                   mprevLogIndex |-> nextIndex[i][j] - 1,
                   mprevLogTerm |-> LogTerm(i, nextIndex[i][j] - 1),
                   mentries     |-> AHRepEntries(i, j),
                   mcommitIndex |-> commitIndex[i],
                   msource      |-> i,
                   mdest        |-> j]

AHHbMsg(i, j) == [mtype        |-> AppendEntriesRequest,
                  msubtype     |-> "heartbeat",
                  mterm        |-> currentTerm[i],
                  mprevLogIndex |-> 0,
                  mprevLogTerm |-> 0,
                  mentries     |-> << >>,
                  mcommitIndex |-> 0,
                  msource      |-> i,
                  mdest        |-> j]

AHRVReqs(i) == {[mtype        |-> RequestVoteRequest,
                 mterm        |-> currentTerm[i] + 1,
                 mlastLogTerm |-> LastLogTerm(i),
                 mlastLogIndex |-> LastLogIndex(i),
                 msource      |-> i,
                 mdest        |-> j] : j \in latestConfig[i] \ {i}}

AHNewCfg(i, s) == IF s \in latestConfig[i] THEN latestConfig[i] \ {s} ELSE latestConfig[i] \cup {s}

AHCfgEnt(i, s) == [term |-> currentTerm[i], type |-> ConfigEntry, config |-> AHNewCfg(i, s), value |-> Nil]

AHValEnt(i, v) == [term |-> currentTerm[i], type |-> ValueEntry, config |-> {}, value |-> v]
















AHRVResp(i, t, g, d) == [mtype |-> RequestVoteResponse, mterm |-> t, mvoteGranted |-> g,
                         msource |-> i, mdest |-> d]

AHAEResp(i, m, t, ok, mi) == [mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                              mterm |-> t, msuccess |-> ok, mmatchIndex |-> mi,
                              msource |-> i, mdest |-> m.msource]

AHX_Timeout(i) ==
  /\ state[i] \in {Follower, Candidate}
  /\ i \in latestConfig[i]
  /\ pendingVote[i] = Nil
  /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
  /\ state' = [state EXCEPT ![i] = Candidate]
  /\ votedFor' = [votedFor EXCEPT ![i] = i]
  /\ votesGranted' = [votesGranted EXCEPT ![i] = {i}]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = currentTerm[i] + 1]
  /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = currentTerm[i] + 1]
  /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = i]
  /\ DOMAIN messages' = DOMAIN messages \cup AHRVReqs(i)
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, leaseContact, diskBlocked,
                 latestConfig, committedConfigIndex, latestConfigIndex, pendingVote>>

AHX_BecomeLeader(i) ==
  /\ state[i] = Candidate
  /\ IsQuorum(votesGranted[i] \cap latestConfig[i], latestConfig[i])
  /\ state' = [state EXCEPT ![i] = Leader]
  /\ nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> Len(log[i]) + 1]]
  /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
  /\ leaseContact' = [leaseContact EXCEPT ![i] = {}]
  /\ UNCHANGED <<currentTerm, votedFor, log, commitIndex, votesGranted, messages, diskBlocked,
                 latestConfig, committedConfigIndex, latestConfigIndex, persistedTerm,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_CPV(i) ==
  /\ pendingVote[i] # Nil
  /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = pendingVote[i].term]
  /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = pendingVote[i].candidate]
  /\ pendingVote' = [pendingVote EXCEPT ![i] = Nil]
  /\ DOMAIN messages' = DOMAIN messages \cup
        {AHRVResp(i, pendingVote[i].term, TRUE, pendingVote[i].candidate)}
  /\ UNCHANGED <<currentTerm, votedFor, state, log, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm>>

AHX_CLL(i) ==
  /\ state[i] = Leader
  /\ \/ state' = state
     \/ state' = [state EXCEPT ![i] = Follower]
  /\ leaseContact' = [leaseContact EXCEPT ![i] = {}]
  /\ UNCHANGED <<currentTerm, votedFor, log, commitIndex, nextIndex, matchIndex, votesGranted,
                 messages, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Disk(i) ==
  /\ \/ diskBlocked' = [diskBlocked EXCEPT ![i] = TRUE]
     \/ diskBlocked' = [diskBlocked EXCEPT ![i] = FALSE]
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 messages, leaseContact, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Crash(i) ==
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ commitIndex' = [commitIndex EXCEPT ![i] = 0]
  /\ nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]
  /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
  /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
  /\ leaseContact' = [leaseContact EXCEPT ![i] = {}]
  /\ diskBlocked' = [diskBlocked EXCEPT ![i] = FALSE]
  /\ currentTerm' = [currentTerm EXCEPT ![i] = persistedTerm[i]]
  /\ votedFor' = [votedFor EXCEPT ![i] = IF persistedVoteTerm[i] = persistedTerm[i]
                                         THEN persistedVotedFor[i] ELSE Nil]
  /\ pendingVote' = [pendingVote EXCEPT ![i] = Nil]
  /\ latestConfig' = [latestConfig EXCEPT ![i] = LatestConfigIn(log[i], Len(log[i]))]
  /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(log[i])]
  /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] = PreviousConfigIndex(log[i])]
  /\ UNCHANGED <<log, messages, persistedTerm, persistedVoteTerm, persistedVotedFor>>

AHX_Adv(i) ==
  /\ state[i] = Leader
  /\ AHAgreeIdxs(i) # {}
  /\ commitIndex' = [commitIndex EXCEPT ![i] = SetMax(AHAgreeIdxs(i))]
  /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
         IF latestConfigIndex[i] <= SetMax(AHAgreeIdxs(i))
         THEN latestConfigIndex[i] ELSE committedConfigIndex[i]]
  /\ \/ state' = state
     \/ state' = [state EXCEPT ![i] = Follower]
  /\ UNCHANGED <<currentTerm, votedFor, log, nextIndex, matchIndex, votesGranted, messages,
                 leaseContact, diskBlocked, latestConfig, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Client(i, v) ==
  /\ state[i] = Leader
  /\ ~diskBlocked[i]
  /\ log' = [log EXCEPT ![i] = Append(log[i], AHValEnt(i, v))]
  /\ UNCHANGED <<currentTerm, votedFor, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 messages, leaseContact, diskBlocked, latestConfig, committedConfigIndex,
                 latestConfigIndex, persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Propose(i, s) ==
  /\ state[i] = Leader
  /\ ~diskBlocked[i]
  /\ committedConfigIndex[i] = latestConfigIndex[i]
  /\ commitIndex[i] > 0
  /\ log[i][commitIndex[i]].term = currentTerm[i]
  /\ \/ s \notin latestConfig[i] /\ s \in Server
     \/ s \in latestConfig[i] /\ Cardinality(latestConfig[i]) > 1
  /\ log' = [log EXCEPT ![i] = Append(log[i], AHCfgEnt(i, s))]
  /\ latestConfig' = [latestConfig EXCEPT ![i] = AHNewCfg(i, s)]
  /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = Len(log[i]) + 1]
  /\ matchIndex' = [matchIndex EXCEPT ![i] =
        [j \in Server |-> IF j \in AHNewCfg(i, s) \cap latestConfig[i] THEN matchIndex[i][j] ELSE 0]]
  /\ UNCHANGED <<currentTerm, votedFor, state, commitIndex, nextIndex, votesGranted, messages,
                 leaseContact, diskBlocked, committedConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Rep(i, j) ==
  /\ state[i] = Leader
  /\ i /= j
  /\ DOMAIN messages' = DOMAIN messages \cup {AHRepMsg(i, j)}
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Hb(i, j) ==
  /\ state[i] = Leader
  /\ i /= j
  /\ DOMAIN messages' = DOMAIN messages \cup {AHHbMsg(i, j)}
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHRVPre(i, m) == /\ m.mtype = RequestVoteRequest /\ m.mdest = i /\ pendingVote[i] = Nil
                 /\ m.msource \in latestConfig[i]

AHX_RVReqA(i, m) ==
  /\ AHRVPre(i, m)
  /\ state[i] = Follower
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, currentTerm[i], FALSE, m.msource)}
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_RVReqB1(i, m) ==
  /\ AHRVPre(i, m)
  /\ m.mterm > currentTerm[i]
  /\ ~AHCanGrant(i, m)
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, m.mterm, FALSE, m.msource)}
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_RVReqB2(i, m) ==
  /\ AHRVPre(i, m)
  /\ m.mterm <= currentTerm[i]
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, currentTerm[i], FALSE, m.msource)}
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_RVReqC(i, m) ==
  /\ AHRVPre(i, m)
  /\ m.mterm = currentTerm[i]
  /\ AHCanGrant(i, m)
  /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
  /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = m.mterm]
  /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = m.msource]
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, currentTerm[i], TRUE, m.msource)}
  /\ UNCHANGED <<currentTerm, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, pendingVote>>

AHX_RVReqD(i, m) ==
  /\ AHRVPre(i, m)
  /\ m.mterm > currentTerm[i]
  /\ AHCanGrant(i, m)
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
  /\ pendingVote' = [pendingVote EXCEPT ![i] = [candidate |-> m.msource, term |-> m.mterm]]
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedVoteTerm, persistedVotedFor>>

AHX_RVRespA(i, m) ==
  /\ m.mtype = RequestVoteResponse /\ m.mdest = i /\ state[i] = Candidate
  /\ m.mterm > currentTerm[i]
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_RVRespB(i, m) ==
  /\ m.mtype = RequestVoteResponse /\ m.mdest = i /\ state[i] = Candidate
  /\ m.mterm <= currentTerm[i]
  /\ votesGranted' = IF m.mterm = currentTerm[i] /\ m.mvoteGranted
                     THEN [votesGranted EXCEPT ![i] = votesGranted[i] \cup {m.msource}]
                     ELSE votesGranted
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHAEPre(i, m) == /\ m.mtype = AppendEntriesRequest /\ m.mdest = i
                 /\ (pendingVote[i] = Nil \/ m.msubtype = "heartbeat")

AHX_AEA(i, m) ==
  /\ AHAEPre(i, m)
  /\ m.mterm < currentTerm[i]
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHAEResp(i, m, currentTerm[i], FALSE, 0)}
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_AEB(i, m) ==
  /\ AHAEPre(i, m)
  /\ m.mterm >= currentTerm[i]
  /\ ~AHLogOk(i, m)
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup {AHAEResp(i, m, m.mterm, FALSE, 0)}
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
  /\ persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm]
                      ELSE persistedTerm
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted,
                 leaseContact, diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_AEC(i, m) ==
  /\ AHAEPre(i, m)
  /\ m.mterm >= currentTerm[i]
  /\ AHLogOk(i, m)
  /\ log' = [log EXCEPT ![i] = AHNewLog(i, m)]
  /\ commitIndex' = [commitIndex EXCEPT ![i] = AHNewCI(i, m)]
  /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(AHNewLog(i, m), LastConfigIndex(AHNewLog(i, m)))]
  /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(AHNewLog(i, m))]
  /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
        IF LastConfigIndex(AHNewLog(i, m)) <= AHNewCI(i, m) THEN LastConfigIndex(AHNewLog(i, m))
        ELSE Max(PreviousConfigIndex(AHNewLog(i, m)),
                 Min(committedConfigIndex[i], LastConfigIndex(AHNewLog(i, m))))]
  /\ DOMAIN messages' \subseteq DOMAIN messages \cup
        {AHAEResp(i, m, m.mterm, TRUE, m.mprevLogIndex + Len(m.mentries))}
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
  /\ persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm]
                      ELSE persistedTerm
  /\ UNCHANGED <<nextIndex, matchIndex, votesGranted, leaseContact, diskBlocked,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHRRPre(i, m) == /\ m.mtype = AppendEntriesResponse /\ m.msubtype = "replicate" /\ m.mdest = i
                 /\ state[i] = Leader

AHX_RRA(i, m) ==
  /\ AHRRPre(i, m)
  /\ m.mterm > currentTerm[i]
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
  /\ leaseContact' = [leaseContact EXCEPT ![i] = {}]
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted, diskBlocked,
                 latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_RRB(i, m) ==
  /\ AHRRPre(i, m)
  /\ m.mterm = currentTerm[i]
  /\ IF m.msuccess
     THEN /\ nextIndex' = [nextIndex EXCEPT ![i][m.msource] = Max(nextIndex[i][m.msource], m.mmatchIndex + 1)]
          /\ matchIndex' = [matchIndex EXCEPT ![i][m.msource] = Max(matchIndex[i][m.msource], m.mmatchIndex)]
          /\ leaseContact' = [leaseContact EXCEPT ![i] = leaseContact[i] \cup {m.msource}]
     ELSE /\ nextIndex' = [nextIndex EXCEPT ![i][m.msource] = Max(1, nextIndex[i][m.msource] - 1)]
          /\ UNCHANGED <<matchIndex, leaseContact>>
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, votesGranted, diskBlocked,
                 latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHX_Disc(m) ==
  /\ DOMAIN messages' \subseteq DOMAIN messages
  /\ \/ leaseContact' = leaseContact
     \/ \E i \in Server : leaseContact' = [leaseContact EXCEPT ![i] = leaseContact[i] \cup {m.msource}]
  /\ UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                 diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex,
                 persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>

AHXNext ==
  \/ \E i \in Server : \/ AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i)
                       \/ AHX_Disk(i) \/ AHX_Crash(i) \/ AHX_Adv(i)
  \/ \E i \in Server, v \in Values : AHX_Client(i, v)
  \/ \E i, j \in Server : AHX_Rep(i, j) \/ AHX_Hb(i, j) \/ AHX_Propose(i, j)
  \/ \E m \in DOMAIN messages :
       \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
       \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
       \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
       \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
       \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
       \/ AHX_Disc(m)






















































AHCfgInd == HRTypeOK /\ HRCfgInv





























AHCfgRel(C1, C2) == C1 = C2 \/ HRAdj(C1, C2) \/ HRAdj(C2, C1)

AHNoCfgBetween(t, lo, hi) ==
  \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = t /\ lo < r /\ r < hi) => z.type # ConfigEntry























AHLockStable ==
  \A v, c \in Server, T \in Nat :
     (\/ currentTerm[v] > T
      \/ /\ currentTerm[v] = T /\ votedFor[v] = c
         /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c)
     => (\/ currentTerm'[v] > T
         \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
            /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c)

AHVFSub == \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c)
AHVFSentSub == \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c)
AHInPESub == \A n \in Nat : \A x : HRInPE(n, x)' => HRInPE(n, x)
AHInPEWeak == \A n \in Nat : \A x : HRInPE(n, x)' =>
                 \/ HRInPE(n, x)
                 \/ \E e \in electionHistory : e.term = x.term /\ currentTerm[e.server] = x.term
                                              /\ n > Len(log[e.server])
AHTermMono == \A s \in Server : currentTerm'[s] >= currentTerm[s]
AHCandStable == \A s \in Server : state'[s] = Candidate =>
                   (state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s])
AHAcksSub == \A l \in Server : state'[l] = Leader => \A k \in Nat : HRAcks(l, k)' \subseteq HRAcks(l, k)



































AHHolderProp(a) ==
  \E Q \in SUBSET Server, C \in SUBSET Server :
     /\ Q \subseteq C /\ IsQuorum(Q, C)
     /\ HRCommitCfgOK(a, C)
     /\ \A v \in Q : HRHolderOK(v, a)



























AHLeaderStable ==
  \A s \in Server : state'[s] = Leader =>
     /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
     /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
     /\ committedConfigIndex'[s] = committedConfigIndex[s]

AHLeaderStable2 ==
  \A s \in Server : state'[s] = Leader => nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]

AHPendStable == \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v]

AHNewMsgOK == \A m \in DOMAIN messages' :
                 m \in DOMAIN messages \/ (HRMsgTermOK(m)' /\ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE))

AHElTermStable == \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term

AHStdFrame0 ==
  /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  /\ log' = log
  /\ AHTermMono /\ AHCandStable /\ AHLockStable
  /\ AHInPESub
  /\ AHLeaderStable /\ AHNewMsgOK /\ AHElTermStable
  /\ \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0

AHStdFrame == AHStdFrame0 /\ AHVFSub /\ AHPendStable












AHRespOK(N) ==
  \A r \in N : /\ r.mtype \in {RequestVoteResponse, AppendEntriesResponse}
               /\ r.mtype = RequestVoteResponse => r.mvoteGranted = FALSE
               /\ r.mtype = AppendEntriesResponse => r.msuccess = FALSE
               /\ HRMsgTermOK(r)'

































AHAppPre(i, x) ==
  /\ state[i] = Leader
  /\ x \in HREntry /\ x.term = currentTerm[i]
  /\ log' = [log EXCEPT ![i] = Append(log[i], x)]
  /\ UNCHANGED <<currentTerm, votedFor, state, commitIndex, nextIndex, votesGranted, messages,
                 committedConfigIndex, persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>
  /\ \A l, v \in Server : matchIndex'[l][v] = matchIndex[l][v] \/ (l = i /\ matchIndex'[l][v] = 0)
  /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory




AHAECCtx(i, m, em) ==
  /\ m \in DOMAIN messages /\ m.mtype = AppendEntriesRequest /\ m.mdest = i
  /\ m.mterm >= currentTerm[i] /\ AHLogOk(i, m)
  /\ em \in electionHistory /\ HRMsgRec(m, em)
















LEMMA AHCore == ASSUME FSFacts PROVE
  /\ GivenInvariant /\ [Next]_vars => GivenInvariant'
  /\ Init => GivenInvariant
  /\ GivenInvariant /\ Next => GivenInvariant'
  /\ HRInvHist => /\ \A e \in electionHistory : e.server \in Server /\ e.term \in Nat /\ e.entries \in Seq(HREntry)
                  /\ \A c \in commitHistory : c.server \in Server /\ c.term \in Nat /\ c.entries \in Seq(HREntry)
  /\ HRInvHist => \A a \in HRACH :
                    /\ a \in commitHistory /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ a.term \in Nat
                    /\ Len(a.entries) \in Nat \ {0} /\ a.entries[Len(a.entries)].term = a.term
  /\ (HRTypeOK /\ HRInvHist /\ HRInvEP /\ HRInvTU /\ HRInvElectU /\ HRInvLC /\ HRInvTermBnd) =>
        \A a1 \in HRACH : \A a2 \in HRACH : Len(a1.entries) <= Len(a2.entries) => HRPre(a1.entries, a2.entries)
  /\ \A a \in Seq(HREntry) : \A b \in Seq(HREntry) : HRPre(a, b) => IsPrefix(a, b)
  /\ (HRTypeOK /\ HRInvHist /\ HRInvEP /\ HRInvElectU /\ HRInvTU) =>
        \A L1 \in HRLogs : \A L2 \in HRLogs : \A n1 \in 1..Len(L1) : \A n2 \in 1..Len(L2) :
           (n1 <= n2 /\ L1[n1].term = L2[n2].term) => \A k \in 1..n1 : L1[k] = L2[k]
  /\ HRTypeOK /\ ProtocolNext => AHXNext
  /\ HRTypeOK /\ AHXNext => HRTypeOK'
  /\ HRTypeOK /\ HRCfgInv /\ AHXNext => HRCfgInv'
  /\ Init => AHCfgInd
<1>. USE SMTT("r30")
<1>q1001.
                 ASSUME NEW S \in SUBSET Nat, S # {}
  PROVE \E m \in S : \A s \in S : m <= s
  <2>. USE <1>q1001
  <2>. QED BY DEF FSFacts
<1>q1002.
                  ASSUME NEW S \in SUBSET Nat, S # {}, NEW b \in Nat, \A s \in S : s <= b
  PROVE SetMax(S) \in S /\ \A y \in S : y <= SetMax(S)
  <2>. USE <1>q1002
  <2>1. \E x \in S : \A y \in S : x >= y
    <3>. DEFINE P(k) == \A s \in S : s <= k
    <3>1. P(b) OBVIOUS
    <3>. HIDE DEF P
    <3>2. PICK m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
      <4>1. {k \in Nat : P(k)} \in SUBSET Nat /\ {k \in Nat : P(k)} # {} BY <3>1
      <4>2. PICK mm \in {k \in Nat : P(k)} : \A s \in {k \in Nat : P(k)} : mm <= s BY <4>1, <1>q1001
      <4>. QED BY <4>2
    <3>. USE <3>2
    <3>3. m \in S
      <4>1. CASE m = 0
        <5>1. PICK s \in S : TRUE OBVIOUS
        <5>. QED BY <5>1, <4>1 DEF P
      <4>2. CASE m > 0
        <5>0. m-1 \in 0..m-1 BY <4>2
        <5>1. ~P(m-1) BY <5>0
        <5>2. PICK s \in S : s > m-1 BY <5>1 DEF P
        <5>. QED BY <5>2 DEF P
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>3 DEF P
  <2>. QED BY <2>1 DEF SetMax
<1>q1003.
                    DOMAIN EmptyBag = {}
  BY DEF EmptyBag, SetToBag
<1>q1004.
                  ASSUME NEW L \in Seq(HREntry)
  PROVE /\ ConfigIndices(L) \subseteq 1..Len(L)
        /\ LastConfigIndex(L) \in 0..Len(L)
        /\ (LastConfigIndex(L) = 0) <=> (ConfigIndices(L) = {})
        /\ LastConfigIndex(L) # 0 => LastConfigIndex(L) \in ConfigIndices(L)
        /\ \A k \in ConfigIndices(L) : k <= LastConfigIndex(L)
        /\ PreviousConfigIndex(L) \in 0..Len(L)
        /\ PreviousConfigIndex(L) <= LastConfigIndex(L)
        /\ PreviousConfigIndex(L) # 0 => PreviousConfigIndex(L) \in ConfigIndices(L)
        /\ \A k \in ConfigIndices(L) : k # LastConfigIndex(L) => k <= PreviousConfigIndex(L)
  <2>. USE <1>q1004
  <2>1. ConfigIndices(L) \subseteq 1..Len(L) BY DEF ConfigIndices
  <2>. USE <2>1
  <2>2. CASE ConfigIndices(L) = {}
    <3>1. LastConfigIndex(L) = 0 BY <2>2 DEF LastConfigIndex
    <3>. USE <3>1
    <3>2. PreviousConfigIndex(L) = 0 BY <2>2 DEF PreviousConfigIndex
    <3>. QED BY <2>2, <3>2
  <2>3. CASE ConfigIndices(L) # {}
    <3>1. SetMax(ConfigIndices(L)) \in ConfigIndices(L) /\ \A y \in ConfigIndices(L) : y <= SetMax(ConfigIndices(L))
      BY <2>3, <1>q1002
    <3>. USE <3>1
    <3>2. LastConfigIndex(L) = SetMax(ConfigIndices(L)) BY <2>3 DEF LastConfigIndex
    <3>. USE <3>2
    <3>3. LastConfigIndex(L) \in 1..Len(L) OBVIOUS
    <3>. USE <3>3
    <3>. DEFINE older == ConfigIndices(L) \ {LastConfigIndex(L)}
    <3>4. CASE older = {}
      <4>1. PreviousConfigIndex(L) = 0 BY <3>4 DEF PreviousConfigIndex
      <4>. QED BY <4>1, <3>4, <2>3
    <3>5. CASE older # {}
      <4>1. PreviousConfigIndex(L) = SetMax(older) BY <3>5 DEF PreviousConfigIndex
      <4>2. SetMax(older) \in older /\ \A y \in older : y <= SetMax(older)
        BY <3>5, <1>q1002
      <4>. QED BY <4>1, <4>2, <2>3
    <3>. QED BY <3>4, <3>5
  <2>. QED BY <2>2, <2>3
<1>q1005.
                   
  /\ Follower # Candidate /\ Follower # Leader /\ Candidate # Leader
  /\ RequestVoteRequest # RequestVoteResponse
  /\ RequestVoteRequest # AppendEntriesRequest
  /\ RequestVoteRequest # AppendEntriesResponse
  /\ RequestVoteResponse # AppendEntriesRequest
  /\ RequestVoteResponse # AppendEntriesResponse
  /\ AppendEntriesRequest # AppendEntriesResponse
  /\ ValueEntry # ConfigEntry
  <2>q2.
                     ASSUME NEW a, NEW b PROVE IsFiniteSet({a, b}) /\ Cardinality({a, b}) <= 2
    <3>. USE <2>q2
    <3>1. IsFiniteSet({a}) /\ Cardinality({a}) = 1 BY DEF FSFacts
    <3>2. IsFiniteSet({a} \cup {b}) /\ Cardinality({a} \cup {b}) <= 2
      BY <3>1 DEF FSFacts
    <3>4. {a, b} = {a} \cup {b} OBVIOUS
    <3>. QED BY <3>2, <3>4
  <2>q1.
                     ASSUME NEW a, NEW b, NEW c PROVE IsFiniteSet({a, b, c}) /\ Cardinality({a, b, c}) <= 3
    <3>. USE <2>q1
    <3>1. IsFiniteSet({a}) /\ Cardinality({a}) = 1 BY DEF FSFacts
    <3>2. IsFiniteSet({a} \cup {b}) /\ Cardinality({a} \cup {b}) <= 2
      BY <3>1 DEF FSFacts
    <3>. USE <3>2
    <3>3a. IsFiniteSet(({a} \cup {b}) \cup {c})
           /\ Cardinality(({a} \cup {b}) \cup {c}) =
                 IF c \in {a} \cup {b} THEN Cardinality({a} \cup {b}) ELSE Cardinality({a} \cup {b}) + 1
      BY DEF FSFacts
    <3>3b. Cardinality({a} \cup {b}) \in Nat BY DEF FSFacts
    <3>3. IsFiniteSet(({a} \cup {b}) \cup {c}) /\ Cardinality(({a} \cup {b}) \cup {c}) <= 3
      BY <3>3a, <3>3b
    <3>4. {a, b, c} = ({a} \cup {b}) \cup {c} OBVIOUS
    <3>. QED BY <3>3, <3>4
  <2>1. Follower # Candidate
    <3>. SUFFICES ASSUME Follower = Candidate PROVE FALSE OBVIOUS
    <3>1. {Follower, Candidate, Leader} = {Follower, Leader} OBVIOUS
    <3>. QED BY <3>1, <2>q2, RoleDomain
  <2>2. Follower # Leader
    <3>. SUFFICES ASSUME Follower = Leader PROVE FALSE OBVIOUS
    <3>1. {Follower, Candidate, Leader} = {Follower, Candidate} OBVIOUS
    <3>. QED BY <3>1, <2>q2, RoleDomain
  <2>3. Candidate # Leader
    <3>. SUFFICES ASSUME Candidate = Leader PROVE FALSE OBVIOUS
    <3>1. {Follower, Candidate, Leader} = {Follower, Candidate} OBVIOUS
    <3>. QED BY <3>1, <2>q2, RoleDomain
  <2>. DEFINE MS == {RequestVoteRequest, RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse}
  <2>4. ASSUME NEW a, NEW b, NEW c, MS = {a, b, c} PROVE FALSE
    BY <2>4, <2>4, <2>q1, MessageDomain
  <2>5. RequestVoteRequest # RequestVoteResponse
    BY <2>4
  <2>6. RequestVoteRequest # AppendEntriesRequest
    <3>. SUFFICES ASSUME RequestVoteRequest = AppendEntriesRequest PROVE FALSE OBVIOUS
    <3>1. MS = {RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse} OBVIOUS
    <3>. QED BY <3>1, <2>4
  <2>7. RequestVoteRequest # AppendEntriesResponse
    <3>. SUFFICES ASSUME RequestVoteRequest = AppendEntriesResponse PROVE FALSE OBVIOUS
    <3>1. MS = {RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse} OBVIOUS
    <3>. QED BY <3>1, <2>4
  <2>8. RequestVoteResponse # AppendEntriesRequest
    <3>. SUFFICES ASSUME RequestVoteResponse = AppendEntriesRequest PROVE FALSE OBVIOUS
    <3>1. MS = {RequestVoteRequest, AppendEntriesRequest, AppendEntriesResponse} OBVIOUS
    <3>. QED BY <3>1, <2>4
  <2>9. RequestVoteResponse # AppendEntriesResponse
    <3>. SUFFICES ASSUME RequestVoteResponse = AppendEntriesResponse PROVE FALSE OBVIOUS
    <3>1. MS = {RequestVoteRequest, AppendEntriesRequest, AppendEntriesResponse} OBVIOUS
    <3>. QED BY <3>1, <2>4
  <2>10. AppendEntriesRequest # AppendEntriesResponse
    <3>. SUFFICES ASSUME AppendEntriesRequest = AppendEntriesResponse PROVE FALSE OBVIOUS
    <3>1. MS = {RequestVoteRequest, RequestVoteResponse, AppendEntriesResponse} OBVIOUS
    <3>. QED BY <3>1, <2>4
  <2>. QED BY <2>1, <2>2, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, EntryDomain
<1>q1006.
                     ASSUME NEW L \in Seq(HREntry), NEW p \in Nat, NEW E \in Seq(HREntry), p <= Len(L)
  PROVE MergeEntries(L, p, E) \in Seq(HREntry)
  <2>. USE <1>q1006
  <2>. DEFINE R == MergeEntries(L, p, E)
  <2>1. CASE Len(E) = 0
    <3>1. R = L BY <2>1 DEF MergeEntries
    <3>. QED BY <3>1
  <2>2. CASE Len(E) # 0
    <3>. DEFINE Q(k) == /\ \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p + j].term = E[j].term
                        /\ \/ k = Len(E) + 1
                           \/ p + k > Len(L)
                           \/ L[p + k].term /= E[k].term
    <3>. DEFINE fn == CHOOSE k \in 1..(Len(E) + 1) : Q(k)
    <3>1. R = IF fn = Len(E) + 1 THEN L
              ELSE SubSeq(L, 1, p + fn - 1) \o SubSeq(E, fn, Len(E))
      BY ZenonT(30), <2>2 DEF MergeEntries
    <3>. USE <3>1
    <3>2. \E k \in 1..(Len(E)+1) : Q(k)
      <4>. DEFINE Bad == {j \in 1..Len(E) : ~(p + j <= Len(L) /\ L[p+j].term = E[j].term)}
      <4>0. Bad \in SUBSET Nat OBVIOUS
      <4>1. CASE Bad = {}
        <5>1. Q(Len(E)+1) BY <4>1
        <5>2. Len(E)+1 \in 1..(Len(E)+1) OBVIOUS
        <5>. HIDE DEF Q
        <5>. QED BY <5>1, <5>2
      <4>2. CASE Bad # {}
        <5>. HIDE DEF Bad
        <5>1. PICK k \in Bad : \A s \in Bad : k <= s BY <4>0, <4>2, <1>q1001
        <5>. USE <5>1
        <5>. USE DEF Bad
        <5>2. k \in 1..Len(E) OBVIOUS
        <5>. USE <5>2
        <5>3. \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p+j].term = E[j].term
          <6>. TAKE j \in 1..(k-1)
          <6>1. j \in 1..Len(E) OBVIOUS
          <6>2. j \notin Bad OBVIOUS
          <6>. QED BY <6>1, <6>2
        <5>4. p + k > Len(L) \/ L[p+k].term /= E[k].term OBVIOUS
        <5>5. Q(k) BY <5>3, <5>4
        <5>. HIDE DEF Q
        <5>. QED BY <5>5
      <4>. QED BY <4>1, <4>2
    <3>3. fn \in 1..(Len(E)+1) /\ Q(fn)
      <4>. HIDE DEF Q
      <4>. QED BY <3>2
    <3>. USE <3>3
    <3>. HIDE DEF fn
    <3>4. CASE fn = Len(E) + 1 BY <3>4
    <3>5. CASE fn # Len(E) + 1
      <4>1. fn \in 1..Len(E) BY <3>5
      <4>. USE <4>1
      <4>2. R = SubSeq(L, 1, p + fn - 1) \o SubSeq(E, fn, Len(E)) BY <3>5
      <4>3. p + fn - 1 <= Len(L)
        <5>1. CASE fn = 1 BY <5>1
        <5>2. CASE fn > 1
          <6>1. fn - 1 \in 1..(fn-1) BY <5>2
          <6>. QED BY <6>1
        <5>. QED BY <5>1, <5>2
      <4>4. SubSeq(L, 1, p + fn - 1) \in Seq(HREntry) BY <4>3
      <4>5. SubSeq(E, fn, Len(E)) \in Seq(HREntry) OBVIOUS
      <4>. QED BY <4>2, <4>4, <4>5
    <3>. QED BY <3>4, <3>5
  <2>. QED BY <2>1, <2>2
<1>q1007.
                     ASSUME NEW L \in Seq(HREntry)
  PROVE /\ HRCfgOf(L) \in SUBSET Server
        /\ LatestConfigIn(L, Len(L)) = HRCfgOf(L)
        /\ \A k \in 0..Len(L) : ConfigAt(L, k) \in SUBSET Server
  <2>. USE <1>q1007
  <2>1. \A k \in 0..Len(L) : ConfigAt(L, k) \in SUBSET Server BY DEF ConfigAt, HREntry
  <2>2. LastConfigIndex(L) \in 0..Len(L) BY <1>q1004
  <2>3. LatestConfigIn(L, Len(L)) = HRCfgOf(L)
    <3>1. Min(Len(L), Len(L)) = Len(L) BY DEF Min
    <3>2. {k \in 1..Min(Len(L), Len(L)) : L[k].type = ConfigEntry} = ConfigIndices(L)
      BY <3>1 DEF ConfigIndices
    <3>. USE <3>2
    <3>3. CASE ConfigIndices(L) = {}
      <4>1. LastConfigIndex(L) = 0 BY <3>3 DEF LastConfigIndex
      <4>. QED BY <3>3, <4>1 DEF LatestConfigIn, HRCfgOf, ConfigAt
    <3>4. CASE ConfigIndices(L) # {}
      <4>1. LastConfigIndex(L) = SetMax(ConfigIndices(L)) BY <3>4 DEF LastConfigIndex
      <4>2. LastConfigIndex(L) # 0 BY <3>4, <1>q1004
      <4>. QED BY <3>4, <4>1, <4>2 DEF LatestConfigIn, HRCfgOf, ConfigAt
    <3>. QED BY <3>3, <3>4
  <2>. QED BY <2>1, <2>2, <2>3 DEF HRCfgOf
<1>q1008.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages
  PROVE /\ m.mtype = RequestVoteRequest => m \in HRMsgRVReq
        /\ m.mtype = RequestVoteResponse => m \in HRMsgRVResp
        /\ m.mtype = AppendEntriesRequest => m \in HRMsgAEReq
        /\ m.mtype = AppendEntriesResponse => m \in HRMsgAEResp
        /\ m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat
        /\ m.mtype \in {RequestVoteRequest, RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse}
  BY <1>q1008, <1>q1005 DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp
<1>q1009.
                         ASSUME HRTypeOK, NEW i \in Server, AHAgreeIdxs(i) # {}
  PROVE /\ SetMax(AHAgreeIdxs(i)) \in AHAgreeIdxs(i)
        /\ \A y \in AHAgreeIdxs(i) : y <= SetMax(AHAgreeIdxs(i))
        /\ SetMax(AHAgreeIdxs(i)) \in (commitIndex[i]+1)..Len(log[i])
        /\ log[i][SetMax(AHAgreeIdxs(i))].term = currentTerm[i]
        /\ IsQuorum(AHAgree(i, SetMax(AHAgreeIdxs(i))) \cap latestConfig[i], latestConfig[i])
  <2>. USE <1>q1009
  <2>1. AHAgreeIdxs(i) \in SUBSET Nat /\ \A y \in AHAgreeIdxs(i) : y <= Len(log[i])
    BY DEF AHAgreeIdxs, HRTypeOK, LastLogIndex
  <2>2. Len(log[i]) \in Nat BY DEF HRTypeOK
  <2>3. SetMax(AHAgreeIdxs(i)) \in AHAgreeIdxs(i) /\ \A y \in AHAgreeIdxs(i) : y <= SetMax(AHAgreeIdxs(i))
    BY <2>1, <2>2, <1>q1002
  <2>. QED BY <2>3 DEF AHAgreeIdxs, LastLogIndex
<1>q1010.
                   ASSUME HRTypeOK, ProtocolNext PROVE AHXNext
  <2>. USE <1>q1010
  <2>q119.
                    ASSUME NEW B, NEW S PROVE DOMAIN (B (-) SetToBag(S)) \subseteq DOMAIN B
    BY <2>q119 DEF \ominus, SetToBag
  <2>q118.
                    ASSUME NEW B, NEW S PROVE DOMAIN (B (+) SetToBag(S)) = DOMAIN B \cup S
    BY <2>q118 DEF \oplus, SetToBag
  <2>q106.
                   ASSUME NEW r, NEW q, Reply(r, q)
    PROVE DOMAIN messages' \subseteq DOMAIN messages \cup {r} /\ r \in DOMAIN messages'
    <3>. USE <2>q106
    <3>1. DOMAIN messages' = DOMAIN (messages (-) SetToBag({q})) \cup {r} BY <2>q118 DEF Reply
    <3>2. DOMAIN (messages (-) SetToBag({q})) \subseteq DOMAIN messages BY <2>q119
    <3>. QED BY <3>1, <3>2
  <2>q105.
                     ASSUME NEW m, Discard(m) PROVE DOMAIN messages' \subseteq DOMAIN messages
    BY <2>q105, <2>q119 DEF Discard
  <2>q104.
                  ASSUME NEW m, Send(m) PROVE DOMAIN messages' = DOMAIN messages \cup {m}
    BY <2>q104, <2>q118 DEF Send
  <2>q27.
                     ASSUME NEW m,
      \/ HandleHeartbeatResponse(m.mdest, m) /\ m.mdest \in Server
      \/ DropStaleMessage(m)
      \/ LoseMessage(m)
    PROVE AHX_Disc(m)
    <3>. USE <2>q27
    <3>1. DOMAIN messages' \subseteq DOMAIN messages
      BY <2>q105 DEF HandleHeartbeatResponse, DropStaleMessage, LoseMessage
    <3>. QED BY <3>1 DEF HandleHeartbeatResponse, DropStaleMessage, LoseMessage, AHX_Disc,
               serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>q26.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, HandleReplicateResponse(m.mdest, m)
    PROVE AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m) \/ AHX_Disc(m)
    <3>. USE <2>q26
    <3>. DEFINE i == m.mdest
    <3>0. m.mterm \in Nat /\ i \in Server /\ currentTerm[i] \in Nat BY <1>q1008 DEF HRTypeOK
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages BY <2>q105 DEF HandleReplicateResponse
    <3>. USE <3>1
    <3>2. CASE m.mterm > currentTerm[i]
      BY <3>2 DEF HandleReplicateResponse, AHX_RRA, AHRRPre, logVars, leaderVars, candidateVars, diskVars, configVars
    <3>3. CASE m.mterm = currentTerm[i]
      BY <3>3 DEF HandleReplicateResponse, AHX_RRB, AHRRPre, serverVars, logVars, candidateVars, diskVars, configVars, persistVars
    <3>4. CASE m.mterm < currentTerm[i]
      BY <3>4 DEF HandleReplicateResponse, AHX_Disc, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
    <3>. QED BY <3>2, <3>3, <3>4
  <2>q25.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, HandleAppendEntriesRequest(m.mdest, m)
    PROVE AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
    <3>. USE <2>q25
    <3>q6.
                           ASSUME NEW i \in Server, NEW mq6
      PROVE HandleAppendEntriesRequest(i, mq6) <=>
        /\ mq6.mtype = AppendEntriesRequest
        /\ mq6.mdest = i
        /\ (pendingVote[i] = Nil \/ mq6.msubtype = "heartbeat")
        /\ \/ /\ mq6.mterm < currentTerm[i]
              /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> mq6.msubtype,
                        mterm |-> currentTerm[i], msuccess |-> FALSE, mmatchIndex |-> 0,
                        msource |-> i, mdest |-> mq6.msource], mq6)
              /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars>>
           \/ /\ mq6.mterm >= currentTerm[i]
              /\ ~AHLogOk(i, mq6)
              /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> mq6.msubtype,
                        mterm |-> mq6.mterm, msuccess |-> FALSE, mmatchIndex |-> 0,
                        msource |-> i, mdest |-> mq6.msource], mq6)
              /\ currentTerm' = [currentTerm EXCEPT ![i] = mq6.mterm]
              /\ state' = [state EXCEPT ![i] = Follower]
              /\ votedFor' = IF mq6.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
              /\ IF mq6.mterm > currentTerm[i]
                 THEN persistedTerm' = [persistedTerm EXCEPT ![i] = mq6.mterm]
                 ELSE UNCHANGED persistedTerm
              /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars,
                             persistedVoteTerm, persistedVotedFor, pendingVote>>
           \/ /\ mq6.mterm >= currentTerm[i]
              /\ AHLogOk(i, mq6)
              /\ log' = [log EXCEPT ![i] = AHNewLog(i, mq6)]
              /\ commitIndex' = [commitIndex EXCEPT ![i] = AHNewCI(i, mq6)]
              /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(AHNewLog(i, mq6), LastConfigIndex(AHNewLog(i, mq6)))]
              /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(AHNewLog(i, mq6))]
              /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                    IF LastConfigIndex(AHNewLog(i, mq6)) <= AHNewCI(i, mq6) THEN LastConfigIndex(AHNewLog(i, mq6))
                    ELSE Max(PreviousConfigIndex(AHNewLog(i, mq6)),
                             Min(committedConfigIndex[i], LastConfigIndex(AHNewLog(i, mq6))))]
              /\ committedConfig' = [committedConfig EXCEPT ![i] =
                    ConfigAt(AHNewLog(i, mq6), committedConfigIndex'[i])]
              /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> mq6.msubtype,
                        mterm |-> mq6.mterm, msuccess |-> TRUE,
                        mmatchIndex |-> mq6.mprevLogIndex + Len(mq6.mentries),
                        msource |-> i, mdest |-> mq6.msource], mq6)
              /\ currentTerm' = [currentTerm EXCEPT ![i] = mq6.mterm]
              /\ state' = [state EXCEPT ![i] = Follower]
              /\ votedFor' = IF mq6.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
              /\ IF mq6.mterm > currentTerm[i]
                 THEN persistedTerm' = [persistedTerm EXCEPT ![i] = mq6.mterm]
                 ELSE UNCHANGED persistedTerm
              /\ UNCHANGED <<leaderVars, candidateVars, leaseVars, diskVars,
                             persistedVoteTerm, persistedVotedFor, pendingVote>>
      BY <3>q6 DEF HandleAppendEntriesRequest, AHLogOk, AHNewLog, AHNewCI
    <3>. DEFINE i == m.mdest
    <3>0. AHAEPre(i, m) /\ i \in Server BY <3>q6, <1>q1008 DEF AHAEPre
    <3>. USE <3>0
    <3>1. CASE /\ m.mterm < currentTerm[i]
               /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                         mterm |-> currentTerm[i], msuccess |-> FALSE, mmatchIndex |-> 0,
                         msource |-> i, mdest |-> m.msource], m)
               /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                              leaseVars, diskVars, configVars, persistVars>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup {AHAEResp(i, m, currentTerm[i], FALSE, 0)}
        BY <3>1, <2>q106 DEF AHAEResp
      <4>. QED BY <4>1, <3>1 DEF AHX_AEA, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
    <3>2. CASE /\ m.mterm >= currentTerm[i]
               /\ ~AHLogOk(i, m)
               /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                         mterm |-> m.mterm, msuccess |-> FALSE, mmatchIndex |-> 0,
                         msource |-> i, mdest |-> m.msource], m)
               /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
               /\ state' = [state EXCEPT ![i] = Follower]
               /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
               /\ IF m.mterm > currentTerm[i]
                  THEN persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                  ELSE UNCHANGED persistedTerm
               /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars,
                              persistedVoteTerm, persistedVotedFor, pendingVote>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup {AHAEResp(i, m, m.mterm, FALSE, 0)}
        BY <3>2, <2>q106 DEF AHAEResp
      <4>2. persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm]
                             ELSE persistedTerm
        BY <3>2
      <4>. QED BY <4>1, <4>2, <3>2 DEF AHX_AEB, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars
    <3>3. CASE /\ m.mterm >= currentTerm[i]
               /\ AHLogOk(i, m)
               /\ log' = [log EXCEPT ![i] = AHNewLog(i, m)]
               /\ commitIndex' = [commitIndex EXCEPT ![i] = AHNewCI(i, m)]
               /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(AHNewLog(i, m), LastConfigIndex(AHNewLog(i, m)))]
               /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(AHNewLog(i, m))]
               /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                     IF LastConfigIndex(AHNewLog(i, m)) <= AHNewCI(i, m) THEN LastConfigIndex(AHNewLog(i, m))
                     ELSE Max(PreviousConfigIndex(AHNewLog(i, m)),
                              Min(committedConfigIndex[i], LastConfigIndex(AHNewLog(i, m))))]
               /\ committedConfig' = [committedConfig EXCEPT ![i] =
                     ConfigAt(AHNewLog(i, m), committedConfigIndex'[i])]
               /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                         mterm |-> m.mterm, msuccess |-> TRUE,
                         mmatchIndex |-> m.mprevLogIndex + Len(m.mentries),
                         msource |-> i, mdest |-> m.msource], m)
               /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
               /\ state' = [state EXCEPT ![i] = Follower]
               /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
               /\ IF m.mterm > currentTerm[i]
                  THEN persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                  ELSE UNCHANGED persistedTerm
               /\ UNCHANGED <<leaderVars, candidateVars, leaseVars, diskVars,
                              persistedVoteTerm, persistedVotedFor, pendingVote>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup
               {AHAEResp(i, m, m.mterm, TRUE, m.mprevLogIndex + Len(m.mentries))}
        BY <3>3, <2>q106 DEF AHAEResp
      <4>2. persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm]
                             ELSE persistedTerm
        BY <3>3
      <4>. QED BY <4>1, <4>2, <3>3 DEF AHX_AEC, leaderVars, candidateVars, leaseVars, diskVars
    <3>4. \/ /\ m.mterm < currentTerm[i]
             /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                       mterm |-> currentTerm[i], msuccess |-> FALSE, mmatchIndex |-> 0,
                       msource |-> i, mdest |-> m.msource], m)
             /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                            leaseVars, diskVars, configVars, persistVars>>
          \/ /\ m.mterm >= currentTerm[i]
             /\ ~AHLogOk(i, m)
             /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                       mterm |-> m.mterm, msuccess |-> FALSE, mmatchIndex |-> 0,
                       msource |-> i, mdest |-> m.msource], m)
             /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
             /\ state' = [state EXCEPT ![i] = Follower]
             /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
             /\ IF m.mterm > currentTerm[i]
                THEN persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                ELSE UNCHANGED persistedTerm
             /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars,
                            persistedVoteTerm, persistedVotedFor, pendingVote>>
          \/ /\ m.mterm >= currentTerm[i]
             /\ AHLogOk(i, m)
             /\ log' = [log EXCEPT ![i] = AHNewLog(i, m)]
             /\ commitIndex' = [commitIndex EXCEPT ![i] = AHNewCI(i, m)]
             /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(AHNewLog(i, m), LastConfigIndex(AHNewLog(i, m)))]
             /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(AHNewLog(i, m))]
             /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                   IF LastConfigIndex(AHNewLog(i, m)) <= AHNewCI(i, m) THEN LastConfigIndex(AHNewLog(i, m))
                   ELSE Max(PreviousConfigIndex(AHNewLog(i, m)),
                            Min(committedConfigIndex[i], LastConfigIndex(AHNewLog(i, m))))]
             /\ committedConfig' = [committedConfig EXCEPT ![i] =
                   ConfigAt(AHNewLog(i, m), committedConfigIndex'[i])]
             /\ Reply([mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
                       mterm |-> m.mterm, msuccess |-> TRUE,
                       mmatchIndex |-> m.mprevLogIndex + Len(m.mentries),
                       msource |-> i, mdest |-> m.msource], m)
             /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
             /\ state' = [state EXCEPT ![i] = Follower]
             /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
             /\ IF m.mterm > currentTerm[i]
                THEN persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                ELSE UNCHANGED persistedTerm
             /\ UNCHANGED <<leaderVars, candidateVars, leaseVars, diskVars,
                            persistedVoteTerm, persistedVotedFor, pendingVote>>
      BY <3>q6
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>q24.
                       ASSUME HRTypeOK, NEW m \in DOMAIN messages, HandleRequestVoteResponse(m.mdest, m)
    PROVE AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
    <3>. USE <2>q24
    <3>. DEFINE i == m.mdest
    <3>0. m.mterm \in Nat /\ i \in Server /\ currentTerm[i] \in Nat BY <1>q1008 DEF HRTypeOK
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages BY <2>q105 DEF HandleRequestVoteResponse
    <3>. USE <3>1
    <3>2. CASE m.mterm > currentTerm[i]
      BY <3>2 DEF HandleRequestVoteResponse, AHX_RVRespA, logVars, leaderVars, leaseVars, diskVars, configVars
    <3>3. CASE ~(m.mterm > currentTerm[i])
      BY <3>0, <3>3 DEF HandleRequestVoteResponse, AHX_RVRespB, logVars, leaderVars, leaseVars, diskVars, configVars, serverVars, persistVars
    <3>. QED BY <3>2, <3>3
  <2>q23.
                      ASSUME HRTypeOK, NEW m \in DOMAIN messages, HandleRequestVoteRequest(m.mdest, m)
    PROVE \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
          \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
    <3>. USE <2>q23
    <3>q7.
                              ASSUME NEW i \in Server, NEW mq7
      PROVE HandleRequestVoteRequest(i, mq7) <=>
        /\ mq7.mtype = RequestVoteRequest
        /\ mq7.mdest = i
        /\ pendingVote[i] = Nil
        /\ mq7.msource \in latestConfig[i]
        /\ \/ /\ state[i] = Follower
              /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> FALSE,
                        msource |-> i, mdest |-> mq7.msource], mq7)
              /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars>>
           \/ /\ \/ mq7.mterm < currentTerm[i]
                 \/ mq7.mterm >= currentTerm[i] /\ ~AHCanGrant(i, mq7)
              /\ Reply([mtype |-> RequestVoteResponse, mterm |-> Max(currentTerm[i], mq7.mterm),
                        mvoteGranted |-> FALSE, msource |-> i, mdest |-> mq7.msource], mq7)
              /\ IF mq7.mterm > currentTerm[i]
                 THEN /\ currentTerm' = [currentTerm EXCEPT ![i] = mq7.mterm]
                      /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
                      /\ state' = [state EXCEPT ![i] = Follower]
                      /\ persistedTerm' = [persistedTerm EXCEPT ![i] = mq7.mterm]
                      /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor, pendingVote>>
                 ELSE UNCHANGED <<serverVars, persistVars>>
              /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
           \/ /\ mq7.mterm = currentTerm[i]
              /\ AHCanGrant(i, mq7)
              /\ votedFor' = [votedFor EXCEPT ![i] = mq7.msource]
              /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = mq7.mterm]
              /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = mq7.msource]
              /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> TRUE,
                        msource |-> i, mdest |-> mq7.msource], mq7)
              /\ UNCHANGED <<currentTerm, state, persistedTerm, pendingVote>>
              /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
           \/ /\ mq7.mterm > currentTerm[i]
              /\ AHCanGrant(i, mq7)
              /\ currentTerm' = [currentTerm EXCEPT ![i] = mq7.mterm]
              /\ votedFor' = [votedFor EXCEPT ![i] = mq7.msource]
              /\ state' = [state EXCEPT ![i] = Follower]
              /\ persistedTerm' = [persistedTerm EXCEPT ![i] = mq7.mterm]
              /\ pendingVote' = [pendingVote EXCEPT ![i] = [candidate |-> mq7.msource, term |-> mq7.mterm]]
              /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor>>
              /\ Discard(mq7)
              /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
      BY <3>q7 DEF HandleRequestVoteRequest, AHCanGrant
    <3>. DEFINE i == m.mdest
    <3>0. AHRVPre(i, m) /\ i \in Server BY <3>q7, <1>q1008 DEF AHRVPre
    <3>. USE <3>0
    <3>00. m.mterm \in Nat /\ currentTerm[i] \in Nat BY <1>q1008 DEF HRTypeOK
    <3>. USE <3>00
    <3>1. CASE state[i] = Follower
               /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> FALSE,
                         msource |-> i, mdest |-> m.msource], m)
               /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                              leaseVars, diskVars, configVars, persistVars>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, currentTerm[i], FALSE, m.msource)}
        BY <3>1, <2>q106 DEF AHRVResp
      <4>. QED BY <4>1, <3>1 DEF AHX_RVReqA, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
    <3>2. CASE /\ \/ m.mterm < currentTerm[i]
                  \/ m.mterm >= currentTerm[i] /\ ~AHCanGrant(i, m)
               /\ Reply([mtype |-> RequestVoteResponse, mterm |-> Max(currentTerm[i], m.mterm),
                         mvoteGranted |-> FALSE, msource |-> i, mdest |-> m.msource], m)
               /\ IF m.mterm > currentTerm[i]
                  THEN /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
                       /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
                       /\ state' = [state EXCEPT ![i] = Follower]
                       /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                       /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor, pendingVote>>
                  ELSE UNCHANGED <<serverVars, persistVars>>
               /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup
                {AHRVResp(i, Max(currentTerm[i], m.mterm), FALSE, m.msource)}
        BY <3>2, <2>q106 DEF AHRVResp
      <4>. USE <4>1
      <4>2. CASE m.mterm > currentTerm[i]
        <5>1. Max(currentTerm[i], m.mterm) = m.mterm BY <4>2 DEF Max
        <5>2. ~AHCanGrant(i, m) BY <3>2, <4>2
        <5>. QED BY <5>1, <5>2, <3>2, <4>2 DEF AHX_RVReqB1, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars
      <4>3. CASE ~(m.mterm > currentTerm[i])
        <5>1. Max(currentTerm[i], m.mterm) = currentTerm[i] BY <4>3 DEF Max
        <5>. QED BY <5>1, <3>2, <4>3 DEF AHX_RVReqB2, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, serverVars, persistVars
      <4>. QED BY <4>2, <4>3
    <3>3. CASE /\ m.mterm = currentTerm[i]
               /\ AHCanGrant(i, m)
               /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
               /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = m.mterm]
               /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = m.msource]
               /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> TRUE,
                         msource |-> i, mdest |-> m.msource], m)
               /\ UNCHANGED <<currentTerm, state, persistedTerm, pendingVote>>
               /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup {AHRVResp(i, currentTerm[i], TRUE, m.msource)}
        BY <3>3, <2>q106 DEF AHRVResp
      <4>. QED BY <4>1, <3>3 DEF AHX_RVReqC, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars
    <3>4. CASE /\ m.mterm > currentTerm[i]
               /\ AHCanGrant(i, m)
               /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
               /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
               /\ state' = [state EXCEPT ![i] = Follower]
               /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
               /\ pendingVote' = [pendingVote EXCEPT ![i] = [candidate |-> m.msource, term |-> m.mterm]]
               /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor>>
               /\ Discard(m)
               /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
      <4>1. DOMAIN messages' \subseteq DOMAIN messages BY <3>4, <2>q105
      <4>. QED BY <4>1, <3>4 DEF AHX_RVReqD, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars
    <3>5. \/ /\ state[i] = Follower
             /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> FALSE,
                       msource |-> i, mdest |-> m.msource], m)
             /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                            leaseVars, diskVars, configVars, persistVars>>
          \/ /\ \/ m.mterm < currentTerm[i]
                \/ m.mterm >= currentTerm[i] /\ ~AHCanGrant(i, m)
             /\ Reply([mtype |-> RequestVoteResponse, mterm |-> Max(currentTerm[i], m.mterm),
                       mvoteGranted |-> FALSE, msource |-> i, mdest |-> m.msource], m)
             /\ IF m.mterm > currentTerm[i]
                THEN /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
                     /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
                     /\ state' = [state EXCEPT ![i] = Follower]
                     /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                     /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor, pendingVote>>
                ELSE UNCHANGED <<serverVars, persistVars>>
             /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
          \/ /\ m.mterm = currentTerm[i]
             /\ AHCanGrant(i, m)
             /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
             /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = m.mterm]
             /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = m.msource]
             /\ Reply([mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> TRUE,
                       msource |-> i, mdest |-> m.msource], m)
             /\ UNCHANGED <<currentTerm, state, persistedTerm, pendingVote>>
             /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
          \/ /\ m.mterm > currentTerm[i]
             /\ AHCanGrant(i, m)
             /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
             /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
             /\ state' = [state EXCEPT ![i] = Follower]
             /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
             /\ pendingVote' = [pendingVote EXCEPT ![i] = [candidate |-> m.msource, term |-> m.mterm]]
             /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor>>
             /\ Discard(m)
             /\ UNCHANGED <<logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars>>
      BY <3>q7
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5
  <2>q22.
                   ASSUME NEW i \in Server, NEW j \in Server, SendHeartbeat(i, j) PROVE AHX_Hb(i, j)
    <3>. USE <2>q22
    <3>1. DOMAIN messages' = DOMAIN messages \cup {AHHbMsg(i, j)} BY <2>q104 DEF SendHeartbeat, AHHbMsg
    <3>. QED BY <3>1 DEF SendHeartbeat, AHX_Hb, serverVars, logVars, leaderVars, candidateVars,
               leaseVars, diskVars, configVars, persistVars
  <2>q21.
                    ASSUME NEW i \in Server, NEW j \in Server, ReplicateEntries(i, j) PROVE AHX_Rep(i, j)
    <3>. USE <2>q21
    <3>q8.
                            ASSUME NEW iq8 \in Server, NEW jq8 \in Server
      PROVE ReplicateEntries(iq8, jq8) <=>
              /\ state[iq8] = Leader
              /\ iq8 /= jq8
              /\ ~diskBlocked[iq8]
              /\ Send(AHRepMsg(iq8, jq8))
              /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars>>
      BY <3>q8 DEF ReplicateEntries, AHRepMsg, AHRepEntries
    <3>1. DOMAIN messages' = DOMAIN messages \cup {AHRepMsg(i, j)} BY <3>q8, <2>q104
    <3>. QED BY <3>1, <3>q8 DEF AHX_Rep, serverVars, logVars, leaderVars, candidateVars,
               leaseVars, diskVars, configVars, persistVars
  <2>q20.
                        ASSUME HRTypeOK, NEW i \in Server, NEW s, ProposeConfigChange(i, s) PROVE AHX_Propose(i, s)
    <3>. USE <2>q20
    <3>q10.
                          ASSUME NEW iq10 \in Server, NEW sq10
      PROVE ProposeConfigChange(iq10, sq10) <=>
              /\ state[iq10] = Leader
              /\ ~diskBlocked[iq10]
              /\ committedConfigIndex[iq10] = latestConfigIndex[iq10]
              /\ commitIndex[iq10] > 0
              /\ log[iq10][commitIndex[iq10]].term = currentTerm[iq10]
              /\ \/ sq10 \notin latestConfig[iq10] /\ sq10 \in Server
                 \/ sq10 \in latestConfig[iq10] /\ Cardinality(latestConfig[iq10]) > 1
              /\ log' = [log EXCEPT ![iq10] = Append(log[iq10], AHCfgEnt(iq10, sq10))]
              /\ latestConfig' = [latestConfig EXCEPT ![iq10] = AHNewCfg(iq10, sq10)]
              /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![iq10] = Len(log'[iq10])]
              /\ matchIndex' = [matchIndex EXCEPT ![iq10] =
                    [j \in Server |-> IF j \in AHNewCfg(iq10, sq10) \cap latestConfig[iq10]
                                      THEN matchIndex[iq10][j] ELSE 0]]
              /\ UNCHANGED <<serverVars, commitIndex, nextIndex, candidateVars, messages,
                             leaseVars, diskVars, committedConfig, committedConfigIndex, persistVars>>
      BY <3>q10 DEF ProposeConfigChange, AHCfgEnt, AHNewCfg
    <3>1. Len(log'[i]) = Len(log[i]) + 1 BY <3>q10 DEF HRTypeOK
    <3>. QED BY <3>1, <3>q10 DEF AHX_Propose, serverVars, candidateVars, leaseVars, diskVars, persistVars
  <2>q19.
                       ASSUME NEW i \in Server, NEW v, ClientRequest(i, v) PROVE AHX_Client(i, v)
    <3>. USE <2>q19
    <3>q11.
                         ASSUME NEW iq11 \in Server, NEW vq11
      PROVE ClientRequest(iq11, vq11) <=>
              /\ state[iq11] = Leader
              /\ ~diskBlocked[iq11]
              /\ log' = [log EXCEPT ![iq11] = Append(log[iq11], AHValEnt(iq11, vq11))]
              /\ UNCHANGED <<serverVars, commitIndex, leaderVars, candidateVars, messages,
                             leaseVars, diskVars, configVars, persistVars>>
      BY <3>q11 DEF ClientRequest, AHValEnt
    <3>. QED BY <3>q11 DEF AHX_Client, serverVars, leaderVars, candidateVars, leaseVars, diskVars,
             configVars, persistVars
  <2>q18.
                    ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE AHX_Adv(i)
    <3>. USE <2>q18
    <3>q5.
                          ASSUME NEW iq5 \in Server
      PROVE AdvanceCommitIndex(iq5) <=>
              /\ state[iq5] = Leader
              /\ AHAgreeIdxs(iq5) # {}
              /\ commitIndex' = [commitIndex EXCEPT ![iq5] = SetMax(AHAgreeIdxs(iq5))]
              /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![iq5] =
                     IF latestConfigIndex[iq5] <= SetMax(AHAgreeIdxs(iq5))
                     THEN latestConfigIndex[iq5] ELSE committedConfigIndex[iq5]]
              /\ committedConfig' = [committedConfig EXCEPT ![iq5] =
                     ConfigAt(log[iq5], committedConfigIndex'[iq5])]
              /\ state' = IF iq5 \in committedConfig'[iq5]
                          THEN state ELSE [state EXCEPT ![iq5] = Follower]
              /\ UNCHANGED <<currentTerm, votedFor, log, leaderVars, candidateVars, messages,
                             leaseVars, diskVars, latestConfig, latestConfigIndex, persistVars>>
      BY <3>q5 DEF AdvanceCommitIndex, AHAgreeIdxs, AHAgree
    <3>1. /\ state[i] = Leader
          /\ AHAgreeIdxs(i) # {}
          /\ commitIndex' = [commitIndex EXCEPT ![i] = SetMax(AHAgreeIdxs(i))]
          /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                 IF latestConfigIndex[i] <= SetMax(AHAgreeIdxs(i))
                 THEN latestConfigIndex[i] ELSE committedConfigIndex[i]]
          /\ state' = IF i \in committedConfig'[i]
                      THEN state ELSE [state EXCEPT ![i] = Follower]
          /\ UNCHANGED <<currentTerm, votedFor, log, leaderVars, candidateVars, messages,
                         leaseVars, diskVars, latestConfig, latestConfigIndex, persistVars>>
      BY <3>q5
    <3>. QED BY <3>1 DEF AHX_Adv, leaderVars, candidateVars, leaseVars, diskVars, persistVars
  <2>q17.
                      ASSUME NEW i \in Server, Crash(i) PROVE AHX_Crash(i)
    BY <2>q17 DEF Crash, AHX_Crash
  <2>q16.
                     ASSUME NEW i \in Server, DiskBlock(i) \/ DiskUnblock(i) PROVE AHX_Disk(i)
    BY <2>q16 DEF DiskBlock, DiskUnblock, AHX_Disk, serverVars, logVars, leaderVars, candidateVars, leaseVars,
           configVars, persistVars
  <2>q15.
                    ASSUME NEW i \in Server, CheckLeaderLease(i) PROVE AHX_CLL(i)
    BY <2>q15 DEF CheckLeaderLease, AHX_CLL, logVars, leaderVars, candidateVars, diskVars, configVars, persistVars
  <2>q14.
                    ASSUME NEW i \in Server, CompletePersistVote(i) PROVE AHX_CPV(i)
    <3>. USE <2>q14
    <3>1. DOMAIN messages' = DOMAIN messages \cup
            {AHRVResp(i, pendingVote[i].term, TRUE, pendingVote[i].candidate)}
      BY <2>q104 DEF CompletePersistVote, AHRVResp
    <3>. QED BY <3>1 DEF CompletePersistVote, AHX_CPV, serverVars, logVars, leaderVars,
               candidateVars, leaseVars, diskVars, configVars
  <2>q13.
                             ASSUME NEW i \in Server, BecomeLeader(i) PROVE AHX_BecomeLeader(i)
    BY <2>q13 DEF BecomeLeader, AHX_BecomeLeader, LastLogIndex, logVars, candidateVars, diskVars, configVars, persistVars
  <2>q12.
                        ASSUME NEW i \in Server, Timeout(i) PROVE AHX_Timeout(i)
    <3>. USE <2>q12
    <3>q9.
                          ASSUME NEW iq9 \in Server
      PROVE Timeout(iq9) <=>
              /\ state[iq9] \in {Follower, Candidate}
              /\ iq9 \in latestConfig[iq9]
              /\ pendingVote[iq9] = Nil
              /\ currentTerm' = [currentTerm EXCEPT ![iq9] = currentTerm[iq9] + 1]
              /\ state' = [state EXCEPT ![iq9] = Candidate]
              /\ votedFor' = [votedFor EXCEPT ![iq9] = iq9]
              /\ votesGranted' = [votesGranted EXCEPT ![iq9] = {iq9}]
              /\ persistedTerm' = [persistedTerm EXCEPT ![iq9] = currentTerm[iq9] + 1]
              /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![iq9] = currentTerm[iq9] + 1]
              /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![iq9] = iq9]
              /\ UNCHANGED pendingVote
              /\ SendAll(AHRVReqs(iq9))
              /\ UNCHANGED <<log, commitIndex, leaderVars, leaseVars, diskVars, configVars>>
      BY <3>q9 DEF Timeout, AHRVReqs
    <3>q4.
                       ASSUME NEW ms, SendAll(ms) PROVE DOMAIN messages' = DOMAIN messages \cup ms
      BY <3>q4, <2>q118 DEF SendAll
    <3>1. DOMAIN messages' = DOMAIN messages \cup AHRVReqs(i) BY <3>q9, <3>q4
    <3>. QED BY <3>1, <3>q9 DEF AHX_Timeout, leaderVars, leaseVars, diskVars, configVars
  <2>1. CASE \E i \in Server :
          \/ Timeout(i)
          \/ BecomeLeader(i)
          \/ CompletePersistVote(i)
          \/ CheckLeaderLease(i)
          \/ DiskBlock(i)
          \/ DiskUnblock(i)
          \/ Crash(i)
          \/ AdvanceCommitIndex(i)
    BY <2>1, <2>q12, <2>q13, <2>q14, <2>q15, <2>q16, <2>q17, <2>q18
    DEF AHXNext
  <2>2. CASE \E i \in Server, value \in Values : ClientRequest(i, value)
    BY <2>2, <2>q19 DEF AHXNext
  <2>3. CASE \E i, j \in Server :
          \/ ReplicateEntries(i, j)
          \/ SendHeartbeat(i, j)
          \/ ProposeConfigChange(i, j)
    BY <2>3, <2>q21, <2>q22, <2>q20 DEF AHXNext
  <2>4. CASE \E m \in DOMAIN messages :
          \/ HandleRequestVoteRequest(m.mdest, m)
          \/ HandleRequestVoteResponse(m.mdest, m)
          \/ HandleAppendEntriesRequest(m.mdest, m)
          \/ HandleReplicateResponse(m.mdest, m)
          \/ HandleHeartbeatResponse(m.mdest, m)
          \/ DropStaleMessage(m)
          \/ LoseMessage(m)
    <3>1. PICK m \in DOMAIN messages :
          \/ HandleRequestVoteRequest(m.mdest, m)
          \/ HandleRequestVoteResponse(m.mdest, m)
          \/ HandleAppendEntriesRequest(m.mdest, m)
          \/ HandleReplicateResponse(m.mdest, m)
          \/ HandleHeartbeatResponse(m.mdest, m)
          \/ DropStaleMessage(m)
          \/ LoseMessage(m)
      BY <2>4
    <3>2. m.mdest \in Server BY <1>q1008
    <3>. QED BY <3>1, <3>2, <2>q23, <2>q24, <2>q25, <2>q26, <2>q27 DEF AHXNext
  <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF ProtocolNext
<1>q1011.
                   ASSUME HRTypeOK, AHXNext PROVE HRTypeOK'
  <2>. USE <1>q1011
  <2>q51.
                    ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_Disc(m) PROVE HRTypeOK'
    <3>. USE <2>q51
    <3>1. m.msource \in Server BY <1>q1008
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_Disc, HRTypeOK
    <3>4. leaseContact' \in [Server -> SUBSET Server] BY <3>1 DEF AHX_Disc, HRTypeOK
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_Disc
  <2>q50.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RRB(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q50
    <3>1. m \in HRMsgAEResp /\ m.mdest \in Server BY <1>q1008 DEF AHX_RRB, AHRRPre
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_RRB, HRTypeOK
    <3>4. /\ nextIndex' \in [Server -> [Server -> Nat \ {0}]]
          /\ matchIndex' \in [Server -> [Server -> Nat]]
          /\ leaseContact' \in [Server -> SUBSET Server]
      BY <3>1 DEF AHX_RRB, HRTypeOK, HRMsgAEResp, Max
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RRB
  <2>q49.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RRA(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q49
    <3>1. m \in HRMsgAEResp /\ m.mdest \in Server BY <1>q1008 DEF AHX_RRA, AHRRPre
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_RRA, HRTypeOK
    <3>4. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ persistedTerm' \in [Server -> Nat]
          /\ leaseContact' \in [Server -> SUBSET Server]
      BY <3>1 DEF AHX_RRA, HRTypeOK, HRMsgAEResp
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RRA
  <2>q48.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_AEC(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q48
    <3>. DEFINE i == m.mdest
    <3>1. m \in HRMsgAEReq /\ i \in Server BY <1>q1008 DEF AHX_AEC, AHAEPre
    <3>. USE <3>1
    <3>2. m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mcommitIndex \in Nat
      BY DEF HRMsgAEReq
    <3>. USE <3>2
    <3>3. AHAEResp(i, m, m.mterm, TRUE, m.mprevLogIndex + Len(m.mentries)) \in HRMsg
      BY DEF HRTypeOK, HRMsg, HRMsgAEResp, HRMsgAEReq, AHAEResp
    <3>4. DOMAIN messages' \subseteq HRMsg BY <3>3 DEF AHX_AEC, HRTypeOK
    <3>5. m.mprevLogIndex <= Len(log[i]) BY DEF AHX_AEC, AHLogOk, LastLogIndex, HRTypeOK
    <3>6. AHNewLog(i, m) \in Seq(HREntry) BY <3>5, <1>q1006 DEF AHNewLog, HRTypeOK
    <3>. USE <3>6
    <3>7. AHNewCI(i, m) \in Nat BY DEF AHNewCI, Min, HRTypeOK
    <3>8. /\ LastConfigIndex(AHNewLog(i, m)) \in Nat
          /\ PreviousConfigIndex(AHNewLog(i, m)) \in Nat
          /\ ConfigAt(AHNewLog(i, m), LastConfigIndex(AHNewLog(i, m))) \in SUBSET Server
      BY <1>q1004, <1>q1007
    <3>9. /\ log' \in [Server -> Seq(HREntry)]
          /\ commitIndex' \in [Server -> Nat]
          /\ latestConfig' \in [Server -> SUBSET Server]
          /\ latestConfigIndex' \in [Server -> Nat]
          /\ committedConfigIndex' \in [Server -> Nat]
      BY <3>7, <3>8 DEF AHX_AEC, HRTypeOK, Max, Min
    <3>10. /\ currentTerm' \in [Server -> Nat]
           /\ votedFor' \in [Server -> Server \cup {Nil}]
           /\ state' \in [Server -> {Follower, Candidate, Leader}]
           /\ persistedTerm' \in [Server -> Nat]
      BY DEF AHX_AEC, HRTypeOK, HRMsgAEReq
    <3>. QED BY <3>4, <3>9, <3>10 DEF HRTypeOK, AHX_AEC
  <2>q47.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_AEB(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q47
    <3>1. m \in HRMsgAEReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_AEB, AHAEPre
    <3>. USE <3>1
    <3>2. AHAEResp(m.mdest, m, m.mterm, FALSE, 0) \in HRMsg
      BY DEF HRTypeOK, HRMsg, HRMsgAEResp, HRMsgAEReq, AHAEResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_AEB, HRTypeOK
    <3>4. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ persistedTerm' \in [Server -> Nat]
      BY DEF AHX_AEB, HRTypeOK, HRMsgAEReq
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_AEB
  <2>q46.
                   ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_AEA(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q46
    <3>1. m \in HRMsgAEReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_AEA, AHAEPre
    <3>2. AHAEResp(m.mdest, m, currentTerm[m.mdest], FALSE, 0) \in HRMsg
      BY <3>1 DEF HRTypeOK, HRMsg, HRMsgAEResp, HRMsgAEReq, AHAEResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_AEA, HRTypeOK
    <3>. QED BY <3>3 DEF HRTypeOK, AHX_AEA
  <2>q45.
                       ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVRespB(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q45
    <3>1. m \in HRMsgRVResp /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVRespB
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_RVRespB, HRTypeOK
    <3>4. votesGranted' \in [Server -> SUBSET Server] BY <3>1 DEF AHX_RVRespB, HRTypeOK, HRMsgRVResp
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RVRespB
  <2>q44.
                       ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVRespA(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q44
    <3>1. m \in HRMsgRVResp /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVRespA
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_RVRespA, HRTypeOK
    <3>4. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ persistedTerm' \in [Server -> Nat]
      BY <3>1 DEF AHX_RVRespA, HRTypeOK, HRMsgRVResp
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RVRespA
  <2>q43.
                      ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVReqD(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q43
    <3>1. m \in HRMsgRVReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVReqD, AHRVPre
    <3>3. DOMAIN messages' \subseteq HRMsg BY DEF AHX_RVReqD, HRTypeOK
    <3>4. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ persistedTerm' \in [Server -> Nat]
          /\ pendingVote' \in [Server -> HRPending \cup {Nil}]
      BY <3>1 DEF AHX_RVReqD, HRTypeOK, HRMsgRVReq, HRPending
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RVReqD
  <2>q42.
                      ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVReqC(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q42
    <3>1. m \in HRMsgRVReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVReqC, AHRVPre
    <3>. USE <3>1
    <3>2. AHRVResp(m.mdest, currentTerm[m.mdest], TRUE, m.msource) \in HRMsg
      BY DEF HRTypeOK, HRMsg, HRMsgRVResp, HRMsgRVReq, AHRVResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_RVReqC, HRTypeOK
    <3>4. /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ persistedVoteTerm' \in [Server -> Nat]
          /\ persistedVotedFor' \in [Server -> Server \cup {Nil}]
      BY DEF AHX_RVReqC, HRTypeOK, HRMsgRVReq
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RVReqC
  <2>q41.
                       ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVReqB2(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q41
    <3>1. m \in HRMsgRVReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVReqB2, AHRVPre
    <3>2. AHRVResp(m.mdest, currentTerm[m.mdest], FALSE, m.msource) \in HRMsg
      BY <3>1 DEF HRTypeOK, HRMsg, HRMsgRVResp, HRMsgRVReq, AHRVResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_RVReqB2, HRTypeOK
    <3>. QED BY <3>3 DEF HRTypeOK, AHX_RVReqB2
  <2>q40.
                       ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVReqB1(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q40
    <3>1. m \in HRMsgRVReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVReqB1, AHRVPre
    <3>. USE <3>1
    <3>2. AHRVResp(m.mdest, m.mterm, FALSE, m.msource) \in HRMsg
      BY DEF HRTypeOK, HRMsg, HRMsgRVResp, HRMsgRVReq, AHRVResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_RVReqB1, HRTypeOK
    <3>4. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ persistedTerm' \in [Server -> Nat]
      BY DEF AHX_RVReqB1, HRTypeOK, HRMsgRVReq
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_RVReqB1
  <2>q39.
                      ASSUME HRTypeOK, NEW m \in DOMAIN messages, AHX_RVReqA(m.mdest, m) PROVE HRTypeOK'
    <3>. USE <2>q39
    <3>1. m \in HRMsgRVReq /\ m.mdest \in Server BY <1>q1008 DEF AHX_RVReqA, AHRVPre
    <3>2. AHRVResp(m.mdest, currentTerm[m.mdest], FALSE, m.msource) \in HRMsg
      BY <3>1 DEF HRTypeOK, HRMsg, HRMsgRVResp, HRMsgRVReq, AHRVResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_RVReqA, HRTypeOK
    <3>. QED BY <3>3 DEF HRTypeOK, AHX_RVReqA
  <2>q38.
                  ASSUME HRTypeOK, NEW i \in Server, NEW j \in Server, AHX_Hb(i, j) PROVE HRTypeOK'
    <3>. USE <2>q38
    <3>1. AHHbMsg(i, j) \in HRMsg BY DEF HRTypeOK, AHHbMsg, HRMsg, HRMsgAEReq, HRSubtypes
    <3>2. DOMAIN messages' \subseteq HRMsg BY <3>1 DEF AHX_Hb, HRTypeOK
    <3>. QED BY <3>2 DEF HRTypeOK, AHX_Hb
  <2>q37.
                   ASSUME HRTypeOK, NEW i \in Server, NEW j \in Server, AHX_Rep(i, j) PROVE HRTypeOK'
    <3>. USE <2>q37
    <3>1. AHRepEntries(i, j) \in Seq(HREntry) BY DEF HRTypeOK, AHRepEntries, LastLogIndex
    <3>2. LogTerm(i, nextIndex[i][j] - 1) \in Nat BY DEF HRTypeOK, LogTerm, HREntry
    <3>3. AHRepMsg(i, j) \in HRMsg BY <3>1, <3>2 DEF HRTypeOK, AHRepMsg, HRMsg, HRMsgAEReq, HRSubtypes
    <3>4. DOMAIN messages' \subseteq HRMsg BY <3>3 DEF AHX_Rep, HRTypeOK
    <3>. QED BY <3>4 DEF HRTypeOK, AHX_Rep
  <2>q36.
                       ASSUME HRTypeOK, NEW i \in Server, NEW s \in Server, AHX_Propose(i, s) PROVE HRTypeOK'
    <3>. USE <2>q36
    <3>1. AHNewCfg(i, s) \in SUBSET Server BY DEF HRTypeOK, AHNewCfg
    <3>. USE <3>1
    <3>2. AHCfgEnt(i, s) \in HREntry BY DEF HRTypeOK, AHCfgEnt, HREntry
    <3>. USE <3>2
    <3>3. log' \in [Server -> Seq(HREntry)] BY IsaT(90) DEF HRTypeOK, AHX_Propose
    <3>4. latestConfig' \in [Server -> SUBSET Server] BY ZenonT(30) DEF HRTypeOK, AHX_Propose
    <3>5. latestConfigIndex' \in [Server -> Nat] BY DEF HRTypeOK, AHX_Propose
    <3>6. matchIndex' \in [Server -> [Server -> Nat]] BY ZenonT(30) DEF HRTypeOK, AHX_Propose
    <3>. QED BY <3>3, <3>4, <3>5, <3>6 DEF HRTypeOK, AHX_Propose
  <2>q35.
                      ASSUME HRTypeOK, NEW i \in Server, NEW v \in Values, AHX_Client(i, v) PROVE HRTypeOK'
    <3>. USE <2>q35
    <3>1. AHValEnt(i, v) \in HREntry BY DEF HRTypeOK, AHValEnt, HREntry
    <3>2. log' \in [Server -> Seq(HREntry)] BY <3>1 DEF HRTypeOK, AHX_Client
    <3>. QED BY <3>2 DEF HRTypeOK, AHX_Client
  <2>q34.
                   ASSUME HRTypeOK, NEW i \in Server, AHX_Adv(i) PROVE HRTypeOK'
    <3>. USE <2>q34
    <3>1. SetMax(AHAgreeIdxs(i)) \in Nat BY <1>q1009 DEF HRTypeOK, AHX_Adv
    <3>2. /\ commitIndex' \in [Server -> Nat]
          /\ committedConfigIndex' \in [Server -> Nat]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
      BY <3>1 DEF HRTypeOK, AHX_Adv
    <3>. QED BY <3>2 DEF HRTypeOK, AHX_Adv
  <2>q33.
                     ASSUME HRTypeOK, NEW i \in Server, AHX_Crash(i) PROVE HRTypeOK'
    <3>. USE <2>q33
    <3>1. log[i] \in Seq(HREntry) BY DEF HRTypeOK
    <3>. USE <3>1
    <3>2. LatestConfigIn(log[i], Len(log[i])) \in SUBSET Server BY <1>q1007
    <3>3. LastConfigIndex(log[i]) \in Nat /\ PreviousConfigIndex(log[i]) \in Nat BY <1>q1004
    <3>4. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ commitIndex' \in [Server -> Nat]
          /\ nextIndex' \in [Server -> [Server -> Nat \ {0}]]
          /\ matchIndex' \in [Server -> [Server -> Nat]]
          /\ votesGranted' \in [Server -> SUBSET Server]
          /\ leaseContact' \in [Server -> SUBSET Server]
          /\ diskBlocked' \in [Server -> BOOLEAN]
      BY IsaT(90) DEF HRTypeOK, AHX_Crash
    <3>5. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ pendingVote' \in [Server -> HRPending \cup {Nil}]
      BY DEF HRTypeOK, AHX_Crash
    <3>6. /\ latestConfig' \in [Server -> SUBSET Server]
          /\ latestConfigIndex' \in [Server -> Nat]
          /\ committedConfigIndex' \in [Server -> Nat]
      BY ZenonT(30), <3>2, <3>3 DEF HRTypeOK, AHX_Crash
    <3>. QED BY <3>4, <3>5, <3>6 DEF HRTypeOK, AHX_Crash
  <2>q32.
                    ASSUME HRTypeOK, NEW i \in Server, AHX_Disk(i) PROVE HRTypeOK'
    <3>. USE <2>q32
    <3>1. diskBlocked' \in [Server -> BOOLEAN] BY DEF HRTypeOK, AHX_Disk
    <3>. QED BY <3>1 DEF HRTypeOK, AHX_Disk
  <2>q31.
                   ASSUME HRTypeOK, NEW i \in Server, AHX_CLL(i) PROVE HRTypeOK'
    <3>. USE <2>q31
    <3>1. /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ leaseContact' \in [Server -> SUBSET Server]
      BY DEF HRTypeOK, AHX_CLL
    <3>. QED BY <3>1 DEF HRTypeOK, AHX_CLL
  <2>q30.
                   ASSUME HRTypeOK, NEW i \in Server, AHX_CPV(i) PROVE HRTypeOK'
    <3>. USE <2>q30
    <3>1. pendingVote[i] \in HRPending BY DEF HRTypeOK, AHX_CPV
    <3>. USE <3>1
    <3>2. AHRVResp(i, pendingVote[i].term, TRUE, pendingVote[i].candidate) \in HRMsg
      BY DEF HRMsg, HRMsgRVResp, HRPending, AHRVResp
    <3>3. DOMAIN messages' \subseteq HRMsg BY <3>2 DEF AHX_CPV, HRTypeOK
    <3>4. /\ persistedVoteTerm' \in [Server -> Nat]
          /\ persistedVotedFor' \in [Server -> Server \cup {Nil}]
          /\ pendingVote' \in [Server -> HRPending \cup {Nil}]
      BY DEF AHX_CPV, HRTypeOK, HRPending
    <3>. QED BY <3>3, <3>4 DEF HRTypeOK, AHX_CPV
  <2>q29.
                            ASSUME HRTypeOK, NEW i \in Server, AHX_BecomeLeader(i) PROVE HRTypeOK'
    <3>. USE <2>q29
    <3>1. nextIndex' \in [Server -> [Server -> Nat \ {0}]] BY DEF HRTypeOK, AHX_BecomeLeader
    <3>2. matchIndex' \in [Server -> [Server -> Nat]] BY DEF HRTypeOK, AHX_BecomeLeader
    <3>3. state' \in [Server -> {Follower, Candidate, Leader}] BY DEF HRTypeOK, AHX_BecomeLeader
    <3>4. leaseContact' \in [Server -> SUBSET Server] BY DEF HRTypeOK, AHX_BecomeLeader
    <3>. QED BY <3>1, <3>2, <3>3, <3>4 DEF HRTypeOK, AHX_BecomeLeader
  <2>q28.
                       ASSUME HRTypeOK, NEW i \in Server, AHX_Timeout(i) PROVE HRTypeOK'
    <3>. USE <2>q28
    <3>1. AHRVReqs(i) \subseteq HRMsg
      BY DEF HRTypeOK, AHRVReqs, HRMsg, HRMsgRVReq, LastLogTerm, LastLogIndex, HREntry
    <3>2. DOMAIN messages' \subseteq HRMsg BY <3>1 DEF AHX_Timeout, HRTypeOK
    <3>3. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ votesGranted' \in [Server -> SUBSET Server]
          /\ persistedTerm' \in [Server -> Nat]
          /\ persistedVoteTerm' \in [Server -> Nat]
          /\ persistedVotedFor' \in [Server -> Server \cup {Nil}]
      BY DEF AHX_Timeout, HRTypeOK
    <3>. QED BY <3>2, <3>3 DEF HRTypeOK, AHX_Timeout
  <2>1. CASE \E i \in Server : \/ AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i)
                               \/ AHX_Disk(i) \/ AHX_Crash(i) \/ AHX_Adv(i)
    BY <2>1, <2>q28, <2>q29, <2>q30, <2>q31, <2>q32, <2>q33, <2>q34
  <2>2. CASE \E i \in Server, v \in Values : AHX_Client(i, v)
    BY <2>2, <2>q35
  <2>3. CASE \E i, j \in Server : AHX_Rep(i, j) \/ AHX_Hb(i, j) \/ AHX_Propose(i, j)
    BY <2>3, <2>q37, <2>q38, <2>q36
  <2>4. CASE \E m \in DOMAIN messages :
         \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
         \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
         \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
         \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
         \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
         \/ AHX_Disc(m)
    BY <2>4, <2>q39, <2>q40, <2>q41, <2>q42, <2>q43, <2>q44, <2>q45,
       <2>q46, <2>q47, <2>q48, <2>q49, <2>q50, <2>q51
  <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF AHXNext
<1>q1012.
                    ASSUME HRCfgInv, UNCHANGED <<log, commitIndex, latestConfigIndex, committedConfigIndex>>
  PROVE HRCfgInv'
  BY <1>q1012 DEF HRCfgInv
<1>q1013.
                    ASSUME HRTypeOK, HRCfgInv, AHXNext PROVE HRCfgInv'
  <2>. USE <1>q1013
  <2>q56.
                    ASSUME HRTypeOK, HRCfgInv, NEW m \in DOMAIN messages, AHX_AEC(m.mdest, m) PROVE HRCfgInv'
    <3>. USE <2>q56
    <3>. DEFINE i == m.mdest
    <3>. DEFINE NL == AHNewLog(i, m)
    <3>1. m \in HRMsgAEReq /\ i \in Server BY <1>q1008 DEF AHX_AEC, AHAEPre
    <3>. USE <3>1
    <3>2. m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mcommitIndex \in Nat
      BY DEF HRMsgAEReq
    <3>. USE <3>2
    <3>3. m.mprevLogIndex <= Len(log[i]) BY DEF AHX_AEC, AHLogOk, LastLogIndex, HRTypeOK
    <3>4. NL \in Seq(HREntry) BY <3>3, <1>q1006 DEF AHNewLog, HRTypeOK
    <3>. USE <3>4
    <3>5. AHNewCI(i, m) \in Nat BY DEF AHNewCI, Min, HRTypeOK
    <3>6. /\ LastConfigIndex(NL) \in 0..Len(NL)
          /\ PreviousConfigIndex(NL) <= LastConfigIndex(NL)
          /\ PreviousConfigIndex(NL) \in 0..Len(NL)
          /\ \A k \in ConfigIndices(NL) : k <= LastConfigIndex(NL)
          /\ \A k \in ConfigIndices(NL) : k # LastConfigIndex(NL) => k <= PreviousConfigIndex(NL)
      BY <1>q1004
    <3>7. \A k \in 1..Len(NL) : NL[k].type = ConfigEntry => k \in ConfigIndices(NL)
      BY DEF ConfigIndices
    <3>8. ASSUME NEW s \in Server
          PROVE /\ committedConfigIndex'[s] <= latestConfigIndex'[s]
                /\ latestConfigIndex'[s] <= Len(log'[s])
                /\ \A k \in 1..Len(log'[s]) :
                     (log'[s][k].type = ConfigEntry /\ k > Max(commitIndex'[s], committedConfigIndex'[s]))
                        => k = latestConfigIndex'[s]
      <4>. USE <3>8
      <4>1. CASE s = i
        <5>1. log'[s] = NL /\ commitIndex'[s] = AHNewCI(i, m) /\ latestConfigIndex'[s] = LastConfigIndex(NL)
              /\ committedConfigIndex'[s] =
                    IF LastConfigIndex(NL) <= AHNewCI(i, m) THEN LastConfigIndex(NL)
                    ELSE Max(PreviousConfigIndex(NL), Min(committedConfigIndex[i], LastConfigIndex(NL)))
          BY <4>1 DEF AHX_AEC, HRTypeOK
        <5>2. committedConfigIndex[i] \in Nat BY DEF HRTypeOK
        <5>. QED BY <5>1, <5>2, <3>5, <3>6, <3>7 DEF Max, Min
      <4>2. CASE s # i
        BY <4>2 DEF AHX_AEC, HRCfgInv, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>8 DEF HRCfgInv
  <2>q55.
                        ASSUME HRTypeOK, HRCfgInv, NEW i \in Server, NEW t, AHX_Propose(i, t) PROVE HRCfgInv'
    <3>. USE <2>q55
    <3>1. /\ Len(log'[i]) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : log'[i][k] = log[i][k]
      BY DEF AHX_Propose, HRTypeOK
    <3>. USE <3>1
    <3>4. ASSUME NEW s \in Server
          PROVE /\ committedConfigIndex'[s] <= latestConfigIndex'[s]
                /\ latestConfigIndex'[s] <= Len(log'[s])
                /\ \A k \in 1..Len(log'[s]) :
                     (log'[s][k].type = ConfigEntry /\ k > Max(commitIndex'[s], committedConfigIndex'[s]))
                        => k = latestConfigIndex'[s]
      <4>. USE <3>4
      <4>1. CASE s = i
        <5>1. committedConfigIndex'[s] <= latestConfigIndex'[s] /\ latestConfigIndex'[s] <= Len(log'[s])
          BY <4>1 DEF AHX_Propose, HRTypeOK, HRCfgInv
        <5>2. ASSUME NEW k \in 1..Len(log'[s]), log'[s][k].type = ConfigEntry,
                     k > Max(commitIndex'[s], committedConfigIndex'[s])
              PROVE k = latestConfigIndex'[s]
          <6>. USE <5>2
          <6>1. CASE k = Len(log[i]) + 1 BY <6>1, <4>1 DEF AHX_Propose, HRTypeOK
          <6>2. CASE k # Len(log[i]) + 1
            <7>1. k \in 1..Len(log[i]) BY <6>2, <4>1 DEF HRTypeOK
            <7>. USE <7>1
            <7>2. log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i])
              BY <5>2, <4>1 DEF AHX_Propose
            <7>. USE <7>2
            <7>3. k = latestConfigIndex[i] BY DEF HRCfgInv
            <7>. QED BY <7>3, <4>1 DEF AHX_Propose, Max, HRTypeOK
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>1, <5>2
      <4>2. CASE s # i
        BY <4>2 DEF AHX_Propose, HRCfgInv, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>4 DEF HRCfgInv
  <2>q54.
                       ASSUME HRTypeOK, HRCfgInv, NEW i \in Server, NEW v, AHX_Client(i, v) PROVE HRCfgInv'
    <3>. USE <2>q54
    <3>1. /\ Len(log'[i]) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : log'[i][k] = log[i][k]
          /\ log'[i][Len(log[i]) + 1].type = ValueEntry
      BY DEF AHX_Client, HRTypeOK, AHValEnt
    <3>. USE <3>1
    <3>4. ASSUME NEW s \in Server
          PROVE /\ committedConfigIndex'[s] <= latestConfigIndex'[s]
                /\ latestConfigIndex'[s] <= Len(log'[s])
                /\ \A k \in 1..Len(log'[s]) :
                     (log'[s][k].type = ConfigEntry /\ k > Max(commitIndex'[s], committedConfigIndex'[s]))
                        => k = latestConfigIndex'[s]
      <4>. USE <3>4
      <4>1. CASE s = i
        <5>1. /\ commitIndex'[i] = commitIndex[i] /\ committedConfigIndex'[i] = committedConfigIndex[i]
              /\ latestConfigIndex'[i] = latestConfigIndex[i]
          BY DEF AHX_Client
        <5>. USE <5>1
        <5>2. /\ committedConfigIndex[i] <= latestConfigIndex[i] /\ latestConfigIndex[i] <= Len(log[i])
              /\ \A k \in 1..Len(log[i]) :
                    (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                       => k = latestConfigIndex[i]
          BY DEF HRCfgInv
        <5>. USE <5>2
        <5>3. ASSUME NEW k \in 1..Len(log'[i]), log'[i][k].type = ConfigEntry,
                     k > Max(commitIndex'[i], committedConfigIndex'[i])
              PROVE k = latestConfigIndex'[i]
          <6>. USE <5>3
          <6>1. k # Len(log[i]) + 1 BY <5>3, <1>q1005
          <6>2. k \in 1..Len(log[i]) BY <6>1 DEF HRTypeOK
          <6>. QED BY <6>2, <5>3
        <5>4. latestConfigIndex'[i] <= Len(log'[i]) BY DEF HRTypeOK
        <5>. QED BY <4>1, <5>3, <5>4
      <4>2. CASE s # i
        BY <4>2 DEF AHX_Client, HRCfgInv, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>4 DEF HRCfgInv
  <2>q53.
                    ASSUME HRTypeOK, HRCfgInv, NEW i \in Server, AHX_Adv(i) PROVE HRCfgInv'
    <3>. USE <2>q53
    <3>1. SetMax(AHAgreeIdxs(i)) \in (commitIndex[i]+1)..Len(log[i]) BY <1>q1009 DEF AHX_Adv
    <3>4. ASSUME NEW s \in Server
          PROVE /\ committedConfigIndex'[s] <= latestConfigIndex'[s]
                /\ latestConfigIndex'[s] <= Len(log'[s])
                /\ \A k \in 1..Len(log'[s]) :
                     (log'[s][k].type = ConfigEntry /\ k > Max(commitIndex'[s], committedConfigIndex'[s]))
                        => k = latestConfigIndex'[s]
      <4>. USE <3>4
      <4>1. CASE s = i
        <5>1. /\ commitIndex'[i] = SetMax(AHAgreeIdxs(i))
              /\ committedConfigIndex'[i] = IF latestConfigIndex[i] <= SetMax(AHAgreeIdxs(i))
                                            THEN latestConfigIndex[i] ELSE committedConfigIndex[i]
              /\ latestConfigIndex'[i] = latestConfigIndex[i] /\ log'[i] = log[i]
          BY DEF AHX_Adv, HRTypeOK
        <5>. USE <5>1
        <5>2. /\ committedConfigIndex[i] <= latestConfigIndex[i] /\ latestConfigIndex[i] <= Len(log[i])
              /\ \A k \in 1..Len(log[i]) :
                    (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                       => k = latestConfigIndex[i]
          BY DEF HRCfgInv
        <5>. USE <5>2
        <5>3. commitIndex[i] \in Nat /\ committedConfigIndex[i] \in Nat /\ latestConfigIndex[i] \in Nat
          BY DEF HRTypeOK
        <5>. USE <5>3
        <5>4. committedConfigIndex'[i] <= latestConfigIndex'[i] OBVIOUS
        <5>5. committedConfigIndex'[i] \in Nat /\ committedConfigIndex'[i] >= committedConfigIndex[i]
          OBVIOUS
        <5>6. ASSUME NEW k \in 1..Len(log'[i]), log'[i][k].type = ConfigEntry,
                     k > Max(commitIndex'[i], committedConfigIndex'[i])
              PROVE k = latestConfigIndex'[i]
          <6>. USE <5>6
          <6>1. k > Max(commitIndex[i], committedConfigIndex[i]) BY <5>6, <5>5, <3>1 DEF Max
          <6>. QED BY <6>1, <5>6
        <5>. QED BY <4>1, <5>4, <5>6
      <4>2. CASE s # i
        BY <4>2 DEF AHX_Adv, HRCfgInv, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>4 DEF HRCfgInv
  <2>q52.
                      ASSUME HRTypeOK, HRCfgInv, NEW i \in Server, AHX_Crash(i) PROVE HRCfgInv'
    <3>. USE <2>q52
    <3>1. log[i] \in Seq(HREntry) BY DEF HRTypeOK
    <3>2. /\ LastConfigIndex(log[i]) \in 0..Len(log[i])
          /\ PreviousConfigIndex(log[i]) <= LastConfigIndex(log[i])
          /\ PreviousConfigIndex(log[i]) \in 0..Len(log[i])
          /\ \A k \in ConfigIndices(log[i]) : k # LastConfigIndex(log[i]) => k <= PreviousConfigIndex(log[i])
      BY <3>1, <1>q1004
    <3>3. \A k \in 1..Len(log[i]) : log[i][k].type = ConfigEntry => k \in ConfigIndices(log[i])
      BY DEF ConfigIndices
    <3>4. ASSUME NEW s \in Server
          PROVE /\ committedConfigIndex'[s] <= latestConfigIndex'[s]
                /\ latestConfigIndex'[s] <= Len(log'[s])
                /\ \A k \in 1..Len(log'[s]) :
                     (log'[s][k].type = ConfigEntry /\ k > Max(commitIndex'[s], committedConfigIndex'[s]))
                        => k = latestConfigIndex'[s]
      <4>. USE <3>4
      <4>1. CASE s = i
        BY <4>1, <3>2, <3>3 DEF AHX_Crash, HRTypeOK, Max
      <4>2. CASE s # i
        BY <4>2 DEF AHX_Crash, HRCfgInv, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>4 DEF HRCfgInv
  <2>1. CASE \E i \in Server : \/ AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i)
                               \/ AHX_Disk(i) \/ AHX_Crash(i) \/ AHX_Adv(i)
    <3>1. PICK i \in Server : \/ AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i)
                              \/ AHX_Disk(i) \/ AHX_Crash(i) \/ AHX_Adv(i)
      BY <2>1
    <3>2. CASE AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i) \/ AHX_Disk(i)
      BY <3>2, <1>q1012 DEF AHX_Timeout, AHX_BecomeLeader, AHX_CPV, AHX_CLL, AHX_Disk
    <3>. QED BY <3>1, <3>2, <2>q52, <2>q53
  <2>2. CASE \E i \in Server, v \in Values : AHX_Client(i, v)
    BY <2>2, <2>q54
  <2>3. CASE \E i, j \in Server : AHX_Rep(i, j) \/ AHX_Hb(i, j) \/ AHX_Propose(i, j)
    <3>1. PICK i, j \in Server : AHX_Rep(i, j) \/ AHX_Hb(i, j) \/ AHX_Propose(i, j) BY <2>3
    <3>2. CASE AHX_Rep(i, j) \/ AHX_Hb(i, j)
      BY <3>2, <1>q1012 DEF AHX_Rep, AHX_Hb
    <3>. QED BY <3>1, <3>2, <2>q55
  <2>4. CASE \E m \in DOMAIN messages :
         \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
         \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
         \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
         \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
         \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
         \/ AHX_Disc(m)
    <3>1. PICK m \in DOMAIN messages :
         \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
         \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
         \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
         \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
         \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
         \/ AHX_Disc(m)
      BY <2>4
    <3>2. CASE \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
               \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
               \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
               \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m)
               \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
               \/ AHX_Disc(m)
      BY <3>2, <1>q1012 DEF AHX_RVReqA, AHX_RVReqB1, AHX_RVReqB2, AHX_RVReqC, AHX_RVReqD,
         AHX_RVRespA, AHX_RVRespB, AHX_AEA, AHX_AEB, AHX_RRA, AHX_RRB, AHX_Disc
    <3>. QED BY <3>1, <3>2, <2>q56
  <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF AHXNext
<1>q1014.
                       Init => AHCfgInd
  <2>. SUFFICES ASSUME Init PROVE AHCfgInd OBVIOUS
  <2>1. HRTypeOK BY <1>q1003 DEF Init, ProtocolInit, HRTypeOK
  <2>2. HRCfgInv BY DEF Init, ProtocolInit, HRCfgInv
  <2>. QED BY <2>1, <2>2 DEF AHCfgInd
<1>q1015.
              ASSUME HRInvTU, NEW n \in Nat, NEW x, NEW y, HRInPE(n, x), HRInPE(n, y), x.term = y.term
  PROVE x = y
  BY <1>q1015, SMTT("r10") DEF HRInvTU
<1>q1016.
                    ASSUME HRInvHist
  PROVE /\ \A e \in electionHistory : e.server \in Server /\ e.term \in Nat /\ e.entries \in Seq(HREntry)
        /\ \A c \in commitHistory : c.server \in Server /\ c.term \in Nat /\ c.entries \in Seq(HREntry)
  BY <1>q1016 DEF HRInvHist, HRRec
<1>q1017.
                    ASSUME HRTypeOK, HRInvHist PROVE \A L \in HRLogs : L \in Seq(HREntry)
  BY <1>q1017, <1>q1016 DEF HRLogs, HRTypeOK
<1>q1018.
                    ASSUME NEW a \in Seq(HREntry), NEW b \in Seq(HREntry), NEW c \in Seq(HREntry),
                           HRPre(a, b), HRPre(b, c)
  PROVE HRPre(a, c)
  BY <1>q1018 DEF HRPre
<1>q1019.
                    ASSUME HRTypeOK, HRInvHist, HRInvEP, NEW L \in HRLogs
  PROVE /\ L \in Seq(HREntry)
        /\ \A k \in 1..Len(L) : HREPAt(L, k) /\ HRInPE(k, L[k])
  BY <1>q1019, <1>q1017 DEF HRInvEP, HRInPE
<1>q1020.
                    ASSUME HRInvHist, HRInvElectU, HRInvTU,
   NEW L1 \in Seq(HREntry), NEW L2 \in Seq(HREntry), NEW n1 \in 1..Len(L1), NEW n2 \in 1..Len(L2),
   n1 <= n2, L1[n1].term = L2[n2].term, HREPAt(L1, n1), HREPAt(L2, n2),
   \A k \in 1..n1 : HRInPE(k, L1[k]) /\ HRInPE(k, L2[k])
  PROVE \A k \in 1..n1 : L1[k] = L2[k]
  <2>. USE <1>q1020
  <2>1. PICK e1 \in electionHistory : /\ e1.term = L1[n1].term /\ Len(e1.entries) < n1 /\ HRPre(e1.entries, L1)
                                      /\ \A j \in (Len(e1.entries)+1)..n1 : L1[j].term = L1[n1].term
    BY DEF HREPAt
  <2>. USE <2>1
  <2>2. PICK e2 \in electionHistory : /\ e2.term = L2[n2].term /\ Len(e2.entries) < n2 /\ HRPre(e2.entries, L2)
                                      /\ \A j \in (Len(e2.entries)+1)..n2 : L2[j].term = L2[n2].term
    BY DEF HREPAt
  <2>. USE <2>2
  <2>3. e1 = e2 BY DEF HRInvElectU
  <2>. USE <2>3
  <2>4. e1.entries \in Seq(HREntry) BY <1>q1016
  <2>. USE <2>4
  <2>5. SUFFICES ASSUME NEW k \in 1..n1 PROVE L1[k] = L2[k] OBVIOUS
  <2>6. CASE k <= Len(e1.entries)
    BY <2>6 DEF HRPre
  <2>7. CASE k > Len(e1.entries)
    <3>1. L1[k].term = L1[n1].term BY <2>7
    <3>2. L2[k].term = L2[n2].term BY <2>7
    <3>3. HRInPE(k, L1[k]) /\ HRInPE(k, L2[k]) OBVIOUS
    <3>4. k \in Nat OBVIOUS
    <3>5. L1[k].term = L2[k].term BY <3>1, <3>2
    <3>. QED BY <3>3, <3>4, <3>5, <1>q1015
  <2>. QED BY <2>6, <2>7
<1>q1021.
                        ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvElectU, HRInvTU,
   NEW L1 \in HRLogs, NEW L2 \in HRLogs, NEW n1 \in 1..Len(L1), NEW n2 \in 1..Len(L2),
   n1 <= n2, L1[n1].term = L2[n2].term
  PROVE \A k \in 1..n1 : L1[k] = L2[k]
  <2>. USE <1>q1021
  <2>1. L1 \in Seq(HREntry) /\ L2 \in Seq(HREntry) BY <1>q1017
  <2>. USE <2>1
  <2>2. HREPAt(L1, n1) /\ HREPAt(L2, n2) BY <1>q1019
  <2>3. \A k \in 1..n1 : HRInPE(k, L1[k]) /\ HRInPE(k, L2[k]) BY <1>q1019
  <2>. QED BY <2>2, <2>3, <1>q1020
<1>q1022.
                   ASSUME HRInvHist, NEW a \in HRACH
  PROVE /\ a \in commitHistory /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ a.term \in Nat
        /\ Len(a.entries) \in Nat \ {0} /\ a.entries[Len(a.entries)].term = a.term
  BY <1>q1022, <1>q1016 DEF HRACH, HRAnchored, HRLogs
<1>q1023.
                     ASSUME HRInvHist, NEW e \in electionHistory
  PROVE e.entries \in HRLogs /\ e.entries \in Seq(HREntry) /\ e.term \in Nat /\ e.server \in Server
  BY <1>q1023, <1>q1016 DEF HRLogs
<1>q1024.
                 ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTU, HRInvElectU, HRInvLC, HRInvTermBnd,
                        NEW a1 \in HRACH, NEW a2 \in HRACH, Len(a1.entries) <= Len(a2.entries)
  PROVE HRPre(a1.entries, a2.entries)
  <2>. USE <1>q1024
  <2>1. /\ a1.entries \in HRLogs /\ a1.entries \in Seq(HREntry) /\ a1.term \in Nat
        /\ Len(a1.entries) \in Nat \ {0} /\ a1.entries[Len(a1.entries)].term = a1.term
    BY <1>q1022
  <2>. USE <2>1
  <2>2. /\ a2.entries \in HRLogs /\ a2.entries \in Seq(HREntry) /\ a2.term \in Nat
        /\ Len(a2.entries) \in Nat \ {0} /\ a2.entries[Len(a2.entries)].term = a2.term
    BY <1>q1022
  <2>. USE <2>2
  <2>3. CASE a1.term = a2.term
    <3>1. \A k \in 1..Len(a1.entries) : a1.entries[k] = a2.entries[k]
      BY <2>3, <1>q1021
    <3>. QED BY <3>1 DEF HRPre
  <2>4. CASE a1.term < a2.term
    <3>1. HREPAt(a2.entries, Len(a2.entries)) BY <1>q1019
    <3>2. PICK e \in electionHistory : e.term = a2.term /\ HRPre(e.entries, a2.entries)
      BY <3>1 DEF HREPAt
    <3>. USE <3>2
    <3>3. HRPre(a1.entries, e.entries) BY <2>4 DEF HRInvLC
    <3>4. e.entries \in Seq(HREntry) BY <1>q1016
    <3>. QED BY <3>3, <3>4, <1>q1018
  <2>5. CASE a1.term > a2.term
    <3>1. HREPAt(a1.entries, Len(a1.entries)) BY <1>q1019
    <3>2. PICK e \in electionHistory : e.term = a1.term /\ HRPre(e.entries, a1.entries)
                                       /\ Len(e.entries) < Len(a1.entries)
      BY <3>1 DEF HREPAt
    <3>. USE <3>2
    <3>3. HRPre(a2.entries, e.entries) BY <2>5 DEF HRInvLC
    <3>4. e.entries \in Seq(HREntry) BY <1>q1016
    <3>. QED BY <3>3, <3>4 DEF HRPre
  <2>. QED BY <2>3, <2>4, <2>5
<1>q1025.
                       ASSUME NEW a \in Seq(HREntry), NEW b \in Seq(HREntry), HRPre(a, b)
  PROVE IsPrefix(a, b)
  <2>. USE <1>q1025
  <2>1. Len(a) <= Len(b) BY DEF HRPre
  <2>. USE <2>1
  <2>2. SubSeq(b, 1, Len(a)) \in Seq(HREntry) /\ Len(SubSeq(b, 1, Len(a))) = Len(a)
        /\ \A k \in 1..Len(a) : SubSeq(b, 1, Len(a))[k] = b[k]
    OBVIOUS
  <2>3. a = SubSeq(b, 1, Len(a)) BY <2>2 DEF HRPre
  <2>. QED BY <2>3 DEF IsPrefix
<1>q1026.
                      ASSUME log' = log, electionHistory' = electionHistory, commitHistory' = commitHistory
  PROVE HRLogs' = HRLogs
  BY <1>q1026 DEF HRLogs
<1>q1027.
                     ASSUME commitHistory' = commitHistory PROVE HRACH' = HRACH
  BY <1>q1027 DEF HRACH, HRAnchored
<1>q1028.
                   ASSUME NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N,
                          \A m \in N : m.mtype # AppendEntriesRequest
  PROVE HRAE' \subseteq HRAE
  BY <1>q1028 DEF HRAE
<1>q1029.
                     ASSUME HRLogs' \subseteq HRLogs, HRAE' \subseteq HRAE PROVE AHInPESub
  BY <1>q1029 DEF AHInPESub, HRInPE
<1>q1030.
                      ASSUME AHInPESub PROVE AHInPEWeak
  BY <1>q1030 DEF AHInPESub, AHInPEWeak
<1>q1031.
                   ASSUME NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N,
     \A m \in N : ~(m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE),
     \A c \in Server : state'[c] # Follower =>
          (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c]),
     \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v]
  PROVE AHVFSub /\ AHVFSentSub
  <2>. USE <1>q1031
  <2>1. AHVFSentSub BY DEF AHVFSentSub, HRVFSent
  <2>. USE <2>1
  <2>2. AHVFSub BY DEF AHVFSub, AHVFSentSub, HRVF
  <2>. QED BY <2>2
<1>q1032.
                     ASSUME NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N,
     \A m \in N : ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE),
     \A l \in Server : state'[l] = Leader => (matchIndex'[l] = matchIndex[l] /\ currentTerm'[l] = currentTerm[l])
  PROVE AHAcksSub
  BY <1>q1032 DEF AHAcksSub, HRAcks
<1>q1033.
                ASSUME HRInvEP, electionHistory \subseteq electionHistory', HRLogs' \subseteq HRLogs
  PROVE HRInvEP'
  BY <1>q1033 DEF HRInvEP, HREPAt
<1>q1034.
                ASSUME HRInvTU, AHInPESub PROVE HRInvTU'
  BY <1>q1034 DEF HRInvTU, AHInPESub
<1>q1035.
                  ASSUME HRInvCfgE, AHInPESub, HRACH \subseteq HRACH' PROVE HRInvCfgE'
  <2>. USE <1>q1035
  <2>. SUFFICES ASSUME NEW n \in Nat, NEW x, HRInPE(n, x)', x.type = ConfigEntry PROVE HRCfgEntryOK(x, n)'
    BY DEF HRInvCfgE
  <2>1. HRCfgEntryOK(x, n) BY DEF HRInvCfgE, AHInPESub
  <2>2. PICK a \in HRACH :
           /\ a.term = x.term
           /\ Len(a.entries) < n
           /\ HRAdj(HRCfgOf(a.entries), x.config)
           /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = x.term /\ Len(a.entries) < r /\ r < n)
                                  => z.type # ConfigEntry
    BY <2>1 DEF HRCfgEntryOK
  <2>. QED BY <2>2 DEF HRCfgEntryOK, AHInPESub
<1>q1036.
                      ASSUME HRInvMsgOK, electionHistory \subseteq electionHistory', HRACH \subseteq HRACH',
                             NEW m \in HRAE
  PROVE HRMsgOK(m)'
  <2>. USE <1>q1036
  <2>1. PICK e \in electionHistory : HRMsgRec(m, e) BY DEF HRInvMsgOK, HRMsgOK
  <2>. QED BY <2>1 DEF HRMsgOK, HRMsgRec, HRImplTerm
<1>q1037.
                   ASSUME HRInvMsgOK, electionHistory \subseteq electionHistory', HRACH \subseteq HRACH',
                          HRAE' \subseteq HRAE
  PROVE HRInvMsgOK'
  BY <1>q1037, <1>q1036 DEF HRInvMsgOK
<1>q1038.
                    ASSUME HRInvElectU, electionHistory' = electionHistory PROVE HRInvElectU'
  BY <1>q1038 DEF HRInvElectU
<1>q1039.
                ASSUME HRInvLC, electionHistory' = electionHistory, commitHistory' = commitHistory
  PROVE HRInvLC'
  BY <1>q1039, <1>q1027 DEF HRInvLC
<1>q1040.
                  ASSUME HRInvCRec, HRTypeOK, HRTypeOK', HRInvHist, commitHistory' = commitHistory, AHTermMono
  PROVE HRInvCRec'
  <2>. USE <1>q1040
  <2>1. HRACH' = HRACH BY <1>q1027
  <2>2. \A c \in commitHistory : c.term <= currentTerm'[c.server]
    BY <1>q1016 DEF HRInvCRec, AHTermMono, HRTypeOK
  <2>. QED BY <2>1, <2>2 DEF HRInvCRec
<1>q1041.
                  ASSUME HRInvLRef, electionHistory' = electionHistory, AHInPESub, HRAE' \subseteq HRAE,
     \A e \in electionHistory : currentTerm'[e.server] = e.term =>
           (currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
  PROVE HRInvLRef'
  <2>. USE <1>q1041
  <2>. SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server] OBVIOUS
  <2>. USE <2>1
  <2>2. HRLRefOK(e) BY DEF HRInvLRef
  <2>. QED BY <2>2 DEF HRLRefOK, AHInPESub
<1>q1042.
                     ASSUME HRTypeOK, HRTypeOK', HRInvHist, NEW a \in HRACH, NEW C, HRCaseB(a, C),
     HRACH \subseteq HRACH', AHInPEWeak,
     \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
          (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
  PROVE HRCaseB(a, C)'
  <2>. USE <1>q1042
  <2>1. HRAdj(HRCfgOf(a.entries), C) BY DEF HRCaseB
  <2>2. PICK a2 \in HRACH :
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
    BY DEF HRCaseB
  <2>. USE <2>2
  <2>3. PICK p \in Nat :
           /\ Len(a.entries) < p
           /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                 /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                 /\ r = p => (z.type = ConfigEntry /\ z.config = C)
           /\ \A e \in electionHistory :
                 (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
    OBVIOUS
  <2>. USE <2>3
  <2>4. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
           /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
           /\ r = p => (z.type = ConfigEntry /\ z.config = C)
    <3>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = a.term
         PROVE /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
               /\ r = p => (z.type = ConfigEntry /\ z.config = C)
      OBVIOUS
    <3>1. CASE HRInPE(r, z) BY <3>1
    <3>2. CASE \E e \in electionHistory : e.term = z.term /\ currentTerm[e.server] = z.term
                                         /\ r > Len(log[e.server])
      <4>1. PICK e \in electionHistory : e.term = z.term /\ currentTerm[e.server] = z.term
                                         /\ r > Len(log[e.server])
        BY <3>2
      <4>. USE <4>1
      <4>2. p <= Len(log[e.server]) OBVIOUS
      <4>3. e.server \in Server /\ log[e.server] \in Seq(HREntry) BY <1>q1016 DEF HRTypeOK
      <4>. QED BY <4>2, <4>3
    <3>. QED BY <3>1, <3>2 DEF AHInPEWeak
  <2>5. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) => p <= Len(log'[e.server])
    <3>. SUFFICES ASSUME NEW e \in electionHistory', e.term = a.term, currentTerm'[e.server] = a.term
         PROVE p <= Len(log'[e.server]) OBVIOUS
    <3>1. e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server])
      OBVIOUS
    <3>. USE <3>1
    <3>2. p <= Len(log[e.server]) OBVIOUS
    <3>3. e.server \in Server /\ log[e.server] \in Seq(HREntry) /\ log'[e.server] \in Seq(HREntry)
      BY <1>q1016 DEF HRTypeOK
    <3>. QED BY <3>2, <3>3
  <2>6. \E pp \in Nat :
           /\ Len(a.entries) < pp
           /\ \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
                 /\ (Len(a2.entries) < r /\ r < pp) => z.type # ConfigEntry
                 /\ r = pp => (z.type = ConfigEntry /\ z.config = C)
           /\ \A e \in electionHistory' :
                 (e.term = a.term /\ currentTerm'[e.server] = a.term) => pp <= Len(log'[e.server])
    BY <2>4, <2>5
  <2>7. a2 \in HRACH' OBVIOUS
  <2>8. \E aa \in HRACH' :
           /\ aa.term = a.term
           /\ HRPre(aa.entries, a.entries)
           /\ Len(aa.entries) < Len(a.entries)
           /\ \A k \in (Len(aa.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
           /\ \E pp \in Nat :
                /\ Len(a.entries) < pp
                /\ \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
                      /\ (Len(aa.entries) < r /\ r < pp) => z.type # ConfigEntry
                      /\ r = pp => (z.type = ConfigEntry /\ z.config = C)
                /\ \A e \in electionHistory' :
                      (e.term = a.term /\ currentTerm'[e.server] = a.term) => pp <= Len(log'[e.server])
    BY <2>6, <2>7
  <2>. QED BY <2>1, <2>8 DEF HRCaseB
<1>q1043.
                       ASSUME HRInvHolder, HRTypeOK, HRTypeOK', HRInvHist,
     HRACH \subseteq HRACH', electionHistory' = electionHistory,
     AHTermMono,
     \A a \in HRACH, v \in Server : HRPre(a.entries, log[v]) => HRPre(a.entries, log'[v]),
     AHCandStable, AHVFSub, AHInPEWeak,
     \A e \in electionHistory : currentTerm'[e.server] = e.term =>
           (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
  PROVE \A a \in HRACH : AHHolderProp(a)'
  <2>. USE <1>q1043
  <2>1. HRACH \subseteq HRACH' OBVIOUS
  <2>. SUFFICES ASSUME NEW a \in HRACH
       PROVE \E Q \in SUBSET Server, C \in SUBSET Server :
                /\ Q \subseteq C /\ IsQuorum(Q, C)
                /\ HRCommitCfgOK(a, C)'
                /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF AHHolderProp
  <2>2. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder
  <2>. USE <2>2
  <2>3. HRCommitCfgOK(a, C)'
    <3>1. CASE C = HRCfgOf(a.entries) BY <3>1 DEF HRCommitCfgOK
    <3>2. CASE HRCaseB(a, C)
      <4>1. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
               (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
        OBVIOUS
      <4>2. HRCaseB(a, C)' BY <3>2, <4>1, <2>1, <1>q1042
      <4>. QED BY <4>2 DEF HRCommitCfgOK
    <3>. QED BY <3>1, <3>2 DEF HRCommitCfgOK
  <2>4. \A v \in Q : HRHolderOK(v, a)'
    <3>. SUFFICES ASSUME NEW v \in Q PROVE HRHolderOK(v, a)' OBVIOUS
    <3>1. HRHolderOK(v, a) OBVIOUS
    <3>. USE <3>1
    <3>2. a.term \in Nat BY <1>q1022
    <3>3. HRHolds(v, a)'
      <4>1. currentTerm'[v] >= currentTerm[v] /\ currentTerm[v] \in Nat /\ currentTerm'[v] \in Nat
        BY DEF AHTermMono, HRTypeOK
      <4>. QED BY <3>2, <4>1 DEF HRHolderOK, HRHolds
    <3>4. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > a.term,
                 HRVF(v, currentTerm[c], c)'
          PROVE HRPre(a.entries, log'[c])
      <4>. USE <3>4
      <4>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
        BY <3>4 DEF AHCandStable
      <4>. USE <4>1
      <4>2. HRVF(v, currentTerm[c], c) BY <3>4 DEF AHVFSub, HRTypeOK
      <4>. QED BY <3>4, <4>2 DEF HRHolderOK
    <3>. QED BY <3>3, <3>4 DEF HRHolderOK
  <2>. QED BY <2>3, <2>4
<1>q1044.
                    ASSUME HRInvHolder, HRTypeOK, HRTypeOK', HRInvHist,
     commitHistory' = commitHistory, electionHistory' = electionHistory,
     AHTermMono,
     \A a \in HRACH, v \in Server : HRPre(a.entries, log[v]) => HRPre(a.entries, log'[v]),
     AHCandStable, AHVFSub, AHInPEWeak,
     \A e \in electionHistory : currentTerm'[e.server] = e.term =>
           (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
  PROVE HRInvHolder'
  <2>. USE <1>q1044
  <2>1. HRACH' = HRACH BY <1>q1027
  <2>. USE <2>1
  <2>2. \A a \in HRACH : AHHolderProp(a)' BY <1>q1043
  <2>. QED BY <2>2 DEF HRInvHolder, AHHolderProp
<1>q1045.
                 ASSUME HRInvAck, HRTypeOK, HRTypeOK', HRInvHist,
     electionHistory' = electionHistory,
     \A l \in Server : state'[l] = Leader =>
           (state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l]),
     AHAcksSub, AHTermMono,
     \A v \in Server : log'[v] = log[v],
     AHCandStable, AHVFSub
  PROVE HRInvAck'
  <2>. USE <1>q1045
  <2>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
       PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
    BY DEF HRInvAck
  <2>1. state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l] BY DEF HRTermEntry
  <2>. USE <2>1
  <2>2. HRTermEntry(l, k) /\ k \in 1..Len(log[l]) BY DEF HRTermEntry
  <2>3. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY <2>2 DEF HRInvAck
  <2>. USE <2>3
  <2>4. \A x \in Server : currentTerm'[x] >= currentTerm[x] /\ currentTerm[x] \in Nat /\ currentTerm'[x] \in Nat
    BY DEF AHTermMono, HRTypeOK
  <2>. USE <2>4
  <2>5. HRAcks(l, k)' \subseteq HRAcks(l, k)
    <3>1. state'[l] = Leader /\ k \in Nat BY DEF HRTermEntry, HRTypeOK
    <3>. QED BY <3>1 DEF AHAcksSub
  <2>. USE <2>5
  <2>6. HRAckLog(l, k)'
    <3>. SUFFICES ASSUME NEW v \in HRAcks(l, k)'
         PROVE /\ currentTerm'[v] >= currentTerm'[l]
               /\ \/ HRHasK(log'[v], log'[l], k)
                  \/ \E e \in electionHistory' :
                        currentTerm'[l] < e.term /\ e.term <= currentTerm'[v] /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRAckLog
    <3>1. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
    <3>. USE <3>1
    <3>2. /\ currentTerm[v] >= currentTerm[l]
          /\ \/ HRHasK(log[v], log[l], k)
             \/ \E e \in electionHistory :
                   currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
      BY DEF HRAckLog
    <3>3. \A e \in electionHistory : e.term \in Nat BY <1>q1016
    <3>. QED BY <3>2, <3>3
  <2>7. HRVoteLog(l, k)'
    <3>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                         NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
         PROVE \/ HRHasK(log'[c], log'[l], k)
               \/ \E e \in electionHistory' :
                     currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRVoteLog
    <3>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c] BY DEF AHCandStable
    <3>. USE <3>1
    <3>2. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
    <3>. USE <3>2
    <3>3. HRVF(v, currentTerm[c], c) BY DEF AHVFSub, HRTypeOK
    <3>. QED BY <3>3 DEF HRVoteLog
  <2>8. HRElecAck(l, k)'
    <3>. SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l], ~HRHasK(e.entries, log'[l], k)
         PROVE \/ \E e2 \in electionHistory' :
                     currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
               \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                     /\ IsQuorum(Q, HRCfgOf(e.entries))
                     /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
      BY DEF HRElecAck
    <3>1. \/ \E e2 \in electionHistory :
                currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
          \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                /\ IsQuorum(Q, HRCfgOf(e.entries))
                /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
      BY DEF HRElecAck
    <3>2. HRCfgOf(e.entries) \in SUBSET Server
      BY <1>q1023, <1>q1007
    <3>. QED BY <3>1, <3>2
  <2>. QED BY <2>6, <2>7, <2>8
<1>q1046.
                  ASSUME HRInvVote, HRTypeOK, HRTypeOK', AHLockStable, AHVFSentSub, AHVFSub, AHTermMono,
     \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v]
  PROVE HRInvVote'
  <2>. USE <1>q1046
  <2>1. \A x \in Server : currentTerm'[x] >= currentTerm[x] /\ currentTerm[x] \in Nat /\ currentTerm'[x] \in Nat
    BY DEF AHTermMono, HRTypeOK
  <2>. USE <2>1
  <2>2. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
        PROVE /\ T <= currentTerm'[c]
              /\ \/ currentTerm'[v] > T
                 \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                    /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
    <3>. USE <2>2
    <3>1. HRVFSent(v, T, c) BY <2>2 DEF AHVFSentSub
    <3>2. /\ T <= currentTerm[c]
          /\ \/ currentTerm[v] > T
             \/ /\ currentTerm[v] = T /\ votedFor[v] = c
                /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
      BY <3>1 DEF HRInvVote
    <3>. QED BY <3>2 DEF AHLockStable
  <2>3. ASSUME NEW v \in Server, pendingVote'[v] # Nil
        PROVE /\ pendingVote'[v].candidate # v
              /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
    <3>. USE <2>3
    <3>1. pendingVote'[v] = pendingVote[v] /\ pendingVote[v] # Nil BY <2>3
    <3>. USE <3>1
    <3>2. pendingVote[v] \in HRPending BY DEF HRTypeOK
    <3>3. pendingVote[v].candidate \in Server /\ pendingVote[v].term \in Nat BY <3>2 DEF HRPending
    <3>. QED BY <3>3 DEF HRInvVote
  <2>4. \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1)' /\ HRVF(v, T, c2)' => c1 = c2
    BY DEF HRInvVote, AHVFSub
  <2>. QED BY <2>2, <2>3, <2>4 DEF HRInvVote
<1>q1047.
                    ASSUME HRInvElectQ, HRTypeOK, HRTypeOK', HRInvHist, electionHistory' = electionHistory,
     AHLockStable, AHVFSub, AHTermMono,
     \A e \in electionHistory : (currentTerm'[e.server] = e.term /\ state'[e.server] = Candidate)
                                   => (currentTerm[e.server] = e.term /\ state[e.server] = Candidate)
  PROVE HRInvElectQ'
  <2>. USE <1>q1047
  <2>. SUFFICES ASSUME NEW e \in electionHistory PROVE HRElectOK(e)' BY DEF HRInvElectQ
  <2>1. HRElectOK(e) BY DEF HRInvElectQ
  <2>. USE <2>1
  <2>2. e.server \in Server /\ e.term \in Nat BY <1>q1016
  <2>. USE <2>2
  <2>3. \A x \in Server : currentTerm'[x] >= currentTerm[x] /\ currentTerm[x] \in Nat /\ currentTerm'[x] \in Nat
    BY DEF AHTermMono, HRTypeOK
  <2>4. PICK Q \in SUBSET HRCfgOf(e.entries) :
           IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2>. USE <2>4
  <2>5. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1016, <1>q1007
  <2>6. \A v \in Q : HRLocked(v, e.term, e.server)'
    <3>. SUFFICES ASSUME NEW v \in Q PROVE HRLocked(v, e.term, e.server)' OBVIOUS
    <3>1. v \in Server BY <2>5
    <3>. USE <3>1
    <3>2. HRLocked(v, e.term, e.server) OBVIOUS
    <3>. USE <3>2
    <3>3. \/ currentTerm'[v] > e.term
          \/ /\ currentTerm'[v] = e.term /\ votedFor'[v] = e.server
             /\ persistedVoteTerm'[v] = e.term /\ persistedVotedFor'[v] = e.server
      BY DEF HRLocked, AHLockStable
    <3>4. \A c2 \in Server : HRVF(v, e.term, c2)' => c2 = e.server
      BY DEF HRLocked, AHVFSub
    <3>. QED BY <3>3, <3>4 DEF HRLocked
  <2>7. e.term >= 1 /\ e.term <= currentTerm'[e.server] BY <2>3 DEF HRElectOK
  <2>8. currentTerm'[e.server] = e.term => state'[e.server] # Candidate BY DEF HRElectOK
  <2>. QED BY <2>6, <2>7, <2>8 DEF HRElectOK
<1>q1048.
                    ASSUME HRInvLeader, HRTypeOK, HRTypeOK',
     \A s \in Server : state'[s] = Leader =>
         /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
         /\ nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]
         /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s],
     electionHistory \subseteq electionHistory', commitHistory' = commitHistory,
     \A m \in DOMAIN messages' : m \in DOMAIN messages \/ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
  PROVE HRInvLeader'
  <2>. USE <1>q1048
  <2>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
       PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
    BY DEF HRInvLeader
  <2>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY DEF HRInvLeader
  <2>. USE <2>1
  <2>2. HRACH' = HRACH BY <1>q1027
  <2>3. HRLdrA(s)' BY DEF HRLdrA
  <2>4. HRLdrB(s)' BY DEF HRLdrB
  <2>5. HRLdrC(s)' BY DEF HRLdrC
  <2>6. HRLdrD(s)' BY <2>2 DEF HRLdrD
  <2>7. HRLdrE(s)' BY DEF HRLdrE
  <2>. QED BY <2>3, <2>4, <2>5, <2>6, <2>7
<1>q1049.
                     ASSUME HRInvMsgTerm, HRTypeOK, HRTypeOK', AHTermMono, AHCandStable,
     electionHistory \subseteq electionHistory',
     \A m \in DOMAIN messages' : m \in DOMAIN messages \/ HRMsgTermOK(m)'
  PROVE HRInvMsgTerm'
  <2>. USE <1>q1049
  <2>. SUFFICES ASSUME NEW m \in DOMAIN messages', m \in DOMAIN messages PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. HRMsgTermOK(m) BY DEF HRInvMsgTerm
  <2>. USE <2>1
  <2>2. m.msource \in Server BY <1>q1008
  <2>. USE <2>2
  <2>3. currentTerm'[m.msource] >= currentTerm[m.msource] /\ currentTerm[m.msource] \in Nat
        /\ currentTerm'[m.msource] \in Nat /\ m.mterm \in Nat
    BY <1>q1008 DEF AHTermMono, HRTypeOK
  <2>4. (m.mtype = RequestVoteRequest /\ state'[m.msource] = Candidate /\ m.mterm = currentTerm'[m.msource])
          => m.mlastLogTerm = HRLastTerm(log'[m.msource]) /\ m.mlastLogIndex = Len(log'[m.msource])
    BY DEF HRMsgTermOK, AHCandStable
  <2>. QED BY <2>3, <2>4 DEF HRMsgTermOK
<1>q1050.
                ASSUME HRInvCI, HRTypeOK, HRTypeOK', HRInvHist, commitHistory' = commitHistory, AHTermMono,
     \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0,
     \A s \in Server, a \in HRACH : HRPre(a.entries, log[s]) => HRPre(a.entries, log'[s])
  PROVE HRInvCI'
  <2>. USE <1>q1050
  <2>. SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
       PROVE \E a \in HRACH' : /\ a.term <= currentTerm'[s]
                               /\ Len(a.entries) = commitIndex'[s]
                               /\ HRPre(a.entries, log'[s])
    BY DEF HRInvCI
  <2>1. HRACH' = HRACH BY <1>q1027
  <2>2. commitIndex'[s] = commitIndex[s] /\ commitIndex[s] > 0 OBVIOUS
  <2>. USE <2>2
  <2>3. PICK a \in HRACH : a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s] /\ HRPre(a.entries, log[s])
    BY DEF HRInvCI
  <2>4. a.term \in Nat BY <1>q1022
  <2>. QED BY <2>1, <2>3, <2>4 DEF AHTermMono, HRTypeOK
<1>q1051.
                 ASSUME HRInvCEP, commitHistory' = commitHistory,
     \A c \in commitHistory : HRPre(c.entries, log[c.server]) => HRPre(c.entries, log'[c.server])
  PROVE HRInvCEP'
  BY <1>q1051 DEF HRInvCEP
<1>q1052.
                  ASSUME HRInvCfgL,
     \A s \in Server : state'[s] = Leader =>
        /\ state[s] = Leader /\ committedConfigIndex'[s] = committedConfigIndex[s]
        /\ latestConfigIndex'[s] = latestConfigIndex[s] /\ commitIndex'[s] = commitIndex[s]
        /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
  PROVE HRInvCfgL'
  BY <1>q1052 DEF HRInvCfgL
<1>q1053.
                  ASSUME HRInvHist, electionHistory' = electionHistory, commitHistory' = commitHistory
  PROVE HRInvHist'
  BY <1>q1053 DEF HRInvHist
<1>q1054.
                  ASSUME HRInvCfgS, UNCHANGED <<latestConfig, log, latestConfigIndex>> PROVE HRInvCfgS'
  BY <1>q1054 DEF HRInvCfgS
<1>q1055.
                     ASSUME GivenInvariant, HRTypeOK', AHStdFrame0
  PROVE /\ HRInvHist' /\ HRInvMsgTerm' /\ HRInvElectU'
        /\ HRInvEP' /\ HRInvTU' /\ HRInvTermBnd'
        /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP'
        /\ HRInvCfgE' /\ HRInvCfgL'
  <2>. USE <1>q1055
  <2>q70.
                       ASSUME HRInvTermBnd, HRTypeOK, HRTypeOK', AHTermMono, AHCandStable,
       log' = log, electionHistory' = electionHistory, commitHistory' = commitHistory
    PROVE HRInvTermBnd'
    <3>. USE <2>q70
    <3>1. \A s \in Server : \A j \in 1..Len(log'[s]) : log'[s][j].term <= currentTerm'[s]
      BY DEF HRInvTermBnd, AHTermMono, HRTypeOK, HREntry
    <3>2. \A s \in Server : state'[s] = Candidate => \A j \in 1..Len(log'[s]) : log'[s][j].term < currentTerm'[s]
      BY DEF HRInvTermBnd, AHCandStable
    <3>. QED BY <3>1, <3>2 DEF HRInvTermBnd
  <2>. USE DEF GivenInvariant, HRInv, AHStdFrame0
  <2>1. HRLogs' = HRLogs BY <1>q1026
  <2>2. HRACH' = HRACH BY <1>q1027
  <2>5. HRInvHist' BY <1>q1053
  <2>6. HRInvMsgTerm' BY <1>q1049 DEF AHNewMsgOK
  <2>10. HRInvElectU' BY <1>q1038
  <2>14. HRInvEP' BY <2>1, <1>q1033
  <2>16. HRInvTU' BY <1>q1034
  <2>19. HRInvTermBnd' BY <2>q70
  <2>20. HRInvCI' BY <1>q1050
  <2>21. HRInvCRec' BY <1>q1040
  <2>22. HRInvLC' BY <1>q1039
  <2>23. HRInvCEP' BY <1>q1051
  <2>28. HRInvCfgE' BY <2>2, <1>q1035
  <2>29. \A s \in Server : state'[s] = Leader =>
          /\ state[s] = Leader /\ committedConfigIndex'[s] = committedConfigIndex[s]
          /\ latestConfigIndex'[s] = latestConfigIndex[s] /\ commitIndex'[s] = commitIndex[s]
          /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
    BY DEF AHLeaderStable
  <2>30. HRInvCfgL' BY <2>29, <1>q1052
  <2>. QED BY <2>5, <2>6, <2>10, <2>14, <2>16, <2>19, <2>20, <2>21, <2>22, <2>23, <2>28, <2>30
<1>q1056.
                    ASSUME GivenInvariant, HRTypeOK', AHStdFrame
  PROVE /\ HRInvHist' /\ HRInvMsgTerm' /\ HRInvElectQ' /\ HRInvElectU'
        /\ HRInvEP' /\ HRInvTU' /\ HRInvTermBnd'
        /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder'
        /\ HRInvCfgE' /\ HRInvCfgL'
  <2>. USE <1>q1056
  <2>. USE DEF GivenInvariant, HRInv, AHStdFrame, AHStdFrame0
  <2>0. /\ HRInvHist' /\ HRInvMsgTerm' /\ HRInvElectU'
        /\ HRInvEP' /\ HRInvTU' /\ HRInvTermBnd'
        /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP'
        /\ HRInvCfgE' /\ HRInvCfgL'
    BY <1>q1055
  <2>. USE <2>0
  <2>8. \A e \in electionHistory : (currentTerm'[e.server] = e.term /\ state'[e.server] = Candidate)
                                      => (currentTerm[e.server] = e.term /\ state[e.server] = Candidate)
    BY <1>q1016 DEF AHCandStable
  <2>9. HRInvElectQ' BY <2>8, <1>q1047
  <2>17. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
             (currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
    BY DEF AHElTermStable
  <2>24. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
             (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
    BY <2>17, <1>q1016 DEF HRTypeOK
  <2>25a. AHInPEWeak BY <1>q1030
  <2>25. HRInvHolder' BY <2>24, <2>25a, <1>q1044
  <2>. QED BY <2>0, <2>9, <2>25
<1>q1057.
                   ASSUME GivenInvariant, HRTypeOK', AHStdFrame, AHLeaderStable2, AHAcksSub
  PROVE HRInvLeader' /\ HRInvAck'
  <2>. USE <1>q1057
  <2>. USE DEF GivenInvariant, HRInv, AHStdFrame, AHStdFrame0
  <2>1. \A m \in DOMAIN messages' : m \in DOMAIN messages \/ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
    BY DEF AHNewMsgOK
  <2>2. \A s \in Server : state'[s] = Leader =>
           /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
           /\ nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]
           /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
    BY DEF AHLeaderStable, AHLeaderStable2
  <2>3. HRInvLeader' BY <2>1, <2>2, <1>q1048
  <2>4. \A l \in Server : state'[l] = Leader =>
             (state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l])
    BY DEF AHLeaderStable
  <2>5. HRInvAck' BY <2>4, <1>q1045
  <2>. QED BY <2>3, <2>5
<1>q1058.
                   ASSUME GivenInvariant, AHStdFrame0, HRAE' \subseteq HRAE
  PROVE HRInvMsgOK' /\ HRInvLRef'
  <2>. USE <1>q1058
  <2>. USE DEF GivenInvariant, HRInv, AHStdFrame0
  <2>1. HRACH' = HRACH BY <1>q1027
  <2>2. HRInvMsgOK' BY <2>1, <1>q1037
  <2>3. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
             (currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
    BY DEF AHElTermStable
  <2>4. HRInvLRef' BY <2>3, <1>q1041
  <2>. QED BY <2>2, <2>4
<1>q1059.
                     ASSUME GivenInvariant, HRTypeOK', AHStdFrame, AHVFSentSub PROVE HRInvVote'
  BY <1>q1059, <1>q1046 DEF GivenInvariant, HRInv, AHStdFrame, AHStdFrame0, AHPendStable
<1>q1060.
                     ASSUME GivenInvariant, HRTypeOK',
     electionHistory' = electionHistory, commitHistory' = commitHistory,
     UNCHANGED <<currentTerm, votedFor, log, commitIndex, nextIndex, matchIndex, votesGranted, latestConfig,
                 committedConfigIndex, latestConfigIndex, persistedTerm, persistedVoteTerm,
                 persistedVotedFor, pendingVote>>,
     \A s \in Server : state'[s] = state[s] \/ state'[s] = Follower,
     NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N, AHRespOK(N)
  PROVE HRInv'
  <2>. USE <1>q1060
  <2>. USE DEF GivenInvariant
  <2>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
    OBVIOUS
  <2>. USE <2>1
  <2>2. \A r \in N : ~(r.mtype = RequestVoteResponse /\ r.mvoteGranted = TRUE)
                     /\ r.mtype # AppendEntriesRequest
                     /\ ~(r.mtype = AppendEntriesResponse /\ r.msuccess = TRUE)
    BY <1>q1005 DEF AHRespOK
  <2>. USE <2>2
  <2>3. AHVFSub /\ AHVFSentSub
    <3>1. \A c \in Server : state'[c] # Follower =>
            (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
      OBVIOUS
    <3>. QED BY <3>1, <1>q1031
  <2>. USE <2>3
  <2>4. HRAE' \subseteq HRAE BY <1>q1028
  <2>. USE <2>4
  <2>5. AHAcksSub BY <1>q1032
  <2>6. AHTermMono BY DEF AHTermMono, HRTypeOK
  <2>7. AHCandStable BY <1>q1005 DEF AHCandStable
  <2>8. AHLockStable BY DEF AHLockStable
  <2>9. AHPendStable BY DEF AHPendStable
  <2>10. AHLeaderStable BY <1>q1005 DEF AHLeaderStable
  <2>11. AHNewMsgOK BY DEF AHNewMsgOK, AHRespOK
  <2>12. AHElTermStable BY DEF AHElTermStable
  <2>12a. AHInPESub BY <1>q1026, <1>q1029
  <2>13. AHStdFrame BY <2>12a, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12 DEF AHStdFrame, AHStdFrame0
  <2>. USE <2>13
  <2>14. HRInvTerm' BY <1>q1005 DEF HRInv, HRInvTerm, HRTermOK
  <2>15. HRInvCfgS' BY <1>q1054 DEF HRInv
  <2>16. AHLeaderStable2 BY <1>q1005 DEF AHLeaderStable2
  <2>17. HRInvLeader' /\ HRInvAck' BY <2>16, <2>5, <1>q1057
  <2>18. HRInvMsgOK' /\ HRInvLRef' BY <1>q1058 DEF AHStdFrame
  <2>19. HRInvVote' BY <1>q1059
  <2>. QED BY <2>14, <2>15, <2>17, <2>18, <2>19, <1>q1056 DEF HRInv
<1>q1061.
                   ASSUME GivenInvariant, Next PROVE GivenInvariant'
  <2>. USE <1>q1061
  <2>q140.
                       ASSUME HRInvMsgTerm, NEW m \in DOMAIN messages PROVE m.msource # m.mdest
    BY <2>q140 DEF HRInvMsgTerm, HRMsgTermOK
  <2>q139.
                    ASSUME HRTypeOK, NEW m \in HRAE
    PROVE /\ m \in HRMsgAEReq /\ m \in DOMAIN messages /\ m.mtype = AppendEntriesRequest
          /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mterm \in Nat /\ m.mcommitIndex \in Nat
          /\ m.msource \in Server /\ m.mdest \in Server /\ m.mprevLogTerm \in Nat
    BY <2>q139, <1>q1008 DEF HRAE, HRMsgAEReq
  <2>q138.
                         ASSUME NEW L \in Seq(HREntry), NEW p \in 0..Len(L),
       p # 0 => L[p].type = ConfigEntry,
       \A k \in 1..Len(L) : k > p => L[k].type # ConfigEntry
    PROVE LastConfigIndex(L) = p
    <3>. USE <2>q138
    <3>1. CASE p = 0
      <4>1. ConfigIndices(L) = {} BY <3>1 DEF ConfigIndices
      <4>. QED BY <4>1, <3>1 DEF LastConfigIndex
    <3>2. CASE p # 0
      <4>1. p \in ConfigIndices(L) BY <3>2 DEF ConfigIndices
      <4>2. \A k \in ConfigIndices(L) : k <= p BY DEF ConfigIndices
      <4>3. /\ LastConfigIndex(L) \in 0..Len(L)
            /\ (LastConfigIndex(L) = 0) <=> (ConfigIndices(L) = {})
            /\ LastConfigIndex(L) # 0 => LastConfigIndex(L) \in ConfigIndices(L)
            /\ \A k \in ConfigIndices(L) : k <= LastConfigIndex(L)
        BY <1>q1004
      <4>. QED BY <4>1, <4>2, <4>3, <3>2
    <3>. QED BY <3>1, <3>2
  <2>q137.
                       ASSUME GivenInvariant, NEW i \in Server, NEW m, NEW em, AHAECCtx(i, m, em)
    PROVE /\ m \in HRAE /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mterm \in Nat
          /\ m.mcommitIndex \in Nat /\ m.msource \in Server /\ m.msource # i
          /\ em.server = m.msource /\ em.term = m.mterm /\ em.entries \in Seq(HREntry) /\ em.entries \in HRLogs
          /\ m.mprevLogIndex <= Len(log[i]) /\ log[i] \in Seq(HREntry) /\ log[i] \in HRLogs
          /\ currentTerm[i] \in Nat
          /\ \A j \in 1..Len(m.mentries) : HRInPE(m.mprevLogIndex + j, m.mentries[j])
    <3>. USE <2>q137
    <3>. USE DEF GivenInvariant, HRInv
    <3>1. m \in HRAE BY DEF AHAECCtx, HRAE
    <3>. USE <3>1
    <3>2. /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mterm \in Nat
          /\ m.mcommitIndex \in Nat /\ m.msource \in Server
      BY <2>q139
    <3>. USE <3>2
    <3>3. m.msource # i BY <2>q140 DEF AHAECCtx
    <3>4. em.server = m.msource /\ em.term = m.mterm BY DEF AHAECCtx, HRMsgRec
    <3>5. em.entries \in Seq(HREntry) /\ em.entries \in HRLogs BY <1>q1023 DEF AHAECCtx
    <3>6. log[i] \in Seq(HREntry) /\ log[i] \in HRLogs /\ currentTerm[i] \in Nat BY DEF HRTypeOK, HRLogs
    <3>. USE <3>6
    <3>7. m.mprevLogIndex <= Len(log[i]) BY DEF AHAECCtx, AHLogOk, LastLogIndex
    <3>8. \A j \in 1..Len(m.mentries) : HRInPE(m.mprevLogIndex + j, m.mentries[j]) BY DEF HRInPE
    <3>. QED BY <3>3, <3>4, <3>5, <3>7, <3>8

    \* the merged log agrees with the leader's implied terms on its first P+Len(E) positions
  <2>q136.
                     ASSUME GivenInvariant, NEW L \in HRLogs, NEW p \in 1..Len(L), L[p].type = ConfigEntry
    PROVE \E a \in HRACH : /\ a.term = L[p].term /\ Len(a.entries) < p
                           /\ HRAdj(HRCfgOf(a.entries), L[p].config)
                           /\ AHNoCfgBetween(L[p].term, Len(a.entries), p)
                           /\ HRPre(a.entries, L)
    <3>. USE <2>q136
    <3>0. L \in Seq(HREntry) /\ p \in Nat BY <1>q1017 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. HRInPE(p, L[p]) BY DEF HRInPE
    <3>2. HRInvCfgE BY DEF GivenInvariant, HRInv
    <3>3. HRCfgEntryOK(L[p], p) BY <3>1, <3>2 DEF HRInvCfgE
    <3>4. PICK a \in HRACH : /\ a.term = L[p].term /\ Len(a.entries) < p
                             /\ HRAdj(HRCfgOf(a.entries), L[p].config)
                             /\ AHNoCfgBetween(L[p].term, Len(a.entries), p)
      BY <3>3 DEF HRCfgEntryOK, AHNoCfgBetween
    <3>. USE <3>4
    <3>5. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry)
          /\ Len(a.entries) \in Nat \ {0} /\ a.entries[Len(a.entries)].term = a.term
      BY <1>q1022 DEF GivenInvariant, HRInv
    <3>. USE <3>5
    <3>6. \A k \in 1..Len(a.entries) : a.entries[k] = L[k]
      BY <1>q1021 DEF GivenInvariant, HRInv
    <3>7. HRPre(a.entries, L) BY <3>6 DEF HRPre
    <3>. QED BY <3>7
  <2>q135.
                       ASSUME NEW L \in Seq(HREntry), NEW p \in 1..Len(L), L[p].type = ConfigEntry,
                              \A k \in (p+1)..Len(L) : L[k].type # ConfigEntry
    PROVE HRCfgOf(L) = L[p].config /\ LastConfigIndex(L) = p
    <3>. USE <2>q135
    <3>1. LastConfigIndex(L) = p BY <2>q138
    <3>. QED BY <3>1 DEF HRCfgOf, ConfigAt
  <2>q134.
                      ASSUME NEW P \in Seq(HREntry), NEW L \in Seq(HREntry), HRPre(P, L),
                             \A k \in (Len(P)+1)..Len(L) : L[k].type # ConfigEntry
    PROVE HRCfgOf(L) = HRCfgOf(P) /\ LastConfigIndex(L) = LastConfigIndex(P)
    <3>. USE <2>q134
    <3>1. /\ LastConfigIndex(P) \in 0..Len(P)
          /\ \A k \in ConfigIndices(P) : k <= LastConfigIndex(P)
          /\ (LastConfigIndex(P) # 0 => LastConfigIndex(P) \in ConfigIndices(P))
      BY <1>q1004
    <3>. USE <3>1
    <3>. DEFINE q == LastConfigIndex(P)
    <3>0. Len(P) <= Len(L) /\ \A j \in 1..Len(P) : P[j] = L[j] BY DEF HRPre
    <3>. USE <3>0
    <3>2. q \in 0..Len(L) OBVIOUS
    <3>3a. q # 0 => (q \in 1..Len(P) /\ P[q].type = ConfigEntry) BY DEF ConfigIndices
    <3>. USE <3>3a
    <3>3. q # 0 => L[q].type = ConfigEntry OBVIOUS
    <3>4. \A k \in 1..Len(L) : k > q => L[k].type # ConfigEntry
      <4>. SUFFICES ASSUME NEW k \in 1..Len(L), k > q, L[k].type = ConfigEntry PROVE FALSE OBVIOUS
      <4>1. CASE k <= Len(P)
        <5>1. P[k] = L[k] BY <4>1
        <5>2. k \in ConfigIndices(P) BY <5>1, <4>1 DEF ConfigIndices
        <5>. QED BY <5>2
      <4>2. CASE k > Len(P) BY <4>2
      <4>. QED BY <4>1, <4>2
    <3>5. LastConfigIndex(L) = q BY <3>2, <3>3, <3>4, <2>q138
    <3>6. ConfigAt(L, q) = ConfigAt(P, q) BY DEF ConfigAt
    <3>. QED BY <3>5, <3>6 DEF HRCfgOf
  <2>q133.
                      ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTermBnd, NEW L \in HRLogs,
                             NEW n \in 1..Len(L), NEW k \in 1..n
    PROVE L[k].term <= L[n].term
    <3>. USE <2>q133
    <3>q59.
                    ASSUME HRInvHist, HRInvTermBnd, NEW Lq59 \in Seq(HREntry), NEW nq59 \in 1..Len(Lq59), HREPAt(Lq59, nq59),
                           NEW kq59 \in 1..nq59
      PROVE Lq59[kq59].term <= Lq59[nq59].term
      <4>. USE <3>q59
      <4>1. PICK e \in electionHistory : /\ e.term = Lq59[nq59].term /\ Len(e.entries) < nq59 /\ HRPre(e.entries, Lq59)
                                        /\ \A j \in (Len(e.entries)+1)..nq59 : Lq59[j].term = Lq59[nq59].term
        BY DEF HREPAt
      <4>. USE <4>1
      <4>2. e.entries \in Seq(HREntry) /\ e.term \in Nat BY <1>q1016
      <4>. USE <4>2
      <4>3. CASE kq59 <= Len(e.entries)
        <5>1. Lq59[kq59] = e.entries[kq59] BY <4>3 DEF HRPre
        <5>2. e.entries[kq59].term < e.term BY <4>3 DEF HRInvTermBnd
        <5>. QED BY <5>1, <5>2
      <4>4. CASE kq59 > Len(e.entries) BY <4>4
      <4>. QED BY <4>3, <4>4
    <3>. QED BY <1>q1019, <3>q59
  <2>q132.
                     ASSUME NEW L \in Seq(HREntry), NEW k \in 1..Len(L)
    PROVE /\ L[k] \in HREntry /\ L[k].term \in Nat /\ L[k].type \in {ValueEntry, ConfigEntry}
          /\ L[k].config \in SUBSET Server
    BY <2>q132 DEF HREntry
  <2>q131.
                   ASSUME NEW L \in Seq(HREntry), NEW p \in Nat, NEW E \in Seq(HREntry), p <= Len(L),
      \A j \in 1..Len(E) : (p + j <= Len(L) /\ L[p+j].term = E[j].term) => L[p+j] = E[j]
    PROVE /\ MergeEntries(L, p, E) \in Seq(HREntry)
          /\ Len(MergeEntries(L, p, E)) >= p + Len(E)
          /\ \A q \in 1..p : MergeEntries(L, p, E)[q] = L[q]
          /\ \A j \in 1..Len(E) : MergeEntries(L, p, E)[p+j] = E[j]
          /\ MergeEntries(L, p, E) = L \/ Len(MergeEntries(L, p, E)) = p + Len(E)
          /\ (\A j \in 1..Len(E) : p + j <= Len(L) /\ L[p+j] = E[j]) => MergeEntries(L, p, E) = L
    <3>. USE <2>q131
    <3>. DEFINE R == MergeEntries(L, p, E)
    <3>1. CASE Len(E) = 0
      <4>1. R = L BY <3>1 DEF MergeEntries
      <4>. QED BY <4>1, <3>1
    <3>2. CASE Len(E) # 0
      <4>. DEFINE Q(k) == /\ \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p + j].term = E[j].term
                          /\ \/ k = Len(E) + 1
                             \/ p + k > Len(L)
                             \/ L[p + k].term /= E[k].term
      <4>. DEFINE fn == CHOOSE k \in 1..(Len(E) + 1) : Q(k)
      <4>1. R = IF fn = Len(E) + 1 THEN L
                ELSE SubSeq(L, 1, p + fn - 1) \o SubSeq(E, fn, Len(E))
        BY ZenonT(30), <3>2 DEF MergeEntries
      <4>. USE <4>1
      <4>2. \E k \in 1..(Len(E)+1) : Q(k)
        <5>. DEFINE Bad == {j \in 1..Len(E) : ~(p + j <= Len(L) /\ L[p+j].term = E[j].term)}
        <5>0. Bad \in SUBSET Nat OBVIOUS
        <5>1. CASE Bad = {}
          <6>1. Q(Len(E)+1) BY <5>1
          <6>2. Len(E)+1 \in 1..(Len(E)+1) OBVIOUS
          <6>. HIDE DEF Q
          <6>. QED BY <6>1, <6>2
        <5>2. CASE Bad # {}
          <6>. HIDE DEF Bad
          <6>1. PICK k \in Bad : \A s \in Bad : k <= s BY <5>0, <5>2, <1>q1001
          <6>. USE <6>1
          <6>. USE DEF Bad
          <6>2. k \in 1..Len(E) OBVIOUS
          <6>. USE <6>2
          <6>3. \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p+j].term = E[j].term
            <7>. TAKE j \in 1..(k-1)
            <7>1. j \in 1..Len(E) OBVIOUS
            <7>2. j \notin Bad OBVIOUS
            <7>. QED BY <7>1, <7>2
          <6>4. p + k > Len(L) \/ L[p+k].term /= E[k].term OBVIOUS
          <6>5. Q(k) BY <6>3, <6>4
          <6>. HIDE DEF Q
          <6>. QED BY <6>5
        <5>. QED BY <5>1, <5>2
      <4>3. fn \in 1..(Len(E)+1) /\ Q(fn)
        <5>. HIDE DEF Q
        <5>. QED BY <4>2
      <4>. USE <4>3
      <4>. HIDE DEF fn
      <4>4. CASE fn = Len(E) + 1
        <5>1. R = L BY <4>4
        <5>2. \A j \in 1..Len(E) : p + j <= Len(L) /\ L[p+j] = E[j] BY <4>4
        <5>. QED BY <5>1, <5>2
      <4>5. CASE fn # Len(E) + 1
        <5>1. fn \in 1..Len(E) BY <4>5
        <5>. USE <5>1
        <5>1a. ~(\A j \in 1..Len(E) : p + j <= Len(L) /\ L[p+j] = E[j]) OBVIOUS
        <5>2. R = SubSeq(L, 1, p + fn - 1) \o SubSeq(E, fn, Len(E)) BY <4>5
        <5>3. p + fn - 1 <= Len(L)
          <6>1. CASE fn = 1 BY <6>1
          <6>2. CASE fn > 1
            <7>1. fn - 1 \in 1..(fn-1) BY <6>2
            <7>. QED BY <7>1
          <6>. QED BY <6>1, <6>2
        <5>4. SubSeq(L, 1, p + fn - 1) \in Seq(HREntry) /\ Len(SubSeq(L, 1, p + fn - 1)) = p + fn - 1
              /\ \A i \in 1..(p + fn - 1) : SubSeq(L, 1, p + fn - 1)[i] = L[i]
          BY <5>3
        <5>5. SubSeq(E, fn, Len(E)) \in Seq(HREntry) /\ Len(SubSeq(E, fn, Len(E))) = Len(E) - fn + 1
              /\ \A i \in 1..(Len(E) - fn + 1) : SubSeq(E, fn, Len(E))[i] = E[fn + i - 1]
          OBVIOUS
        <5>6. R \in Seq(HREntry) /\ Len(R) = p + Len(E)
              /\ \A i \in 1..(p + Len(E)) : R[i] = IF i <= p + fn - 1 THEN L[i] ELSE E[i - p]
          BY <5>2, <5>4, <5>5
        <5>. USE <5>6
        <5>7. \A j \in 1..Len(E) : R[p+j] = E[j]
          <6>. TAKE j \in 1..Len(E)
          <6>1. CASE j < fn
            <7>1. j \in 1..(fn-1) BY <6>1
            <7>2. p + j <= Len(L) /\ L[p+j].term = E[j].term BY <7>1
            <7>3. L[p+j] = E[j] BY <7>2
            <7>. QED BY <7>3, <6>1
          <6>2. CASE j >= fn BY <6>2
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>7, <5>1a
      <4>. QED BY <4>4, <4>5
    <3>. QED BY <3>1, <3>2
  <2>q130.
                      ASSUME GivenInvariant, NEW i \in Server, NEW m, NEW em, AHAECCtx(i, m, em)
    PROVE /\ \A k \in 1..m.mprevLogIndex : log[i][k].term = HRImplTerm(em, m.mterm, k)
          /\ \A k \in 1..m.mprevLogIndex : k <= Len(em.entries) => log[i][k] = em.entries[k]
          /\ \A j \in 1..Len(m.mentries) :
                /\ m.mentries[j].term = HRImplTerm(em, m.mterm, m.mprevLogIndex + j)
                /\ (m.mprevLogIndex + j <= Len(em.entries) => m.mentries[j] = em.entries[m.mprevLogIndex + j])
    <3>. USE <2>q130
    <3>. USE DEF GivenInvariant, HRInv
    <3>0. /\ m \in HRAE /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mterm \in Nat
          /\ em.server = m.msource /\ em.term = m.mterm /\ em.entries \in Seq(HREntry) /\ em.entries \in HRLogs
          /\ m.mprevLogIndex <= Len(log[i]) /\ log[i] \in Seq(HREntry) /\ log[i] \in HRLogs
      BY <2>q137
    <3>. USE <3>0
    <3>. DEFINE P == m.mprevLogIndex
    <3>. DEFINE T == m.mterm
    <3>1. \A j \in 1..Len(m.mentries) :
            /\ m.mentries[j].term = HRImplTerm(em, T, P + j)
            /\ (P + j <= Len(em.entries) => m.mentries[j] = em.entries[P + j])
      BY DEF AHAECCtx, HRMsgRec, HRImplTerm
    <3>. USE <3>1
    <3>2. CASE P = 0 BY <3>2
    <3>3. CASE P # 0
      <4>1. log[i][P].term = HRImplTerm(em, T, P) BY <3>3 DEF AHAECCtx, AHLogOk, LogTerm, HRMsgRec
      <4>. USE <4>1
      <4>2. P \in 1..Len(log[i]) BY <3>3
      <4>. USE <4>2
      <4>3. CASE P <= Len(em.entries)
        <5>1. log[i][P].term = em.entries[P].term BY <4>3 DEF HRImplTerm
        <5>2. \A k \in 1..P : log[i][k] = em.entries[k] BY <5>1, <4>3, <1>q1021
        <5>. QED BY <5>2, <4>3 DEF HRImplTerm
      <4>4. CASE P > Len(em.entries)
        <5>1. log[i][P].term = T BY <4>4 DEF HRImplTerm
        <5>. USE <5>1
        <5>2. HREPAt(log[i], P) BY <1>q1019
        <5>3. PICK e \in electionHistory : /\ e.term = log[i][P].term /\ Len(e.entries) < P
                                           /\ HRPre(e.entries, log[i])
                                           /\ \A j \in (Len(e.entries)+1)..P : log[i][j].term = log[i][P].term
          BY <5>2 DEF HREPAt
        <5>. USE <5>3
        <5>4. e = em BY DEF HRInvElectU, AHAECCtx
        <5>. USE <5>4
        <5>5. \A k \in 1..P : k <= Len(em.entries) => log[i][k] = em.entries[k] BY DEF HRPre
        <5>. USE <5>5
        <5>6. \A k \in 1..P : log[i][k].term = HRImplTerm(em, T, k)
          BY DEF HRImplTerm
        <5>. QED BY <5>6
      <4>. QED BY <4>3, <4>4
    <3>. QED BY <3>2, <3>3

    \* compatibility needed by <2>q131
  <2>q129.
                         ASSUME NEW L \in Seq(HREntry) PROVE HRLastTerm(L) \in Nat
                                /\ (Len(L) > 0 => HRLastTerm(L) = L[Len(L)].term)
                                /\ (Len(L) = 0 => HRLastTerm(L) = 0)
    BY <2>q129 DEF HRLastTerm, HREntry
  <2>q128.
                    ASSUME GivenInvariant, NEW L \in HRLogs, NEW A \in HRACH, HRPre(A.entries, L),
         \A a \in HRACH : (HRPre(a.entries, L) /\ Len(a.entries) < Len(L)) => Len(a.entries) <= Len(A.entries)
    PROVE \/ /\ \A k \in (Len(A.entries)+1)..Len(L) : L[k].type # ConfigEntry
             /\ HRCfgOf(L) = HRCfgOf(A.entries)
          \/ \E p \in (Len(A.entries)+1)..Len(L) :
               /\ L[p].type = ConfigEntry /\ L[p].term = A.term
               /\ HRCfgOf(L) = L[p].config
               /\ HRAdj(HRCfgOf(A.entries), L[p].config)
               /\ \A k \in (Len(A.entries)+1)..Len(L) : k # p => L[k].type # ConfigEntry
               /\ \E a \in HRACH : Len(a.entries) <= Len(A.entries) /\ AHNoCfgBetween(A.term, Len(a.entries), p)
    <3>. USE <2>q128
    <3>0. /\ L \in Seq(HREntry)
          /\ A.entries \in HRLogs /\ A.entries \in Seq(HREntry) /\ A.term \in Nat
          /\ Len(A.entries) \in Nat \ {0} /\ A.entries[Len(A.entries)].term = A.term
          /\ Len(A.entries) <= Len(L) /\ L[Len(A.entries)] = A.entries[Len(A.entries)]
          /\ HRInvTU /\ HRInvHist /\ HRInvEP /\ HRInvTermBnd /\ HRTypeOK
      BY <1>q1017, <1>q1022 DEF GivenInvariant, HRInv, HRPre
    <3>. USE <3>0
    <3>. DEFINE nA == Len(A.entries)
    <3>. DEFINE CI == {k \in (nA+1)..Len(L) : L[k].type = ConfigEntry}
    <3>1. CI \subseteq 1..Len(L) /\ \A q \in CI : L[q].type = ConfigEntry /\ nA < q OBVIOUS
    <3>. USE <3>1
    <3>2. ASSUME NEW q \in CI
          PROVE /\ L[q].term = A.term
                /\ \E a \in HRACH : /\ Len(a.entries) <= nA /\ a.term = A.term
                                    /\ HRAdj(HRCfgOf(a.entries), L[q].config)
                                    /\ AHNoCfgBetween(A.term, Len(a.entries), q)
                                    /\ HRPre(a.entries, L)
      <4>. USE <3>2
      <4>0. q \in 1..Len(L) /\ L[q].type = ConfigEntry /\ nA < q OBVIOUS
      <4>. USE <4>0
      <4>1. PICK a \in HRACH : /\ a.term = L[q].term /\ Len(a.entries) < q
                               /\ HRAdj(HRCfgOf(a.entries), L[q].config)
                               /\ AHNoCfgBetween(L[q].term, Len(a.entries), q)
                               /\ HRPre(a.entries, L)
        BY <2>q136
      <4>. USE <4>1
      <4>2. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
            /\ a.entries[Len(a.entries)].term = a.term
        BY <1>q1022
      <4>. USE <4>2
      <4>3. Len(a.entries) <= nA OBVIOUS
      <4>. USE <4>3
      <4>4. L[Len(a.entries)] = a.entries[Len(a.entries)] BY DEF HRPre
      <4>5. L[Len(a.entries)].term <= L[nA].term BY <2>q133
      <4>6. L[nA].term <= L[q].term BY <2>q133
      <4>7. L[q].term \in Nat /\ L[nA].term \in Nat /\ L[Len(a.entries)].term \in Nat
        BY <2>q132
      <4>8. L[q].term = A.term BY <4>4, <4>5, <4>6, <4>7
      <4>. QED BY <4>8
    <3>3. CASE CI = {}
      <4>1. \A k \in (nA+1)..Len(L) : L[k].type # ConfigEntry BY <3>3
      <4>. USE <4>1
      <4>2. HRCfgOf(L) = HRCfgOf(A.entries) BY <2>q134
      <4>. QED BY <4>2
    <3>4. CASE CI # {}
      <4>1. CI \in SUBSET Nat OBVIOUS
      <4>. HIDE DEF CI
      <4>2. PICK p \in CI : \A k \in CI : p <= k BY <4>1, <3>4, <1>q1001
      <4>. USE DEF CI
      <4>0. p \in 1..Len(L) /\ L[p].type = ConfigEntry /\ nA < p OBVIOUS
      <4>. USE <4>0
      <4>3. L[p].term = A.term BY <3>2
      <4>. USE <4>3
      <4>4. PICK a \in HRACH : /\ Len(a.entries) <= nA /\ a.term = A.term
                               /\ HRAdj(HRCfgOf(a.entries), L[p].config)
                               /\ AHNoCfgBetween(A.term, Len(a.entries), p)
                               /\ HRPre(a.entries, L)
        BY <3>2
      <4>. USE <4>4
      <4>5. \A k \in (nA+1)..Len(L) : k # p => L[k].type # ConfigEntry
        <5>. SUFFICES ASSUME NEW k \in (nA+1)..Len(L), k # p, L[k].type = ConfigEntry PROVE FALSE OBVIOUS
        <5>1. k \in CI OBVIOUS
        <5>. USE <5>1
        <5>2. p < k BY <4>2
        <5>3. PICK b \in HRACH : Len(b.entries) <= nA /\ AHNoCfgBetween(A.term, Len(b.entries), k)
          BY <3>2
        <5>4. Len(b.entries) \in Nat BY <1>q1022
        <5>5. HRInPE(p, L[p]) BY DEF HRInPE
        <5>. QED BY <5>2, <5>3, <5>4, <5>5 DEF AHNoCfgBetween
      <4>. USE <4>5
      <4>6. HRCfgOf(L) = L[p].config BY <2>q135
      <4>7. HRCfgOf(a.entries) = HRCfgOf(A.entries)
        <5>1. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term
          BY <1>q1022
        <5>. USE <5>1
        <5>2. HRPre(a.entries, A.entries) BY <1>q1024 DEF GivenInvariant, HRInv
        <5>3. \A k \in (Len(a.entries)+1)..nA : A.entries[k].type # ConfigEntry
          <6>. SUFFICES ASSUME NEW k \in (Len(a.entries)+1)..nA, A.entries[k].type = ConfigEntry
               PROVE FALSE OBVIOUS
          <6>0. k \in 1..Len(L) /\ k \in 1..nA OBVIOUS
          <6>. USE <6>0
          <6>1. A.entries[k] = L[k] BY DEF HRPre
          <6>2. L[Len(a.entries)] = a.entries[Len(a.entries)] BY DEF HRPre
          <6>3. L[Len(a.entries)].term <= L[k].term BY <2>q133
          <6>4. L[k].term <= L[nA].term BY <2>q133
          <6>5. L[k].term \in Nat /\ L[Len(a.entries)].term \in Nat /\ L[nA].term \in Nat
            BY <2>q132
          <6>6. L[k].term = A.term BY <6>2, <6>3, <6>4, <6>5
          <6>7. HRInPE(k, L[k]) BY DEF HRInPE
          <6>8. k < p OBVIOUS
          <6>. QED BY <6>1, <6>6, <6>7, <6>8 DEF AHNoCfgBetween
        <5>. QED BY <5>2, <5>3, <2>q134
      <4>. QED BY <4>6, <4>7
    <3>. QED BY <3>3, <3>4
  <2>q127.
                    ASSUME GivenInvariant, NEW i \in Server, NEW m, NEW em, AHAECCtx(i, m, em)
    PROVE LET NL == AHNewLog(i, m) IN
          /\ NL \in Seq(HREntry)
          /\ Len(NL) >= m.mprevLogIndex + Len(m.mentries)
          /\ \A q \in 1..m.mprevLogIndex : NL[q] = log[i][q]
          /\ \A j \in 1..Len(m.mentries) : NL[m.mprevLogIndex + j] = m.mentries[j]
          /\ NL = log[i] \/ Len(NL) = m.mprevLogIndex + Len(m.mentries)
          /\ (\A j \in 1..Len(m.mentries) : m.mprevLogIndex + j <= Len(log[i])
                                           /\ log[i][m.mprevLogIndex + j] = m.mentries[j]) => NL = log[i]
          /\ \A k \in 1..(m.mprevLogIndex + Len(m.mentries)) : NL[k].term = HRImplTerm(em, m.mterm, k)
          /\ \A k \in 1..(m.mprevLogIndex + Len(m.mentries)) : k <= Len(em.entries) => NL[k] = em.entries[k]
          /\ \A k \in 1..Len(NL) : HRInPE(k, NL[k])
    <3>. USE <2>q127
    <3>q95.
                          ASSUME GivenInvariant, NEW iq95 \in Server, NEW mq95, NEW emq95, AHAECCtx(iq95, mq95, emq95)
      PROVE \A j \in 1..Len(mq95.mentries) :
              (mq95.mprevLogIndex + j <= Len(log[iq95]) /\ log[iq95][mq95.mprevLogIndex + j].term = mq95.mentries[j].term)
                => log[iq95][mq95.mprevLogIndex + j] = mq95.mentries[j]
      <4>. USE <3>q95
      <4>0. /\ mq95.mprevLogIndex \in Nat /\ mq95.mentries \in Seq(HREntry) /\ log[iq95] \in HRLogs /\ log[iq95] \in Seq(HREntry)
            /\ \A j \in 1..Len(mq95.mentries) : HRInPE(mq95.mprevLogIndex + j, mq95.mentries[j])
            /\ HRInvTU
        BY <2>q137 DEF GivenInvariant, HRInv
      <4>. USE <4>0
      <4>. SUFFICES ASSUME NEW j \in 1..Len(mq95.mentries), mq95.mprevLogIndex + j <= Len(log[iq95]),
                           log[iq95][mq95.mprevLogIndex + j].term = mq95.mentries[j].term
           PROVE log[iq95][mq95.mprevLogIndex + j] = mq95.mentries[j] OBVIOUS
      <4>1. HRInPE(mq95.mprevLogIndex + j, log[iq95][mq95.mprevLogIndex + j]) BY DEF HRInPE
      <4>2. mq95.mprevLogIndex + j \in Nat OBVIOUS
      <4>. QED BY <4>1, <4>2, <1>q1015

      \* the merged log
    <3>0. /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ log[i] \in Seq(HREntry)
          /\ m.mprevLogIndex <= Len(log[i]) /\ log[i] \in HRLogs
          /\ \A j \in 1..Len(m.mentries) : HRInPE(m.mprevLogIndex + j, m.mentries[j])
      BY <2>q137
    <3>. USE <3>0
    <3>1. \A j \in 1..Len(m.mentries) :
            (m.mprevLogIndex + j <= Len(log[i]) /\ log[i][m.mprevLogIndex + j].term = m.mentries[j].term)
              => log[i][m.mprevLogIndex + j] = m.mentries[j]
      BY <3>q95
    <3>2. /\ AHNewLog(i, m) \in Seq(HREntry)
          /\ Len(AHNewLog(i, m)) >= m.mprevLogIndex + Len(m.mentries)
          /\ \A q \in 1..m.mprevLogIndex : AHNewLog(i, m)[q] = log[i][q]
          /\ \A j \in 1..Len(m.mentries) : AHNewLog(i, m)[m.mprevLogIndex + j] = m.mentries[j]
          /\ AHNewLog(i, m) = log[i] \/ Len(AHNewLog(i, m)) = m.mprevLogIndex + Len(m.mentries)
          /\ (\A j \in 1..Len(m.mentries) : m.mprevLogIndex + j <= Len(log[i])
                                           /\ log[i][m.mprevLogIndex + j] = m.mentries[j]) => AHNewLog(i, m) = log[i]
      BY <3>1, <2>q131 DEF AHNewLog
    <3>. USE <3>2
    <3>3. /\ \A k \in 1..m.mprevLogIndex : log[i][k].term = HRImplTerm(em, m.mterm, k)
          /\ \A k \in 1..m.mprevLogIndex : k <= Len(em.entries) => log[i][k] = em.entries[k]
          /\ \A j \in 1..Len(m.mentries) :
                /\ m.mentries[j].term = HRImplTerm(em, m.mterm, m.mprevLogIndex + j)
                /\ (m.mprevLogIndex + j <= Len(em.entries) => m.mentries[j] = em.entries[m.mprevLogIndex + j])
      BY <2>q130
    <3>. USE <3>3
    <3>4. \A k \in 1..(m.mprevLogIndex + Len(m.mentries)) :
            /\ AHNewLog(i, m)[k].term = HRImplTerm(em, m.mterm, k)
            /\ (k <= Len(em.entries) => AHNewLog(i, m)[k] = em.entries[k])
      <4>. SUFFICES ASSUME NEW k \in 1..(m.mprevLogIndex + Len(m.mentries))
           PROVE /\ AHNewLog(i, m)[k].term = HRImplTerm(em, m.mterm, k)
                 /\ (k <= Len(em.entries) => AHNewLog(i, m)[k] = em.entries[k])
        OBVIOUS
      <4>1. CASE k <= m.mprevLogIndex BY <4>1
      <4>2. CASE k > m.mprevLogIndex
        <5>1. k - m.mprevLogIndex \in 1..Len(m.mentries) /\ k = m.mprevLogIndex + (k - m.mprevLogIndex)
          BY <4>2
        <5>. QED BY <5>1
      <4>. QED BY <4>1, <4>2
    <3>5. \A k \in 1..Len(AHNewLog(i, m)) : HRInPE(k, AHNewLog(i, m)[k])
      <4>. SUFFICES ASSUME NEW k \in 1..Len(AHNewLog(i, m)) PROVE HRInPE(k, AHNewLog(i, m)[k]) OBVIOUS
      <4>1. CASE k <= m.mprevLogIndex BY <4>1 DEF HRInPE
      <4>2. CASE k > m.mprevLogIndex /\ k <= m.mprevLogIndex + Len(m.mentries)
        <5>1. k - m.mprevLogIndex \in 1..Len(m.mentries) /\ k = m.mprevLogIndex + (k - m.mprevLogIndex)
          BY <4>2
        <5>. QED BY <5>1
      <4>3. CASE k > m.mprevLogIndex + Len(m.mentries)
        <5>1. AHNewLog(i, m) = log[i] BY <4>3
        <5>. QED BY <5>1 DEF HRInPE
      <4>. QED BY <4>1, <4>2, <4>3
    <3>. QED BY <3>4, <3>5

    \* committed prefixes (with term <= mterm) are consistent with the message entries
  <2>q126.
                       ASSUME NEW L1, NEW L2, NEW k \in Nat, k <= Len(L2), HREPAt(L1, k),
                             \A j \in 1..k : L1[j] = L2[j], L1 \in Seq(HREntry), L2 \in Seq(HREntry),
                             \A e \in electionHistory : e.entries \in Seq(HREntry)
    PROVE HREPAt(L2, k)
    <3>. USE <2>q126
    <3>1. PICK e \in electionHistory : /\ e.term = L1[k].term /\ Len(e.entries) < k /\ HRPre(e.entries, L1)
                                      /\ \A j \in (Len(e.entries)+1)..k : L1[j].term = L1[k].term
      BY DEF HREPAt
    <3>. USE <3>1
    <3>2. e.entries \in Seq(HREntry) OBVIOUS
    <3>. USE <3>2
    <3>3. HRPre(e.entries, L2) BY DEF HRPre
    <3>. QED BY <3>3 DEF HREPAt
  <2>q125.
                   ASSUME RecordEvents, HRTypeOK, HRTypeOK',
       \A s \in Server : state'[s] = Leader => state[s] = Leader,
       \A s \in Server : commitIndex'[s] <= commitIndex[s]
    PROVE electionHistory' = electionHistory /\ commitHistory' = commitHistory
    <3>. USE <2>q125
    <3>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {} OBVIOUS
    <3>2. {s \in Server : commitIndex'[s] > commitIndex[s]} = {} BY DEF HRTypeOK
    <3>. QED BY ZenonT(30), <3>1, <3>2 DEF RecordEvents
  <2>q124.
                    ASSUME NEW X, X # {}, \A x \in X : Len(x.entries) \in Nat,
                           NEW b \in Nat, \A x \in X : Len(x.entries) <= b
    PROVE \E x \in X : \A y \in X : Len(y.entries) <= Len(x.entries)
    <3>. USE <2>q124
    <3>. DEFINE S == {Len(x.entries) : x \in X}
    <3>1. S \in SUBSET Nat /\ S # {} /\ \A s \in S : s <= b OBVIOUS
    <3>2. SetMax(S) \in S /\ \A y \in S : y <= SetMax(S) BY <3>1, <1>q1002
    <3>. QED BY <3>2
  <2>q123.
                      ASSUME GivenInvariant, NEW L1 \in HRLogs, NEW L2 \in HRLogs, NEW k \in 1..Len(L1),
         LogUpToDate(HRLastTerm(L2), Len(L2), HRLastTerm(L1), Len(L1))
    PROVE \/ HRHasK(L2, L1, k)
          \/ \E e \in electionHistory : L1[k].term < e.term /\ e.term <= HRLastTerm(L2)
                                        /\ ~HRHasK(e.entries, L1, k)
    <3>. USE <2>q123
    <3>0. /\ L1 \in Seq(HREntry) /\ L2 \in Seq(HREntry) /\ HRInvElectU /\ HRInvHist
          /\ HRTypeOK /\ HRInvEP /\ HRInvTermBnd /\ HRInvTU
      BY <1>q1017 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. /\ HRLastTerm(L1) = L1[Len(L1)].term /\ L1[k].term <= L1[Len(L1)].term
          /\ HRLastTerm(L1) \in Nat /\ L1[k].term \in Nat /\ HRLastTerm(L2) \in Nat
      BY <2>q133, <2>q129, <2>q132
    <3>. USE <3>1
    <3>3. CASE HRLastTerm(L2) > HRLastTerm(L1)
      <4>1. Len(L2) >= 1 BY <3>3, <2>q129
      <4>. USE <4>1
      <4>2. HREPAt(L2, Len(L2)) BY <1>q1019
      <4>3. PICK e \in electionHistory : e.term = L2[Len(L2)].term /\ HRPre(e.entries, L2)
        BY <4>2 DEF HREPAt
      <4>. USE <4>3
      <4>4. e.entries \in Seq(HREntry) /\ e.term = HRLastTerm(L2) BY <1>q1016, <2>q129
      <4>. USE <4>4
      <4>5. CASE HRHasK(e.entries, L1, k)
        BY <4>5 DEF HRHasK, HRPre
      <4>6. CASE ~HRHasK(e.entries, L1, k)
        <5>1. L1[k].term < e.term BY <3>3
        <5>2. e.term <= HRLastTerm(L2) OBVIOUS
        <5>. QED BY <5>1, <5>2, <4>6
      <4>. QED BY <4>5, <4>6
    <3>4. CASE HRLastTerm(L2) = HRLastTerm(L1) /\ Len(L2) >= Len(L1)
      <4>1. Len(L2) >= 1 /\ HRLastTerm(L2) = L2[Len(L2)].term BY <3>4, <2>q129
      <4>. USE <4>1
      <4>2. CASE L1[k].term = HRLastTerm(L1)
        <5>1. L1[k].term = L2[Len(L2)].term BY <4>2, <3>4
        <5>2. k <= Len(L2) BY <3>4
        <5>. USE <5>2
        <5>3. \A j \in 1..k : L1[j] = L2[j] BY <5>1, <1>q1021
        <5>. QED BY <5>3 DEF HRHasK
      <4>3. CASE L1[k].term # HRLastTerm(L1)
        <5>1. HREPAt(L1, Len(L1)) /\ HREPAt(L2, Len(L2)) BY <1>q1019
        <5>. USE <5>1
        <5>2. PICK e1 \in electionHistory : e1.term = L1[Len(L1)].term /\ HRPre(e1.entries, L1)
          BY DEF HREPAt
        <5>. USE <5>2
        <5>3. PICK e2 \in electionHistory : e2.term = L2[Len(L2)].term /\ HRPre(e2.entries, L2)
          BY DEF HREPAt
        <5>. USE <5>3
        <5>4. e1 = e2 BY <3>4 DEF HRInvElectU
        <5>5. e1.entries \in Seq(HREntry) BY <1>q1016
        <5>6. CASE HRHasK(e1.entries, L1, k)
          BY <5>6, <5>4, <5>5 DEF HRHasK, HRPre
        <5>7. CASE ~HRHasK(e1.entries, L1, k)
          <6>1. L1[k].term < e1.term BY <4>3
          <6>2. e1.term <= HRLastTerm(L2) BY <3>4
          <6>. QED BY <6>1, <6>2, <5>7
        <5>. QED BY <5>6, <5>7
      <4>. QED BY <4>2, <4>3
    <3>. QED BY <3>3, <3>4 DEF LogUpToDate
  <2>q122.
                       ASSUME GivenInvariant, NEW L1 \in HRLogs, NEW L2 \in HRLogs, NEW A \in HRACH,
         HRPre(A.entries, L1), HRPre(A.entries, L2),
         \A a \in HRACH : (HRPre(a.entries, L1) /\ Len(a.entries) < Len(L1)) => Len(a.entries) <= Len(A.entries),
         \A a \in HRACH : (HRPre(a.entries, L2) /\ Len(a.entries) < Len(L2)) => Len(a.entries) <= Len(A.entries)
    PROVE AHCfgRel(HRCfgOf(L1), HRCfgOf(L2))
    <3>. USE <2>q122
    <3>. DEFINE nA == Len(A.entries)
    <3>1. \/ /\ \A k \in (nA+1)..Len(L1) : L1[k].type # ConfigEntry
             /\ HRCfgOf(L1) = HRCfgOf(A.entries)
          \/ \E p \in (nA+1)..Len(L1) :
               /\ L1[p].type = ConfigEntry /\ L1[p].term = A.term
               /\ HRCfgOf(L1) = L1[p].config
               /\ HRAdj(HRCfgOf(A.entries), L1[p].config)
               /\ \A k \in (nA+1)..Len(L1) : k # p => L1[k].type # ConfigEntry
               /\ \E a \in HRACH : Len(a.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a.entries), p)
      BY <2>q128
    <3>2. \/ /\ \A k \in (nA+1)..Len(L2) : L2[k].type # ConfigEntry
             /\ HRCfgOf(L2) = HRCfgOf(A.entries)
          \/ \E p \in (nA+1)..Len(L2) :
               /\ L2[p].type = ConfigEntry /\ L2[p].term = A.term
               /\ HRCfgOf(L2) = L2[p].config
               /\ HRAdj(HRCfgOf(A.entries), L2[p].config)
               /\ \A k \in (nA+1)..Len(L2) : k # p => L2[k].type # ConfigEntry
               /\ \E a \in HRACH : Len(a.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a.entries), p)
      BY <2>q128
    <3>3. nA \in Nat /\ L1 \in Seq(HREntry) /\ L2 \in Seq(HREntry) /\ HRInvTU
      BY <1>q1022, <1>q1017 DEF GivenInvariant, HRInv
    <3>. USE <3>3
    <3>4. ASSUME NEW p1 \in (nA+1)..Len(L1), NEW p2 \in (nA+1)..Len(L2),
                 L1[p1].type = ConfigEntry, L1[p1].term = A.term,
                 L2[p2].type = ConfigEntry, L2[p2].term = A.term,
                 \E a \in HRACH : Len(a.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a.entries), p1),
                 \E a \in HRACH : Len(a.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a.entries), p2)
          PROVE L1[p1] = L2[p2]
      <4>. USE <3>4
      <4>0. p1 \in Nat /\ p2 \in Nat /\ p1 \in 1..Len(L1) /\ p2 \in 1..Len(L2) OBVIOUS
      <4>. USE <4>0
      <4>1. HRInPE(p1, L1[p1]) /\ HRInPE(p2, L2[p2]) BY DEF HRInPE
      <4>. USE <4>1
      <4>2. PICK a1 \in HRACH : Len(a1.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a1.entries), p1) BY <3>4
      <4>3. PICK a2 \in HRACH : Len(a2.entries) <= nA /\ AHNoCfgBetween(A.term, Len(a2.entries), p2) BY <3>4
      <4>4. Len(a1.entries) \in Nat /\ Len(a2.entries) \in Nat BY <1>q1022 DEF GivenInvariant, HRInv
      <4>. USE <4>4
      <4>5. ~(p1 < p2) BY <4>3, <3>4 DEF AHNoCfgBetween
      <4>6. ~(p2 < p1) BY <4>2, <3>4 DEF AHNoCfgBetween
      <4>7. p1 = p2 BY <4>5, <4>6
      <4>8. HRInPE(p1, L2[p2]) BY <4>7
      <4>. QED BY <4>8, <3>4, <1>q1015
    <3>. QED BY <3>1, <3>2, <3>4 DEF AHCfgRel, HRAdj
  <2>q121.
                      ASSUME GivenInvariant, NEW L \in HRLogs,
                             \A a \in HRACH : ~(HRPre(a.entries, L) /\ Len(a.entries) < Len(L))
    PROVE (\A k \in 1..Len(L) : L[k].type # ConfigEntry) /\ HRCfgOf(L) = Server
    <3>. USE <2>q121
    <3>0. L \in Seq(HREntry) BY <1>q1017 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. \A k \in 1..Len(L) : L[k].type # ConfigEntry
      <4>. SUFFICES ASSUME NEW k \in 1..Len(L), L[k].type = ConfigEntry PROVE FALSE OBVIOUS
      <4>1. PICK a \in HRACH : Len(a.entries) < k /\ HRPre(a.entries, L) BY <2>q136
      <4>2. Len(a.entries) \in Nat BY <1>q1022 DEF GivenInvariant, HRInv
      <4>. QED BY <4>1, <4>2
    <3>. USE <3>1
    <3>2. 0 \in 0..Len(L) OBVIOUS
    <3>3. LastConfigIndex(L) = 0 BY <3>2, <2>q138
    <3>. QED BY <3>3 DEF HRCfgOf, ConfigAt
  <2>q120.
                       ASSUME NEW C1 \in SUBSET Server, NEW C2 \in SUBSET Server,
      NEW Q1 \in SUBSET C1, NEW Q2 \in SUBSET C2, IsQuorum(Q1, C1), IsQuorum(Q2, C2),
      C1 = C2 \/ HRAdj(C1, C2) \/ HRAdj(C2, C1)
    PROVE Q1 \cap Q2 # {}
    <3>. USE <2>q120
    <3>0. IsFiniteSet(Server) BY ServerDomain
    <3>. USE <3>0
    <3>1. /\ IsFiniteSet(C1) /\ IsFiniteSet(C2) /\ IsFiniteSet(Q1) /\ IsFiniteSet(Q2)
          /\ Cardinality(Q1) <= Cardinality(C1) /\ Cardinality(Q2) <= Cardinality(C2)
          /\ Cardinality(C1) \in Nat /\ Cardinality(C2) \in Nat
          /\ Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat
      BY <3>0 DEF FSFacts
    <3>. USE <3>1
    <3>2. SUFFICES ASSUME Q1 \cap Q2 = {} PROVE FALSE OBVIOUS
    <3>3. ASSUME NEW U, IsFiniteSet(U), Q1 \subseteq U, Q2 \subseteq U,
                 Cardinality(Q1) + Cardinality(Q2) > Cardinality(U)
          PROVE FALSE
      BY <3>3, <3>3, <3>2 DEF FSFacts
    <3>4. CASE C1 = C2
      BY <3>4, <3>3 DEF IsQuorum
    <3>5. CASE HRAdj(C1, C2)
      <4>1. PICK x \in Server : \/ x \notin C1 /\ C2 = C1 \cup {x}
                                \/ x \in C1 /\ C2 = C1 \ {x}
        BY <3>5 DEF HRAdj
      <4>2. CASE x \notin C1 /\ C2 = C1 \cup {x}
        <5>1. Cardinality(C2) = Cardinality(C1) + 1
          BY <4>2 DEF FSFacts
        <5>. QED BY <5>1, <4>2, <3>3 DEF IsQuorum
      <4>3. CASE x \in C1 /\ C2 = C1 \ {x}
        <5>1. Cardinality(C2) = Cardinality(C1) - 1
          BY <4>3 DEF FSFacts
        <5>. QED BY <5>1, <4>3, <3>3 DEF IsQuorum
      <4>. QED BY <4>1, <4>2, <4>3
    <3>6. CASE HRAdj(C2, C1)
      <4>1. PICK x \in Server : \/ x \notin C2 /\ C1 = C2 \cup {x}
                                \/ x \in C2 /\ C1 = C2 \ {x}
        BY <3>6 DEF HRAdj
      <4>2. CASE x \notin C2 /\ C1 = C2 \cup {x}
        <5>1. Cardinality(C1) = Cardinality(C2) + 1
          BY <4>2 DEF FSFacts
        <5>. QED BY <5>1, <4>2, <3>3 DEF IsQuorum
      <4>3. CASE x \in C2 /\ C1 = C2 \ {x}
        <5>1. Cardinality(C1) = Cardinality(C2) - 1
          BY <4>3 DEF FSFacts
        <5>. QED BY <5>1, <4>3, <3>3 DEF IsQuorum
      <4>. QED BY <4>1, <4>2, <4>3
    <3>. QED BY <3>4, <3>5, <3>6
  <2>q117.
                    ASSUME GivenInvariant, NEW i \in Server, NEW m, NEW em, AHAECCtx(i, m, em),
                           NEW k \in 1..Len(AHNewLog(i, m))
    PROVE HREPAt(AHNewLog(i, m), k)
    <3>. USE <2>q117
    <3>0. /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ log[i] \in Seq(HREntry) /\ log[i] \in HRLogs
          /\ m.mprevLogIndex <= Len(log[i]) /\ m.mterm \in Nat
          /\ em.term = m.mterm /\ em.entries \in Seq(HREntry) /\ em.entries \in HRLogs
          /\ \A e \in electionHistory : e.entries \in Seq(HREntry)
          /\ HRInvEP /\ HRInvHist /\ HRTypeOK
      BY <2>q137, <1>q1016 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>. DEFINE NL == AHNewLog(i, m)
    <3>. DEFINE P == m.mprevLogIndex
    <3>. DEFINE E == m.mentries
    <3>1. /\ NL \in Seq(HREntry)
          /\ Len(NL) >= P + Len(E)
          /\ \A q \in 1..P : NL[q] = log[i][q]
          /\ NL = log[i] \/ Len(NL) = P + Len(E)
          /\ \A q \in 1..(P + Len(E)) : NL[q].term = HRImplTerm(em, m.mterm, q)
          /\ \A q \in 1..(P + Len(E)) : q <= Len(em.entries) => NL[q] = em.entries[q]
      BY <2>q127
    <3>. USE <3>1
    <3>2. CASE k <= P
      <4>1. HREPAt(log[i], k) BY <3>2, <1>q1019
      <4>. QED BY <4>1, <3>2, <2>q126
    <3>3. CASE k > P + Len(E)
      <4>1. NL = log[i] BY <3>3
      <4>. QED BY <4>1, <1>q1019
    <3>4. CASE k > P /\ k <= P + Len(E) /\ k <= Len(em.entries)
      <4>1. HREPAt(em.entries, k) BY <3>4, <1>q1019
      <4>2. \A q \in 1..k : em.entries[q] = NL[q] BY <3>4
      <4>. QED BY <4>1, <4>2, <3>4, <2>q126
    <3>5. CASE k > P /\ k <= P + Len(E) /\ k > Len(em.entries)
      <4>1. NL[k].term = m.mterm BY <3>5 DEF HRImplTerm
      <4>. USE <4>1
      <4>2. HRPre(em.entries, NL) BY <3>5 DEF HRPre
      <4>3. \A q \in (Len(em.entries)+1)..k : NL[q].term = NL[k].term BY <3>5 DEF HRImplTerm
      <4>. QED BY <4>2, <4>3, <3>5 DEF AHAECCtx, HREPAt
    <3>. QED BY <3>2, <3>3, <3>4, <3>5
  <2>q116.
                      ASSUME GivenInvariant, NEW i \in Server, NEW m, NEW em, AHAECCtx(i, m, em),
                             NEW Pf \in Seq(HREntry), HRPre(Pf, log[i]),
                             \A j \in 1..Len(m.mentries) : m.mprevLogIndex + j <= Len(Pf)
                                                             => m.mentries[j] = Pf[m.mprevLogIndex + j]
    PROVE HRPre(Pf, AHNewLog(i, m))
    <3>. USE <2>q116
    <3>0. /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ log[i] \in Seq(HREntry)
          /\ m.mprevLogIndex <= Len(log[i])
      BY <2>q137
    <3>. USE <3>0
    <3>. DEFINE NL == AHNewLog(i, m)
    <3>. DEFINE P == m.mprevLogIndex
    <3>. DEFINE E == m.mentries
    <3>1. /\ NL \in Seq(HREntry)
          /\ Len(NL) >= P + Len(E)
          /\ \A q \in 1..P : NL[q] = log[i][q]
          /\ \A j \in 1..Len(E) : NL[P + j] = E[j]
          /\ NL = log[i] \/ Len(NL) = P + Len(E)
          /\ (\A j \in 1..Len(E) : P + j <= Len(log[i]) /\ log[i][P + j] = E[j]) => NL = log[i]
      BY <2>q127
    <3>. USE <3>1
    <3>2. Len(Pf) <= Len(log[i]) /\ \A q \in 1..Len(Pf) : Pf[q] = log[i][q] BY DEF HRPre
    <3>. USE <3>2
    <3>3. CASE NL = log[i] BY <3>3 DEF HRPre
    <3>4. CASE NL # log[i]
      <4>1. Len(NL) = P + Len(E) BY <3>4
      <4>2. Len(Pf) <= P + Len(E)
        <5>. SUFFICES ASSUME Len(Pf) > P + Len(E) PROVE FALSE OBVIOUS
        <5>1. \A j \in 1..Len(E) : P + j <= Len(log[i]) /\ log[i][P + j] = E[j]
          OBVIOUS
        <5>. QED BY <5>1, <3>4
      <4>. USE <4>2
      <4>3. \A q \in 1..Len(Pf) : NL[q] = Pf[q]
        <5>. SUFFICES ASSUME NEW q \in 1..Len(Pf) PROVE NL[q] = Pf[q] OBVIOUS
        <5>1. CASE q <= P BY <5>1
        <5>2. CASE q > P
          <6>1. q - P \in 1..Len(E) /\ q = P + (q - P) BY <5>2
          <6>. QED BY <6>1
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>1, <4>3 DEF HRPre
    <3>. QED BY <3>3, <3>4
  <2>q115.
                       ASSUME GivenInvariant, HRTypeOK', NEW i \in Server, NEW x, AHAppPre(i, x)
    PROVE /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
          /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
          /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
    <3>. USE <2>q115
    <3>. USE DEF GivenInvariant
    <3>. DEFINE t == currentTerm[i]
    <3>. DEFINE NL == Append(log[i], x)
    <3>. DEFINE n == Len(log[i]) + 1
    <3>0. /\ state[i] = Leader /\ x \in HREntry /\ x.term = t /\ t \in Nat
          /\ log[i] \in Seq(HREntry) /\ log'[i] = NL
          /\ NL \in Seq(HREntry) /\ Len(NL) = n /\ NL[n] = x
          /\ \A j \in 1..Len(log[i]) : NL[j] = log[i][j]
          /\ \A s \in Server : s # i => log'[s] = log[s]
          /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY DEF AHAppPre, HRTypeOK
    <3>. USE <3>0
    <3>1. PICK ei \in electionHistory : ei.server = i /\ ei.term = t BY DEF HRInv, HRInvLeader, HRLdrA
    <3>. USE <3>1
    <3>2. HRLRefOK(ei) BY DEF HRInv, HRInvLRef
    <3>. USE <3>2
    <3>3. /\ HRPre(ei.entries, log[i])
          /\ \A j \in (Len(ei.entries)+1)..Len(log[i]) : log[i][j].term = t
          /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = t) => r <= Len(log[i])
          /\ ei.entries \in Seq(HREntry)
      BY <1>q1016 DEF HRLRefOK, HRInv
    <3>. USE <3>3
    <3>4. HRLogs' \subseteq HRLogs \cup {NL} BY DEF HRLogs, AHAppPre
    <3>. USE <3>4
    <3>5. HRAE' = HRAE BY DEF HRAE, AHAppPre
    <3>. USE <3>5
    <3>6. \A r \in Nat : \A z : HRInPE(r, z)' => (HRInPE(r, z) \/ (r = n /\ z = x))
      <4>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)' PROVE HRInPE(r, z) \/ (r = n /\ z = x) OBVIOUS
      <4>1. CASE \E L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z
        <5>1. PICK L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z BY <4>1
        <5>. USE <5>1
        <5>2. CASE L \in HRLogs BY <5>2 DEF HRInPE
        <5>3. CASE L = NL
          <6>1. CASE r = n BY <6>1, <5>3
          <6>2. CASE r # n
            <7>1. r \in 1..Len(log[i]) /\ z = log[i][r] BY <6>2, <5>3
            <7>2. log[i] \in HRLogs BY DEF HRLogs
            <7>. QED BY <7>1, <7>2 DEF HRInPE
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>2, <5>3
      <4>2. CASE \E m \in HRAE' : \E j \in 1..Len(m.mentries) : r = m.mprevLogIndex + j /\ m.mentries[j] = z
        BY <4>2 DEF HRInPE
      <4>. QED BY <4>1, <4>2 DEF HRInPE
    <3>. USE <3>6
    <3>7. \A z : HRInPE(n, z) => z.term # t
      OBVIOUS
    <3>. USE <3>7
    <3>8. AHVFSub /\ AHVFSentSub BY DEF AHVFSub, AHVFSentSub, HRVF, HRVFSent, AHAppPre
    <3>. USE <3>8
    <3>9. AHTermMono /\ AHCandStable /\ AHLockStable
      <4>1. AHTermMono BY DEF AHTermMono, AHAppPre, HRTypeOK
      <4>2. AHCandStable BY <1>q1005 DEF AHCandStable, AHAppPre
      <4>3. AHLockStable BY DEF AHLockStable, AHAppPre
      <4>. QED BY <4>1, <4>2, <4>3
    <3>. USE <3>9
    <3>10. HRInvHist' BY <1>q1053 DEF HRInv
    <3>11. HRInvTerm' BY DEF HRInv, HRInvTerm, HRTermOK, AHAppPre
    <3>12. HRInvMsgTerm' BY <1>q1049 DEF HRInv, AHAppPre
    <3>13. HRInvVote' BY <1>q1046 DEF HRInv, AHAppPre
    <3>14. HRInvElectQ'
      <4>1. \A e \in electionHistory : (currentTerm'[e.server] = e.term /\ state'[e.server] = Candidate)
                                         => (currentTerm[e.server] = e.term /\ state[e.server] = Candidate)
        BY DEF AHAppPre
      <4>. QED BY <4>1, <1>q1047 DEF HRInv
    <3>15. HRInvElectU' BY <1>q1038 DEF HRInv
    <3>16. HRInvMsgOK'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. QED BY <4>1, <1>q1037 DEF HRInv
    <3>17. HRInvEP'
      <4>. SUFFICES ASSUME NEW L \in HRLogs', NEW k \in 1..Len(L) PROVE HREPAt(L, k)' BY DEF HRInvEP
      <4>0. \A e \in electionHistory : e.entries \in Seq(HREntry) BY <1>q1016 DEF HRInv
      <4>1. CASE L \in HRLogs
        <5>1. HREPAt(L, k) BY <4>1 DEF HRInv, HRInvEP
        <5>. QED BY <5>1 DEF HREPAt
      <4>2. CASE L = NL
        <5>1. CASE k <= Len(log[i])
          <6>1. HREPAt(log[i], k) BY <5>1 DEF HRInv, HRInvEP, HRLogs
          <6>2. HREPAt(NL, k) BY <6>1, <5>1, <4>0, <2>q126
          <6>. QED BY <6>2, <4>2 DEF HREPAt
        <5>2. CASE k = n
          <6>1. HRPre(ei.entries, NL) BY DEF HRPre
          <6>2. Len(ei.entries) < n BY DEF HRPre
          <6>3. \A j \in (Len(ei.entries)+1)..n : NL[j].term = NL[n].term OBVIOUS
          <6>4. HREPAt(NL, n) BY <6>1, <6>2, <6>3 DEF HREPAt
          <6>. QED BY <6>4, <4>2, <5>2 DEF HREPAt
        <5>. QED BY <5>1, <5>2, <4>2
      <4>. QED BY <4>1, <4>2
    <3>18. HRInvTU'
      <4>. SUFFICES ASSUME NEW r \in Nat, NEW y, NEW z, HRInPE(r, y)', HRInPE(r, z)', y.term = z.term
           PROVE y = z BY DEF HRInvTU
      <4>1. HRInPE(r, y) \/ (r = n /\ y = x) OBVIOUS
      <4>2. HRInPE(r, z) \/ (r = n /\ z = x) OBVIOUS
      <4>3. CASE HRInPE(r, y) /\ HRInPE(r, z) BY <4>3, <1>q1015 DEF HRInv
      <4>4. CASE r = n /\ y = x /\ HRInPE(r, z) BY <4>4
      <4>5. CASE r = n /\ z = x /\ HRInPE(r, y) BY <4>5
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <4>5
    <3>19. HRInvLRef'
      <4>. SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
        BY DEF HRInvLRef
      <4>0. e \in electionHistory /\ currentTerm[e.server] = e.term /\ e.server \in Server
        BY <1>q1016 DEF AHAppPre, HRInv
      <4>. USE <4>0
      <4>1. HRLRefOK(e) BY DEF HRInv, HRInvLRef
      <4>2. CASE e.server = i
        <5>1. e = ei BY <4>2 DEF HRInv, HRInvElectU
        <5>2. HRPre(ei.entries, NL) BY DEF HRPre
        <5>3. \A j \in (Len(ei.entries)+1)..Len(NL) : NL[j].term = ei.term OBVIOUS
        <5>4. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = ei.term) => r <= Len(NL)
          OBVIOUS
        <5>5. \A m \in HRAE' : m.mterm = ei.term => m.mprevLogIndex + Len(m.mentries) <= Len(NL)
          <6>. SUFFICES ASSUME NEW mm \in HRAE', mm.mterm = ei.term
               PROVE mm.mprevLogIndex + Len(mm.mentries) <= Len(NL) OBVIOUS
          <6>1. mm \in HRAE OBVIOUS
          <6>. USE <6>1
          <6>2. mm.mprevLogIndex \in Nat /\ mm.mentries \in Seq(HREntry) BY <2>q139
          <6>3. mm.mprevLogIndex + Len(mm.mentries) <= Len(log[i]) BY DEF HRLRefOK
          <6>. QED BY <6>2, <6>3
        <5>. QED BY <5>1, <5>2, <5>3, <5>4, <5>5 DEF HRLRefOK
      <4>3. CASE e.server # i
        <5>1. e.term # t BY <4>3 DEF HRInv, HRInvElectU
        <5>2. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = e.term) => HRInPE(r, z)
          BY <5>1
        <5>. QED BY <4>1, <4>3, <5>2 DEF HRLRefOK
      <4>. QED BY <4>2, <4>3
    <3>20. HRInvTermBnd'
      <4>1. \A j \in 1..Len(NL) : NL[j].term <= t BY DEF HRInv, HRInvTermBnd
      <4>. QED BY <4>1, <1>q1005 DEF HRInv, HRInvTermBnd, AHAppPre, HRTypeOK
    <3>21. \A s \in Server, a \in HRACH : HRPre(a.entries, log[s]) => HRPre(a.entries, log'[s])
      BY <1>q1022 DEF HRPre, HRInv
    <3>. USE <3>21
    <3>22. HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP'
      <4>1. HRInvCI' BY <1>q1050 DEF HRInv, AHAppPre
      <4>2. HRInvCRec' BY <1>q1040 DEF HRInv
      <4>3. HRInvLC' BY <1>q1039 DEF HRInv
      <4>4. \A c \in commitHistory : HRPre(c.entries, log[c.server]) => HRPre(c.entries, log'[c.server])
        BY <1>q1016 DEF HRPre, HRInv
      <4>5. HRInvCEP' BY <4>4, <1>q1051 DEF HRInv
      <4>. QED BY <4>1, <4>2, <4>3, <4>5
    <3>23. HRInvHolder'
      <4>1. AHInPEWeak
        <5>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', ~HRInPE(r, z)
             PROVE \E e \in electionHistory : e.term = z.term /\ currentTerm[e.server] = z.term
                                              /\ r > Len(log[e.server])
          BY DEF AHInPEWeak
        <5>1. r = n /\ z = x OBVIOUS
        <5>. QED BY <5>1
      <4>2. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
               (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
        <5>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
             PROVE currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server])
          OBVIOUS
        <5>1. e.server \in Server BY <1>q1016 DEF HRInv
        <5>. USE <5>1
        <5>2. currentTerm' = currentTerm BY DEF AHAppPre
        <5>. USE <5>2
        <5>3. log[e.server] \in Seq(HREntry) BY DEF HRTypeOK
        <5>. USE <5>3
        <5>4. CASE e.server = i BY <5>4
        <5>5. CASE e.server # i BY <5>5
        <5>. QED BY <5>4, <5>5
      <4>. QED BY <4>1, <4>2, <1>q1044 DEF HRInv
    <3>24. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. state[l] = Leader /\ currentTerm'[l] = currentTerm[l] BY DEF HRTermEntry, AHAppPre
      <4>. USE <4>0
      <4>a. \A v \in Server : currentTerm'[v] = currentTerm[v] BY DEF AHAppPre
      <4>. USE <4>a
      <4>b. \A c \in Server : state'[c] = Candidate => (c # i /\ log'[c] = log[c] /\ state[c] = Candidate)
        BY <1>q1005 DEF AHAppPre
      <4>c. \A c, v \in Server, T \in Nat : HRVF(v, T, c)' <=> HRVF(v, T, c)
        BY DEF HRVF, HRVFSent, AHAppPre
      <4>d. \A e \in electionHistory : HRCfgOf(e.entries) \in SUBSET Server
        BY <1>q1016, <1>q1007 DEF HRInv
      <4>. USE <4>d
      <4>1. CASE l = i /\ k = n
        <5>1. HRAcks(l, k)' = {}
          <6>1. \A v \in Server : matchIndex[i][v] <= Len(log[i]) BY DEF HRInv, HRInvLeader, HRLdrB
          <6>2. \A v \in Server : matchIndex'[i][v] < n
            BY <6>1 DEF AHAppPre, HRTypeOK
          <6>3. \A m \in DOMAIN messages :
                  (m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.mterm = t /\ m.msuccess = TRUE)
                     => m.mmatchIndex <= Len(log[i])
            BY DEF HRInv, HRInvLeader, HRLdrC
          <6>4. \A m \in DOMAIN messages : m.mtype = AppendEntriesResponse => m.mmatchIndex \in Nat
            BY <1>q1008 DEF HRMsgAEResp
          <6>5. messages' = messages /\ currentTerm' = currentTerm BY DEF AHAppPre
          <6>6. \A v \in Server : matchIndex'[i][v] \in Nat BY DEF HRTypeOK
          <6>. QED BY <6>2, <6>3, <6>4, <6>5, <6>6, <4>1 DEF HRAcks
        <5>. USE <5>1
        <5>2. HRAckLog(l, k)' /\ HRVoteLog(l, k)' BY DEF HRAckLog, HRVoteLog
        <5>3. HRElecAck(l, k)'
          <6>. SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l], ~HRHasK(e.entries, log'[l], k)
               PROVE \E Q \in SUBSET HRCfgOf(e.entries) :
                         /\ IsQuorum(Q, HRCfgOf(e.entries))
                         /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
            BY DEF HRElecAck
          <6>1. e \in electionHistory /\ e.term > t BY <4>1 DEF AHAppPre
          <6>. USE <6>1
          <6>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
                   IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
            BY DEF HRInv, HRInvElectQ, HRElectOK
          <6>. USE <6>2
          <6>3. \A v \in Q : currentTerm[v] >= e.term
            BY <1>q1016 DEF HRLocked, HRInv, HRTypeOK
          <6>4. e.term \in Nat BY <1>q1016 DEF HRInv
          <6>5. \A v \in Q : currentTerm'[v] > currentTerm'[l]
            <7>. SUFFICES ASSUME NEW v \in Q PROVE currentTerm'[v] > currentTerm'[l] OBVIOUS
            <7>1. v \in Server OBVIOUS
            <7>. USE <7>1
            <7>2. currentTerm[v] \in Nat /\ currentTerm'[v] = currentTerm[v] BY DEF HRTypeOK
            <7>3. currentTerm'[l] = t BY <4>1
            <7>. QED BY <7>2, <7>3, <6>3, <6>4
          <6>. QED BY <6>5
        <5>. QED BY <5>2, <5>3
      <4>2. CASE ~(l = i /\ k = n)
        <5>0. k \in 1..Len(log[l]) /\ \A j \in 1..k : log'[l][j] = log[l][j]
          <6>1. CASE l = i BY <6>1, <4>2
          <6>2. CASE l # i BY <6>2
          <6>. QED BY <6>1, <6>2
        <5>. USE <5>0
        <5>1. HRTermEntry(l, k) BY DEF HRTermEntry
        <5>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY <5>1 DEF HRInv, HRInvAck
        <5>. USE <5>2
        <5>3. HRAcks(l, k)' \subseteq HRAcks(l, k) BY DEF HRAcks, AHAppPre, HRTypeOK
        <5>. USE <5>3
        <5>4. \A L : HRHasK(L, log'[l], k) <=> HRHasK(L, log[l], k) BY DEF HRHasK
        <5>. USE <5>4
        <5>5. \A v \in Server : HRHasK(log[v], log[l], k) => HRHasK(log'[v], log'[l], k)
          BY DEF HRHasK
        <5>6. HRAckLog(l, k)'
          BY <5>5 DEF HRAckLog, HRAcks, AHAppPre
        <5>7. HRVoteLog(l, k)'
          <6>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                               NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
               PROVE \/ HRHasK(log'[c], log'[l], k)
                     \/ \E e \in electionHistory' :
                           currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
            BY DEF HRVoteLog
          <6>1. c # i /\ log'[c] = log[c] /\ state[c] = Candidate BY <4>b
          <6>2. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
          <6>. USE <6>2
          <6>3. HRVF(v, currentTerm[c], c) BY <4>c DEF HRTypeOK
          <6>. QED BY <6>1, <6>3 DEF HRVoteLog
        <5>8. HRElecAck(l, k)'
          BY DEF HRElecAck, HRTypeOK
        <5>. QED BY <5>6, <5>7, <5>8
      <4>. QED BY <4>1, <4>2
    <3>. QED BY <3>10, <3>11, <3>12, <3>13, <3>14, <3>15, <3>16, <3>17, <3>18, <3>19, <3>20, <3>22, <3>23, <3>24
  <2>q114.
                      ASSUME GivenInvariant, NEW m \in DOMAIN messages, AHRVPre(m.mdest, m), AHCanGrant(m.mdest, m),
                             NEW l \in Server, NEW k \in 1..Len(log[l]), HRTermEntry(l, k),
                             HRHasK(log[m.mdest], log[l], k),
                             state[m.msource] = Candidate, m.mterm = currentTerm[m.msource]
    PROVE \/ HRHasK(log[m.msource], log[l], k)
          \/ \E e \in electionHistory : currentTerm[l] < e.term /\ e.term <= currentTerm[m.msource]
                                        /\ ~HRHasK(e.entries, log[l], k)
    <3>. USE <2>q114
    <3>. USE DEF GivenInvariant, HRInv
    <3>. DEFINE c == m.msource
    <3>. DEFINE i == m.mdest
    <3>0. c \in Server /\ i \in Server /\ log[c] \in Seq(HREntry) /\ log[i] \in Seq(HREntry) /\ log[l] \in Seq(HREntry)
      BY <1>q1008 DEF HRTypeOK
    <3>. USE <3>0
    <3>1. m.mlastLogTerm = HRLastTerm(log[c]) /\ m.mlastLogIndex = Len(log[c])
      BY DEF AHRVPre, HRInvMsgTerm, HRMsgTermOK
    <3>2. LogUpToDate(HRLastTerm(log[c]), Len(log[c]), HRLastTerm(log[i]), Len(log[i]))
      BY <3>1 DEF AHCanGrant, LastLogTerm, LastLogIndex, HRLastTerm
    <3>3. log[c] \in HRLogs /\ log[i] \in HRLogs BY DEF HRLogs
    <3>4. k \in 1..Len(log[i]) /\ \A j \in 1..k : log[i][j] = log[l][j] BY DEF HRHasK
    <3>. USE <3>4
    <3>5. \/ HRHasK(log[c], log[i], k)
          \/ \E e \in electionHistory : log[i][k].term < e.term /\ e.term <= HRLastTerm(log[c])
                                        /\ ~HRHasK(e.entries, log[i], k)
      BY <3>2, <3>3, <2>q123
    <3>6. log[i][k].term = currentTerm[l] BY DEF HRTermEntry
    <3>7. HRLastTerm(log[c]) <= currentTerm[c]
      <4>1. \A j \in 1..Len(log[c]) : log[c][j].term < currentTerm[c] BY DEF HRInvTermBnd
      <4>. QED BY <4>1 DEF HRLastTerm, HRTypeOK
    <3>8. \A e \in electionHistory : HRHasK(e.entries, log[i], k) <=> HRHasK(e.entries, log[l], k)
      BY DEF HRHasK
    <3>9. HRHasK(log[c], log[i], k) => HRHasK(log[c], log[l], k) BY DEF HRHasK
    <3>10. \A e \in electionHistory : e.term \in Nat BY <1>q1016
    <3>11. HRLastTerm(log[c]) \in Nat /\ currentTerm[c] \in Nat /\ currentTerm[l] \in Nat
      BY <2>q129 DEF HRTypeOK
    <3>. QED BY <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11
  <2>q113.
                        ASSUME GivenInvariant, NEW m \in DOMAIN messages, AHRVPre(m.mdest, m), AHCanGrant(m.mdest, m),
                               NEW a \in HRACH, HRPre(a.entries, log[m.mdest]),
                               state[m.msource] = Candidate, m.mterm = currentTerm[m.msource]
    PROVE HRPre(a.entries, log[m.msource])
    <3>. USE <2>q113
    <3>q60.
                           ASSUME GivenInvariant, NEW L1 \in HRLogs, NEW L2 \in HRLogs, NEW aq60 \in HRACH,
           HRPre(aq60.entries, L1),
           LogUpToDate(HRLastTerm(L2), Len(L2), HRLastTerm(L1), Len(L1))
      PROVE HRPre(aq60.entries, L2)
      <4>. USE <3>q60
      <4>0. L1 \in Seq(HREntry) /\ L2 \in Seq(HREntry) /\ HRInvLC /\ HRInvHist
        BY <1>q1017 DEF GivenInvariant, HRInv
      <4>. USE <4>0
      <4>1. /\ aq60.entries \in Seq(HREntry) /\ Len(aq60.entries) \in Nat \ {0}
            /\ aq60.entries[Len(aq60.entries)].term = aq60.term
        BY <1>q1022
      <4>. USE <4>1
      <4>. DEFINE k == Len(aq60.entries)
      <4>2. k \in 1..Len(L1) /\ \A j \in 1..k : L1[j] = aq60.entries[j] BY DEF HRPre
      <4>. USE <4>2
      <4>3. \/ HRHasK(L2, L1, k)
            \/ \E e \in electionHistory : L1[k].term < e.term /\ e.term <= HRLastTerm(L2)
                                          /\ ~HRHasK(e.entries, L1, k)
        BY <2>q123
      <4>4. ASSUME NEW e \in electionHistory, aq60.term < e.term PROVE HRHasK(e.entries, L1, k)
        <5>. USE <4>4
        <5>1. HRPre(aq60.entries, e.entries) BY <4>4 DEF HRInvLC
        <5>2. e.entries \in Seq(HREntry) BY <1>q1016
        <5>. QED BY <5>1, <5>2 DEF HRPre, HRHasK
      <4>5. L1[k].term = aq60.term OBVIOUS
      <4>. QED BY <4>3, <4>4, <4>5 DEF HRHasK, HRPre
    <3>. USE DEF GivenInvariant, HRInv
    <3>0. m.msource \in Server /\ m.mdest \in Server BY <1>q1008
    <3>. USE <3>0
    <3>1. m.mlastLogTerm = HRLastTerm(log[m.msource]) /\ m.mlastLogIndex = Len(log[m.msource])
      BY DEF AHRVPre, HRInvMsgTerm, HRMsgTermOK
    <3>2. LogUpToDate(HRLastTerm(log[m.msource]), Len(log[m.msource]),
                      HRLastTerm(log[m.mdest]), Len(log[m.mdest]))
      BY <3>1 DEF AHCanGrant, LastLogTerm, LastLogIndex, HRLastTerm
    <3>3. log[m.msource] \in HRLogs /\ log[m.mdest] \in HRLogs BY <3>0 DEF HRLogs
    <3>. QED BY <3>2, <3>3, <3>q60
  <2>q112.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, state[i] = Leader, NEW M,
       M.mtype = AppendEntriesRequest, M.msource = i, M.mterm = currentTerm[i], M.mdest # i,
       M.mprevLogIndex \in Nat, M.mentries \in Seq(HREntry),
       DOMAIN messages' = DOMAIN messages \cup {M},
       UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                   latestConfig, committedConfigIndex, latestConfigIndex, persistedTerm, persistedVoteTerm,
                   persistedVotedFor, pendingVote>>,
       \A e \in electionHistory : (e.server = i /\ e.term = currentTerm[i]) => HRMsgRec(M, e),
       \A j \in 1..Len(M.mentries) : HRInPE(M.mprevLogIndex + j, M.mentries[j]),
       M.mprevLogIndex + Len(M.mentries) <= Len(log[i])
    PROVE HRInv'
    <3>. USE <2>q112
    <3>. USE DEF GivenInvariant
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK
    <3>. USE <3>1
    <3>2. HRAE' = HRAE \cup {M} BY DEF HRAE
    <3>. USE <3>2
    <3>3. HRLogs' = HRLogs BY <1>q1026
    <3>4. AHInPESub BY <3>3 DEF AHInPESub, HRInPE
    <3>. USE <3>4
    <3>5. AHVFSub /\ AHVFSentSub
      <4>1. \A m \in {M} : ~(m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE) BY <1>q1005
      <4>. QED BY <4>1, <1>q1031
    <3>. USE <3>5
    <3>6. AHAcksSub
      <4>1. \A m \in {M} : ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE) BY <1>q1005
      <4>. QED BY <4>1, <1>q1032
    <3>7. HRMsgTermOK(M)' BY <1>q1005 DEF HRMsgTermOK, HRTypeOK
    <3>8. AHNewMsgOK BY <3>7, <1>q1005 DEF AHNewMsgOK
    <3>9. AHStdFrame
      BY <3>8, <1>q1005 DEF AHStdFrame, AHStdFrame0, AHTermMono, AHCandStable, AHLockStable, AHPendStable, AHLeaderStable, AHElTermStable, HRTypeOK
    <3>. USE <3>9
    <3>10. AHLeaderStable2 BY DEF AHLeaderStable2
    <3>11. HRInvLeader' /\ HRInvAck' BY <3>10, <3>6, <1>q1057
    <3>12. HRInvTerm' BY DEF HRInv, HRInvTerm, HRTermOK
    <3>13. HRInvCfgS' BY <1>q1054 DEF HRInv
    <3>14. PICK ei \in electionHistory : ei.server = i /\ ei.term = currentTerm[i]
      BY DEF HRInv, HRInvLeader, HRLdrA
    <3>. USE <3>14
    <3>15. HRInvMsgOK'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>1
      <4>2. HRMsgOK(M)' BY DEF HRMsgOK, HRMsgRec, HRImplTerm
      <4>3. \A m \in HRAE : HRMsgOK(m)' BY <1>q1036 DEF HRInv
      <4>. QED BY <4>2, <4>3 DEF HRInvMsgOK
    <3>16. HRInvLRef'
      <4>. SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
        BY DEF HRInvLRef
      <4>1. HRLRefOK(e) BY DEF HRInv, HRInvLRef
      <4>. USE <4>1
      <4>2. \A m \in HRAE' : m.mterm = e.term => m.mprevLogIndex + Len(m.mentries) <= Len(log'[e.server])
        <5>. SUFFICES ASSUME NEW m \in HRAE', m.mterm = e.term
             PROVE m.mprevLogIndex + Len(m.mentries) <= Len(log'[e.server]) OBVIOUS
        <5>1. CASE m \in HRAE BY <5>1 DEF HRLRefOK
        <5>2. CASE m = M
          <6>1. e = ei BY <5>2 DEF HRInv, HRInvElectU
          <6>. QED BY <6>1, <5>2
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>2 DEF HRLRefOK, AHInPESub
    <3>17. HRInvVote' BY <1>q1059
    <3>. QED BY <3>11, <3>12, <3>13, <3>15, <3>16, <3>17, <1>q1056 DEF HRInv
  <2>q111.
                        ASSUME GivenInvariant, NEW l \in Server, NEW el \in electionHistory,
                               el.server = l, el.term = currentTerm[l]
    PROVE /\ HRPre(el.entries, log[l])
          /\ \A k \in 1..Len(log[l]) : log[l][k].term = HRImplTerm(el, currentTerm[l], k)
          /\ \A k \in 1..Len(log[l]) : k <= Len(el.entries) => log[l][k] = el.entries[k]
    <3>. USE <2>q111
    <3>. USE DEF GivenInvariant, HRInv
    <3>1. HRLRefOK(el) BY DEF HRInvLRef
    <3>2. el.entries \in Seq(HREntry) /\ log[l] \in Seq(HREntry) BY <1>q1016 DEF HRTypeOK
    <3>. QED BY <3>1, <3>2 DEF HRLRefOK, HRImplTerm, HRPre
  <2>q110.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, NEW T2 \in Nat,
       T2 >= currentTerm[i],
       currentTerm' = [currentTerm EXCEPT ![i] = T2],
       state' = [state EXCEPT ![i] = Follower],
       votedFor' = IF T2 > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor,
       persistedTerm' = IF T2 > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = T2] ELSE persistedTerm,
       UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted, latestConfig,
                   committedConfigIndex, latestConfigIndex, persistedVoteTerm, persistedVotedFor, pendingVote>>,
       NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N, AHRespOK(N)
    PROVE HRInv'
    <3>. USE <2>q110
    <3>. USE DEF GivenInvariant
    <3>0. currentTerm[i] \in Nat BY DEF HRTypeOK
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125, <1>q1005 DEF HRTypeOK
    <3>. USE <3>1
    <3>2. \A r \in N : ~(r.mtype = RequestVoteResponse /\ r.mvoteGranted = TRUE)
                       /\ r.mtype # AppendEntriesRequest
                       /\ ~(r.mtype = AppendEntriesResponse /\ r.msuccess = TRUE)
      BY <1>q1005 DEF AHRespOK
    <3>. USE <3>2
    <3>3. AHVFSub /\ AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        BY DEF HRTypeOK
      <4>. QED BY <4>1, <1>q1031
    <3>. USE <3>3
    <3>4. HRAE' \subseteq HRAE BY <1>q1028
    <3>. USE <3>4
    <3>5. AHAcksSub
      <4>1. \A l \in Server : state'[l] = Leader => (matchIndex'[l] = matchIndex[l] /\ currentTerm'[l] = currentTerm[l])
        BY <1>q1005 DEF HRTypeOK
      <4>. QED BY <4>1, <1>q1032
    <3>6. AHTermMono BY DEF AHTermMono, HRTypeOK
    <3>7. AHCandStable BY <1>q1005 DEF AHCandStable, HRTypeOK
    <3>8. AHLockStable BY DEF AHLockStable, HRTypeOK
    <3>9. AHPendStable BY DEF AHPendStable
    <3>10. AHLeaderStable BY <1>q1005 DEF AHLeaderStable, HRTypeOK
    <3>10a. AHLeaderStable2 BY <1>q1005 DEF AHLeaderStable2, HRTypeOK
    <3>11. AHNewMsgOK BY DEF AHNewMsgOK, AHRespOK
    <3>12. AHElTermStable
      <4>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
           PROVE currentTerm[e.server] = e.term BY DEF AHElTermStable
      <4>1. e.server \in Server /\ e.term \in Nat /\ e.term <= currentTerm[e.server]
        BY <1>q1016 DEF HRInv, HRInvElectQ, HRElectOK
      <4>. QED BY <4>1 DEF HRTypeOK
    <3>12a. AHInPESub BY <1>q1026, <1>q1029
    <3>13. AHStdFrame BY <3>12a, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12 DEF AHStdFrame, AHStdFrame0
    <3>. USE <3>13
    <3>13a. HRInvLeader' /\ HRInvAck' BY <3>10a, <3>5, <1>q1057
    <3>13b. HRInvMsgOK' /\ HRInvLRef' BY <1>q1058 DEF AHStdFrame
    <3>14. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. USE <4>1
      <4>2. CASE s # i BY <4>2 DEF HRTermOK, HRTypeOK
      <4>3. CASE s = i
        <5>1. pendingVote[i] # Nil => pendingVote[i] \in HRPending BY DEF HRTypeOK
        <5>2. persistedVoteTerm[i] \in Nat /\ persistedTerm[i] \in Nat BY DEF HRTypeOK
        <5>. QED BY <4>3, <5>1, <5>2, <1>q1005 DEF HRTermOK, HRTypeOK, HRPending
      <4>. QED BY <4>2, <4>3
    <3>15. HRInvCfgS' BY <1>q1054 DEF HRInv
    <3>13c. HRInvVote' BY <1>q1059
    <3>. QED BY <3>13a, <3>13b, <3>13c, <3>14, <3>15, <1>q1056 DEF HRInv
  <2>q109.
                      ASSUME GivenInvariant, HRTypeOK', RecordEvents,
       UNCHANGED <<currentTerm, votedFor, log, commitIndex, nextIndex, matchIndex, votesGranted, latestConfig,
                   committedConfigIndex, latestConfigIndex, persistedTerm, persistedVoteTerm,
                   persistedVotedFor, pendingVote>>,
       \A s \in Server : state'[s] = state[s] \/ state'[s] = Follower,
       NEW N, DOMAIN messages' \subseteq DOMAIN messages \cup N, AHRespOK(N)
    PROVE HRInv'
    <3>. USE <2>q109
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125, <1>q1005 DEF HRTypeOK, GivenInvariant
    <3>. QED BY <3>1, <1>q1060
  <2>q108.
                         ASSUME GivenInvariant, HRTypeOK', AHStdFrame0, AHLeaderStable2
    PROVE HRInvLeader'
    <3>. USE <2>q108
    <3>. USE DEF GivenInvariant, HRInv, AHStdFrame0
    <3>1. \A m \in DOMAIN messages' : m \in DOMAIN messages \/ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
      BY DEF AHNewMsgOK
    <3>2. \A s \in Server : state'[s] = Leader =>
             /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
             /\ nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]
             /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
      BY DEF AHLeaderStable, AHLeaderStable2
    <3>. QED BY <3>1, <3>2, <1>q1048
  <2>q107.
                        ASSUME GivenInvariant, NEW i \in Server, state[i] = Candidate,
         NEW Q \in SUBSET latestConfig[i], IsQuorum(Q, latestConfig[i]),
         \A v \in Q : HRVF(v, currentTerm[i], i),
         NEW a0 \in HRACH, a0.term < currentTerm[i]
    PROVE HRPre(a0.entries, log[i])
    <3>. USE <2>q107
    <3>q62.
                      ASSUME NEW X, X # {}, \A x \in X : Len(x.entries) \in Nat
      PROVE \E x \in X : \A y \in X : Len(x.entries) <= Len(y.entries)
      <4>. USE <3>q62
      <4>. DEFINE S == {Len(x.entries) : x \in X}
      <4>1. S \in SUBSET Nat /\ S # {} OBVIOUS
      <4>2. PICK m \in S : \A s \in S : m <= s BY <4>1, <1>q1001
      <4>. QED BY <4>2
    <3>. USE DEF GivenInvariant, HRInv
    <3>. DEFINE T == currentTerm[i]
    <3>. DEFINE Bad == {x \in HRACH : x.term < T /\ ~HRPre(x.entries, log[i])}
    <3>. SUFFICES ASSUME Bad # {} PROVE FALSE OBVIOUS
    <3>0. /\ log[i] \in HRLogs /\ log[i] \in Seq(HREntry) /\ T \in Nat
          /\ latestConfig[i] = HRCfgOf(log[i]) /\ latestConfig[i] \in SUBSET Server
      BY DEF HRLogs, HRTypeOK, HRInvCfgS
    <3>. USE <3>0
    <3>1. PICK a \in Bad : \A x \in Bad : Len(a.entries) <= Len(x.entries)
      <4>1. \A x \in Bad : Len(x.entries) \in Nat BY <1>q1022
      <4>. QED BY <4>1, <3>q62
    <3>. USE <3>1
    <3>2. /\ a \in HRACH /\ a.term < T /\ ~HRPre(a.entries, log[i])
          /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ a.term \in Nat
          /\ Len(a.entries) \in Nat \ {0} /\ a.entries[Len(a.entries)].term = a.term
      BY <1>q1022
    <3>. USE <3>2
    <3>3. \A x \in HRACH : Len(x.entries) < Len(a.entries) => HRPre(x.entries, log[i])
      <4>. SUFFICES ASSUME NEW x \in HRACH, Len(x.entries) < Len(a.entries), ~HRPre(x.entries, log[i])
           PROVE FALSE OBVIOUS
      <4>1. /\ x.entries \in Seq(HREntry) /\ Len(x.entries) \in Nat \ {0}
            /\ x.entries[Len(x.entries)].term = x.term
        BY <1>q1022
      <4>. USE <4>1
      <4>2. HRPre(x.entries, a.entries) BY <1>q1024
      <4>3. x.term <= a.term
        <5>1. a.entries[Len(x.entries)] = x.entries[Len(x.entries)] BY <4>2 DEF HRPre
        <5>2. a.entries[Len(x.entries)].term <= a.entries[Len(a.entries)].term
          BY <2>q133
        <5>. QED BY <5>1, <5>2
      <4>3a. x.term \in Nat BY <1>q1022
      <4>4. x \in Bad BY <4>3, <4>3a
      <4>. QED BY <4>4
    <3>4. \A x \in HRACH : HRPre(x.entries, log[i]) => Len(x.entries) < Len(a.entries)
      <4>. SUFFICES ASSUME NEW x \in HRACH, HRPre(x.entries, log[i])
           PROVE Len(x.entries) < Len(a.entries) OBVIOUS
      <4>1. x.entries \in Seq(HREntry) /\ Len(x.entries) \in Nat BY <1>q1022
      <4>. USE <4>1
      <4>2. ASSUME Len(x.entries) >= Len(a.entries) PROVE FALSE
        <5>. USE <4>2
        <5>1. HRPre(a.entries, x.entries) BY <4>2, <1>q1024
        <5>2. HRPre(a.entries, log[i]) BY <5>1, <1>q1018
        <5>. QED BY <5>2
      <4>. QED BY <4>2
    <3>. USE <3>4
    <3>5. PICK Qa \in SUBSET Server, Ca \in SUBSET Server :
             /\ Qa \subseteq Ca /\ IsQuorum(Qa, Ca)
             /\ HRCommitCfgOK(a, Ca)
             /\ \A v \in Qa : HRHolderOK(v, a)
      BY DEF HRInvHolder
    <3>. USE <3>5
    <3>6. AHCfgRel(HRCfgOf(log[i]), Ca)
      <4>. DEFINE B == {b \in HRACH : Len(b.entries) < Len(a.entries)}
      <4>1. CASE B = {}
        <5>1. \A x \in HRACH : ~(HRPre(x.entries, log[i]) /\ Len(x.entries) < Len(log[i]))
          BY <4>1
        <5>2. HRCfgOf(log[i]) = Server BY <5>1, <2>q121
        <5>3. \A x \in HRACH : ~(HRPre(x.entries, a.entries) /\ Len(x.entries) < Len(a.entries))
          BY <4>1
        <5>4. HRCfgOf(a.entries) = Server BY <5>3, <2>q121
        <5>5. Ca = HRCfgOf(a.entries)
          <6>1. ~HRCaseB(a, Ca) BY <4>1 DEF HRCaseB
          <6>. QED BY <6>1 DEF HRCommitCfgOK
        <5>. QED BY <5>2, <5>4, <5>5 DEF AHCfgRel
      <4>2. CASE B # {}
        <5>1. PICK b \in B : \A y \in B : Len(y.entries) <= Len(b.entries)
          <6>1. \A y \in B : Len(y.entries) \in Nat BY <1>q1022
          <6>. USE <6>1
          <6>2. \A y \in B : Len(y.entries) <= Len(a.entries) OBVIOUS
          <6>. QED BY <4>2, <6>2, <2>q124
        <5>. USE <5>1
        <5>2. /\ b \in HRACH /\ Len(b.entries) < Len(a.entries)
              /\ b.entries \in HRLogs /\ b.entries \in Seq(HREntry) /\ b.term \in Nat
              /\ Len(b.entries) \in Nat \ {0} /\ b.entries[Len(b.entries)].term = b.term
          BY <1>q1022
        <5>. USE <5>2
        <5>3. HRPre(b.entries, log[i]) BY <3>3
        <5>. USE <5>3
        <5>4. HRPre(b.entries, a.entries) BY <1>q1024
        <5>. USE <5>4
        <5>5. \A x \in HRACH : (HRPre(x.entries, log[i]) /\ Len(x.entries) < Len(log[i]))
                                  => Len(x.entries) <= Len(b.entries)
          BY <1>q1022
        <5>. USE <5>5
        <5>6. \A x \in HRACH : (HRPre(x.entries, a.entries) /\ Len(x.entries) < Len(a.entries))
                                  => Len(x.entries) <= Len(b.entries)
          BY <1>q1022
        <5>7. CASE Ca = HRCfgOf(a.entries)
          <6>1. AHCfgRel(HRCfgOf(log[i]), HRCfgOf(a.entries))
            BY <5>6, <2>q122
          <6>. QED BY <6>1, <5>7
        <5>8. CASE HRCaseB(a, Ca)
          <6>1. PICK a2 \in HRACH :
                  /\ a2.term = a.term
                  /\ HRPre(a2.entries, a.entries)
                  /\ Len(a2.entries) < Len(a.entries)
                  /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
                  /\ \E p \in Nat :
                       /\ Len(a.entries) < p
                       /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                             /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                             /\ r = p => (z.type = ConfigEntry /\ z.config = Ca)
                       /\ \A e \in electionHistory :
                             (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
            BY <5>8 DEF HRCaseB
          <6>. USE <6>1
          <6>2. HRAdj(HRCfgOf(a.entries), Ca) BY <5>8 DEF HRCaseB
          <6>3. PICK pB \in Nat :
                       /\ Len(a.entries) < pB
                       /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                             /\ (Len(a2.entries) < r /\ r < pB) => z.type # ConfigEntry
                             /\ r = pB => (z.type = ConfigEntry /\ z.config = Ca)
            OBVIOUS
          <6>. USE <6>3
          <6>4. /\ a2.entries \in Seq(HREntry) /\ Len(a2.entries) \in Nat \ {0}
                /\ a2.entries[Len(a2.entries)].term = a2.term
            BY <1>q1022
          <6>. USE <6>4
          <6>5. Len(a2.entries) <= Len(b.entries) OBVIOUS
          <6>. USE <6>5
          <6>6. b.term = a.term
            <7>1. a.entries[Len(a2.entries)] = a2.entries[Len(a2.entries)] BY DEF HRPre
            <7>2. a.entries[Len(b.entries)] = b.entries[Len(b.entries)] BY DEF HRPre
            <7>3. a.entries[Len(a2.entries)].term <= a.entries[Len(b.entries)].term
              BY <2>q133
            <7>4. a.entries[Len(b.entries)].term <= a.entries[Len(a.entries)].term
              BY <2>q133
            <7>. QED BY <7>1, <7>2, <7>3, <7>4
          <6>. USE <6>6
          <6>7. HRCfgOf(a.entries) = HRCfgOf(b.entries)
            <7>1. \A k \in (Len(b.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
              OBVIOUS
            <7>. QED BY <7>1, <2>q134
          <6>8. \/ /\ \A k \in (Len(b.entries)+1)..Len(log[i]) : log[i][k].type # ConfigEntry
                   /\ HRCfgOf(log[i]) = HRCfgOf(b.entries)
                \/ \E p \in (Len(b.entries)+1)..Len(log[i]) :
                     /\ log[i][p].type = ConfigEntry /\ log[i][p].term = b.term
                     /\ HRCfgOf(log[i]) = log[i][p].config
                     /\ HRAdj(HRCfgOf(b.entries), log[i][p].config)
                     /\ \A k \in (Len(b.entries)+1)..Len(log[i]) : k # p => log[i][k].type # ConfigEntry
                     /\ \E x \in HRACH : Len(x.entries) <= Len(b.entries) /\ AHNoCfgBetween(b.term, Len(x.entries), p)
            BY <2>q128
          <6>9. CASE HRCfgOf(log[i]) = HRCfgOf(b.entries)
            BY <6>9, <6>7, <6>2 DEF AHCfgRel
          <6>10. ASSUME NEW p \in (Len(b.entries)+1)..Len(log[i]),
                        log[i][p].type = ConfigEntry, log[i][p].term = b.term,
                        HRCfgOf(log[i]) = log[i][p].config,
                        \A k \in (Len(b.entries)+1)..Len(log[i]) : k # p => log[i][k].type # ConfigEntry
                 PROVE AHCfgRel(HRCfgOf(log[i]), Ca)
            <7>. USE <6>10
            <7>1. HRInPE(p, log[i][p]) BY DEF HRInPE
            <7>. USE <7>1
            <7>2. ~(p < pB) BY <6>10
            <7>3. CASE p = pB
              BY <7>3, <6>10 DEF AHCfgRel
            <7>4. CASE p > pB
              <8>1. pB \in (Len(b.entries)+1)..Len(log[i]) /\ pB \in 1..Len(log[i]) BY <7>4
              <8>. USE <8>1
              <8>2. log[i][pB].type # ConfigEntry BY <7>4, <6>10
              <8>3. CASE log[i][pB].term = a.term
                <9>1. HRInPE(pB, log[i][pB]) BY DEF HRInPE
                <9>. QED BY <9>1, <8>2, <8>3
              <8>4. CASE log[i][pB].term # a.term
                <9>1. HREPAt(log[i], p) BY <1>q1019
                <9>2. PICK e \in electionHistory : /\ e.term = log[i][p].term /\ Len(e.entries) < p
                                                   /\ \A j \in (Len(e.entries)+1)..p : log[i][j].term = log[i][p].term
                  BY <9>1 DEF HREPAt
                <9>. USE <9>2
                <9>3. e.entries \in Seq(HREntry) BY <1>q1016
                <9>. USE <9>3
                <9>4. pB <= Len(e.entries) BY <8>4, <6>10, <7>4
                <9>5. HREPAt(a.entries, Len(a.entries)) BY <1>q1019
                <9>6. PICK e2 \in electionHistory : e2.term = a.term /\ Len(e2.entries) < Len(a.entries)
                  BY <9>5 DEF HREPAt
                <9>. USE <9>6
                <9>7. e = e2 BY <6>10 DEF HRInvElectU
                <9>. QED BY <9>4, <9>7
              <8>. QED BY <8>3, <8>4
            <7>. QED BY <7>2, <7>3, <7>4
          <6>. QED BY <6>8, <6>9, <6>10
        <5>. QED BY <5>7, <5>8 DEF HRCommitCfgOK
      <4>. QED BY <4>1, <4>2
    <3>7. Q \cap Qa # {} BY <3>6, <2>q120 DEF AHCfgRel
    <3>8. PICK v \in Q \cap Qa : TRUE BY <3>7
    <3>. USE <3>8
    <3>9. HRHolderOK(v, a) OBVIOUS
    <3>10. HRPre(a.entries, log[i]) BY <3>9 DEF HRHolderOK
    <3>. QED BY <3>10
  <2>q101.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW l \in Server, AHX_Adv(l)
    PROVE HRInv'
    <3>. USE <2>q101
    <3>q64.
                         ASSUME GivenInvariant, NEW lq64 \in Server, state[lq64] = Leader,
           NEW n \in 1..Len(log[lq64]), log[lq64][n].term = currentTerm[lq64],
           IsQuorum(AHAgree(lq64, n) \cap latestConfig[lq64], latestConfig[lq64]),
           NEW e0 \in electionHistory, e0.term > currentTerm[lq64]
      PROVE HRHasK(e0.entries, log[lq64], n)
      <4>. USE <3>q64
      <4>q63.
                         ASSUME NEW X, X # {}, \A x \in X : x.term \in Nat
        PROVE \E x \in X : \A y \in X : x.term <= y.term
        <5>. USE <4>q63
        <5>. DEFINE S == {x.term : x \in X}
        <5>1. S \in SUBSET Nat /\ S # {} OBVIOUS
        <5>2. PICK m \in S : \A s \in S : m <= s BY <5>1, <1>q1001
        <5>. QED BY <5>2
      <4>q61.
                              ASSUME GivenInvariant, NEW s \in Server, NEW es \in electionHistory,
             es.server = s, es.term = currentTerm[s], NEW a \in HRACH, a.term <= currentTerm[s]
        PROVE HRPre(a.entries, log[s])
        <5>. USE <4>q61
        <5>0. /\ HRInvLRef /\ HRInvLC /\ HRInvHist /\ HRInvElectU /\ HRTypeOK /\ HRInvEP /\ HRInvTU
          BY DEF GivenInvariant, HRInv
        <5>. USE <5>0
        <5>1. HRLRefOK(es) BY DEF HRInvLRef
        <5>. USE <5>1
        <5>2. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
          BY <1>q1022
        <5>. USE <5>2
        <5>3. log[s] \in HRLogs /\ log[s] \in Seq(HREntry) /\ currentTerm[s] \in Nat BY DEF HRLogs, HRTypeOK
        <5>. USE <5>3
        <5>4. es.entries \in Seq(HREntry) BY <1>q1016
        <5>. USE <5>4
        <5>5. CASE a.term < currentTerm[s]
          <6>1. HRPre(a.entries, es.entries) BY <5>5 DEF HRInvLC
          <6>2. HRPre(es.entries, log[s]) BY DEF HRLRefOK
          <6>. QED BY <6>1, <6>2, <1>q1018
        <5>6. CASE a.term = currentTerm[s]
          <6>1. HREPAt(a.entries, Len(a.entries)) BY <1>q1019
          <6>2. PICK e \in electionHistory : e.term = a.term /\ Len(e.entries) < Len(a.entries)
            BY <6>1 DEF HREPAt
          <6>. USE <6>2
          <6>3. e = es BY <5>6 DEF HRInvElectU
          <6>4. HRInPE(Len(a.entries), a.entries[Len(a.entries)]) BY DEF HRInPE
          <6>5. Len(a.entries) <= Len(log[s]) BY <6>4, <5>6 DEF HRLRefOK
          <6>. USE <6>5
          <6>6. Len(a.entries) \in (Len(es.entries)+1)..Len(log[s]) BY <6>3
          <6>7. log[s][Len(a.entries)].term = es.term BY <6>6 DEF HRLRefOK
          <6>8. \A j \in 1..Len(a.entries) : a.entries[j] = log[s][j]
            BY <6>7, <5>6, <1>q1021
          <6>. QED BY <6>8 DEF HRPre
        <5>. QED BY <5>5, <5>6
      <4>. USE DEF GivenInvariant, HRInv
      <4>. DEFINE tl == currentTerm[lq64]
      <4>. DEFINE Bad == {e \in electionHistory : e.term > tl /\ ~HRHasK(e.entries, log[lq64], n)}
      <4>. SUFFICES ASSUME Bad # {} PROVE FALSE OBVIOUS
      <4>0. /\ log[lq64] \in HRLogs /\ log[lq64] \in Seq(HREntry) /\ tl \in Nat
            /\ latestConfig[lq64] = HRCfgOf(log[lq64]) /\ latestConfig[lq64] \in SUBSET Server
        BY DEF HRLogs, HRTypeOK, HRInvCfgS
      <4>. USE <4>0
      <4>1. PICK e \in Bad : \A x \in Bad : e.term <= x.term
        <5>1. \A x \in Bad : x.term \in Nat BY <1>q1016
        <5>. QED BY <5>1, <4>q63
      <4>. USE <4>1
      <4>2. /\ e \in electionHistory /\ e.term > tl /\ ~HRHasK(e.entries, log[lq64], n)
            /\ e.entries \in HRLogs /\ e.entries \in Seq(HREntry) /\ e.term \in Nat
        BY <1>q1023
      <4>. USE <4>2
      <4>3. HRElecAck(lq64, n) BY DEF HRInvAck, HRTermEntry
      <4>4. PICK Qe \in SUBSET HRCfgOf(e.entries) :
              /\ IsQuorum(Qe, HRCfgOf(e.entries))
              /\ \A v \in Qe : currentTerm[v] > tl /\ v \notin HRAcks(lq64, n)
        <5>1. ~\E e2 \in electionHistory : tl < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[lq64], n)
          BY <1>q1016
        <5>. QED BY <5>1, <4>3 DEF HRElecAck
      <4>. USE <4>4
      <4>5. PICK el \in electionHistory : el.server = lq64 /\ el.term = tl BY DEF HRInvLeader, HRLdrA
      <4>6. \A x \in HRACH : HRPre(x.entries, e.entries) /\ Len(x.entries) < Len(e.entries) => x.term <= tl
        <5>. SUFFICES ASSUME NEW x \in HRACH, HRPre(x.entries, e.entries), Len(x.entries) < Len(e.entries)
             PROVE x.term <= tl OBVIOUS
        <5>0. x.term \in Nat BY <1>q1022
        <5>. SUFFICES ASSUME x.term > tl PROVE FALSE BY <5>0
        <5>1. /\ x.entries \in HRLogs /\ x.entries \in Seq(HREntry) /\ Len(x.entries) \in Nat \ {0}
              /\ x.entries[Len(x.entries)].term = x.term /\ x.term \in Nat
          BY <1>q1022
        <5>. USE <5>1
        <5>2. HREPAt(x.entries, Len(x.entries)) BY <1>q1019
        <5>3. PICK ex \in electionHistory : ex.term = x.term /\ HRPre(ex.entries, x.entries)
          BY <5>2 DEF HREPAt
        <5>. USE <5>3
        <5>4. x.term < e.term
          <6>1. e.entries[Len(x.entries)] = x.entries[Len(x.entries)] BY DEF HRPre
          <6>. QED BY <6>1 DEF HRInvTermBnd
        <5>. USE <5>4
        <5>5. ex \notin Bad BY <1>q1016
        <5>6. HRHasK(ex.entries, log[lq64], n) BY <5>5
        <5>7. ex.entries \in Seq(HREntry) BY <1>q1016
        <5>8. HRHasK(e.entries, log[lq64], n) BY <5>6, <5>7 DEF HRHasK, HRPre
        <5>. QED BY <5>8
      <4>. USE <4>6
      <4>7. \A x \in HRACH : HRPre(x.entries, log[lq64]) => x.term <= tl
        <5>. SUFFICES ASSUME NEW x \in HRACH, HRPre(x.entries, log[lq64]) PROVE x.term <= tl OBVIOUS
        <5>1. /\ x.entries \in Seq(HREntry) /\ Len(x.entries) \in Nat \ {0}
              /\ x.entries[Len(x.entries)].term = x.term
          BY <1>q1022
        <5>. USE <5>1
        <5>2. log[lq64][Len(x.entries)] = x.entries[Len(x.entries)] BY DEF HRPre
        <5>. QED BY <5>2 DEF HRInvTermBnd, HRPre
      <4>. USE <4>7
      <4>8. AHCfgRel(HRCfgOf(log[lq64]), HRCfgOf(e.entries))
        <5>. DEFINE AS == {x \in HRACH : x.term <= tl}
        <5>1. CASE AS = {}
          <6>1. HRCfgOf(log[lq64]) = Server BY <5>1, <2>q121
          <6>2. HRCfgOf(e.entries) = Server BY <5>1, <2>q121
          <6>. QED BY <6>1, <6>2 DEF AHCfgRel
        <5>2. CASE AS # {}
          <6>1. \A x \in AS : HRPre(x.entries, log[lq64]) BY <4>5, <4>q61
          <6>. USE <6>1
          <6>2. PICK A \in AS : \A y \in AS : Len(y.entries) <= Len(A.entries)
            <7>1. \A y \in AS : Len(y.entries) \in Nat BY <1>q1022
            <7>. USE <7>1
            <7>2. \A y \in AS : Len(y.entries) <= Len(log[lq64]) BY <1>q1022 DEF HRPre
            <7>. QED BY <5>2, <7>2, <2>q124
          <6>. USE <6>2
          <6>3. HRPre(A.entries, log[lq64]) OBVIOUS
          <6>3a. A.term \in Nat BY <1>q1022
          <6>4. HRPre(A.entries, e.entries) BY <6>3a DEF HRInvLC
          <6>5. \A x \in HRACH : (HRPre(x.entries, log[lq64]) /\ Len(x.entries) < Len(log[lq64]))
                                    => Len(x.entries) <= Len(A.entries)
            OBVIOUS
          <6>6. \A x \in HRACH : (HRPre(x.entries, e.entries) /\ Len(x.entries) < Len(e.entries))
                                    => Len(x.entries) <= Len(A.entries)
            OBVIOUS
          <6>. QED BY <6>3, <6>4, <6>5, <6>6, <2>q122
        <5>. QED BY <5>1, <5>2
      <4>9. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1007
      <4>10. (AHAgree(lq64, n) \cap latestConfig[lq64]) \cap Qe # {}
        BY <4>8, <4>9, <2>q120 DEF AHCfgRel
      <4>11. PICK v \in (AHAgree(lq64, n) \cap latestConfig[lq64]) \cap Qe : TRUE BY <4>10
      <4>. USE <4>11
      <4>12. CASE v = lq64 BY <4>12
      <4>13. CASE v # lq64
        <5>1. matchIndex[lq64][v] >= n BY <4>13 DEF AHAgree
        <5>2. v \in HRAcks(lq64, n) BY <5>1 DEF HRAcks
        <5>. QED BY <5>2
      <4>. QED BY <4>12, <4>13
    <3>. USE DEF GivenInvariant
    <3>. DEFINE t == currentTerm[l]
    <3>. DEFINE n == SetMax(AHAgreeIdxs(l))
    <3>. DEFINE CN == [server |-> l, term |-> t, entries |-> SubSeq(log[l], 1, n)]
    <3>. DEFINE QA == AHAgree(l, n) \cap latestConfig[l]
    <3>0. /\ state[l] = Leader /\ t \in Nat /\ log[l] \in Seq(HREntry) /\ log[l] \in HRLogs
          /\ n \in (commitIndex[l]+1)..Len(log[l]) /\ log[l][n].term = t
          /\ IsQuorum(QA, latestConfig[l]) /\ commitIndex[l] \in Nat
          /\ latestConfig[l] = HRCfgOf(log[l]) /\ latestConfig[l] \in SUBSET Server
          /\ latestConfigIndex[l] = LastConfigIndex(log[l])
      BY <1>q1009 DEF AHX_Adv, HRTypeOK, HRLogs, HRInv, HRInvCfgS
    <3>. USE <3>0
    <3>1. /\ commitIndex' = [commitIndex EXCEPT ![l] = n]
          /\ \A s \in Server : state'[s] = state[s] \/ (s = l /\ state'[s] = Follower)
          /\ UNCHANGED <<currentTerm, votedFor, log, nextIndex, matchIndex, votesGranted, messages,
                         latestConfig, latestConfigIndex, persistedTerm, persistedVoteTerm, persistedVotedFor,
                         pendingVote>>
      BY DEF AHX_Adv, HRTypeOK
    <3>. USE <3>1
    <3>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory \cup {CN}
      <4>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {} BY <1>q1005
      <4>2. {s \in Server : commitIndex'[s] > commitIndex[s]} = {l} BY DEF HRTypeOK
      <4>3. currentTerm'[l] = t /\ log'[l] = log[l] /\ commitIndex'[l] = n BY DEF HRTypeOK
      <4>4. {[server |-> s, term |-> currentTerm'[s], entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {l}}
              = {CN}
        BY <4>3
      <4>5. {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] : s \in {}} = {} OBVIOUS
      <4>. QED BY ZenonT(30), SMTT("r30"), IsaT(60), <4>1, <4>2, <4>4, <4>5 DEF RecordEvents
    <3>. USE <3>2
    <3>3. /\ CN.entries \in Seq(HREntry) /\ Len(CN.entries) = n
          /\ \A q \in 1..n : CN.entries[q] = log[l][q]
          /\ HRPre(CN.entries, log[l]) /\ CN.entries[n].term = t
      BY DEF HRPre
    <3>. USE <3>3
    <3>4. HRAnchored(CN) /\ HRACH' = HRACH \cup {CN} BY DEF HRACH, HRAnchored
    <3>. USE <3>4
    <3>5. \A e \in electionHistory : e.term > t => HRHasK(e.entries, log[l], n)
      BY <3>q64
    <3>. USE <3>5
    <3>6. \A e \in electionHistory : e.term > t => HRPre(CN.entries, e.entries)
      BY <1>q1016 DEF HRHasK, HRPre, HRInv
    <3>7. PICK el \in electionHistory : el.server = l /\ el.term = t BY DEF HRInv, HRInvLeader, HRLdrA
    \* frame facts
    <3>. USE <3>7
    <3>8. HRLogs' \subseteq HRLogs \cup {CN.entries} BY DEF HRLogs
    <3>. USE <3>8
    <3>9. AHInPESub
      <4>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)' PROVE HRInPE(r, z) BY DEF AHInPESub
      <4>1. CASE \E L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z
        <5>1. PICK L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z BY <4>1
        <5>. USE <5>1
        <5>2. CASE L = CN.entries BY <5>2 DEF HRInPE
        <5>. QED BY <5>2 DEF HRInPE
      <4>. QED BY <4>1 DEF HRInPE, HRAE
    <3>. USE <3>9
    <3>10. AHTermMono /\ AHCandStable /\ AHLockStable /\ AHPendStable
      BY <1>q1005 DEF AHTermMono, AHCandStable, AHLockStable, AHPendStable, HRTypeOK
    <3>. USE <3>10
    <3>11. AHVFSub /\ AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        OBVIOUS
      <4>2. DOMAIN messages' \subseteq DOMAIN messages \cup {} OBVIOUS
      <4>. QED BY <4>1, <4>2, <1>q1031 DEF AHPendStable
    <3>. USE <3>11
    <3>12. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
              (currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
      OBVIOUS
    \* conjuncts
    <3>. USE <3>12
    <3>13. HRInvHist'
      <4>1. CN \in HRRec BY DEF HRRec
      <4>. QED BY <4>1 DEF HRInv, HRInvHist
    <3>14. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. QED BY <4>1, <1>q1005 DEF HRTermOK
    <3>15. HRInvMsgTerm' BY <1>q1049 DEF HRInv
    <3>16. HRInvVote' BY <1>q1046 DEF HRInv, AHPendStable
    <3>17. HRInvElectQ'
      <4>1. \A e \in electionHistory : (currentTerm'[e.server] = e.term /\ state'[e.server] = Candidate)
                                         => (currentTerm[e.server] = e.term /\ state[e.server] = Candidate)
        BY <1>q1005, <1>q1016 DEF HRInv
      <4>. QED BY <4>1, <1>q1047 DEF HRInv
    <3>18. HRInvElectU' BY <1>q1038 DEF HRInv
    <3>19. HRInvMsgOK'
      <4>1. HRAE' = HRAE BY DEF HRAE
      <4>. QED BY <4>1, <1>q1037 DEF HRInv
    <3>20. HRInvTU' BY <1>q1034 DEF HRInv
    <3>21. HRInvLRef'
      <4>1. HRAE' = HRAE BY DEF HRAE
      <4>. QED BY <4>1, <1>q1041 DEF HRInv
    <3>22. HRInvCfgE' BY <1>q1035 DEF HRInv
    <3>23. HRInvEP'
      <4>. SUFFICES ASSUME NEW L \in HRLogs', NEW k \in 1..Len(L) PROVE HREPAt(L, k)' BY DEF HRInvEP
      <4>0. \A e \in electionHistory : e.entries \in Seq(HREntry) BY <1>q1016 DEF HRInv
      <4>1. CASE L \in HRLogs BY <4>1 DEF HRInv, HRInvEP, HREPAt
      <4>2. CASE L = CN.entries
        <5>1. k \in 1..n BY <4>2
        <5>. USE <5>1
        <5>2. HREPAt(log[l], k) BY DEF HRInv, HRInvEP
        <5>3. HREPAt(CN.entries, k) BY <5>2, <4>0, <2>q126
        <5>. QED BY <5>3, <4>2 DEF HREPAt
      <4>. QED BY <4>1, <4>2
    <3>24. HRInvTermBnd'
      <4>1. \A q \in 1..n : CN.entries[q].term <= CN.term BY DEF HRInv, HRInvTermBnd
      <4>. QED BY <4>1 DEF HRInv, HRInvTermBnd, AHCandStable
    <3>25. HRInvCI'
      <4>. SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
           PROVE \E a \in HRACH' : /\ a.term <= currentTerm'[s]
                                   /\ Len(a.entries) = commitIndex'[s]
                                   /\ HRPre(a.entries, log'[s])
        BY DEF HRInvCI
      <4>1. CASE s = l
        <5>1. CN \in HRACH' OBVIOUS
        <5>2. commitIndex'[l] = n /\ currentTerm'[l] = t /\ log'[l] = log[l] BY DEF HRTypeOK
        <5>3. CN.term = t /\ Len(CN.entries) = n /\ HRPre(CN.entries, log[l]) OBVIOUS
        <5>. QED BY <5>1, <5>2, <5>3, <4>1
      <4>2. CASE s # l
        <5>0. commitIndex'[s] = commitIndex[s] /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
          BY <4>2 DEF HRTypeOK
        <5>. USE <5>0
        <5>1. PICK a \in HRACH : a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                                 /\ HRPre(a.entries, log[s])
          BY DEF HRInv, HRInvCI
        <5>. QED BY <5>1
      <4>. QED BY <4>1, <4>2
    <3>26. HRInvCRec'
      <4>1. \A c \in commitHistory' : \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
        BY DEF HRInv, HRInvCRec
      <4>2. \A c \in commitHistory' : c.term <= currentTerm'[c.server]
        BY DEF HRInv, HRInvCRec
      <4>. QED BY <4>1, <4>2 DEF HRInvCRec
    <3>27. HRInvLC' BY <3>6 DEF HRInv, HRInvLC
    <3>28. HRInvCEP' BY DEF HRInv, HRInvCEP
    <3>29. HRInvCfgS' BY DEF HRInv, HRInvCfgS
    <3>30. HRInvCfgL'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
           PROVE \/ latestConfigIndex'[s] <= commitIndex'[s]
                 \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
        BY DEF HRInvCfgL
      <4>1. CASE s # l
        BY <4>1 DEF HRInv, HRInvCfgL, AHX_Adv, HRTypeOK
      <4>2. CASE s = l
        <5>1. committedConfigIndex'[l] = IF latestConfigIndex[l] <= n THEN latestConfigIndex[l]
                                         ELSE committedConfigIndex[l]
          BY DEF AHX_Adv, HRTypeOK
        <5>2. CASE latestConfigIndex[l] <= n BY <5>2, <4>2 DEF HRTypeOK
        <5>3. CASE ~(latestConfigIndex[l] <= n)
          <6>1. committedConfigIndex[l] = latestConfigIndex[l] BY <5>1, <5>3, <4>2
          <6>2. latestConfigIndex[l] <= commitIndex[l] \/ log[l][latestConfigIndex[l]].term < t
            BY <6>1 DEF HRInv, HRInvCfgL
          <6>. QED BY <6>2, <4>2 DEF HRTypeOK
        <5>. QED BY <5>2, <5>3
      <4>. QED BY <4>1, <4>2
    <3>31. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
           PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
        BY DEF HRInvLeader
      <4>0. state[s] = Leader BY <1>q1005
      <4>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY <4>0 DEF HRInv, HRInvLeader
      <4>. USE <4>1
      <4>2. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' BY DEF HRLdrA, HRLdrB, HRLdrC
      <4>. USE <4>2
      <4>3. CASE s # l
        <5>0. commitIndex'[s] = commitIndex[s] BY <4>3 DEF HRTypeOK
        <5>. USE <5>0
        <5>1. HRLdrD(s)'
          <6>. SUFFICES ASSUME NEW b \in HRACH', b.term = currentTerm'[s]
               PROVE Len(b.entries) <= commitIndex'[s] BY DEF HRLdrD
          <6>1. CASE b \in HRACH BY <6>1, <4>3 DEF HRLdrD
          <6>2. CASE b = CN
            <7>1. t = currentTerm[s] BY <6>2
            <7>2. PICK es \in electionHistory : es.server = s /\ es.term = currentTerm[s] BY DEF HRLdrA
            <7>. USE <7>2
            <7>3. es = el BY <7>1 DEF HRInv, HRInvElectU
            <7>. QED BY <7>3, <4>3
          <6>. QED BY <6>1, <6>2
        <5>2. HRLdrE(s)' BY <4>3 DEF HRLdrE
        <5>. QED BY <5>1, <5>2
      <4>4. CASE s = l
        <5>0. commitIndex'[l] = n BY DEF HRTypeOK
        <5>. USE <5>0
        <5>1. HRLdrD(s)'
          <6>. SUFFICES ASSUME NEW b \in HRACH', b.term = currentTerm'[s]
               PROVE Len(b.entries) <= commitIndex'[s] BY DEF HRLdrD
          <6>1. CASE b \in HRACH
            <7>0. b.entries \in Seq(HREntry) BY <6>1, <1>q1022 DEF HRInv
            <7>1. Len(b.entries) <= commitIndex[l] BY <6>1, <4>4 DEF HRLdrD
            <7>. QED BY <7>0, <7>1, <4>4
          <6>2. CASE b = CN BY <6>2, <4>4
          <6>. QED BY <6>1, <6>2
        <5>2. HRLdrE(s)' BY <4>4 DEF HRLdrE, HRTypeOK
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>3, <4>4
    <3>32. HRInvAck'
      <4>1. AHAcksSub
        <5>1. \A s \in Server : state'[s] = Leader => (matchIndex'[s] = matchIndex[s] /\ currentTerm'[s] = currentTerm[s])
          OBVIOUS
        <5>2. DOMAIN messages' \subseteq DOMAIN messages \cup {} OBVIOUS
        <5>. QED BY <5>1, <5>2, <1>q1032
      <4>2. \A s \in Server : state'[s] = Leader =>
              (state[s] = Leader /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s])
        BY <1>q1005
      <4>. QED BY <4>1, <4>2, <1>q1045 DEF HRInv
    \* the main part: holders of the new commit
    <3>33. HRInvHolder'
      <4>1. \A a \in HRACH : AHHolderProp(a)'
        <5>1. \A a \in HRACH, v \in Server : HRPre(a.entries, log[v]) => HRPre(a.entries, log'[v]) OBVIOUS
        <5>2. AHInPEWeak BY <1>q1030
        <5>3. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
                 (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
          <6>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
               PROVE currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server])
            OBVIOUS
          <6>1. e.server \in Server BY <1>q1016 DEF HRInv
          <6>. USE <6>1
          <6>2. log[e.server] \in Seq(HREntry) BY DEF HRTypeOK
          <6>. QED BY <6>2
        <5>. QED BY <5>1, <5>2, <5>3, <1>q1043 DEF HRInv
      <4>2. \A cn \in {CN} : AHHolderProp(cn)'
        <5>. SUFFICES ASSUME NEW cn \in {CN} PROVE AHHolderProp(cn)' OBVIOUS
        <5>00. cn = CN OBVIOUS
        <5>. USE <5>00
        <5>0. QA \subseteq latestConfig[l] /\ QA \in SUBSET Server OBVIOUS
        <5>. USE <5>0
        <5>1. \A cc \in {latestConfig[l]} : HRCommitCfgOK(cn, cc)'
          <6>1. CASE latestConfigIndex[l] <= n
            <7>1. \A k \in (n+1)..Len(log[l]) : log[l][k].type # ConfigEntry
              <8>. SUFFICES ASSUME NEW k \in (n+1)..Len(log[l]), log[l][k].type = ConfigEntry PROVE FALSE
                OBVIOUS
              <8>1. k \in ConfigIndices(log[l]) BY DEF ConfigIndices
              <8>2. k <= LastConfigIndex(log[l]) /\ LastConfigIndex(log[l]) \in 0..Len(log[l]) BY <8>1, <1>q1004
              <8>. QED BY <8>2, <6>1
            <7>2. HRCfgOf(log[l]) = HRCfgOf(CN.entries) BY <7>1, <2>q134
            <7>. QED BY <7>2 DEF HRCommitCfgOK
          <6>2. CASE ~(latestConfigIndex[l] <= n)
            <7>. DEFINE p == latestConfigIndex[l]
            <7>1. p \in 1..Len(log[l]) /\ log[l][p].type = ConfigEntry
              BY <6>2, <1>q1004 DEF ConfigIndices
            <7>. USE <7>1
            <7>2. log[l][p].term = t
              <8>1. log[l][n].term <= log[l][p].term BY <6>2, <2>q133 DEF HRInv
              <8>2. log[l][p].term <= t BY DEF HRInv, HRInvTermBnd
              <8>. QED BY <8>1, <8>2, <2>q132
            <7>. USE <7>2
            <7>0. p \in 0..Len(log[l]) BY <1>q1004
            <7>. USE <7>0
            <7>3. \A k \in (p+1)..Len(log[l]) : log[l][k].type # ConfigEntry
              <8>. SUFFICES ASSUME NEW k \in (p+1)..Len(log[l]), log[l][k].type = ConfigEntry PROVE FALSE
                OBVIOUS
              <8>1. k \in ConfigIndices(log[l]) BY DEF ConfigIndices
              <8>2. k <= LastConfigIndex(log[l]) BY <8>1, <1>q1004
              <8>. QED BY <8>2
            <7>4. HRCfgOf(log[l]) = log[l][p].config BY <7>3, <2>q135
            <7>. USE <7>4
            <7>5. PICK a2 \in HRACH : /\ a2.term = log[l][p].term /\ Len(a2.entries) < p
                                      /\ HRAdj(HRCfgOf(a2.entries), log[l][p].config)
                                      /\ AHNoCfgBetween(log[l][p].term, Len(a2.entries), p)
                                      /\ HRPre(a2.entries, log[l])
              BY <2>q136
            <7>. USE <7>5
            <7>6. /\ a2.entries \in Seq(HREntry) /\ Len(a2.entries) \in Nat \ {0}
                  /\ a2.entries[Len(a2.entries)].term = a2.term
              BY <1>q1022 DEF HRInv
            <7>. USE <7>6
            <7>7. Len(a2.entries) <= commitIndex[l] BY DEF HRInv, HRInvLeader, HRLdrD
            <7>8. Len(a2.entries) < n BY <7>7
            <7>. USE <7>8
            <7>9. HRPre(a2.entries, CN.entries) BY DEF HRPre
            <7>. USE <7>9
            <7>10. \A k \in (Len(a2.entries)+1)..n : CN.entries[k].type # ConfigEntry
              <8>. SUFFICES ASSUME NEW k \in (Len(a2.entries)+1)..n, CN.entries[k].type = ConfigEntry
                   PROVE FALSE OBVIOUS
              <8>1. k \in 1..Len(log[l]) /\ CN.entries[k] = log[l][k] OBVIOUS
              <8>. USE <8>1
              <8>2. log[l][Len(a2.entries)] = a2.entries[Len(a2.entries)] BY DEF HRPre
              <8>3. log[l][Len(a2.entries)].term <= log[l][k].term BY <2>q133 DEF HRInv
              <8>4. log[l][k].term <= log[l][n].term BY <2>q133 DEF HRInv
              <8>5. log[l][k].term = t BY <8>2, <8>3, <8>4, <2>q132
              <8>6. HRInPE(k, log[l][k]) BY DEF HRInPE
              <8>7. k < p BY <6>2
              <8>. QED BY <8>5, <8>6, <8>7 DEF AHNoCfgBetween
            <7>. USE <7>10
            <7>11. HRCfgOf(CN.entries) = HRCfgOf(a2.entries) BY <2>q134
            <7>12. HRAdj(HRCfgOf(CN.entries), latestConfig[l]) BY <7>11
            <7>13. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = cn.term) =>
                        /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                        /\ r = p => (z.type = ConfigEntry /\ z.config = latestConfig[l])
              <8>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = t
                   PROVE /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                         /\ r = p => (z.type = ConfigEntry /\ z.config = latestConfig[l])
                OBVIOUS
              <8>1. HRInPE(r, z) BY DEF AHInPESub
              <8>. USE <8>1
              <8>2. (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry BY DEF AHNoCfgBetween
              <8>3. r = p => z = log[l][p]
                <9>. SUFFICES ASSUME r = p PROVE z = log[l][p] OBVIOUS
                <9>1. HRInPE(p, log[l][p]) BY DEF HRInPE
                <9>. QED BY <9>1, <1>q1015 DEF HRInv
              <8>. QED BY <8>2, <8>3
            <7>14. \A e \in electionHistory' :
                      (e.term = cn.term /\ currentTerm'[e.server] = cn.term) => p <= Len(log'[e.server])
              <8>. SUFFICES ASSUME NEW e \in electionHistory', e.term = t, currentTerm'[e.server] = t
                   PROVE p <= Len(log'[e.server]) OBVIOUS
              <8>1. e = el BY DEF HRInv, HRInvElectU
              <8>. QED BY <8>1
            <7>15. n < p BY <6>2
            <7>16. \A cc \in {latestConfig[l]} : HRCaseB(cn, cc)'
              BY <7>12, <7>13, <7>14, <7>15 DEF HRCaseB
            <7>. QED BY <7>16 DEF HRCommitCfgOK
          <6>. QED BY <6>1, <6>2
        <5>2. \A v \in QA : HRHolderOK(v, cn)'
          <6>. SUFFICES ASSUME NEW v \in QA PROVE HRHolderOK(v, cn)' OBVIOUS
          <6>0. v \in Server OBVIOUS
          <6>. USE <6>0
          <6>1. CASE v = l
            <7>1. HRHolds(l, cn)' BY DEF HRHolds
            <7>2. \A c \in Server : (state'[c] = Candidate /\ currentTerm'[c] > t /\ HRVF(l, currentTerm[c], c)')
                                      => FALSE
              <8>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > t,
                                   HRVF(l, currentTerm[c], c)'
                   PROVE FALSE OBVIOUS
              <8>1. currentTerm[c] \in Nat /\ currentTerm'[c] = currentTerm[c] BY DEF HRTypeOK
              <8>. USE <8>1
              <8>2. HRVF(l, currentTerm[c], c) BY DEF AHVFSub
              <8>3. pendingVote[l] = Nil BY <1>q1005 DEF HRInv, HRInvTerm, HRTermOK
              <8>4. HRVFSent(l, currentTerm[c], c) BY <8>2, <8>3 DEF HRVF
              <8>5. currentTerm[l] >= currentTerm[c] BY <8>4 DEF HRInv, HRInvVote
              <8>. QED BY <8>5
            <7>. QED BY <7>1, <7>2, <6>1 DEF HRHolderOK
          <6>2. CASE v # l
            <7>1. matchIndex[l][v] >= n BY <6>2 DEF AHAgree
            <7>2. v \in HRAcks(l, n) BY <7>1 DEF HRAcks
            <7>. USE <7>2
            <7>3. HRTermEntry(l, n) BY DEF HRTermEntry
            <7>4. HRAckLog(l, n) /\ HRVoteLog(l, n) BY <7>3 DEF HRInv, HRInvAck
            <7>. USE <7>4
            <7>5. currentTerm[v] >= t /\ HRHasK(log[v], log[l], n)
              <8>1. /\ currentTerm[v] >= currentTerm[l]
                    /\ \/ HRHasK(log[v], log[l], n)
                       \/ \E e \in electionHistory :
                             currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], n)
                BY DEF HRAckLog
              <8>. QED BY <8>1
            <7>6. HRHolds(v, cn)' BY <7>5 DEF HRHolds, HRHasK, HRPre, HRTypeOK
            <7>7. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > t, HRVF(v, currentTerm[c], c)'
                  PROVE HRPre(cn.entries, log'[c])
              <8>. USE <7>7
              <8>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c] /\ currentTerm[c] \in Nat
                BY <7>7, <1>q1005 DEF HRTypeOK
              <8>. USE <8>1
              <8>2. HRVF(v, currentTerm[c], c) BY <7>7 DEF AHVFSub
              <8>3. \/ HRHasK(log[c], log[l], n)
                    \/ \E e \in electionHistory :
                          currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], n)
                BY <8>2, <7>7 DEF HRVoteLog
              <8>4. HRHasK(log[c], log[l], n) BY <8>3
              <8>. QED BY <8>4 DEF HRHasK, HRPre, HRTypeOK
            <7>. QED BY <7>6, <7>7 DEF HRHolderOK
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>1, <5>2 DEF AHHolderProp
      <4>. QED BY <4>1, <4>2 DEF HRInvHolder, AHHolderProp
    <3>. QED BY <3>13, <3>14, <3>15, <3>16, <3>17, <3>18, <3>19, <3>20, <3>21, <3>22, <3>23, <3>24, <3>25,
                <3>26, <3>27, <3>28, <3>29, <3>30, <3>31, <3>32, <3>33 DEF HRInv
  <2>q100.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                          AHX_AEC(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q100
    <3>q99.
                            ASSUME NEW a, NEW b, a.entries = b.entries, a.term = b.term
      PROVE AHHolderProp(a)' <=> AHHolderProp(b)'
      BY <3>q99 DEF AHHolderProp, HRCommitCfgOK, HRCaseB, HRHolderOK, HRHolds
    <3>q98.
                          ASSUME GivenInvariant, NEW i \in Server, NEW mq98, NEW em, AHAECCtx(i, mq98, em),
                                 mq98.mcommitIndex > commitIndex[i]
      PROVE /\ AHNewCI(i, mq98) = mq98.mcommitIndex
            /\ mq98.mcommitIndex \in 1..Len(AHNewLog(i, mq98))
            /\ \E a \in HRACH : /\ a.term <= mq98.mterm /\ Len(a.entries) = mq98.mcommitIndex
                                /\ HRPre(a.entries, AHNewLog(i, mq98))
                                /\ a.entries = SubSeq(AHNewLog(i, mq98), 1, mq98.mcommitIndex)
      <4>. USE <3>q98
      <4>0. /\ mq98.mprevLogIndex \in Nat /\ mq98.mentries \in Seq(HREntry) /\ mq98.mcommitIndex \in Nat /\ mq98.mterm \in Nat
            /\ commitIndex[i] \in Nat
            /\ HRInvHist /\ HRInvElectU /\ HRInvTU /\ HRInvEP /\ HRTypeOK
        BY <2>q137 DEF GivenInvariant, HRInv, HRTypeOK
      <4>. USE <4>0
      <4>. DEFINE NL == AHNewLog(i, mq98)
      <4>. DEFINE mci == mq98.mcommitIndex
      <4>1. /\ NL \in Seq(HREntry)
            /\ Len(NL) >= mq98.mprevLogIndex + Len(mq98.mentries)
            /\ \A k \in 1..(mq98.mprevLogIndex + Len(mq98.mentries)) : NL[k].term = HRImplTerm(em, mq98.mterm, k)
            /\ \A k \in 1..Len(NL) : HRInPE(k, NL[k])
        BY <2>q127
      <4>. USE <4>1
      <4>2. mci <= mq98.mprevLogIndex + Len(mq98.mentries) BY DEF AHAECCtx, HRMsgRec
      <4>. USE <4>2
      <4>3. mci \in 1..Len(NL) OBVIOUS
      <4>. USE <4>3
      <4>4. AHNewCI(i, mq98) = mci BY DEF AHNewCI, Min
      <4>5. PICK a \in HRACH : /\ a.term <= mq98.mterm /\ Len(a.entries) = mci
                              /\ a.entries[mci].term = HRImplTerm(em, mq98.mterm, mci)
        BY DEF AHAECCtx, HRMsgRec
      <4>. USE <4>5
      <4>6. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
        BY <1>q1022
      <4>. USE <4>6
      <4>7. NL[mci].term = a.entries[mci].term OBVIOUS
      <4>8. HREPAt(NL, mci) BY <2>q117
      <4>9. HREPAt(a.entries, mci) /\ \A k \in 1..mci : HRInPE(k, a.entries[k]) BY <1>q1019
      <4>10. \A k \in 1..mci : a.entries[k] = NL[k]
        BY <4>7, <4>8, <4>9, <1>q1020
      <4>. USE <4>10
      <4>11. HRPre(a.entries, NL) BY DEF HRPre
      <4>12. a.entries = SubSeq(NL, 1, mci)
        <5>1. SubSeq(NL, 1, mci) \in Seq(HREntry) /\ Len(SubSeq(NL, 1, mci)) = mci
              /\ \A k \in 1..mci : SubSeq(NL, 1, mci)[k] = NL[k]
          OBVIOUS
        <5>. QED BY <5>1
      <4>. QED BY <4>4, <4>11, <4>12
    <3>q97.
                           ASSUME GivenInvariant, NEW i \in Server, NEW mq97, NEW em, AHAECCtx(i, mq97, em),
                                  NEW a \in HRACH, a.term <= mq97.mterm, HRPre(a.entries, log[i])
      PROVE HRPre(a.entries, AHNewLog(i, mq97))
      <4>. USE <3>q97
      <4>q96.
                             ASSUME GivenInvariant, NEW iq96 \in Server, NEW mq96, NEW emq96, AHAECCtx(iq96, mq96, emq96),
                                    NEW aq96 \in HRACH, aq96.term <= mq96.mterm
        PROVE \A j \in 1..Len(mq96.mentries) : mq96.mprevLogIndex + j <= Len(aq96.entries)
                                              => mq96.mentries[j] = aq96.entries[mq96.mprevLogIndex + j]
        <5>. USE <4>q96
        <5>0. /\ mq96 \in HRAE /\ mq96.mprevLogIndex \in Nat /\ mq96.mentries \in Seq(HREntry) /\ mq96.mterm \in Nat
              /\ emq96.server = mq96.msource /\ emq96.term = mq96.mterm /\ emq96.entries \in Seq(HREntry) /\ emq96.entries \in HRLogs
              /\ \A j \in 1..Len(mq96.mentries) : HRInPE(mq96.mprevLogIndex + j, mq96.mentries[j])
              /\ HRInvLC /\ HRInvTU /\ HRInvElectU /\ HRInvHist /\ HRInvEP /\ HRTypeOK
          BY <2>q137 DEF GivenInvariant, HRInv
        <5>. USE <5>0
        <5>1. /\ aq96.entries \in HRLogs /\ aq96.entries \in Seq(HREntry) /\ aq96.term \in Nat
              /\ Len(aq96.entries) \in Nat \ {0} /\ aq96.entries[Len(aq96.entries)].term = aq96.term
          BY <1>q1022
        <5>. USE <5>1
        <5>2. \A j \in 1..Len(mq96.mentries) :
                /\ mq96.mentries[j].term = HRImplTerm(emq96, mq96.mterm, mq96.mprevLogIndex + j)
                /\ (mq96.mprevLogIndex + j <= Len(emq96.entries) => mq96.mentries[j] = emq96.entries[mq96.mprevLogIndex + j])
          BY <2>q130
        <5>. USE <5>2
        <5>. SUFFICES ASSUME NEW j \in 1..Len(mq96.mentries), mq96.mprevLogIndex + j <= Len(aq96.entries)
             PROVE mq96.mentries[j] = aq96.entries[mq96.mprevLogIndex + j] OBVIOUS
        <5>. DEFINE k == mq96.mprevLogIndex + j
        <5>3. k \in 1..Len(aq96.entries) /\ k \in Nat OBVIOUS
        <5>. USE <5>3
        <5>4. CASE aq96.term < mq96.mterm
          <6>1. HRPre(aq96.entries, emq96.entries) BY <5>4 DEF HRInvLC, AHAECCtx
          <6>2. k <= Len(emq96.entries) /\ aq96.entries[k] = emq96.entries[k] BY <6>1 DEF HRPre
          <6>. QED BY <6>2
        <5>5. CASE aq96.term = mq96.mterm
          <6>1. HREPAt(aq96.entries, Len(aq96.entries)) BY <1>q1019
          <6>2. PICK e \in electionHistory : /\ e.term = aq96.term /\ Len(e.entries) < Len(aq96.entries)
                                             /\ HRPre(e.entries, aq96.entries)
                                             /\ \A q \in (Len(e.entries)+1)..Len(aq96.entries) :
                                                   aq96.entries[q].term = aq96.entries[Len(aq96.entries)].term
            BY <6>1 DEF HREPAt
          <6>. USE <6>2
          <6>3. e = emq96 BY <5>5 DEF HRInvElectU, AHAECCtx
          <6>. USE <6>3
          <6>4. CASE k <= Len(emq96.entries)
            <7>1. aq96.entries[k] = emq96.entries[k] BY <6>4 DEF HRPre
            <7>. QED BY <7>1, <6>4
          <6>5. CASE k > Len(emq96.entries)
            <7>1. mq96.mentries[j].term = mq96.mterm BY <6>5 DEF HRImplTerm
            <7>2. aq96.entries[k].term = mq96.mterm BY <6>5, <5>5
            <7>3. HRInPE(k, aq96.entries[k]) BY DEF HRInPE
            <7>. QED BY <7>1, <7>2, <7>3, <1>q1015
          <6>. QED BY <6>4, <6>5
        <5>. QED BY <5>4, <5>5

        \* aq96 prefix of the old log that agrees with the message entries survives the merge
      <4>1. a.entries \in Seq(HREntry) BY <1>q1022 DEF GivenInvariant, HRInv
      <4>2. \A j \in 1..Len(mq97.mentries) : mq97.mprevLogIndex + j <= Len(a.entries)
                                           => mq97.mentries[j] = a.entries[mq97.mprevLogIndex + j]
        BY <4>q96
      <4>. QED BY <4>1, <4>2, <2>q116

      \* every position of the merged log satisfies the election-prefix property
    <3>q3.
                         ASSUME NEW L \in Seq(HREntry), NEW k \in 0..Len(L)
      PROVE /\ SubSeq(L, 1, k) \in Seq(HREntry) /\ Len(SubSeq(L, 1, k)) = k
            /\ \A q \in 1..k : SubSeq(L, 1, k)[q] = L[q]
      BY <3>q3
    <3>. USE DEF GivenInvariant
    <3>. DEFINE i == m.mdest
    <3>. DEFINE T == m.mterm
    <3>. DEFINE NL == AHNewLog(i, m)
    <3>. DEFINE NCI == AHNewCI(i, m)
    <3>. DEFINE R == AHAEResp(i, m, m.mterm, TRUE, m.mprevLogIndex + Len(m.mentries))
    <3>. DEFINE CN == [server |-> i, term |-> T, entries |-> SubSeq(NL, 1, NCI)]
    <3>0. /\ i \in Server /\ m \in HRAE /\ m.mtype = AppendEntriesRequest /\ m.mdest = i
          /\ T \in Nat /\ T >= currentTerm[i] /\ currentTerm[i] \in Nat /\ AHLogOk(i, m)
          /\ commitIndex[i] \in Nat
      BY <1>q1008 DEF AHX_AEC, AHAEPre, HRAE, HRTypeOK
    <3>. USE <3>0
    <3>1. PICK em \in electionHistory : HRMsgRec(m, em) BY DEF HRInv, HRInvMsgOK, HRMsgOK
    <3>. USE <3>1
    <3>2. AHAECCtx(i, m, em) BY DEF AHAECCtx
    <3>. USE <3>2
    <3>3. /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mcommitIndex \in Nat
          /\ m.msource \in Server /\ m.msource # i
          /\ em.server = m.msource /\ em.term = T /\ em.entries \in Seq(HREntry) /\ em.entries \in HRLogs
          /\ log[i] \in Seq(HREntry) /\ log[i] \in HRLogs
      BY <2>q137
    <3>. USE <3>3
    <3>4. /\ NL \in Seq(HREntry)
          /\ \A k \in 1..(m.mprevLogIndex + Len(m.mentries)) : NL[k].term = HRImplTerm(em, T, k)
          /\ \A k \in 1..Len(NL) : HRInPE(k, NL[k])
          /\ Len(NL) >= m.mprevLogIndex + Len(m.mentries)
          /\ NL = log[i] \/ Len(NL) = m.mprevLogIndex + Len(m.mentries)
      BY <2>q127
    <3>. USE <3>4
    <3>5. /\ log' = [log EXCEPT ![i] = NL] /\ commitIndex' = [commitIndex EXCEPT ![i] = NCI]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = T] /\ state' = [state EXCEPT ![i] = Follower]
          /\ log'[i] = NL /\ commitIndex'[i] = NCI /\ currentTerm'[i] = T /\ state'[i] = Follower
          /\ \A s \in Server : s # i => /\ log'[s] = log[s] /\ commitIndex'[s] = commitIndex[s]
                                      /\ currentTerm'[s] = currentTerm[s] /\ state'[s] = state[s]
      BY DEF AHX_AEC, HRTypeOK
    <3>. USE <3>5
    <3>5a. m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries) BY DEF HRMsgRec
    <3>6. /\ NCI \in Nat /\ NCI >= commitIndex[i]
          /\ (NCI > commitIndex[i] => NCI <= Len(NL))
          /\ (~(NCI > commitIndex[i]) => NCI = commitIndex[i])
      BY <3>5a DEF AHNewCI, Min
    \* histories
    <3>7. electionHistory' = electionHistory
      <4>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {} BY <1>q1005
      <4>. QED BY ZenonT(30), <4>1 DEF RecordEvents
    <3>. USE <3>7
    <3>8. commitHistory' = commitHistory \cup (IF NCI > commitIndex[i] THEN {CN} ELSE {})
      <4>1. {s \in Server : commitIndex'[s] > commitIndex[s]} = IF NCI > commitIndex[i] THEN {i} ELSE {}
        BY DEF HRTypeOK
      <4>. QED BY <4>1 DEF RecordEvents
    \* the new commit record is equivalent to an existing anchored one
    <3>. USE <3>8
    <3>9. NCI > commitIndex[i] =>
            /\ NCI = m.mcommitIndex /\ NCI \in 1..Len(NL)
            /\ \E a \in HRACH : a.term <= T /\ a.entries = CN.entries /\ HRPre(a.entries, NL)
      BY <3>q98 DEF AHNewCI, Min
    <3>. USE <3>9
    <3>10. \A b \in HRACH' : \E a \in HRACH : a.entries = b.entries /\ a.term = b.term
      <4>. SUFFICES ASSUME NEW b \in HRACH' PROVE \E a \in HRACH : a.entries = b.entries /\ a.term = b.term
        OBVIOUS
      <4>1. b \in commitHistory' /\ HRAnchored(b) BY DEF HRACH
      <4>. USE <4>1
      <4>2. CASE b \in commitHistory BY <4>2 DEF HRACH
      <4>3. CASE b = CN /\ NCI > commitIndex[i]
        <5>1. PICK a \in HRACH : a.term <= T /\ a.entries = CN.entries BY <4>3
        <5>2. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term
          BY <1>q1022 DEF HRInv
        <5>3. CN.entries[Len(CN.entries)].term = T BY <4>3 DEF HRAnchored
        <5>. QED BY <5>1, <5>2, <5>3, <4>3
      <4>. QED BY <4>2, <4>3
    <3>. USE <3>10
    <3>11. HRACH \subseteq HRACH' BY DEF HRACH
    \* entries visible after the step were visible before
    <3>. USE <3>11
    <3>12. HRAE' \subseteq HRAE
      <4>1. DOMAIN messages' \subseteq DOMAIN messages \cup {R} BY DEF AHX_AEC
      <4>. QED BY <4>1, <1>q1028, <1>q1005 DEF AHAEResp
    <3>. USE <3>12
    <3>13. AHInPESub
      <4>. SUFFICES ASSUME NEW n \in Nat, NEW x, HRInPE(n, x)' PROVE HRInPE(n, x) BY DEF AHInPESub
      <4>1. CASE \E L \in HRLogs' : n \in 1..Len(L) /\ L[n] = x
        <5>1. PICK L \in HRLogs' : n \in 1..Len(L) /\ L[n] = x BY <4>1
        <5>. USE <5>1
        <5>2. CASE L \in HRLogs BY <5>2 DEF HRInPE
        <5>3. CASE L = NL BY <5>3
        <5>4. CASE L = CN.entries /\ NCI > commitIndex[i]
          <6>1. PICK a \in HRACH : a.entries = CN.entries BY <5>4
          <6>2. a.entries \in HRLogs BY <1>q1022 DEF HRInv
          <6>. QED BY <6>1, <6>2, <5>4 DEF HRInPE
        <5>5. L \in HRLogs \/ L = NL \/ (L = CN.entries /\ NCI > commitIndex[i])
          BY DEF HRLogs
        <5>. QED BY <5>2, <5>3, <5>4, <5>5
      <4>2. CASE \E mm \in HRAE' : \E j \in 1..Len(mm.mentries) : n = mm.mprevLogIndex + j /\ mm.mentries[j] = x
        BY <4>2 DEF HRInPE
      <4>. QED BY <4>1, <4>2 DEF HRInPE
    \* frame-like facts
    <3>. USE <3>13
    <3>14. AHTermMono BY DEF AHTermMono, HRTypeOK
    <3>. USE <3>14
    <3>15. AHCandStable BY <1>q1005 DEF AHCandStable
    <3>. USE <3>15
    <3>16. AHVFSub /\ AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        BY DEF AHX_AEC
      <4>2. \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v] BY DEF AHX_AEC
      <4>3. DOMAIN messages' \subseteq DOMAIN messages \cup {R} BY DEF AHX_AEC
      <4>4. \A mm \in {R} : ~(mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE) BY <1>q1005 DEF AHAEResp
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <1>q1031
    <3>. USE <3>16
    <3>17. AHLockStable
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat,
                           \/ currentTerm[v] > t
                           \/ /\ currentTerm[v] = t /\ votedFor[v] = c
                              /\ persistedVoteTerm[v] = t /\ persistedVotedFor[v] = c
           PROVE \/ currentTerm'[v] > t
                 \/ /\ currentTerm'[v] = t /\ votedFor'[v] = c
                    /\ persistedVoteTerm'[v] = t /\ persistedVotedFor'[v] = c
        BY DEF AHLockStable
      <4>1. CASE v # i BY <4>1 DEF AHX_AEC, HRTypeOK
      <4>2. CASE v = i BY <4>2 DEF AHX_AEC, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. USE <3>17
    <3>18. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
              (e.server # i /\ currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
      <4>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
           PROVE e.server # i /\ currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server] OBVIOUS
      <4>0. e.server \in Server BY <1>q1016 DEF HRInv
      <4>1. e.server # i
        <5>. SUFFICES ASSUME e.server = i PROVE FALSE OBVIOUS
        <5>1. e.term = T OBVIOUS
        <5>2. e = em BY <5>1 DEF HRInv, HRInvElectU
        <5>. QED BY <5>2
      <4>. QED BY <4>0, <4>1
    \* conjuncts
    <3>. USE <3>18
    <3>20. HRInvHist'
      <4>1. NCI > commitIndex[i] => CN \in HRRec
        <5>1. NCI > commitIndex[i] => SubSeq(NL, 1, NCI) \in Seq(HREntry) OBVIOUS
        <5>. QED BY <5>1 DEF HRRec
      <4>. QED BY <4>1 DEF HRInv, HRInvHist
    <3>21. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. USE <4>1
      <4>2. CASE s # i BY <4>2 DEF HRTermOK, HRTypeOK, AHX_AEC
      <4>3. CASE s = i
        <5>1. pendingVote[i] # Nil => pendingVote[i] \in HRPending BY DEF HRTypeOK
        <5>2. persistedVoteTerm[i] \in Nat /\ persistedTerm[i] \in Nat BY DEF HRTypeOK
        <5>. QED BY <4>3, <5>1, <5>2, <1>q1005 DEF HRTermOK, HRTypeOK, AHX_AEC, HRPending
      <4>. QED BY <4>2, <4>3
    <3>22. HRInvMsgTerm'
      <4>1. HRMsgTermOK(R)'
        <5>1. R.mterm <= currentTerm'[R.msource] /\ R.msource # R.mdest BY DEF AHAEResp
        <5>2. \E e \in electionHistory' : e.server = R.mdest /\ e.term = R.mterm BY DEF AHAEResp
        <5>. QED BY <5>1, <5>2, <1>q1005 DEF HRMsgTermOK, AHAEResp
      <4>2. \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HRMsgTermOK(mm)'
        BY <4>1 DEF AHX_AEC
      <4>. QED BY <4>2, <1>q1049 DEF HRInv
    <3>23. HRInvVote' BY <1>q1046 DEF HRInv, AHX_AEC
    <3>24. HRInvElectQ'
      <4>1. \A e \in electionHistory : (currentTerm'[e.server] = e.term /\ state'[e.server] = Candidate)
                                         => (currentTerm[e.server] = e.term /\ state[e.server] = Candidate)
        BY <1>q1016 DEF HRInv
      <4>. QED BY <4>1, <1>q1047 DEF HRInv
    <3>25. HRInvElectU' BY <1>q1038 DEF HRInv
    <3>26. HRInvMsgOK' BY <1>q1037 DEF HRInv
    <3>27. HRInvTU' BY <1>q1034 DEF HRInv
    <3>28. HRInvLRef' BY <1>q1041 DEF HRInv
    <3>29. HRInvCfgE' BY <1>q1035 DEF HRInv
    <3>30. HRInvEP'
      <4>. SUFFICES ASSUME NEW L \in HRLogs', NEW k \in 1..Len(L) PROVE HREPAt(L, k)' BY DEF HRInvEP
      <4>0. \A e \in electionHistory : e.entries \in Seq(HREntry) BY <1>q1016 DEF HRInv
      <4>1. L \in HRLogs \/ L = NL \/ (L = CN.entries /\ NCI > commitIndex[i])
        BY DEF HRLogs
      <4>2. CASE L \in HRLogs BY <4>2 DEF HRInv, HRInvEP, HREPAt
      <4>3. CASE L = NL BY <4>3, <2>q117 DEF HREPAt
      <4>4. CASE L = CN.entries /\ NCI > commitIndex[i]
        <5>1. NCI \in 1..Len(NL) BY <4>4
        <5>. USE <5>1
        <5>2. L = SubSeq(NL, 1, NCI) /\ Len(L) = NCI /\ L \in Seq(HREntry) /\ (\A q \in 1..NCI : L[q] = NL[q])
          BY <4>4
        <5>. USE <5>2
        <5>2a. k \in 1..Len(NL) OBVIOUS
        <5>3. HREPAt(NL, k) BY <5>2a, <2>q117
        <5>4. HREPAt(L, k) BY <5>3, <4>0, <2>q126
        <5>. QED BY <5>4 DEF HREPAt
      <4>. QED BY <4>1, <4>2, <4>3, <4>4
    <3>31. HRInvTermBnd'
      <4>1. \A k \in 1..Len(NL) : NL[k].term <= T
        <5>. SUFFICES ASSUME NEW k \in 1..Len(NL) PROVE NL[k].term <= T OBVIOUS
        <5>1. CASE k <= m.mprevLogIndex + Len(m.mentries)
          <6>1. NL[k].term = HRImplTerm(em, T, k) BY <5>1
          <6>. USE <6>1
          <6>2. \A q \in 1..Len(em.entries) : em.entries[q].term < em.term BY DEF HRInv, HRInvTermBnd
          <6>3. CASE k <= Len(em.entries) BY <6>2, <6>3, <2>q132 DEF HRImplTerm
          <6>4. CASE k > Len(em.entries) BY <6>4 DEF HRImplTerm
          <6>. QED BY <6>3, <6>4
        <5>2. CASE k > m.mprevLogIndex + Len(m.mentries)
          <6>1. NL = log[i] BY <5>2
          <6>. USE <6>1
          <6>2. log[i][k].term <= currentTerm[i] BY DEF HRInv, HRInvTermBnd
          <6>3. log[i][k].term \in Nat BY <2>q132
          <6>. QED BY <6>2, <6>3
        <5>. QED BY <5>1, <5>2
      <4>. USE <4>1
      <4>2. NCI > commitIndex[i] => \A k \in 1..Len(CN.entries) : CN.entries[k].term <= CN.term
        OBVIOUS
      <4>. QED BY <4>2, <1>q1005 DEF HRInv, HRInvTermBnd, HRTypeOK
    <3>32. \A a \in HRACH : HRPre(a.entries, log[i]) => HRPre(a.entries, NL)
      <4>. SUFFICES ASSUME NEW a \in HRACH, HRPre(a.entries, log[i]) PROVE HRPre(a.entries, NL) OBVIOUS
      <4>1. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
            /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
        BY <1>q1022 DEF HRInv
      <4>. USE <4>1
      <4>2. a.term <= currentTerm[i]
        <5>1. log[i][Len(a.entries)] = a.entries[Len(a.entries)] BY DEF HRPre
        <5>. QED BY <5>1 DEF HRInv, HRInvTermBnd, HRPre
      <4>3. a.term <= T BY <4>2
      <4>. QED BY <4>3, <3>q97
    <3>. USE <3>32
    <3>33. HRInvCI'
      <4>. SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
           PROVE \E a \in HRACH' : /\ a.term <= currentTerm'[s]
                                   /\ Len(a.entries) = commitIndex'[s]
                                   /\ HRPre(a.entries, log'[s])
        BY DEF HRInvCI
      <4>1. CASE s # i
        <5>1. PICK a \in HRACH : a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                                 /\ HRPre(a.entries, log[s])
          BY <4>1 DEF HRInv, HRInvCI
        <5>. QED BY <5>1, <4>1
      <4>2. CASE s = i /\ NCI > commitIndex[i]
        <5>1. PICK a \in HRACH : a.term <= T /\ a.entries = CN.entries /\ HRPre(a.entries, NL) BY <4>2
        <5>. USE <5>1
        <5>2. Len(a.entries) = NCI BY <4>2
        <5>. QED BY <5>2, <4>2
      <4>3. CASE s = i /\ ~(NCI > commitIndex[i])
        <5>1. NCI = commitIndex[i] BY <4>3, <3>6
        <5>. USE <5>1
        <5>2. PICK a \in HRACH : a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                                 /\ HRPre(a.entries, log[i])
          BY <4>3 DEF HRInv, HRInvCI
        <5>3. a.term \in Nat BY <1>q1022 DEF HRInv
        <5>. QED BY <5>2, <5>3, <4>3
      <4>. QED BY <4>1, <4>2, <4>3
    <3>34. HRInvCRec'
      <4>1. \A c \in commitHistory' : \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
        <5>. SUFFICES ASSUME NEW c \in commitHistory' PROVE \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
          OBVIOUS
        <5>1. CASE c \in commitHistory BY <5>1 DEF HRInv, HRInvCRec
        <5>2. CASE c = CN /\ NCI > commitIndex[i] BY <5>2
        <5>. QED BY <5>1, <5>2
      <4>2. \A c \in commitHistory' : c.term <= currentTerm'[c.server]
        <5>. SUFFICES ASSUME NEW c \in commitHistory' PROVE c.term <= currentTerm'[c.server] OBVIOUS
        <5>1. CASE c \in commitHistory
          <6>1. c.server \in Server /\ c.term \in Nat BY <5>1, <1>q1016 DEF HRInv
          <6>. QED BY <5>1, <6>1 DEF HRInv, HRInvCRec, AHTermMono, HRTypeOK
        <5>2. CASE c = CN /\ NCI > commitIndex[i] BY <5>2
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>1, <4>2 DEF HRInvCRec
    <3>35. HRInvLC'
      <4>. SUFFICES ASSUME NEW b \in HRACH', NEW e \in electionHistory', b.term < e.term
           PROVE HRPre(b.entries, e.entries) BY DEF HRInvLC
      <4>1. PICK a \in HRACH : a.entries = b.entries /\ a.term = b.term OBVIOUS
      <4>. QED BY <4>1 DEF HRInv, HRInvLC
    <3>36. HRInvCEP'
      <4>. SUFFICES ASSUME NEW c \in commitHistory' PROVE HRPre(c.entries, log'[c.server]) BY DEF HRInvCEP
      <4>1. CASE c \in commitHistory /\ c.server # i
        <5>1. c.server \in Server BY <4>1, <1>q1016 DEF HRInv
        <5>. QED BY <4>1, <5>1 DEF HRInv, HRInvCEP
      <4>2. CASE c \in commitHistory /\ c.server = i
        <5>1. HRPre(c.entries, log[i]) BY <4>2 DEF HRInv, HRInvCEP
        <5>2. PICK a \in HRACH : a.term <= c.term /\ a.entries = c.entries BY <4>2 DEF HRInv, HRInvCRec
        <5>. QED BY <5>1, <5>2, <4>2
      <4>3. CASE c = CN /\ NCI > commitIndex[i] BY <4>3
      <4>. QED BY <4>1, <4>2, <4>3
    <3>37. HRInvHolder'
      <4>1. \A a \in HRACH, v \in Server : HRPre(a.entries, log[v]) => HRPre(a.entries, log'[v])
        OBVIOUS
      <4>2. AHInPEWeak BY <1>q1030
      <4>3. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
               (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
        <5>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
             PROVE currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server])
          OBVIOUS
        <5>1. e.server \in Server BY <1>q1016 DEF HRInv
        <5>2. log[e.server] \in Seq(HREntry) BY <5>1 DEF HRTypeOK
        <5>3. currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server] OBVIOUS
        <5>. QED BY <5>2, <5>3
      <4>4. \A a \in HRACH : AHHolderProp(a)'
        BY <4>1, <4>2, <4>3, <1>q1043 DEF HRInv
      <4>5. \A b \in HRACH' : AHHolderProp(b)'
        <5>. SUFFICES ASSUME NEW b \in HRACH' PROVE AHHolderProp(b)' OBVIOUS
        <5>1. PICK a \in HRACH : a.entries = b.entries /\ a.term = b.term OBVIOUS
        <5>. QED BY <5>1, <4>4, <3>q99
      <4>. QED BY <4>5 DEF HRInvHolder, AHHolderProp
    <3>38. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
           PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
        BY DEF HRInvLeader
      <4>0. s # i /\ state[s] = Leader /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
            /\ commitIndex'[s] = commitIndex[s]
        BY <1>q1005
      <4>. USE <4>0
      <4>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY DEF HRInv, HRInvLeader
      <4>. USE <4>1
      <4>2. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrE(s)'
        <5>1. nextIndex' = nextIndex /\ matchIndex' = matchIndex BY DEF AHX_AEC
        <5>2. latestConfigIndex'[s] = latestConfigIndex[s] BY DEF AHX_AEC, HRTypeOK
        <5>3. HRLdrA(s)' BY DEF HRLdrA
        <5>4. HRLdrB(s)' BY <5>1 DEF HRLdrB
        <5>5. HRLdrE(s)' BY <5>2 DEF HRLdrE
        <5>. QED BY <5>3, <5>4, <5>5
      <4>3. HRLdrD(s)'
        <5>. SUFFICES ASSUME NEW b \in HRACH', b.term = currentTerm'[s]
             PROVE Len(b.entries) <= commitIndex'[s] BY DEF HRLdrD
        <5>1. PICK a \in HRACH : a.entries = b.entries /\ a.term = b.term OBVIOUS
        <5>. QED BY <5>1 DEF HRLdrD
      <4>4. HRLdrC(s)'
        <5>. SUFFICES ASSUME NEW mm \in DOMAIN messages', mm.mtype = AppendEntriesResponse, mm.mdest = s,
                             mm.mterm = currentTerm'[s], mm.msuccess = TRUE
             PROVE mm.mmatchIndex <= Len(log'[s]) BY DEF HRLdrC
        <5>1. CASE mm \in DOMAIN messages BY <5>1 DEF HRLdrC
        <5>2. CASE mm = R
          <6>1. s = m.msource /\ currentTerm[s] = T BY <5>2 DEF AHAEResp
          <6>. USE <6>1
          <6>2. PICK es \in electionHistory : es.server = s /\ es.term = currentTerm[s] BY DEF HRLdrA
          <6>. USE <6>2
          <6>3. es = em BY DEF HRInv, HRInvElectU
          <6>. USE <6>3
          <6>4. HRLRefOK(em) BY DEF HRInv, HRInvLRef
          <6>5. m.mprevLogIndex + Len(m.mentries) <= Len(log[s]) BY <6>4 DEF HRLRefOK
          <6>. QED BY <6>5, <5>2 DEF AHAEResp
        <5>. QED BY <5>1, <5>2 DEF AHX_AEC
      <4>. QED BY <4>2, <4>3, <4>4
    <3>39. HRInvCfgS'
      <4>1. latestConfig'[i] = HRCfgOf(NL) /\ latestConfigIndex'[i] = LastConfigIndex(NL)
        BY DEF AHX_AEC, HRCfgOf, HRTypeOK
      <4>. QED BY <4>1 DEF HRInv, HRInvCfgS, AHX_AEC, HRTypeOK
    <3>40. HRInvCfgL'
      <4>1. \A s \in Server : state'[s] = Leader =>
              /\ state[s] = Leader /\ committedConfigIndex'[s] = committedConfigIndex[s]
              /\ latestConfigIndex'[s] = latestConfigIndex[s] /\ commitIndex'[s] = commitIndex[s]
              /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
        BY <1>q1005 DEF AHX_AEC, HRTypeOK
      <4>. QED BY <4>1, <1>q1052 DEF HRInv
    <3>41. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. l # i /\ state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l]
            /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ currentTerm[l] \in Nat
        BY <1>q1005 DEF HRTermEntry, HRTypeOK
      <4>. USE <4>0
      <4>1. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY DEF HRInv, HRInvAck
      <4>. USE <4>1
      <4>2. \A v \in HRAcks(l, k)' : v \in HRAcks(l, k) \/ (v = i /\ currentTerm[l] = T /\ l = m.msource
                                                           /\ k <= m.mprevLogIndex + Len(m.mentries))
        <5>. SUFFICES ASSUME NEW v \in HRAcks(l, k)', v \notin HRAcks(l, k)
             PROVE v = i /\ currentTerm[l] = T /\ l = m.msource /\ k <= m.mprevLogIndex + Len(m.mentries)
          OBVIOUS
        <5>1. matchIndex'[l] = matchIndex[l] BY DEF AHX_AEC
        <5>2. DOMAIN messages' \subseteq DOMAIN messages \cup {R} BY DEF AHX_AEC
        <5>. QED BY <5>1, <5>2 DEF HRAcks, AHAEResp
      <4>. USE <4>2
      <4>3. \A e \in electionHistory : HRCfgOf(e.entries) \in SUBSET Server
        BY <1>q1016, <1>q1007 DEF HRInv
      <4>4. HRAckLog(l, k)'
        <5>. SUFFICES ASSUME NEW v \in HRAcks(l, k)'
             PROVE /\ currentTerm'[v] >= currentTerm'[l]
                   /\ \/ HRHasK(log'[v], log'[l], k)
                      \/ \E e \in electionHistory' :
                            currentTerm'[l] < e.term /\ e.term <= currentTerm'[v] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRAckLog
        <5>0. /\ v \in Server
              /\ \A e \in electionHistory : e.term \in Nat
              /\ currentTerm'[l] = currentTerm[l] /\ log'[l] = log[l] /\ electionHistory' = electionHistory
          BY <1>q1016 DEF HRAcks, HRInv
        <5>. USE <5>0
        <5>1. CASE v # i
          <6>1. v \in HRAcks(l, k) BY <5>1
          <6>2. currentTerm'[v] = currentTerm[v] /\ log'[v] = log[v] BY <5>1
          <6>3. /\ currentTerm[v] >= currentTerm[l]
                /\ \/ HRHasK(log[v], log[l], k)
                   \/ \E e \in electionHistory :
                         currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
            BY <6>1 DEF HRAckLog
          <6>. QED BY <6>2, <6>3
        <5>2. CASE v = i /\ v \in HRAcks(l, k)
          <6>0. currentTerm'[v] = T /\ log'[v] = NL BY <5>2
          <6>. USE <6>0
          <6>1. /\ currentTerm[i] >= currentTerm[l]
                /\ \/ HRHasK(log[i], log[l], k)
                   \/ \E e \in electionHistory :
                         currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
            BY <5>2 DEF HRAckLog
          <6>. USE <6>1
          <6>2. T >= currentTerm'[l] OBVIOUS
          <6>. USE <6>2
          <6>3. CASE \E e \in electionHistory :
                      currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
            <7>1. PICK e \in electionHistory :
                     currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
              BY <6>3
            <7>. USE <7>1
            <7>2. e.term \in Nat /\ e.term <= T OBVIOUS
            <7>. QED BY <7>2
          <6>4. CASE HRHasK(log[i], log[l], k)
            <7>. DEFINE Pf == SubSeq(log[l], 1, k)
            <7>0. log[l] \in Seq(HREntry) /\ k \in 0..Len(log[l]) /\ k \in Nat BY DEF HRTypeOK
            <7>. USE <7>0
            <7>1. Pf \in Seq(HREntry) /\ Len(Pf) = k /\ \A q \in 1..k : Pf[q] = log[l][q]
              BY <3>q3
            <7>. USE <7>1
            <7>2. HRPre(Pf, log[i]) BY <6>4 DEF HRHasK, HRPre
            <7>3. CASE HRHasK(em.entries, log[l], k) \/ currentTerm[l] = T
              <8>1. \A j \in 1..Len(m.mentries) : m.mprevLogIndex + j <= Len(Pf) => m.mentries[j] = Pf[m.mprevLogIndex + j]
                <9>. SUFFICES ASSUME NEW j \in 1..Len(m.mentries), m.mprevLogIndex + j <= k
                     PROVE m.mentries[j] = log[l][m.mprevLogIndex + j]
                  OBVIOUS
                <9>0. m.mprevLogIndex + j \in 1..Len(log[l]) /\ m.mprevLogIndex + j \in Nat OBVIOUS
                <9>. USE <9>0
                <9>1. /\ m.mentries[j].term = HRImplTerm(em, T, m.mprevLogIndex + j)
                      /\ (m.mprevLogIndex + j <= Len(em.entries) => m.mentries[j] = em.entries[m.mprevLogIndex + j])
                  BY <2>q130
                <9>. USE <9>1
                <9>2. CASE HRHasK(em.entries, log[l], k)
                  BY <9>2 DEF HRHasK
                <9>3. CASE ~HRHasK(em.entries, log[l], k) /\ currentTerm[l] = T
                  <10>1. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l]
                    BY DEF HRInv, HRInvLeader, HRLdrA
                  <10>. USE <10>1
                  <10>2. el = em BY <9>3 DEF HRInv, HRInvElectU
                  <10>3. \A q \in 1..Len(log[l]) : log[l][q].term = HRImplTerm(em, T, q)
                    BY <10>2, <9>3, <2>q111
                  <10>4. log[l][m.mprevLogIndex + j].term = m.mentries[j].term BY <10>3
                  <10>5. HRInPE(m.mprevLogIndex + j, log[l][m.mprevLogIndex + j])
                    <11>1. log[l] \in HRLogs BY DEF HRLogs
                    <11>. QED BY <11>1 DEF HRInPE
                  <10>6. HRInPE(m.mprevLogIndex + j, m.mentries[j]) BY <2>q137
                  <10>. QED BY <10>4, <10>5, <10>6, <1>q1015 DEF HRInv
                <9>. QED BY <9>2, <9>3, <7>3
              <8>2. HRPre(Pf, NL) BY <7>2, <8>1, <2>q116
              <8>3. HRHasK(NL, log[l], k) BY <8>2 DEF HRPre, HRHasK
              <8>. QED BY <8>3
            <7>4. CASE ~HRHasK(em.entries, log[l], k) /\ currentTerm[l] # T
              <8>1. currentTerm[l] < T BY <7>4
              <8>2. em \in electionHistory /\ em.term = T OBVIOUS
              <8>. QED BY <8>1, <8>2, <7>4
            <7>. QED BY <7>3, <7>4
          <6>. QED BY <6>3, <6>4
        <5>3. CASE v = i /\ v \notin HRAcks(l, k)
          <6>0. currentTerm'[v] = T /\ log'[v] = NL BY <5>3
          <6>1. currentTerm[l] = T /\ l = m.msource /\ k <= m.mprevLogIndex + Len(m.mentries) BY <5>3
          <6>. USE <6>1
          <6>2. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l]
            BY DEF HRInv, HRInvLeader, HRLdrA
          <6>. USE <6>2
          <6>3. el = em BY DEF HRInv, HRInvElectU
          <6>4. \A q \in 1..Len(log[l]) : log[l][q].term = HRImplTerm(em, T, q) BY <6>3, <2>q111
          <6>5. \A q \in 1..k : NL[q] = log[l][q]
            <7>. SUFFICES ASSUME NEW q \in 1..k PROVE NL[q] = log[l][q] OBVIOUS
            <7>0. /\ q \in 1..Len(log[l]) /\ q \in Nat /\ q \in 1..Len(NL)
                  /\ q \in 1..(m.mprevLogIndex + Len(m.mentries))
              BY DEF HRTypeOK
            <7>. USE <7>0
            <7>1. NL[q].term = HRImplTerm(em, T, q) OBVIOUS
            <7>2. log[l][q].term = HRImplTerm(em, T, q) BY <6>4
            <7>3. HRInPE(q, NL[q]) OBVIOUS
            <7>4. HRInPE(q, log[l][q])
              <8>1. log[l] \in HRLogs BY DEF HRLogs
              <8>. QED BY <8>1 DEF HRInPE
            <7>. QED BY <7>1, <7>2, <7>3, <7>4, <1>q1015 DEF HRInv
          <6>6. HRHasK(NL, log[l], k) BY <6>5 DEF HRHasK
          <6>. QED BY <6>6, <6>0
        <5>. QED BY <5>1, <5>2, <5>3
      <4>5. HRVoteLog(l, k)'
        <5>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                             NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
             PROVE \/ HRHasK(log'[c], log'[l], k)
                   \/ \E e \in electionHistory' :
                         currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRVoteLog
        <5>1. c # i /\ state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
          BY <1>q1005
        <5>. USE <5>1
        <5>2. currentTerm[c] \in Nat BY DEF HRTypeOK
        <5>. USE <5>2
        <5>3. HRVF(v, currentTerm[c], c) BY DEF AHVFSub, HRAcks
        <5>. USE <5>3
        <5>4. v \in HRAcks(l, k)
          <6>. SUFFICES ASSUME v \notin HRAcks(l, k) PROVE FALSE OBVIOUS
          <6>1. v = i /\ currentTerm[l] = T OBVIOUS
          <6>. USE <6>1
          <6>2. currentTerm[c] > T OBVIOUS
          <6>. USE <6>2
          <6>3. CASE HRVFSent(i, currentTerm[c], c)
            <7>1. currentTerm[i] >= currentTerm[c] BY <6>3 DEF HRInv, HRInvVote
            <7>. QED BY <7>1
          <6>4. CASE pendingVote[i] # Nil /\ pendingVote[i] = [candidate |-> c, term |-> currentTerm[c]]
            <7>1. pendingVote[i].term <= currentTerm[i] BY <6>4 DEF HRInv, HRInvTerm, HRTermOK
            <7>. QED BY <7>1, <6>4
          <6>. QED BY <6>3, <6>4 DEF HRVF
        <5>. QED BY <5>4 DEF HRVoteLog
      <4>6. HRElecAck(l, k)'
        <5>. SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l], ~HRHasK(e.entries, log'[l], k)
             PROVE \/ \E e2 \in electionHistory' :
                         currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                   \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                         /\ IsQuorum(Q, HRCfgOf(e.entries))
                         /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
          BY DEF HRElecAck
        <5>1. \/ \E e2 \in electionHistory :
                    currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
              \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                    /\ IsQuorum(Q, HRCfgOf(e.entries))
                    /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
          BY DEF HRElecAck
        <5>2. ASSUME NEW Q \in SUBSET HRCfgOf(e.entries),
                     \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
              PROVE \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
          <6>. USE <5>2
          <6>. SUFFICES ASSUME NEW v \in Q PROVE currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
            OBVIOUS
          <6>0. v \in Server BY <4>3
          <6>1. currentTerm'[v] > currentTerm'[l] BY <5>2, <6>0 DEF AHTermMono, HRTypeOK
          <6>2. v \notin HRAcks(l, k)'
            <7>. SUFFICES ASSUME v \in HRAcks(l, k)' PROVE FALSE OBVIOUS
            <7>1. v = i /\ currentTerm[l] = T BY <5>2
            <7>. QED BY <7>1, <5>2
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>4, <4>5, <4>6
    <3>. QED BY <3>20, <3>21, <3>22, <3>23, <3>24, <3>25, <3>26, <3>27, <3>28, <3>29, <3>30, <3>31,
                <3>33, <3>34, <3>35, <3>36, <3>37, <3>38, <3>39, <3>40, <3>41 DEF HRInv
  <2>q94.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, NEW s \in Server,
                              AHX_Propose(i, s)
    PROVE HRInv'
    <3>. USE <2>q94
    <3>. USE DEF GivenInvariant
    <3>. DEFINE t == currentTerm[i]
    <3>. DEFINE x == AHCfgEnt(i, s)
    <3>. DEFINE NC == AHNewCfg(i, s)
    <3>. DEFINE NL == Append(log[i], x)
    <3>. DEFINE n == Len(log[i]) + 1
    <3>. DEFINE ci == commitIndex[i]
    <3>0. /\ NC \in SUBSET Server /\ x \in HREntry /\ x.term = t /\ x.type = ConfigEntry /\ x.config = NC
          /\ log[i] \in Seq(HREntry) /\ log'[i] = NL /\ state[i] = Leader /\ t \in Nat
          /\ NL \in Seq(HREntry) /\ Len(NL) = n /\ NL[n] = x
          /\ \A j \in 1..Len(log[i]) : NL[j] = log[i][j]
          /\ ci \in Nat /\ ci > 0 /\ ci <= Len(log[i]) /\ log[i][ci].term = t
          /\ committedConfigIndex[i] = latestConfigIndex[i]
          /\ latestConfigIndex[i] \in Nat /\ latestConfigIndex[i] <= Len(log[i])
      <4>1. NC \in SUBSET Server BY DEF AHX_Propose, AHNewCfg, HRTypeOK
      <4>2. ci <= Len(log[i])
        <5>1. PICK a \in HRACH : Len(a.entries) = ci /\ HRPre(a.entries, log[i])
          BY DEF AHX_Propose, HRInv, HRInvCI
        <5>. QED BY <5>1 DEF HRPre
      <4>3. latestConfigIndex[i] <= Len(log[i]) BY DEF HRCfgInv
      <4>. QED BY <4>1, <4>2, <4>3, <1>q1005 DEF AHX_Propose, AHCfgEnt, HREntry, HRTypeOK
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK, AHX_Propose
    <3>. USE <3>1
    <3>2. AHAppPre(i, x)
      <4>1. \A l, v \in Server : matchIndex'[l][v] = matchIndex[l][v] \/ (l = i /\ matchIndex'[l][v] = 0)
        BY DEF AHX_Propose, HRTypeOK
      <4>. QED BY <4>1 DEF AHAppPre, AHX_Propose
    <3>3. /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
          /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
          /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
      BY <3>2, <2>q115
    \* key fact: the latest config index is committed
    <3>4. latestConfigIndex[i] <= ci
      <4>. SUFFICES ASSUME latestConfigIndex[i] > ci PROVE FALSE OBVIOUS
      <4>1. log[i][latestConfigIndex[i]].term < t BY DEF HRInv, HRInvCfgL
      <4>2. log[i] \in HRLogs BY DEF HRLogs
      <4>3. log[i][ci].term <= log[i][latestConfigIndex[i]].term BY <4>2, <2>q133 DEF HRInv
      <4>4. latestConfigIndex[i] \in 1..Len(log[i]) OBVIOUS
      <4>5. log[i][latestConfigIndex[i]].term \in Nat BY <4>4, <2>q132
      <4>. QED BY <4>1, <4>3, <4>5
    <3>. USE <3>4
    <3>5. \A k \in (ci+1)..Len(log[i]) : log[i][k].type # ConfigEntry
      <4>. SUFFICES ASSUME NEW k \in (ci+1)..Len(log[i]), log[i][k].type = ConfigEntry PROVE FALSE OBVIOUS
      <4>1. k > Max(ci, committedConfigIndex[i]) BY DEF Max
      <4>2. k = latestConfigIndex[i] BY <4>1 DEF HRCfgInv
      <4>. QED BY <4>2
    <3>. USE <3>5
    <3>6. PICK ei \in electionHistory : ei.server = i /\ ei.term = t BY DEF HRInv, HRInvLeader, HRLdrA
    <3>. USE <3>6
    <3>7. /\ HRPre(ei.entries, log[i])
          /\ \A j \in (Len(ei.entries)+1)..Len(log[i]) : log[i][j].term = t
          /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = t) => r <= Len(log[i])
          /\ ei.entries \in Seq(HREntry)
      <4>1. HRLRefOK(ei) BY DEF HRInv, HRInvLRef
      <4>. QED BY <4>1, <1>q1016 DEF HRLRefOK, HRInv
    <3>. USE <3>7
    <3>8. HRInvCfgS'
      <4>1. \A k \in (n+1)..Len(NL) : NL[k].type # ConfigEntry OBVIOUS
      <4>2. HRCfgOf(NL) = NC /\ LastConfigIndex(NL) = n BY <4>1, <2>q135
      <4>. QED BY <4>2 DEF HRInv, HRInvCfgS, AHX_Propose, HRTypeOK
    <3>9. HRInvCfgL'
      BY DEF HRInv, HRInvCfgL, AHX_Propose, HRTypeOK
    <3>10. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s2 \in Server, state'[s2] = Leader
           PROVE (HRLdrA(s2) /\ HRLdrB(s2) /\ HRLdrC(s2) /\ HRLdrD(s2) /\ HRLdrE(s2))'
        BY DEF HRInvLeader
      <4>0. state[s2] = Leader BY DEF AHX_Propose
      <4>1. HRLdrA(s2) /\ HRLdrB(s2) /\ HRLdrC(s2) /\ HRLdrD(s2) /\ HRLdrE(s2) BY <4>0 DEF HRInv, HRInvLeader
      <4>. USE <4>1
      <4>2. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>2
      <4>3. CASE s2 # i
        BY <4>3 DEF HRLdrA, HRLdrB, HRLdrC, HRLdrD, HRLdrE, AHX_Propose, HRTypeOK
      <4>4. CASE s2 = i
        <5>1. HRLdrA(s2)' BY DEF HRLdrA, AHX_Propose
        <5>2. HRLdrB(s2)' BY <4>4 DEF HRLdrB, AHX_Propose, HRTypeOK
        <5>3. HRLdrC(s2)'
          <6>. SUFFICES ASSUME NEW mm \in DOMAIN messages', mm.mtype = AppendEntriesResponse, mm.mdest = s2,
                               mm.mterm = currentTerm'[s2], mm.msuccess = TRUE
               PROVE mm.mmatchIndex <= Len(log'[s2]) BY DEF HRLdrC
          <6>1. mm \in DOMAIN messages /\ currentTerm'[s2] = currentTerm[s2] BY DEF AHX_Propose
          <6>. USE <6>1
          <6>2. mm.mmatchIndex <= Len(log[s2]) BY DEF HRLdrC
          <6>3. mm \in HRMsgAEResp BY <1>q1008
          <6>4. mm.mmatchIndex \in Nat BY <6>3 DEF HRMsgAEResp
          <6>. QED BY <6>2, <6>4, <4>4
        <5>4. HRLdrD(s2)' BY DEF HRLdrD, AHX_Propose
        <5>5. HRLdrE(s2)'
          <6>. SUFFICES ASSUME NEW p \in 1..Len(NL), NL[p].type = ConfigEntry, NL[p].term = t,
                               p # n
               PROVE p <= ci
            BY <4>4 DEF HRLdrE, AHX_Propose, HRTypeOK
          <6>1. p \in 1..Len(log[i]) /\ log[i][p] = NL[p] OBVIOUS
          <6>. QED BY <6>1
        <5>. QED BY <5>1, <5>2, <5>3, <5>4, <5>5
      <4>. QED BY <4>3, <4>4
    <3>11. HRInvCfgE'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>1
      <4>2. \A r \in Nat : \A z : HRInPE(r, z)' => (HRInPE(r, z) \/ (r = n /\ z = x))
        <5>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)' PROVE HRInPE(r, z) \/ (r = n /\ z = x)
          OBVIOUS
        <5>1. CASE \E L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z
          <6>1. PICK L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z BY <5>1
          <6>. USE <6>1
          <6>2. L \in HRLogs \/ L = NL
            <7>1. \A s0 \in Server : s0 # i => log'[s0] = log[s0] BY DEF AHX_Propose, HRTypeOK
            <7>2. HRLogs' \subseteq HRLogs \cup {NL} BY <7>1 DEF HRLogs
            <7>. QED BY <7>2
          <6>3. CASE L = NL /\ r = n BY <6>3
          <6>4. CASE L = NL /\ r # n
            <7>1. r \in 1..Len(log[i]) /\ z = log[i][r] BY <6>4
            <7>. QED BY <7>1 DEF HRInPE, HRLogs
          <6>5. CASE L \in HRLogs BY <6>5 DEF HRInPE
          <6>. QED BY <6>2, <6>3, <6>4, <6>5
        <5>2. CASE \E m \in HRAE' : \E j \in 1..Len(m.mentries) : r = m.mprevLogIndex + j /\ m.mentries[j] = z
          BY <5>2 DEF HRInPE, HRAE, AHX_Propose
        <5>. QED BY <5>1, <5>2 DEF HRInPE
      <4>. USE <4>2
      <4>3. \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = t) => r < n OBVIOUS
      \* existing config entries remain OK
      <4>4. ASSUME NEW r \in Nat, NEW z, HRInPE(r, z), z.type = ConfigEntry PROVE HRCfgEntryOK(z, r)'
        <5>. USE <4>4
        <5>1. HRCfgEntryOK(z, r) BY <4>4 DEF HRInv, HRInvCfgE
        <5>2. PICK a \in HRACH :
                 /\ a.term = z.term
                 /\ Len(a.entries) < r
                 /\ HRAdj(HRCfgOf(a.entries), z.config)
                 /\ \A r2 \in Nat : \A z2 : (HRInPE(r2, z2) /\ z2.term = z.term /\ Len(a.entries) < r2 /\ r2 < r)
                                        => z2.type # ConfigEntry
          BY <5>1 DEF HRCfgEntryOK
        <5>. USE <5>2
        <5>3. \A r2 \in Nat : \A z2 : (HRInPE(r2, z2)' /\ z2.term = z.term /\ Len(a.entries) < r2 /\ r2 < r)
                                        => z2.type # ConfigEntry
          <6>. SUFFICES ASSUME NEW r2 \in Nat, NEW z2, HRInPE(r2, z2)', z2.term = z.term,
                               Len(a.entries) < r2, r2 < r
               PROVE z2.type # ConfigEntry OBVIOUS
          <6>1. CASE HRInPE(r2, z2) BY <6>1
          <6>2. CASE r2 = n /\ z2 = x
            <7>1. z.term = t BY <6>2
            <7>2. r < n BY <7>1, <4>3, <4>4
            <7>. QED BY <7>2, <6>2
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>3 DEF HRCfgEntryOK
      \* the new config entry
      <4>5. \A xx \in {x} : \A nn \in {n} : HRCfgEntryOK(xx, nn)'
        <5>. SUFFICES ASSUME NEW xx \in {x}, NEW nn \in {n} PROVE HRCfgEntryOK(xx, nn)' OBVIOUS
        <5>0. xx = x /\ nn = n OBVIOUS
        <5>1. PICK a \in HRACH : a.term <= t /\ Len(a.entries) = ci /\ HRPre(a.entries, log[i])
          BY DEF HRInv, HRInvCI
        <5>. USE <5>1
        <5>2. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term
          BY <1>q1022 DEF HRInv
        <5>. USE <5>2
        <5>3. a.term = t BY DEF HRPre
        <5>. USE <5>3
        <5>4. HRCfgOf(a.entries) = latestConfig[i]
          <6>1. \A k \in (Len(a.entries)+1)..Len(log[i]) : log[i][k].type # ConfigEntry OBVIOUS
          <6>2. HRCfgOf(log[i]) = HRCfgOf(a.entries) BY <6>1, <2>q134
          <6>. QED BY <6>2 DEF HRInv, HRInvCfgS
        <5>5. HRAdj(HRCfgOf(a.entries), NC)
          BY <5>4 DEF HRAdj, AHNewCfg, AHX_Propose, HRTypeOK
        <5>6. \A r2 \in Nat : \A z2 : (HRInPE(r2, z2)' /\ z2.term = t /\ ci < r2 /\ r2 < n)
                                        => z2.type # ConfigEntry
          <6>. SUFFICES ASSUME NEW r2 \in Nat, NEW z2, HRInPE(r2, z2)', z2.term = t, ci < r2, r2 < n
               PROVE z2.type # ConfigEntry OBVIOUS
          <6>1. HRInPE(r2, z2) OBVIOUS
          <6>. USE <6>1
          <6>2. r2 \in 1..Len(log[i]) OBVIOUS
          <6>. USE <6>2
          <6>3. Len(ei.entries) < Len(a.entries)
            <7>1. HREPAt(a.entries, Len(a.entries)) BY <1>q1019 DEF HRInv
            <7>2. PICK e \in electionHistory : e.term = a.term /\ Len(e.entries) < Len(a.entries)
              BY <7>1 DEF HREPAt
            <7>. USE <7>2
            <7>3. e = ei BY DEF HRInv, HRInvElectU
            <7>. QED BY <7>3
          <6>4. log[i][r2].term = t BY <6>3
          <6>5. HRInPE(r2, log[i][r2]) BY DEF HRInPE, HRLogs
          <6>6. z2 = log[i][r2] BY <6>4, <6>5, <1>q1015 DEF HRInv
          <6>7. r2 \in (ci+1)..Len(log[i]) OBVIOUS
          <6>. QED BY <6>6, <6>7
        <5>. QED BY <5>0, <5>5, <5>6 DEF HRCfgEntryOK
      <4>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.type = ConfigEntry PROVE HRCfgEntryOK(z, r)'
        BY DEF HRInvCfgE
      <4>6. CASE HRInPE(r, z) BY <4>6, <4>4
      <4>7. CASE r = n /\ z = x
        <5>1. z \in {x} /\ r \in {n} BY <4>7
        <5>. QED BY <5>1, <4>5
      <4>. QED BY <4>6, <4>7
    <3>. QED BY <3>3, <3>8, <3>9, <3>10, <3>11 DEF HRInv
  <2>q93.
                      ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, NEW v \in Values,
                             AHX_Client(i, v)
    PROVE HRInv'
    <3>. USE <2>q93
    <3>. USE DEF GivenInvariant
    <3>. DEFINE x == AHValEnt(i, v)
    <3>. DEFINE NL == Append(log[i], x)
    <3>. DEFINE n == Len(log[i]) + 1
    <3>0. /\ x \in HREntry /\ x.term = currentTerm[i] /\ x.type = ValueEntry
          /\ log[i] \in Seq(HREntry) /\ log'[i] = NL /\ state[i] = Leader
          /\ NL \in Seq(HREntry) /\ Len(NL) = n /\ NL[n] = x
          /\ \A j \in 1..Len(log[i]) : NL[j] = log[i][j]
      BY DEF AHX_Client, AHValEnt, HREntry, HRTypeOK
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK, AHX_Client
    <3>. USE <3>1
    <3>2. AHAppPre(i, x) BY DEF AHAppPre, AHX_Client
    <3>3. /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
          /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
          /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
      BY <3>2, <2>q115
    <3>4. HRInvCfgS'
      <4>1. \A k \in (Len(log[i])+1)..Len(NL) : NL[k].type # ConfigEntry BY <1>q1005
      <4>2. HRPre(log[i], NL) BY DEF HRPre
      <4>3. HRCfgOf(NL) = HRCfgOf(log[i]) /\ LastConfigIndex(NL) = LastConfigIndex(log[i])
        BY <4>1, <4>2, <2>q134
      <4>. QED BY <4>3 DEF HRInv, HRInvCfgS, AHX_Client, HRTypeOK
    <3>5. HRInvCfgL'
      <4>1. \A s \in Server : latestConfigIndex[s] <= Len(log[s]) BY DEF HRCfgInv
      <4>. QED BY <4>1 DEF HRInv, HRInvCfgL, AHX_Client, HRTypeOK
    <3>6. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
           PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
        BY DEF HRInvLeader
      <4>0. state[s] = Leader BY DEF AHX_Client
      <4>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY <4>0 DEF HRInv, HRInvLeader
      <4>. USE <4>1
      <4>2. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>2
      <4>3. CASE s # i
        BY <4>3 DEF HRLdrA, HRLdrB, HRLdrC, HRLdrD, HRLdrE, AHX_Client, HRTypeOK
      <4>4. CASE s = i
        <5>1. HRLdrA(s)' BY DEF HRLdrA, AHX_Client
        <5>2. HRLdrB(s)' BY <4>4 DEF HRLdrB, AHX_Client, HRTypeOK
        <5>3. HRLdrC(s)'
          <6>. SUFFICES ASSUME NEW mm \in DOMAIN messages', mm.mtype = AppendEntriesResponse, mm.mdest = s,
                               mm.mterm = currentTerm'[s], mm.msuccess = TRUE
               PROVE mm.mmatchIndex <= Len(log'[s]) BY DEF HRLdrC
          <6>1. mm \in DOMAIN messages /\ currentTerm'[s] = currentTerm[s] BY DEF AHX_Client
          <6>. USE <6>1
          <6>2. mm.mmatchIndex <= Len(log[s]) BY DEF HRLdrC
          <6>3. mm \in HRMsgAEResp BY <1>q1008
          <6>4. mm.mmatchIndex \in Nat BY <6>3 DEF HRMsgAEResp
          <6>. QED BY <6>2, <6>4, <4>4
        <5>4. HRLdrD(s)' BY DEF HRLdrD, AHX_Client
        <5>5. HRLdrE(s)' BY <4>4, <1>q1005 DEF HRLdrE, AHX_Client, HRTypeOK
        <5>. QED BY <5>1, <5>2, <5>3, <5>4, <5>5
      <4>. QED BY <4>3, <4>4
    <3>7. HRInvCfgE'
      <4>1. \A r \in Nat : \A z : HRInPE(r, z)' => (HRInPE(r, z) \/ z.type # ConfigEntry)
        <5>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)' PROVE HRInPE(r, z) \/ z.type # ConfigEntry
          OBVIOUS
        <5>1. CASE \E L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z
          <6>1. PICK L \in HRLogs' : r \in 1..Len(L) /\ L[r] = z BY <5>1
          <6>. USE <6>1
          <6>2. L \in HRLogs \/ L = NL
            <7>1. \A s0 \in Server : s0 # i => log'[s0] = log[s0] BY DEF AHX_Client, HRTypeOK
            <7>2. HRLogs' \subseteq HRLogs \cup {NL} BY <7>1 DEF HRLogs
            <7>. QED BY <7>2
          <6>3. CASE L = NL /\ r = n BY <6>3, <1>q1005
          <6>4. CASE L = NL /\ r # n
            <7>1. r \in 1..Len(log[i]) /\ z = log[i][r] BY <6>4
            <7>. QED BY <7>1 DEF HRInPE, HRLogs
          <6>5. CASE L \in HRLogs BY <6>5 DEF HRInPE
          <6>. QED BY <6>2, <6>3, <6>4, <6>5
        <5>2. CASE \E m \in HRAE' : \E j \in 1..Len(m.mentries) : r = m.mprevLogIndex + j /\ m.mentries[j] = z
          BY <5>2 DEF HRInPE, HRAE, AHX_Client
        <5>. QED BY <5>1, <5>2 DEF HRInPE
      <4>. USE <4>1
      <4>2. HRACH' = HRACH BY <1>q1027
      <4>. SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.type = ConfigEntry PROVE HRCfgEntryOK(z, r)'
        BY DEF HRInvCfgE
      <4>3. HRCfgEntryOK(z, r) BY DEF HRInv, HRInvCfgE
      <4>. QED BY <4>2, <4>3 DEF HRCfgEntryOK
    <3>. QED BY <3>3, <3>4, <3>5, <3>6, <3>7 DEF HRInv
  <2>q92.
                      ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                             AHX_RVReqD(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q92
    <3>. USE DEF GivenInvariant
    <3>. DEFINE i == m.mdest
    <3>. DEFINE c0 == m.msource
    <3>. DEFINE T == m.mterm
    <3>0. /\ i \in Server /\ c0 \in Server /\ c0 # i /\ T \in Nat /\ T > currentTerm[i]
          /\ currentTerm[i] \in Nat /\ pendingVote[i] = Nil
          /\ T <= currentTerm[c0] /\ m.mtype = RequestVoteRequest
      <4>1. i \in Server /\ c0 \in Server /\ c0 # i /\ T \in Nat BY <1>q1008, <2>q140 DEF HRInv
      <4>2. T > currentTerm[i] /\ pendingVote[i] = Nil /\ m.mtype = RequestVoteRequest BY DEF AHX_RVReqD, AHRVPre
      <4>. USE <4>2
      <4>3. T <= currentTerm[c0] BY DEF HRInv, HRInvMsgTerm, HRMsgTermOK
      <4>. QED BY <4>1, <4>3 DEF HRTypeOK
    <3>. USE <3>0
    <3>0b. /\ AHRVPre(i, m) /\ AHCanGrant(i, m)
           /\ currentTerm'[i] = T /\ votedFor'[i] = c0 /\ state'[i] = Follower /\ persistedTerm'[i] = T
           /\ pendingVote'[i] = [candidate |-> c0, term |-> T]
           /\ \A s \in Server : s # i =>
                /\ currentTerm'[s] = currentTerm[s] /\ votedFor'[s] = votedFor[s]
                /\ state'[s] = state[s] /\ persistedTerm'[s] = persistedTerm[s]
                /\ pendingVote'[s] = pendingVote[s]
           /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, votesGranted, leaseContact, diskBlocked,
                          latestConfig, committedConfigIndex, latestConfigIndex, persistedVoteTerm, persistedVotedFor>>
           /\ DOMAIN messages' \subseteq DOMAIN messages
      BY DEF AHX_RVReqD, HRTypeOK
    <3>0c. \A s \in Server :
             /\ currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat
             /\ persistedTerm[s] \in Nat /\ persistedTerm'[s] \in Nat
             /\ persistedVoteTerm[s] \in Nat /\ persistedVoteTerm'[s] \in Nat
             /\ votedFor[s] \in Server \cup {Nil} /\ votedFor'[s] \in Server \cup {Nil}
             /\ persistedVotedFor[s] \in Server \cup {Nil} /\ persistedVotedFor'[s] \in Server \cup {Nil}
             /\ state[s] \in {Follower, Candidate, Leader} /\ state'[s] \in {Follower, Candidate, Leader}
             /\ log[s] \in Seq(HREntry) /\ log'[s] \in Seq(HREntry)
             /\ pendingVote[s] \in HRPending \cup {Nil} /\ pendingVote'[s] \in HRPending \cup {Nil}
             /\ votesGranted[s] \in SUBSET Server /\ votesGranted'[s] \in SUBSET Server
             /\ commitIndex[s] \in Nat /\ commitIndex'[s] \in Nat
      BY DEF HRTypeOK
    <3>. USE <3>0b, <3>0c
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125, <1>q1005
    <3>. USE <3>1
    <3>2. AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        OBVIOUS
      <4>. QED BY <4>1 DEF AHVFSentSub, HRVFSent
    <3>. USE <3>2
    <3>3. ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HRVF(v, t, c)'
          PROVE HRVF(v, t, c) \/ (v = i /\ t = T /\ c = c0)
      <4>. USE <3>3
      <4>1. CASE HRVFSent(v, t, c)' BY <4>1 DEF AHVFSentSub, HRVF
      <4>2. CASE pendingVote'[v] # Nil /\ pendingVote'[v] = [candidate |-> c, term |-> t]
        <5>1. CASE v = i BY <4>2, <5>1
        <5>2. CASE v # i BY <4>2, <5>2 DEF HRVF
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>1, <4>2 DEF HRVF
    <3>4. \A c \in Server : ~HRVF(i, T, c)
      <4>. SUFFICES ASSUME NEW c \in Server, HRVF(i, T, c) PROVE FALSE OBVIOUS
      <4>1. CASE HRVFSent(i, T, c)
        <5>1. currentTerm[i] >= T BY <4>1 DEF HRInv, HRInvVote
        <5>. QED BY <5>1
      <4>. QED BY <4>1 DEF HRVF
    <3>5. AHLockStable BY DEF AHLockStable
    <3>. USE <3>5
    <3>5b. HRAE' \subseteq HRAE BY DEF HRAE
    <3>. USE <3>5b
    <3>6. AHStdFrame0
      <4>1. AHInPESub
        <5>1. HRLogs' = HRLogs BY <1>q1026
        <5>2. HRAE' \subseteq HRAE OBVIOUS
        <5>. QED BY <5>1, <5>2, <1>q1029
      <4>2. AHElTermStable
        <5>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
             PROVE currentTerm[e.server] = e.term BY DEF AHElTermStable
        <5>1. e.server \in Server /\ e.term <= currentTerm[e.server]
          BY <1>q1016 DEF HRInv, HRInvElectQ, HRElectOK
        <5>. QED BY <5>1
      <4>3. AHTermMono BY DEF AHTermMono
      <4>4. AHCandStable BY <1>q1005 DEF AHCandStable
      <4>5. AHLeaderStable BY <1>q1005 DEF AHLeaderStable
      <4>6. AHNewMsgOK BY DEF AHNewMsgOK
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <4>5, <4>6 DEF AHStdFrame0
    <3>. USE <3>6
    <3>7. /\ HRInvHist' /\ HRInvMsgTerm' /\ HRInvElectU'
          /\ HRInvEP' /\ HRInvTU' /\ HRInvTermBnd'
          /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP'
          /\ HRInvCfgE' /\ HRInvCfgL'
      BY <1>q1055
    <3>8. HRInvLeader' BY <2>q108, <1>q1005 DEF AHLeaderStable2
    <3>9. HRInvMsgOK' /\ HRInvLRef' BY <1>q1058
    <3>10. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. USE <4>1
      <4>2. CASE s # i BY <4>2 DEF HRTermOK
      <4>3. CASE s = i
        <5>1. persistedVoteTerm[i] <= currentTerm[i] /\ persistedVoteTerm[i] \in Nat BY <4>3 DEF HRTermOK
        <5>. QED BY <4>3, <5>1, <1>q1005 DEF HRTermOK
      <4>. QED BY <4>2, <4>3
    <3>11. HRInvCfgS' BY <1>q1054 DEF HRInv
    <3>12. HRInvVote'
      <4>1. ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HRVFSent(v, t, c)'
            PROVE /\ t <= currentTerm'[c]
                  /\ \/ currentTerm'[v] > t
                     \/ /\ currentTerm'[v] = t /\ votedFor'[v] = c
                        /\ persistedVoteTerm'[v] = t /\ persistedVotedFor'[v] = c
        <5>. USE <4>1
        <5>1. HRVFSent(v, t, c) BY <4>1 DEF AHVFSentSub
        <5>2. /\ t <= currentTerm[c]
              /\ \/ currentTerm[v] > t
                 \/ /\ currentTerm[v] = t /\ votedFor[v] = c
                    /\ persistedVoteTerm[v] = t /\ persistedVotedFor[v] = c
          BY <5>1 DEF HRInv, HRInvVote
        <5>. QED BY <5>2 DEF AHLockStable
      <4>2. ASSUME NEW v \in Server, pendingVote'[v] # Nil
            PROVE /\ pendingVote'[v].candidate # v
                  /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
        <5>. USE <4>2
        <5>1. CASE v = i BY <5>1
        <5>2. CASE v # i
          <6>1. pendingVote'[v] = pendingVote[v] /\ pendingVote[v] \in HRPending BY <5>2, <4>2
          <6>. USE <6>1
          <6>2. pendingVote[v].candidate \in Server /\ pendingVote[v].term \in Nat BY DEF HRPending
          <6>. USE <6>2
          <6>3. pendingVote[v].candidate # v /\ pendingVote[v].term <= currentTerm[pendingVote[v].candidate]
            BY <4>2 DEF HRInv, HRInvVote
          <6>4. currentTerm'[pendingVote[v].candidate] >= currentTerm[pendingVote[v].candidate]
            OBVIOUS
          <6>. QED BY <6>3, <6>4
        <5>. QED BY <5>1, <5>2
      <4>3. ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW t \in Nat,
                   HRVF(v, t, c1)', HRVF(v, t, c2)'
            PROVE c1 = c2
        <5>. USE <4>3
        <5>1. HRVF(v, t, c1) \/ (v = i /\ t = T /\ c1 = c0) BY <4>3, <3>3
        <5>2. HRVF(v, t, c2) \/ (v = i /\ t = T /\ c2 = c0) BY <4>3, <3>3
        <5>. QED BY <5>1, <5>2, <3>4 DEF HRInv, HRInvVote
      <4>. QED BY <4>1, <4>2, <4>3 DEF HRInvVote
    <3>13. HRInvElectQ'
      <4>. SUFFICES ASSUME NEW e \in electionHistory PROVE HRElectOK(e)' BY DEF HRInvElectQ
      <4>1. HRElectOK(e) BY DEF HRInv, HRInvElectQ
      <4>. USE <4>1
      <4>2. e.server \in Server /\ e.term \in Nat /\ e.term <= currentTerm[e.server]
        BY <1>q1016 DEF HRInv, HRElectOK
      <4>. USE <4>2
      <4>3. PICK Qe \in SUBSET HRCfgOf(e.entries) :
               IsQuorum(Qe, HRCfgOf(e.entries)) /\ \A v \in Qe : HRLocked(v, e.term, e.server)
        BY DEF HRElectOK
      <4>. USE <4>3
      <4>4. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1016, <1>q1007 DEF HRInv
      <4>5. \A v \in Qe : HRLocked(v, e.term, e.server)'
        <5>. SUFFICES ASSUME NEW v \in Qe PROVE HRLocked(v, e.term, e.server)' OBVIOUS
        <5>1. v \in Server /\ HRLocked(v, e.term, e.server) BY <4>4
        <5>. USE <5>1
        <5>2. \/ currentTerm'[v] > e.term
              \/ /\ currentTerm'[v] = e.term /\ votedFor'[v] = e.server
                 /\ persistedVoteTerm'[v] = e.term /\ persistedVotedFor'[v] = e.server
          BY DEF HRLocked, AHLockStable
        <5>3. currentTerm[v] >= e.term BY DEF HRLocked
        <5>4. \A c2 \in Server : HRVF(v, e.term, c2)' => c2 = e.server
          <6>. SUFFICES ASSUME NEW c2 \in Server, HRVF(v, e.term, c2)' PROVE c2 = e.server OBVIOUS
          <6>1. HRVF(v, e.term, c2) \/ (v = i /\ e.term = T /\ c2 = c0) BY <3>3
          <6>2. ~(v = i /\ e.term = T) BY <5>3
          <6>. QED BY <6>1, <6>2 DEF HRLocked
        <5>. QED BY <5>2, <5>4 DEF HRLocked
      <4>6. e.term >= 1 /\ e.term <= currentTerm'[e.server] BY DEF HRElectOK
      <4>7. currentTerm'[e.server] = e.term => state'[e.server] # Candidate
        BY <1>q1005 DEF HRElectOK
      <4>. QED BY <4>5, <4>6, <4>7 DEF HRElectOK
    <3>14. HRInvHolder'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>1
      <4>. SUFFICES ASSUME NEW a \in HRACH
           PROVE \E Q \in SUBSET Server, C \in SUBSET Server :
                    /\ Q \subseteq C /\ IsQuorum(Q, C)
                    /\ HRCommitCfgOK(a, C)'
                    /\ \A v \in Q : HRHolderOK(v, a)'
        BY DEF HRInvHolder
      <4>2. PICK Q \in SUBSET Server, C \in SUBSET Server :
               /\ Q \subseteq C /\ IsQuorum(Q, C)
               /\ HRCommitCfgOK(a, C)
               /\ \A v \in Q : HRHolderOK(v, a)
        BY DEF HRInv, HRInvHolder
      <4>. USE <4>2
      <4>3. HRCommitCfgOK(a, C)'
        <5>1. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
                 (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
          <6>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
               PROVE currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server])
            OBVIOUS
          <6>1. e.server \in Server BY <1>q1016 DEF HRInv
          <6>2. currentTerm[e.server] = e.term BY DEF AHStdFrame0, AHElTermStable
          <6>3. log[e.server] \in Seq(HREntry) /\ log'[e.server] = log[e.server] BY <6>1
          <6>. QED BY <6>2, <6>3
        <5>2. ASSUME HRCaseB(a, C) PROVE HRCaseB(a, C)'
          <6>. USE <5>2
          <6>1. AHInPEWeak BY <1>q1030 DEF AHStdFrame0
          <6>2. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
                  (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
            BY <5>1
          <6>3. HRACH \subseteq HRACH' OBVIOUS
          <6>. QED BY <5>2, <6>1, <6>2, <6>3, <1>q1042 DEF HRInv
        <5>. QED BY <5>2 DEF HRCommitCfgOK
      <4>4. \A v \in Q : HRHolderOK(v, a)'
        <5>. SUFFICES ASSUME NEW v \in Q PROVE HRHolderOK(v, a)' OBVIOUS
        <5>1. HRHolderOK(v, a) OBVIOUS
        <5>. USE <5>1
        <5>2. a.term \in Nat BY <1>q1022 DEF HRInv
        <5>3. HRHolds(v, a)' BY <5>2 DEF HRHolderOK, HRHolds
        <5>4. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > a.term,
                     HRVF(v, currentTerm[c], c)'
              PROVE HRPre(a.entries, log'[c])
          <6>. USE <5>4
          <6>1. c # i /\ state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
            BY <5>4, <1>q1005
          <6>. USE <6>1
          <6>2. currentTerm[c] \in Nat OBVIOUS
          <6>3. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T /\ c = c0) BY <6>2, <5>4, <3>3
          <6>4. CASE HRVF(v, currentTerm[c], c) BY <6>4, <5>4 DEF HRHolderOK
          <6>5. CASE v = i /\ currentTerm[c] = T /\ c = c0
            <7>1. HRPre(a.entries, log[i]) BY <6>5 DEF HRHolderOK, HRHolds
            <7>2. AHRVPre(i, m) /\ AHCanGrant(i, m) OBVIOUS
            <7>. QED BY <7>1, <7>2, <6>5, <2>q113
          <6>. QED BY <6>3, <6>4, <6>5
        <5>. QED BY <5>3, <5>4 DEF HRHolderOK
      <4>. QED BY <4>3, <4>4
    <3>15. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. state[l] = Leader /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ l # i
        BY <1>q1005 DEF HRTermEntry
      <4>. USE <4>0
      <4>1. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY DEF HRInv, HRInvAck
      <4>. USE <4>1
      <4>2. HRAcks(l, k)' \subseteq HRAcks(l, k)
        <5>1. matchIndex'[l] = matchIndex[l] /\ currentTerm'[l] = currentTerm[l] OBVIOUS
        <5>. QED BY <5>1 DEF HRAcks
      <4>. USE <4>2
      <4>3. \A x \in Server : currentTerm'[x] >= currentTerm[x] /\ currentTerm[x] \in Nat /\ currentTerm'[x] \in Nat
        OBVIOUS
      <4>. USE <4>3
      <4>4. HRAckLog(l, k)'
        <5>. SUFFICES ASSUME NEW v \in HRAcks(l, k)'
             PROVE /\ currentTerm'[v] >= currentTerm'[l]
                   /\ \/ HRHasK(log'[v], log'[l], k)
                      \/ \E e \in electionHistory' :
                            currentTerm'[l] < e.term /\ e.term <= currentTerm'[v] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRAckLog
        <5>1. v \in HRAcks(l, k) OBVIOUS
        <5>. USE <5>1
        <5>2. v \in Server BY DEF HRAcks
        <5>. USE <5>2
        <5>3. /\ currentTerm[v] >= currentTerm[l]
              /\ \/ HRHasK(log[v], log[l], k)
                 \/ \E e \in electionHistory :
                       currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
          BY DEF HRAckLog
        <5>4. \A e \in electionHistory : e.term \in Nat BY <1>q1016 DEF HRInv
        <5>5. currentTerm'[l] = currentTerm[l] /\ log'[v] = log[v] /\ log'[l] = log[l] OBVIOUS
        <5>. QED BY <5>3, <5>4, <5>5
      <4>5. HRVoteLog(l, k)'
        <5>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                             NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
             PROVE \/ HRHasK(log'[c], log'[l], k)
                   \/ \E e \in electionHistory' :
                         currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRVoteLog
        <5>0. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
        <5>. USE <5>0
        <5>1. c # i /\ state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
          BY <1>q1005
        <5>. USE <5>1
        <5>2. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T /\ c = c0) BY <3>3
        <5>3. CASE HRVF(v, currentTerm[c], c) BY <5>3 DEF HRVoteLog
        <5>4. CASE v = i /\ currentTerm[c] = T /\ c = c0
          <6>1. \/ HRHasK(log[i], log[l], k)
                \/ \E e \in electionHistory :
                      currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
            BY <5>4 DEF HRAckLog
          <6>2. AHRVPre(i, m) /\ AHCanGrant(i, m) OBVIOUS
          <6>3. HRHasK(log[i], log[l], k) =>
                  \/ HRHasK(log[c0], log[l], k)
                  \/ \E e \in electionHistory : currentTerm[l] < e.term /\ e.term <= currentTerm[c0]
                                                /\ ~HRHasK(e.entries, log[l], k)
            BY <6>2, <5>4, <2>q114
          <6>. QED BY <6>1, <6>3, <5>4, <1>q1016 DEF HRInv
        <5>. QED BY <5>2, <5>3, <5>4
      <4>6. HRElecAck(l, k)'
        <5>1. \A e \in electionHistory : HRCfgOf(e.entries) \in SUBSET Server
          BY <1>q1016, <1>q1007 DEF HRInv
        <5>. QED BY <5>1 DEF HRElecAck
      <4>. QED BY <4>4, <4>5, <4>6
    <3>. QED BY <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, <3>13, <3>14, <3>15 DEF HRInv
  <2>q91.
                      ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                             AHX_RVReqC(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q91
    <3>. USE DEF GivenInvariant
    <3>. DEFINE i == m.mdest
    <3>. DEFINE c0 == m.msource
    <3>. DEFINE T == currentTerm[i]
    <3>. DEFINE R == AHRVResp(i, T, TRUE, c0)
    <3>0. /\ i \in Server /\ c0 \in Server /\ c0 # i /\ T \in Nat /\ m.mterm = T
          /\ pendingVote[i] = Nil /\ votedFor[i] \in {Nil, c0} /\ state[i] = Follower
          /\ T <= currentTerm[c0] /\ m.mtype = RequestVoteRequest
      <4>1. i \in Server /\ c0 \in Server /\ c0 # i BY <1>q1008, <2>q140 DEF HRInv
      <4>. USE <4>1
      <4>2. m.mterm = T /\ pendingVote[i] = Nil /\ m.mtype = RequestVoteRequest BY DEF AHX_RVReqC, AHRVPre
      <4>. USE <4>2
      <4>3. votedFor[i] \in {Nil, c0} BY DEF AHX_RVReqC, AHCanGrant
      <4>4. state[i] # Follower => votedFor[i] = i BY DEF HRInv, HRInvTerm, HRTermOK
      <4>5. Nil \notin Server BY SentinelDomain
      <4>6. T <= currentTerm[c0] BY DEF HRInv, HRInvMsgTerm, HRMsgTermOK
      <4>. QED BY <4>3, <4>4, <4>5, <4>6 DEF HRTypeOK
    <3>. USE <3>0
    <3>0b. /\ AHRVPre(i, m) /\ AHCanGrant(i, m)
           /\ votedFor'[i] = c0 /\ persistedVoteTerm'[i] = T /\ persistedVotedFor'[i] = c0
           /\ \A s \in Server : s # i =>
                /\ votedFor'[s] = votedFor[s] /\ persistedVoteTerm'[s] = persistedVoteTerm[s]
                /\ persistedVotedFor'[s] = persistedVotedFor[s]
           /\ UNCHANGED <<currentTerm, log, state, commitIndex, nextIndex, matchIndex, votesGranted, leaseContact,
                          diskBlocked, latestConfig, committedConfigIndex, latestConfigIndex, persistedTerm, pendingVote>>
           /\ DOMAIN messages' \subseteq DOMAIN messages \cup {R}
      BY DEF AHX_RVReqC, HRTypeOK
    <3>0c. \A s \in Server :
             /\ currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat
             /\ persistedTerm[s] \in Nat /\ persistedTerm'[s] \in Nat
             /\ persistedVoteTerm[s] \in Nat /\ persistedVoteTerm'[s] \in Nat
             /\ votedFor[s] \in Server \cup {Nil} /\ votedFor'[s] \in Server \cup {Nil}
             /\ persistedVotedFor[s] \in Server \cup {Nil} /\ persistedVotedFor'[s] \in Server \cup {Nil}
             /\ state[s] \in {Follower, Candidate, Leader} /\ state'[s] \in {Follower, Candidate, Leader}
             /\ log[s] \in Seq(HREntry) /\ log'[s] \in Seq(HREntry)
             /\ pendingVote[s] \in HRPending \cup {Nil} /\ pendingVote'[s] \in HRPending \cup {Nil}
             /\ votesGranted[s] \in SUBSET Server /\ votesGranted'[s] \in SUBSET Server
             /\ commitIndex[s] \in Nat /\ commitIndex'[s] \in Nat
      BY DEF HRTypeOK
    <3>. USE <3>0b, <3>0c
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125
    <3>. USE <3>1
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {R} OBVIOUS
    <3>. USE <3>2
    <3>3. ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HRVF(v, t, c)'
          PROVE HRVF(v, t, c) \/ (v = i /\ t = T /\ c = c0)
      <4>. USE <3>3
      <4>1. CASE \E mm \in DOMAIN messages' :
                   /\ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE
                   /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = t
        BY <4>1 DEF HRVF, HRVFSent, AHRVResp
      <4>2. CASE state'[c] # Follower /\ currentTerm'[c] = t /\ v \in votesGranted'[c]
        BY <4>2 DEF HRVF, HRVFSent
      <4>3. CASE pendingVote'[v] # Nil /\ pendingVote'[v] = [candidate |-> c, term |-> t]
        BY <4>3 DEF HRVF
      <4>. QED BY <4>1, <4>2, <4>3 DEF HRVF, HRVFSent
    <3>4. ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HRVFSent(v, t, c)'
          PROVE HRVFSent(v, t, c) \/ (v = i /\ t = T /\ c = c0)
      <4>. USE <3>4
      <4>1. CASE \E mm \in DOMAIN messages' :
                   /\ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE
                   /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = t
        BY <4>1 DEF HRVFSent, AHRVResp
      <4>2. CASE state'[c] # Follower /\ currentTerm'[c] = t /\ v \in votesGranted'[c]
        BY <4>2 DEF HRVFSent
      <4>. QED BY <4>1, <4>2 DEF HRVFSent
    <3>5. \A c \in Server : HRVF(i, T, c) => c = c0
      <4>. SUFFICES ASSUME NEW c \in Server, HRVF(i, T, c) PROVE c = c0 OBVIOUS
      <4>1. CASE HRVFSent(i, T, c)
        <5>1. currentTerm[i] = T /\ (currentTerm[i] > T \/ votedFor[i] = c) BY <4>1 DEF HRInv, HRInvVote
        <5>2. votedFor[i] = c BY <5>1
        <5>. QED BY <5>2, SentinelDomain
      <4>2. CASE ~HRVFSent(i, T, c) BY <4>2 DEF HRVF
      <4>. QED BY <4>1, <4>2
    <3>6. AHLockStable
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat,
                           \/ currentTerm[v] > t
                           \/ /\ currentTerm[v] = t /\ votedFor[v] = c
                              /\ persistedVoteTerm[v] = t /\ persistedVotedFor[v] = c
           PROVE \/ currentTerm'[v] > t
                 \/ /\ currentTerm'[v] = t /\ votedFor'[v] = c
                    /\ persistedVoteTerm'[v] = t /\ persistedVotedFor'[v] = c
        BY DEF AHLockStable
      <4>1. CASE v # i BY <4>1
      <4>2. CASE v = i BY <4>2, SentinelDomain
      <4>. QED BY <4>1, <4>2
    <3>. USE <3>6
    <3>7. AHInPESub /\ HRAE' \subseteq HRAE
      <4>1. HRLogs' = HRLogs BY <1>q1026
      <4>2. HRAE' \subseteq HRAE BY <1>q1028, <1>q1005 DEF AHRVResp
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>. USE <3>7
    <3>8. \A mm \in {R} : HRMsgTermOK(mm)' BY <1>q1005 DEF HRMsgTermOK, AHRVResp
    <3>9. AHStdFrame0
      BY <3>8, <1>q1005 DEF AHStdFrame0, AHTermMono, AHCandStable, AHPendStable, AHLeaderStable, AHElTermStable, AHNewMsgOK, AHRVResp
    <3>. USE <3>9
    <3>10. /\ HRInvHist' /\ HRInvMsgTerm' /\ HRInvElectU'
           /\ HRInvEP' /\ HRInvTU' /\ HRInvTermBnd'
           /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP'
           /\ HRInvCfgE' /\ HRInvCfgL'
      BY <1>q1055
    <3>11. HRInvLeader' BY <2>q108 DEF AHLeaderStable2
    <3>12. HRInvMsgOK' /\ HRInvLRef' BY <1>q1058
    <3>13. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. USE <4>1
      <4>2. CASE s # i BY <4>2 DEF HRTermOK
      <4>3. CASE s = i BY <4>3, <1>q1005 DEF HRTermOK
      <4>. QED BY <4>2, <4>3
    <3>14. HRInvCfgS' BY <1>q1054 DEF HRInv
    <3>15. HRInvVote'
      <4>1. ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HRVFSent(v, t, c)'
            PROVE /\ t <= currentTerm'[c]
                  /\ \/ currentTerm'[v] > t
                     \/ /\ currentTerm'[v] = t /\ votedFor'[v] = c
                        /\ persistedVoteTerm'[v] = t /\ persistedVotedFor'[v] = c
        <5>. USE <4>1
        <5>1. CASE HRVFSent(v, t, c)
          <6>1. /\ t <= currentTerm[c]
                /\ \/ currentTerm[v] > t
                   \/ /\ currentTerm[v] = t /\ votedFor[v] = c
                      /\ persistedVoteTerm[v] = t /\ persistedVotedFor[v] = c
            BY <5>1 DEF HRInv, HRInvVote
          <6>. QED BY <6>1 DEF AHLockStable
        <5>2. CASE v = i /\ t = T /\ c = c0 BY <5>2
        <5>. QED BY <4>1, <5>1, <5>2, <3>4
      <4>2. ASSUME NEW v \in Server, pendingVote'[v] # Nil
            PROVE /\ pendingVote'[v].candidate # v
                  /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
        BY <4>2, <4>2 DEF HRInv, HRInvVote
      <4>3. ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW t \in Nat,
                   HRVF(v, t, c1)', HRVF(v, t, c2)'
            PROVE c1 = c2
        <5>. USE <4>3
        <5>1. HRVF(v, t, c1) \/ (v = i /\ t = T /\ c1 = c0) BY <4>3, <3>3
        <5>2. HRVF(v, t, c2) \/ (v = i /\ t = T /\ c2 = c0) BY <4>3, <3>3
        <5>. QED BY <5>1, <5>2, <3>5 DEF HRInv, HRInvVote
      <4>. QED BY <4>1, <4>2, <4>3 DEF HRInvVote
    <3>16. HRInvElectQ'
      <4>. SUFFICES ASSUME NEW e \in electionHistory PROVE HRElectOK(e)' BY DEF HRInvElectQ
      <4>1. HRElectOK(e) BY DEF HRInv, HRInvElectQ
      <4>. USE <4>1
      <4>2. e.server \in Server /\ e.term \in Nat BY <1>q1016 DEF HRInv
      <4>. USE <4>2
      <4>3. PICK Qe \in SUBSET HRCfgOf(e.entries) :
               IsQuorum(Qe, HRCfgOf(e.entries)) /\ \A v \in Qe : HRLocked(v, e.term, e.server)
        BY DEF HRElectOK
      <4>. USE <4>3
      <4>4. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1016, <1>q1007 DEF HRInv
      <4>5. \A v \in Qe : HRLocked(v, e.term, e.server)'
        <5>. SUFFICES ASSUME NEW v \in Qe PROVE HRLocked(v, e.term, e.server)' OBVIOUS
        <5>1. v \in Server /\ HRLocked(v, e.term, e.server) BY <4>4
        <5>. USE <5>1
        <5>2. \/ currentTerm'[v] > e.term
              \/ /\ currentTerm'[v] = e.term /\ votedFor'[v] = e.server
                 /\ persistedVoteTerm'[v] = e.term /\ persistedVotedFor'[v] = e.server
          BY DEF HRLocked, AHLockStable
        <5>3. \A c2 \in Server : HRVF(v, e.term, c2)' => c2 = e.server
          <6>. SUFFICES ASSUME NEW c2 \in Server, HRVF(v, e.term, c2)' PROVE c2 = e.server OBVIOUS
          <6>1. HRVF(v, e.term, c2) \/ (v = i /\ e.term = T /\ c2 = c0) BY <3>3
          <6>2. CASE HRVF(v, e.term, c2) BY <6>2 DEF HRLocked
          <6>3. CASE v = i /\ e.term = T /\ c2 = c0
            <7>1. currentTerm[i] > T \/ votedFor[i] = e.server BY <6>3 DEF HRLocked
            <7>2. votedFor[i] = e.server BY <7>1
            <7>. QED BY <7>2, <6>3, SentinelDomain
          <6>. QED BY <6>1, <6>2, <6>3
        <5>. QED BY <5>2, <5>3 DEF HRLocked
      <4>6. e.term >= 1 /\ e.term <= currentTerm'[e.server] BY DEF HRElectOK
      <4>7. currentTerm'[e.server] = e.term => state'[e.server] # Candidate BY DEF HRElectOK
      <4>. QED BY <4>5, <4>6, <4>7 DEF HRElectOK
    <3>17. HRInvHolder'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>1
      <4>. SUFFICES ASSUME NEW a \in HRACH
           PROVE \E Q \in SUBSET Server, C \in SUBSET Server :
                    /\ Q \subseteq C /\ IsQuorum(Q, C)
                    /\ HRCommitCfgOK(a, C)'
                    /\ \A v \in Q : HRHolderOK(v, a)'
        BY DEF HRInvHolder
      <4>2. PICK Q \in SUBSET Server, C \in SUBSET Server :
               /\ Q \subseteq C /\ IsQuorum(Q, C)
               /\ HRCommitCfgOK(a, C)
               /\ \A v \in Q : HRHolderOK(v, a)
        BY DEF HRInv, HRInvHolder
      <4>. USE <4>2
      <4>3. HRCommitCfgOK(a, C)'
        <5>1. ASSUME HRCaseB(a, C) PROVE HRCaseB(a, C)'
          <6>. USE <5>1
          <6>1. AHInPEWeak BY <1>q1030
          <6>2. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
                  (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
            BY <1>q1016 DEF HRInv
          <6>3. HRACH \subseteq HRACH' OBVIOUS
          <6>. QED BY <5>1, <6>1, <6>2, <6>3, <1>q1042 DEF HRInv
        <5>. QED BY <5>1 DEF HRCommitCfgOK
      <4>4. \A v \in Q : HRHolderOK(v, a)'
        <5>. SUFFICES ASSUME NEW v \in Q PROVE HRHolderOK(v, a)' OBVIOUS
        <5>1. HRHolderOK(v, a) OBVIOUS
        <5>. USE <5>1
        <5>2. HRHolds(v, a)' BY DEF HRHolderOK, HRHolds
        <5>3. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > a.term,
                     HRVF(v, currentTerm[c], c)'
              PROVE HRPre(a.entries, log'[c])
          <6>. USE <5>3
          <6>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
            BY <5>3
          <6>. USE <6>1
          <6>2. currentTerm[c] \in Nat OBVIOUS
          <6>3. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T /\ c = c0) BY <6>2, <5>3, <3>3
          <6>4. CASE HRVF(v, currentTerm[c], c) BY <6>4, <5>3 DEF HRHolderOK
          <6>5. CASE v = i /\ currentTerm[c] = T /\ c = c0
            <7>1. HRPre(a.entries, log[i]) BY <6>5 DEF HRHolderOK, HRHolds
            <7>2. AHRVPre(i, m) /\ AHCanGrant(i, m) OBVIOUS
            <7>. QED BY <7>1, <7>2, <6>5, <2>q113
          <6>. QED BY <6>3, <6>4, <6>5
        <5>. QED BY <5>2, <5>3 DEF HRHolderOK
      <4>. QED BY <4>3, <4>4
    <3>18. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. state[l] = Leader /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ l # i
        BY <1>q1005 DEF HRTermEntry
      <4>. USE <4>0
      <4>1. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY DEF HRInv, HRInvAck
      <4>. USE <4>1
      <4>2. HRAcks(l, k)' \subseteq HRAcks(l, k)
        <5>1. \A mm \in {R} : ~(mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE) BY <1>q1005 DEF AHRVResp
        <5>2. AHAcksSub BY <5>1, <1>q1032
        <5>. QED BY <5>2 DEF AHAcksSub
      <4>. USE <4>2
      <4>3. HRAckLog(l, k)' BY DEF HRAckLog
      <4>4. HRVoteLog(l, k)'
        <5>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                             NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
             PROVE \/ HRHasK(log'[c], log'[l], k)
                   \/ \E e \in electionHistory' :
                         currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRVoteLog
        <5>0. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
        <5>. USE <5>0
        <5>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] OBVIOUS
        <5>. USE <5>1
        <5>2. currentTerm[c] \in Nat OBVIOUS
        <5>3. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T /\ c = c0) BY <5>2, <3>3
        <5>4. CASE HRVF(v, currentTerm[c], c) BY <5>4 DEF HRVoteLog
        <5>5. CASE v = i /\ currentTerm[c] = T /\ c = c0
          <6>1. \/ HRHasK(log[i], log[l], k)
                \/ \E e \in electionHistory :
                      currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
            BY <5>5 DEF HRAckLog
          <6>2. AHRVPre(i, m) /\ AHCanGrant(i, m) OBVIOUS
          <6>3. HRHasK(log[i], log[l], k) =>
                  \/ HRHasK(log[c0], log[l], k)
                  \/ \E e \in electionHistory : currentTerm[l] < e.term /\ e.term <= currentTerm[c0]
                                                /\ ~HRHasK(e.entries, log[l], k)
            BY <6>2, <5>5, <2>q114
          <6>. QED BY <6>1, <6>3, <5>5
        <5>. QED BY <5>3, <5>4, <5>5
      <4>5. HRElecAck(l, k)'
        <5>1. \A e \in electionHistory : HRCfgOf(e.entries) \in SUBSET Server
          BY <1>q1016, <1>q1007 DEF HRInv
        <5>. QED BY <5>1 DEF HRElecAck
      <4>. QED BY <4>3, <4>4, <4>5
    <3>. QED BY <3>10, <3>11, <3>12, <3>13, <3>14, <3>15, <3>16, <3>17, <3>18 DEF HRInv
  <2>q90.
                     ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_Crash(i)
    PROVE HRInv'
    <3>. USE <2>q90
    <3>. USE DEF GivenInvariant
    <3>0. /\ currentTerm[i] = persistedTerm[i] /\ currentTerm' = currentTerm
          /\ log[i] \in Seq(HREntry) /\ persistedVoteTerm[i] <= currentTerm[i]
      <4>1. currentTerm[i] = persistedTerm[i] /\ persistedVoteTerm[i] <= currentTerm[i]
        BY DEF HRInv, HRInvTerm, HRTermOK
      <4>. USE <4>1
      <4>2. currentTerm' = currentTerm BY DEF AHX_Crash, HRTypeOK
      <4>. QED BY <4>2 DEF HRTypeOK
    <3>. USE <3>0
    <3>1a. \A s \in Server : state'[s] = Leader => state[s] = Leader BY <1>q1005 DEF AHX_Crash, HRTypeOK
    <3>1b. \A s \in Server : commitIndex'[s] <= commitIndex[s] BY DEF AHX_Crash, HRTypeOK
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <3>1a, <3>1b, <2>q125
    <3>. USE <3>1
    <3>2. AHVFSub /\ AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        BY DEF AHX_Crash, HRTypeOK
      <4>2. \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v] BY DEF AHX_Crash, HRTypeOK
      <4>3. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_Crash
      <4>. QED BY <4>1, <4>2, <4>3, <1>q1031
    <3>. USE <3>2
    <3>3. AHLockStable
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat,
                           \/ currentTerm[v] > T
                           \/ /\ currentTerm[v] = T /\ votedFor[v] = c
                              /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
           PROVE \/ currentTerm'[v] > T
                 \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                    /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
        BY DEF AHLockStable
      <4>1. CASE v # i BY <4>1 DEF AHX_Crash, HRTypeOK
      <4>2. CASE v = i BY <4>2 DEF AHX_Crash, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>4. AHInPESub
      <4>1. HRLogs' = HRLogs BY <1>q1026 DEF AHX_Crash
      <4>2. HRAE' \subseteq HRAE BY IsaT(90), <1>q1028 DEF AHX_Crash
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>5. AHStdFrame
      <4>1. AHTermMono BY DEF AHTermMono, HRTypeOK
      <4>2. AHCandStable BY <1>q1005 DEF AHCandStable, AHX_Crash, HRTypeOK
      <4>3. AHPendStable BY DEF AHPendStable, AHX_Crash, HRTypeOK
      <4>4. AHLeaderStable BY <1>q1005 DEF AHLeaderStable, AHX_Crash, HRTypeOK
      <4>5. AHNewMsgOK BY DEF AHNewMsgOK, AHX_Crash
      <4>6. AHElTermStable BY DEF AHElTermStable
      <4>7. \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0 BY DEF AHX_Crash, HRTypeOK
      <4>. QED BY <3>3, <3>4, <4>1, <4>2, <4>3, <4>4, <4>5, <4>6, <4>7 DEF AHStdFrame, AHStdFrame0, AHX_Crash
    <3>. USE <3>5
    <3>6. HRInvLeader' /\ HRInvAck'
      <4>1. AHLeaderStable2 BY <1>q1005 DEF AHLeaderStable2, AHX_Crash, HRTypeOK
      <4>2. AHAcksSub
        <5>1. \A l \in Server : state'[l] = Leader => (matchIndex'[l] = matchIndex[l] /\ currentTerm'[l] = currentTerm[l])
          BY <1>q1005 DEF AHX_Crash, HRTypeOK
        <5>2. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_Crash
        <5>. QED BY <5>1, <5>2, <1>q1032
      <4>. QED BY <4>1, <4>2, <1>q1057
    <3>7. HRInvMsgOK' /\ HRInvLRef' BY IsaT(90), <1>q1028, <1>q1058 DEF AHX_Crash, AHStdFrame
    <3>8. HRInvVote' BY <1>q1059
    <3>9. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>2. CASE s # i BY <4>1, <4>2 DEF HRTermOK, HRTypeOK, AHX_Crash
      <4>3. CASE s = i BY <4>3, <1>q1005 DEF HRTermOK, HRTypeOK, AHX_Crash
      <4>. QED BY <4>2, <4>3
    <3>10. HRInvCfgS'
      <4>1. LatestConfigIn(log[i], Len(log[i])) = HRCfgOf(log[i]) BY <1>q1007
      <4>. QED BY <4>1 DEF HRInv, HRInvCfgS, AHX_Crash, HRTypeOK
    <3>. QED BY <3>6, <3>7, <3>8, <3>9, <3>10, <1>q1056 DEF HRInv
  <2>q89.
                  ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_BecomeLeader(i)
    PROVE HRInv'
    <3>. USE <2>q89
    <3>q88.
                          ASSUME GivenInvariant, NEW n \in Nat, NEW x, HRInPE(n, x)
      PROVE \E e \in electionHistory : e.term = x.term
      <4>. USE <3>q88
      <4>. USE DEF GivenInvariant, HRInv
      <4>1. CASE \E L \in HRLogs : n \in 1..Len(L) /\ L[n] = x
        <5>1. PICK L \in HRLogs : n \in 1..Len(L) /\ L[n] = x BY <4>1
        <5>. USE <5>1
        <5>2. HREPAt(L, n) BY <1>q1019
        <5>. QED BY <5>2 DEF HREPAt
      <4>2. CASE \E m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x
        <5>1. PICK m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x BY <4>2
        <5>. USE <5>1
        <5>2. PICK j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x OBVIOUS
        <5>. USE <5>2
        <5>3. PICK e \in electionHistory : HRMsgRec(m, e) BY DEF HRInvMsgOK, HRMsgOK
        <5>. USE <5>3
        <5>4. m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) BY <2>q139
        <5>5. CASE m.mprevLogIndex + j <= Len(e.entries)
          <6>1. x = e.entries[n] BY <5>5 DEF HRMsgRec
          <6>2. e.entries \in HRLogs /\ e.entries \in Seq(HREntry) BY <1>q1023
          <6>3. HREPAt(e.entries, n) BY <6>2, <5>4, <5>5, <1>q1019
          <6>. QED BY <6>1, <6>3 DEF HREPAt
        <5>6. CASE ~(m.mprevLogIndex + j <= Len(e.entries))
          <6>1. x.term = m.mterm /\ e.term = m.mterm BY <5>6 DEF HRMsgRec
          <6>. QED BY <6>1
        <5>. QED BY <5>5, <5>6
      <4>. QED BY <4>1, <4>2 DEF HRInPE
    <3>q87.
                        ASSUME GivenInvariant, NEW iq87 \in Server, state[iq87] = Candidate,
           IsQuorum(votesGranted[iq87] \cap latestConfig[iq87], latestConfig[iq87]),
           NEW e \in electionHistory, e.term = currentTerm[iq87]
      PROVE FALSE
      <4>. USE <3>q87
      <4>. USE DEF GivenInvariant, HRInv
      <4>. DEFINE T == currentTerm[iq87]
      <4>. DEFINE Q == votesGranted[iq87] \cap latestConfig[iq87]
      <4>0. /\ log[iq87] \in HRLogs /\ log[iq87] \in Seq(HREntry) /\ T \in Nat
            /\ latestConfig[iq87] = HRCfgOf(log[iq87]) /\ latestConfig[iq87] \in SUBSET Server
            /\ e.entries \in HRLogs /\ e.entries \in Seq(HREntry) /\ e.server \in Server
        BY <1>q1023 DEF HRLogs, HRTypeOK, HRInvCfgS
      <4>. USE <4>0
      <4>1. \A v \in Q : HRVF(v, T, iq87)
        BY <1>q1005 DEF HRVF, HRVFSent
      <4>. USE <4>1
      <4>2. e.server # iq87 BY DEF HRInvElectQ, HRElectOK
      <4>3. PICK Qe \in SUBSET HRCfgOf(e.entries) :
              IsQuorum(Qe, HRCfgOf(e.entries)) /\ \A v \in Qe : HRLocked(v, e.term, e.server)
        BY DEF HRInvElectQ, HRElectOK
      <4>. USE <4>3
      <4>4. \A a \in HRACH : a.term < T => HRPre(a.entries, log[iq87])
        BY <2>q107
      <4>5. \A a \in HRACH : a.term < T => HRPre(a.entries, e.entries)
        BY DEF HRInvLC
      <4>. USE <4>5
      <4>6. \A a \in HRACH : HRPre(a.entries, log[iq87]) => a.term < T
        <5>. SUFFICES ASSUME NEW a \in HRACH, HRPre(a.entries, log[iq87]) PROVE a.term < T OBVIOUS
        <5>1. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term
          BY <1>q1022
        <5>. USE <5>1
        <5>2. log[iq87][Len(a.entries)] = a.entries[Len(a.entries)] BY DEF HRPre
        <5>. QED BY <5>2 DEF HRInvTermBnd, HRPre
      <4>. USE <4>6
      <4>7. \A a \in HRACH : HRPre(a.entries, e.entries) => a.term < T
        <5>. SUFFICES ASSUME NEW a \in HRACH, HRPre(a.entries, e.entries) PROVE a.term < T OBVIOUS
        <5>1. /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat \ {0}
              /\ a.entries[Len(a.entries)].term = a.term
          BY <1>q1022
        <5>. USE <5>1
        <5>2. e.entries[Len(a.entries)] = a.entries[Len(a.entries)] BY DEF HRPre
        <5>. QED BY <5>2 DEF HRInvTermBnd, HRPre
      <4>. USE <4>7
      <4>8. AHCfgRel(HRCfgOf(log[iq87]), HRCfgOf(e.entries))
        <5>. DEFINE AS == {a \in HRACH : a.term < T}
        <5>1. CASE AS = {}
          <6>1. HRCfgOf(log[iq87]) = Server BY <5>1, <2>q121
          <6>2. HRCfgOf(e.entries) = Server BY <5>1, <2>q121
          <6>. QED BY <6>1, <6>2 DEF AHCfgRel
        <5>2. CASE AS # {}
          <6>1. PICK A \in AS : \A y \in AS : Len(y.entries) <= Len(A.entries)
            <7>1. \A y \in AS : Len(y.entries) \in Nat BY <1>q1022
            <7>. USE <7>1
            <7>2. \A y \in AS : Len(y.entries) <= Len(e.entries) BY <1>q1022 DEF HRPre
            <7>. QED BY <5>2, <7>2, <2>q124
          <6>. USE <6>1
          <6>2. HRPre(A.entries, log[iq87]) /\ HRPre(A.entries, e.entries) BY <4>4
          <6>3. \A x \in HRACH : (HRPre(x.entries, log[iq87]) /\ Len(x.entries) < Len(log[iq87]))
                                    => Len(x.entries) <= Len(A.entries)
            OBVIOUS
          <6>4. \A x \in HRACH : (HRPre(x.entries, e.entries) /\ Len(x.entries) < Len(e.entries))
                                    => Len(x.entries) <= Len(A.entries)
            OBVIOUS
          <6>. QED BY <6>2, <6>3, <6>4, <2>q122
        <5>. QED BY <5>1, <5>2
      <4>9. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1007
      <4>10. Q \cap Qe # {} BY <4>8, <4>9, <2>q120 DEF AHCfgRel
      <4>11. PICK v \in Q \cap Qe : TRUE BY <4>10
      <4>. USE <4>11
      <4>12. HRVF(v, T, iq87) OBVIOUS
      <4>13. HRLocked(v, T, e.server) OBVIOUS
      <4>. QED BY <4>12, <4>13, <4>2 DEF HRLocked
    <3>. USE DEF GivenInvariant
    <3>. DEFINE T == currentTerm[i]
    <3>. DEFINE EN == [server |-> i, term |-> currentTerm[i], entries |-> log[i]]
    <3>. DEFINE Q == votesGranted[i] \cap latestConfig[i]
    <3>0. /\ state[i] = Candidate /\ IsQuorum(Q, latestConfig[i])
          /\ log[i] \in HRLogs /\ log[i] \in Seq(HREntry) /\ T \in Nat /\ T >= 1
          /\ latestConfig[i] = HRCfgOf(log[i]) /\ latestConfig[i] \in SUBSET Server
          /\ \A j \in 1..Len(log[i]) : log[i][j].term < T
          /\ votedFor[i] = i /\ pendingVote[i] = Nil
      BY <1>q1005 DEF AHX_BecomeLeader, HRLogs, HRTypeOK, HRInv, HRInvCfgS, HRInvTermBnd, HRInvTerm, HRTermOK
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory \cup {EN} /\ commitHistory' = commitHistory
      <4>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {i}
        BY <1>q1005 DEF AHX_BecomeLeader, HRTypeOK
      <4>2. {s \in Server : commitIndex'[s] > commitIndex[s]} = {} BY DEF AHX_BecomeLeader, HRTypeOK
      <4>3. currentTerm'[i] = T /\ log'[i] = log[i] BY DEF AHX_BecomeLeader
      <4>4. {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] : s \in {i}} = {EN} BY <4>3
      <4>5. {[server |-> s, term |-> currentTerm'[s], entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {}} = {}
        OBVIOUS
      <4>. QED BY ZenonT(30), SMTT("r30"), IsaT(60), <4>1, <4>2, <4>4, <4>5 DEF RecordEvents
    <3>. USE <3>1
    <3>2. \A e \in electionHistory : e.term # T BY <3>q87
    <3>. USE <3>2
    <3>3. \A n \in Nat : \A x : HRInPE(n, x) => x.term # T BY <3>q88
    <3>. USE <3>3
    <3>4. \A a \in HRACH : a.term # T
      <4>. SUFFICES ASSUME NEW a \in HRACH, a.term = T PROVE FALSE OBVIOUS
      <4>1. /\ a.entries \in HRLogs /\ Len(a.entries) \in Nat \ {0} /\ a.entries[Len(a.entries)].term = a.term
        BY <1>q1022 DEF HRInv
      <4>. USE <4>1
      <4>2. HRInPE(Len(a.entries), a.entries[Len(a.entries)]) BY DEF HRInPE
      <4>. QED BY <4>2
    <3>. USE <3>4
    <3>5. \A v \in Q : HRVFSent(v, T, i) /\ HRVF(v, T, i) BY <1>q1005 DEF HRVF, HRVFSent
    <3>. USE <3>5
    <3>6. AHVFSub /\ AHVFSentSub
      <4>1. \A c \in Server : state'[c] # Follower =>
              (state[c] # Follower /\ currentTerm'[c] = currentTerm[c] /\ votesGranted'[c] \subseteq votesGranted[c])
        BY <1>q1005 DEF AHX_BecomeLeader, HRTypeOK
      <4>2. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_BecomeLeader
      <4>. QED BY <4>1, <4>2, <1>q1031 DEF AHX_BecomeLeader
    <3>8. \A v \in Server, c \in Server, t \in Nat : HRVF(v, t, c)' <=> HRVF(v, t, c)
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat PROVE HRVF(v, t, c)' <=> HRVF(v, t, c)
        OBVIOUS
      <4>1. HRVFSent(v, t, c)' <=> HRVFSent(v, t, c)
        <5>1. (state'[c] # Follower) <=> (state[c] # Follower) BY <1>q1005 DEF AHX_BecomeLeader, HRTypeOK
        <5>. QED BY <5>1 DEF HRVFSent, AHX_BecomeLeader
      <4>. QED BY <4>1 DEF HRVF, AHX_BecomeLeader
    <3>. USE <3>8
    <3>9. HRLogs' = HRLogs
      <4>1. {e.entries : e \in electionHistory'} = {e.entries : e \in electionHistory} \cup {log[i]} OBVIOUS
      <4>. QED BY <4>1 DEF HRLogs, AHX_BecomeLeader
    <3>. USE <3>9
    <3>10. HRACH' = HRACH BY <1>q1027
    <3>. USE <3>10
    <3>11. HRAE' = HRAE BY DEF HRAE, AHX_BecomeLeader
    <3>. USE <3>11
    <3>12. AHInPESub BY <1>q1029
    <3>. USE <3>12
    <3>13. HRInvHist'
      <4>1. EN \in HRRec BY DEF HRRec
      <4>. QED BY <4>1 DEF HRInv, HRInvHist
    <3>14. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. QED BY <4>1, <1>q1005 DEF HRTermOK, HRTypeOK, AHX_BecomeLeader
    <3>15. HRInvMsgTerm'
      <4>1. AHTermMono BY DEF AHTermMono, AHX_BecomeLeader, HRTypeOK
      <4>2. AHCandStable BY <1>q1005 DEF AHCandStable, AHX_BecomeLeader, HRTypeOK
      <4>. QED BY <4>1, <4>2, <1>q1049 DEF HRInv, AHX_BecomeLeader
    <3>16. HRInvVote'
      <4>1. AHLockStable BY DEF AHLockStable, AHX_BecomeLeader
      <4>2. AHTermMono BY DEF AHTermMono, AHX_BecomeLeader, HRTypeOK
      <4>3. \A v \in Server : pendingVote'[v] # Nil => pendingVote'[v] = pendingVote[v] BY DEF AHX_BecomeLeader
      <4>. QED BY <3>6, <4>1, <4>2, <4>3, <1>q1046 DEF HRInv
    <3>17. HRInvElectQ'
      <4>1. \A e \in electionHistory : HRElectOK(e)'
        <5>. SUFFICES ASSUME NEW e \in electionHistory PROVE HRElectOK(e)' OBVIOUS
        <5>1. HRElectOK(e) BY DEF HRInv, HRInvElectQ
        <5>. USE <5>1
        <5>2. PICK Qe \in SUBSET HRCfgOf(e.entries) :
                 IsQuorum(Qe, HRCfgOf(e.entries)) /\ \A v \in Qe : HRLocked(v, e.term, e.server)
          BY DEF HRElectOK
        <5>. USE <5>2
        <5>3. HRCfgOf(e.entries) \in SUBSET Server /\ e.server \in Server /\ e.term \in Nat
          BY <1>q1016, <1>q1007 DEF HRInv
        <5>. USE <5>3
        <5>4. \A v \in Qe : HRLocked(v, e.term, e.server)'
          BY DEF HRLocked, AHX_BecomeLeader
        <5>5. e.term >= 1 /\ e.term <= currentTerm'[e.server] BY DEF HRElectOK, AHX_BecomeLeader
        <5>6. currentTerm'[e.server] = e.term => state'[e.server] # Candidate
          BY <1>q1005 DEF HRElectOK, AHX_BecomeLeader, HRTypeOK
        <5>. QED BY <5>4, <5>5, <5>6 DEF HRElectOK
      <4>2. \A ee \in {EN} : HRElectOK(ee)'
        <5>. SUFFICES ASSUME NEW ee \in {EN} PROVE HRElectOK(ee)' OBVIOUS
        <5>0. ee.server = i /\ ee.term = T /\ ee.entries = log[i] OBVIOUS
        <5>. USE <5>0
        <5>1. HRCfgOf(ee.entries) = latestConfig[i] OBVIOUS
        <5>. USE <5>1
        <5>2. Q \in SUBSET HRCfgOf(ee.entries) OBVIOUS
        <5>3. \A v \in Q : HRLocked(v, ee.term, ee.server)'
          <6>. SUFFICES ASSUME NEW v \in Q PROVE HRLocked(v, ee.term, ee.server)' OBVIOUS
          <6>1. v \in Server OBVIOUS
          <6>. USE <6>1
          <6>2. \/ currentTerm[v] > T
                \/ /\ currentTerm[v] = T /\ votedFor[v] = i
                   /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = i
            BY DEF HRInv, HRInvVote
          <6>3. \A c2 \in Server : HRVF(v, T, c2) => c2 = i BY DEF HRInv, HRInvVote
          <6>. QED BY <6>2, <6>3 DEF HRLocked, AHX_BecomeLeader
        <5>4. currentTerm'[i] = T /\ state'[i] = Leader BY DEF AHX_BecomeLeader, HRTypeOK
        <5>. QED BY <5>2, <5>3, <5>4, <1>q1005 DEF HRElectOK
      <4>. QED BY <4>1, <4>2 DEF HRInvElectQ
    <3>18. HRInvElectU'
      BY DEF HRInv, HRInvElectU
    <3>19. HRInvEP' BY <1>q1033 DEF HRInv
    <3>20. HRInvMsgOK' BY <1>q1037 DEF HRInv
    <3>21. HRInvTU' BY <1>q1034 DEF HRInv
    <3>22. HRInvCfgE' BY <1>q1035 DEF HRInv
    <3>23. HRInvLRef'
      <4>1. \A e \in electionHistory : currentTerm'[e.server] = e.term => HRLRefOK(e)'
        <5>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
          OBVIOUS
        <5>1. HRLRefOK(e) BY DEF HRInv, HRInvLRef, AHX_BecomeLeader
        <5>. QED BY <5>1 DEF HRLRefOK, AHInPESub, AHX_BecomeLeader
      <4>2. \A ee \in {EN} : HRLRefOK(ee)'
        <5>. SUFFICES ASSUME NEW ee \in {EN} PROVE HRLRefOK(ee)' OBVIOUS
        <5>0. ee.server = i /\ ee.term = T /\ ee.entries = log[i] /\ log'[i] = log[i] BY DEF AHX_BecomeLeader
        <5>1. HRPre(log[i], log[i]) BY DEF HRPre
        <5>2. \A n \in Nat : \A x : HRInPE(n, x)' /\ x.term = T => n <= Len(log[i])
          BY DEF AHInPESub
        <5>3. \A m \in HRAE : m.mterm # T
          <6>. SUFFICES ASSUME NEW m \in HRAE, m.mterm = T PROVE FALSE OBVIOUS
          <6>1. PICK e \in electionHistory : HRMsgRec(m, e) BY DEF HRInv, HRInvMsgOK, HRMsgOK
          <6>. QED BY <6>1 DEF HRMsgRec
        <5>. QED BY <5>0, <5>1, <5>2, <5>3 DEF HRLRefOK
      <4>. QED BY <4>1, <4>2 DEF HRInvLRef
    <3>24. HRInvTermBnd'
      BY <1>q1005 DEF HRInv, HRInvTermBnd, AHX_BecomeLeader, HRTypeOK
    <3>25. HRInvLC'
      <4>1. \A a \in HRACH : a.term < T => HRPre(a.entries, log[i])
        BY <2>q107
      <4>. QED BY <4>1 DEF HRInv, HRInvLC
    <3>26. HRInvCI' /\ HRInvCRec' /\ HRInvCEP' /\ HRInvCfgS'
      <4>1. AHTermMono BY DEF AHTermMono, AHX_BecomeLeader, HRTypeOK
      <4>. QED BY <4>1, <1>q1050, <1>q1040, <1>q1051, <1>q1054 DEF HRInv, AHX_BecomeLeader
    <3>27. HRInvCfgL'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
           PROVE \/ latestConfigIndex'[s] <= commitIndex'[s]
                 \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
        BY DEF HRInvCfgL
      <4>1. CASE s = i
        <5>1. latestConfigIndex[i] = LastConfigIndex(log[i]) BY DEF HRInv, HRInvCfgS
        <5>2. LastConfigIndex(log[i]) \in 0..Len(log[i]) BY <1>q1004
        <5>. QED BY <4>1, <5>1, <5>2 DEF AHX_BecomeLeader, HRTypeOK
      <4>2. CASE s # i BY <4>2 DEF HRInv, HRInvCfgL, AHX_BecomeLeader, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>28. HRInvHolder'
      <4>. SUFFICES ASSUME NEW a \in HRACH
           PROVE \E QQ \in SUBSET Server, C \in SUBSET Server :
                    /\ QQ \subseteq C /\ IsQuorum(QQ, C)
                    /\ HRCommitCfgOK(a, C)'
                    /\ \A v \in QQ : HRHolderOK(v, a)'
        BY DEF HRInvHolder
      <4>1. PICK QQ \in SUBSET Server, C \in SUBSET Server :
               /\ QQ \subseteq C /\ IsQuorum(QQ, C)
               /\ HRCommitCfgOK(a, C)
               /\ \A v \in QQ : HRHolderOK(v, a)
        BY DEF HRInv, HRInvHolder
      <4>. USE <4>1
      <4>2. HRCommitCfgOK(a, C)'
        <5>1. ASSUME HRCaseB(a, C) PROVE HRCaseB(a, C)'
          <6>. USE <5>1
          <6>1. AHInPEWeak BY <1>q1030
          <6>2. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
                  (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
            <7>. SUFFICES ASSUME NEW e \in electionHistory', e.term = a.term, currentTerm'[e.server] = a.term
                 PROVE e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server])
              OBVIOUS
            <7>1. e # EN OBVIOUS
            <7>2. e \in electionHistory BY <7>1
            <7>. USE <7>2
            <7>3. e.server \in Server BY <1>q1016 DEF HRInv
            <7>. QED BY <7>3 DEF AHX_BecomeLeader, HRTypeOK
          <6>3. HRACH \subseteq HRACH' OBVIOUS
          <6>. QED BY <5>1, <6>1, <6>2, <6>3, <1>q1042 DEF HRInv
        <5>. QED BY <5>1 DEF HRCommitCfgOK
      <4>3. \A v \in QQ : HRHolderOK(v, a)'
        <5>. SUFFICES ASSUME NEW v \in QQ PROVE HRHolderOK(v, a)' OBVIOUS
        <5>1. HRHolderOK(v, a) OBVIOUS
        <5>. USE <5>1
        <5>2. HRHolds(v, a)' BY DEF HRHolderOK, HRHolds, AHX_BecomeLeader
        <5>3. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > a.term,
                     HRVF(v, currentTerm[c], c)'
              PROVE HRPre(a.entries, log'[c])
          <6>. USE <5>3
          <6>1. c # i /\ state[c] = Candidate BY <5>3, <1>q1005 DEF AHX_BecomeLeader, HRTypeOK
          <6>. USE <6>1
          <6>2. HRVF(v, currentTerm[c], c) BY <5>3 DEF HRTypeOK, AHX_BecomeLeader
          <6>. QED BY <6>2, <5>3 DEF HRHolderOK, AHX_BecomeLeader
        <5>. QED BY <5>2, <5>3 DEF HRHolderOK
      <4>. QED BY <4>2, <4>3
    <3>29. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
           PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
        BY DEF HRInvLeader
      <4>1. CASE s = i
        <5>1. HRLdrA(i)' BY DEF HRLdrA, AHX_BecomeLeader
        <5>2. HRLdrB(i)' BY DEF HRLdrB, AHX_BecomeLeader, HRTypeOK
        <5>3. HRLdrC(i)'
          <6>. SUFFICES ASSUME NEW m \in DOMAIN messages, m.mtype = AppendEntriesResponse, m.mdest = i,
                               m.mterm = T, m.msuccess = TRUE
               PROVE FALSE
            BY DEF HRLdrC, AHX_BecomeLeader
          <6>1. \E e \in electionHistory : e.server = i /\ e.term = T BY DEF HRInv, HRInvMsgTerm, HRMsgTermOK
          <6>. QED BY <6>1
        <5>4. HRLdrD(i)' BY DEF HRLdrD, AHX_BecomeLeader
        <5>5. HRLdrE(i)' BY DEF HRLdrE, AHX_BecomeLeader
        <5>. QED BY <4>1, <5>1, <5>2, <5>3, <5>4, <5>5
      <4>2. CASE s # i
        <5>1. state[s] = Leader BY <4>2 DEF AHX_BecomeLeader, HRTypeOK
        <5>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY <5>1 DEF HRInv, HRInvLeader
        <5>. QED BY <5>2, <4>2 DEF HRLdrA, HRLdrB, HRLdrC, HRLdrD, HRLdrE, AHX_BecomeLeader, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>30. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. l # i
        <5>. SUFFICES ASSUME l = i PROVE FALSE OBVIOUS
        <5>1. log[i][k].term = T BY DEF HRTermEntry, AHX_BecomeLeader
        <5>. QED BY <5>1 DEF AHX_BecomeLeader
      <4>. USE <4>0
      <4>1. state[l] = Leader /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l])
        BY DEF HRTermEntry, AHX_BecomeLeader, HRTypeOK
      <4>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY <4>1 DEF HRInv, HRInvAck
      <4>. USE <4>2
      <4>3. HRAcks(l, k)' = HRAcks(l, k)
        <5>1. matchIndex'[l] = matchIndex[l] /\ currentTerm' = currentTerm /\ messages' = messages
          BY DEF AHX_BecomeLeader, HRTypeOK
        <5>. QED BY <5>1 DEF HRAcks
      <4>. USE <4>3
      <4>4. HRAckLog(l, k)' BY DEF HRAckLog, AHX_BecomeLeader
      <4>5. HRVoteLog(l, k)'
        <5>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                             NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
             PROVE \/ HRHasK(log'[c], log'[l], k)
                   \/ \E e \in electionHistory' :
                         currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRVoteLog, AHX_BecomeLeader
        <5>1. c # i /\ state[c] = Candidate BY <1>q1005 DEF AHX_BecomeLeader, HRTypeOK
        <5>2. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
        <5>. USE <5>2
        <5>3. HRVF(v, currentTerm[c], c)
          <6>1. currentTerm' = currentTerm BY DEF AHX_BecomeLeader
          <6>2. currentTerm[c] \in Nat BY DEF HRTypeOK
          <6>3. \A tt \in {currentTerm[c]} : HRVF(v, tt, c)' BY <6>1
          <6>. QED BY <6>2, <6>3
        <5>. QED BY <5>1, <5>3 DEF HRVoteLog, AHX_BecomeLeader
      <4>6. HRElecAck(l, k)'
        <5>. SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l], ~HRHasK(e.entries, log'[l], k)
             PROVE \/ \E e2 \in electionHistory' :
                         currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                   \/ \E QQ \in SUBSET HRCfgOf(e.entries) :
                         /\ IsQuorum(QQ, HRCfgOf(e.entries))
                         /\ \A v \in QQ : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
          BY DEF HRElecAck
        <5>1. CASE e \in electionHistory
          <6>1. \/ \E e2 \in electionHistory :
                      currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
                \/ \E QQ \in SUBSET HRCfgOf(e.entries) :
                      /\ IsQuorum(QQ, HRCfgOf(e.entries))
                      /\ \A v \in QQ : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
            BY <5>1 DEF HRElecAck, AHX_BecomeLeader
          <6>. QED BY <6>1 DEF AHX_BecomeLeader
        <5>2. CASE e = EN
          <6>1. T > currentTerm[l] /\ ~HRHasK(log[i], log[l], k) BY <5>2 DEF AHX_BecomeLeader
          <6>. USE <6>1
          <6>2. CASE \E v \in Q : v \in HRAcks(l, k)
            <7>1. PICK v \in Q : v \in HRAcks(l, k) BY <6>2
            <7>. USE <7>1
            <7>2. HRVF(v, T, i) OBVIOUS
            <7>3. \/ HRHasK(log[i], log[l], k)
                  \/ \E e2 \in electionHistory :
                        currentTerm[l] < e2.term /\ e2.term <= T /\ ~HRHasK(e2.entries, log[l], k)
              BY <7>2 DEF HRVoteLog
            <7>4. PICK e2 \in electionHistory :
                        currentTerm[l] < e2.term /\ e2.term <= T /\ ~HRHasK(e2.entries, log[l], k)
              BY <7>3
            <7>. USE <7>4
            <7>5. e2.term < T /\ e2.term \in Nat BY <1>q1016 DEF HRInv
            <7>. QED BY <7>5, <5>2 DEF AHX_BecomeLeader
          <6>3. CASE ~\E v \in Q : v \in HRAcks(l, k)
            <7>1. Q \in SUBSET HRCfgOf(EN.entries) /\ IsQuorum(Q, HRCfgOf(EN.entries)) OBVIOUS
            <7>2. \A v \in Q : currentTerm[v] >= T
              BY DEF HRInv, HRInvVote
            <7>3. \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
              BY <7>2, <6>3 DEF AHX_BecomeLeader, HRTypeOK
            <7>. QED BY <7>1, <7>3, <5>2
          <6>. QED BY <6>2, <6>3
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>4, <4>5, <4>6
    <3>. QED BY <3>13, <3>14, <3>15, <3>16, <3>17, <3>18, <3>19, <3>20, <3>21, <3>22, <3>23, <3>24, <3>25,
                <3>26, <3>27, <3>28, <3>29, <3>30 DEF HRInv
  <2>q86.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_Timeout(i)
    PROVE HRInv'
    <3>. USE <2>q86
    <3>. USE DEF GivenInvariant
    <3>. DEFINE T1 == currentTerm[i] + 1
    <3>0. /\ currentTerm[i] \in Nat /\ T1 \in Nat /\ state[i] \in {Follower, Candidate}
          /\ pendingVote[i] = Nil /\ log[i] \in Seq(HREntry)
      BY DEF AHX_Timeout, HRTypeOK
    <3>. USE <3>0
    <3>0b. /\ state[i] \in {Follower, Candidate} /\ i \in latestConfig[i] /\ pendingVote[i] = Nil
           /\ currentTerm'[i] = T1 /\ state'[i] = Candidate /\ votedFor'[i] = i /\ votesGranted'[i] = {i}
           /\ persistedTerm'[i] = T1 /\ persistedVoteTerm'[i] = T1 /\ persistedVotedFor'[i] = i
           /\ \A s \in Server : s # i =>
                /\ currentTerm'[s] = currentTerm[s] /\ state'[s] = state[s] /\ votedFor'[s] = votedFor[s]
                /\ votesGranted'[s] = votesGranted[s] /\ persistedTerm'[s] = persistedTerm[s]
                /\ persistedVoteTerm'[s] = persistedVoteTerm[s] /\ persistedVotedFor'[s] = persistedVotedFor[s]
           /\ UNCHANGED <<log, commitIndex, nextIndex, matchIndex, leaseContact, diskBlocked,
                          latestConfig, committedConfigIndex, latestConfigIndex, pendingVote>>
           /\ DOMAIN messages' = DOMAIN messages \cup AHRVReqs(i)
      BY DEF AHX_Timeout, HRTypeOK
    <3>0c. \A s \in Server :
             /\ currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat
             /\ persistedTerm[s] \in Nat /\ persistedTerm'[s] \in Nat
             /\ persistedVoteTerm[s] \in Nat /\ persistedVoteTerm'[s] \in Nat
             /\ votedFor[s] \in Server \cup {Nil} /\ votedFor'[s] \in Server \cup {Nil}
             /\ persistedVotedFor[s] \in Server \cup {Nil} /\ persistedVotedFor'[s] \in Server \cup {Nil}
             /\ state[s] \in {Follower, Candidate, Leader} /\ state'[s] \in {Follower, Candidate, Leader}
             /\ log[s] \in Seq(HREntry) /\ log'[s] \in Seq(HREntry)
             /\ pendingVote[s] \in HRPending \cup {Nil} /\ pendingVote'[s] \in HRPending \cup {Nil}
             /\ votesGranted[s] \in SUBSET Server /\ votesGranted'[s] \in SUBSET Server
             /\ commitIndex[s] \in Nat /\ commitIndex'[s] \in Nat
      BY DEF HRTypeOK
    <3>. USE <3>0b, <3>0c
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125, <1>q1005
    <3>. USE <3>1
    <3>2. \A m \in AHRVReqs(i) : m.mtype = RequestVoteRequest BY DEF AHRVReqs
    <3>. USE <3>2
    <3>3. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
          PROVE HRVFSent(v, T, c) \/ (v = i /\ T = T1 /\ c = i)
      <4>. USE <3>3
      <4>1. CASE \E mm \in DOMAIN messages' :
                   /\ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE
                   /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = T
        BY <4>1, <1>q1005 DEF HRVFSent
      <4>2. CASE state'[c] # Follower /\ currentTerm'[c] = T /\ v \in votesGranted'[c]
        <5>1. CASE c = i BY <4>2, <5>1
        <5>2. CASE c # i BY <4>2, <5>2 DEF HRVFSent
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <3>3, <4>1, <4>2 DEF HRVFSent
    <3>4. \A c \in Server, T \in Nat : ~HRVF(i, T1, c)
      <4>. SUFFICES ASSUME NEW c \in Server, HRVF(i, T1, c) PROVE FALSE OBVIOUS
      <4>1. CASE HRVFSent(i, T1, c)
        <5>1. currentTerm[i] >= T1 BY <4>1 DEF HRInv, HRInvVote
        <5>. QED BY <5>1
      <4>2. CASE pendingVote[i] # Nil BY <4>2
      <4>. QED BY <4>1, <4>2 DEF HRVF
    <3>4b. \A v \in Server : ~HRVF(v, T1, i)
      <4>. SUFFICES ASSUME NEW v \in Server, HRVF(v, T1, i) PROVE FALSE OBVIOUS
      <4>1. CASE HRVFSent(v, T1, i)
        <5>1. T1 <= currentTerm[i] BY <4>1 DEF HRInv, HRInvVote
        <5>. QED BY <5>1
      <4>2. CASE pendingVote[v] # Nil /\ pendingVote[v] = [candidate |-> i, term |-> T1]
        <5>1. pendingVote[v].term <= currentTerm[pendingVote[v].candidate] BY <4>2 DEF HRInv, HRInvVote
        <5>. QED BY <5>1, <4>2
      <4>. QED BY <4>1, <4>2 DEF HRVF
    <3>. USE <3>4b
    <3>5. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVF(v, T, c)'
          PROVE HRVF(v, T, c) \/ (v = i /\ T = T1 /\ c = i)
      <4>. USE <3>5
      <4>1. CASE HRVFSent(v, T, c)' BY <4>1, <3>3 DEF HRVF
      <4>2. CASE pendingVote'[v] # Nil /\ pendingVote'[v] = [candidate |-> c, term |-> T]
        BY <4>2 DEF HRVF
      <4>. QED BY <3>5, <4>1, <4>2 DEF HRVF
    <3>6. AHLockStable BY DEF AHLockStable
    <3>. USE <3>6
    <3>7. AHTermMono BY DEF AHTermMono
    <3>. USE <3>7
    <3>8. AHInPESub
      <4>1. HRLogs' = HRLogs BY <1>q1026
      <4>2. HRAE' \subseteq HRAE BY <1>q1028, <1>q1005
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>. USE <3>8
    <3>9. \A m \in AHRVReqs(i) : HRMsgTermOK(m)' /\ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
      BY <1>q1005 DEF AHRVReqs, HRMsgTermOK, LastLogTerm, LastLogIndex, HRLastTerm
    <3>10. HRInvMsgTerm'
      <4>. SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)' BY DEF HRInvMsgTerm
      <4>1. CASE m \in AHRVReqs(i) BY <4>1, <3>9
      <4>2. CASE m \in DOMAIN messages
        <5>1. HRMsgTermOK(m) BY <4>2 DEF HRInv, HRInvMsgTerm
        <5>. USE <5>1
        <5>2. m.msource \in Server /\ m.mterm \in Nat BY <4>2, <1>q1008
        <5>. USE <5>2
        <5>3. m.mterm <= currentTerm[m.msource] BY DEF HRMsgTermOK
        <5>. USE <5>3
        <5>4. CASE m.msource = i
          <6>1. m.mterm <= currentTerm'[m.msource] /\ m.msource # m.mdest
            BY <5>4 DEF HRMsgTermOK
          <6>2. ~(m.mtype = RequestVoteRequest /\ state'[m.msource] = Candidate
                  /\ m.mterm = currentTerm'[m.msource])
            BY <5>4
          <6>3. (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
                  => \E e \in electionHistory' : e.server = m.mdest /\ e.term = m.mterm
            BY DEF HRMsgTermOK
          <6>. QED BY <6>1, <6>2, <6>3 DEF HRMsgTermOK
        <5>5. CASE m.msource # i
          BY <5>5, <1>q1005 DEF HRMsgTermOK
        <5>. QED BY <5>4, <5>5
      <4>. QED BY <4>1, <4>2
    <3>11. HRInvVote'
      <4>1. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
            PROVE /\ T <= currentTerm'[c]
                  /\ \/ currentTerm'[v] > T
                     \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                        /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
        <5>. USE <4>1
        <5>1. CASE HRVFSent(v, T, c)
          <6>1. /\ T <= currentTerm[c]
                /\ \/ currentTerm[v] > T
                   \/ /\ currentTerm[v] = T /\ votedFor[v] = c
                      /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
            BY <5>1 DEF HRInv, HRInvVote
          <6>. QED BY <6>1 DEF AHLockStable, AHTermMono
        <5>2. CASE v = i /\ T = T1 /\ c = i BY <5>2
        <5>. QED BY <4>1, <5>1, <5>2, <3>3
      <4>2. ASSUME NEW v \in Server, pendingVote'[v] # Nil
            PROVE /\ pendingVote'[v].candidate # v
                  /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
        <5>. USE <4>2
        <5>1. pendingVote'[v] = pendingVote[v] /\ pendingVote[v] \in HRPending BY <4>2
        <5>. USE <5>1
        <5>2. pendingVote[v].candidate \in Server BY DEF HRPending
        <5>. QED BY <5>2, <4>2 DEF HRInv, HRInvVote, HRPending, AHTermMono
      <4>3. ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW T \in Nat,
                   HRVF(v, T, c1)', HRVF(v, T, c2)'
            PROVE c1 = c2
        <5>. USE <4>3
        <5>1. HRVF(v, T, c1) \/ (v = i /\ T = T1 /\ c1 = i) BY <4>3, <3>5
        <5>2. HRVF(v, T, c2) \/ (v = i /\ T = T1 /\ c2 = i) BY <4>3, <3>5
        <5>. QED BY <5>1, <5>2, <3>4 DEF HRInv, HRInvVote
      <4>. QED BY <4>1, <4>2, <4>3 DEF HRInvVote
    <3>12. HRInvElectQ'
      <4>. SUFFICES ASSUME NEW e \in electionHistory PROVE HRElectOK(e)' BY DEF HRInvElectQ
      <4>1. HRElectOK(e) BY DEF HRInv, HRInvElectQ
      <4>. USE <4>1
      <4>2. e.server \in Server /\ e.term \in Nat /\ e.term <= currentTerm[e.server]
        BY <1>q1016 DEF HRInv, HRElectOK
      <4>. USE <4>2
      <4>3. PICK Q \in SUBSET HRCfgOf(e.entries) :
               IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
        BY DEF HRElectOK
      <4>. USE <4>3
      <4>4. HRCfgOf(e.entries) \in SUBSET Server BY <1>q1016, <1>q1007 DEF HRInv
      <4>5. \A v \in Q : HRLocked(v, e.term, e.server)'
        <5>. SUFFICES ASSUME NEW v \in Q PROVE HRLocked(v, e.term, e.server)' OBVIOUS
        <5>1. v \in Server /\ HRLocked(v, e.term, e.server) BY <4>4
        <5>. USE <5>1
        <5>2. \/ currentTerm'[v] > e.term
              \/ /\ currentTerm'[v] = e.term /\ votedFor'[v] = e.server
                 /\ persistedVoteTerm'[v] = e.term /\ persistedVotedFor'[v] = e.server
          BY DEF HRLocked, AHLockStable
        <5>3. currentTerm[v] >= e.term BY DEF HRLocked
        <5>4. \A c2 \in Server : HRVF(v, e.term, c2)' => c2 = e.server
          <6>. SUFFICES ASSUME NEW c2 \in Server, HRVF(v, e.term, c2)' PROVE c2 = e.server OBVIOUS
          <6>1. HRVF(v, e.term, c2) \/ (v = i /\ e.term = T1 /\ c2 = i) BY <3>5
          <6>2. ~(v = i /\ e.term = T1) BY <5>3
          <6>. QED BY <6>1, <6>2 DEF HRLocked
        <5>. QED BY <5>2, <5>4 DEF HRLocked
      <4>6. e.term >= 1 /\ e.term <= currentTerm'[e.server] BY DEF HRElectOK, AHTermMono
      <4>7. currentTerm'[e.server] = e.term => state'[e.server] # Candidate
        <5>1. CASE e.server = i BY <5>1
        <5>2. CASE e.server # i BY <5>2 DEF HRElectOK
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>5, <4>6, <4>7 DEF HRElectOK
    <3>13. HRInvTermBnd'
      <4>1. \A j \in 1..Len(log[i]) : log[i][j].term < T1 BY DEF HRInv, HRInvTermBnd, HREntry
      <4>. QED BY <4>1 DEF HRInv, HRInvTermBnd, AHTermMono
    <3>14. HRInvHolder'
      <4>1. HRACH' = HRACH BY <1>q1027
      <4>. USE <4>1
      <4>. SUFFICES ASSUME NEW a \in HRACH
           PROVE \E Q \in SUBSET Server, C \in SUBSET Server :
                    /\ Q \subseteq C /\ IsQuorum(Q, C)
                    /\ HRCommitCfgOK(a, C)'
                    /\ \A v \in Q : HRHolderOK(v, a)'
        BY DEF HRInvHolder
      <4>2. PICK Q \in SUBSET Server, C \in SUBSET Server :
               /\ Q \subseteq C /\ IsQuorum(Q, C)
               /\ HRCommitCfgOK(a, C)
               /\ \A v \in Q : HRHolderOK(v, a)
        BY DEF HRInv, HRInvHolder
      <4>. USE <4>2
      <4>3. HRCommitCfgOK(a, C)'
        <5>1. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
                 (currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]))
          <6>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
               PROVE currentTerm[e.server] = e.term /\ Len(log'[e.server]) >= Len(log[e.server]) OBVIOUS
          <6>1. e.server \in Server /\ e.term <= currentTerm[e.server]
            BY <1>q1016 DEF HRInv, HRInvElectQ, HRElectOK
          <6>. QED BY <6>1
        <5>2. ASSUME HRCaseB(a, C) PROVE HRCaseB(a, C)'
          <6>. USE <5>2
          <6>1. AHInPEWeak BY <1>q1030
          <6>2. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term) =>
                  (e \in electionHistory /\ currentTerm[e.server] = a.term /\ Len(log'[e.server]) >= Len(log[e.server]))
            BY <5>1
          <6>3. HRACH \subseteq HRACH' OBVIOUS
          <6>. QED BY <5>2, <6>1, <6>2, <6>3, <1>q1042 DEF HRInv
        <5>. QED BY <5>2 DEF HRCommitCfgOK
      <4>4. \A v \in Q : HRHolderOK(v, a)'
        <5>. SUFFICES ASSUME NEW v \in Q PROVE HRHolderOK(v, a)' OBVIOUS
        <5>1. HRHolderOK(v, a) OBVIOUS
        <5>. USE <5>1
        <5>2. a.term \in Nat BY <1>q1022 DEF HRInv
        <5>3. HRHolds(v, a)' BY <5>2 DEF HRHolderOK, HRHolds, AHTermMono
        <5>4. ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > a.term,
                     HRVF(v, currentTerm[c], c)'
              PROVE HRPre(a.entries, log'[c])
          <6>. USE <5>4
          <6>1. CASE c = i
            <7>1. \A tt \in {T1} : HRVF(v, tt, i)' BY <6>1, <5>4
            <7>2. v = i BY <7>1, <3>5
            <7>. QED BY <7>2, <6>1 DEF HRHolderOK, HRHolds
          <6>2. CASE c # i
            <7>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
              BY <6>2, <5>4
            <7>. USE <7>1
            <7>2. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T1 /\ c = i)
              BY <5>4, <3>5
            <7>. QED BY <7>2, <6>2, <5>4 DEF HRHolderOK
          <6>. QED BY <6>1, <6>2
        <5>. QED BY <5>3, <5>4 DEF HRHolderOK
      <4>. QED BY <4>3, <4>4
    <3>15. HRInvAck'
      <4>. SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
           PROVE (HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k))'
        BY DEF HRInvAck
      <4>0. l # i /\ state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l]
        BY <1>q1005 DEF HRTermEntry
      <4>. USE <4>0
      <4>1. HRTermEntry(l, k) /\ k \in 1..Len(log[l]) BY DEF HRTermEntry
      <4>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k) BY <4>1 DEF HRInv, HRInvAck
      <4>. USE <4>2
      <4>3. HRAcks(l, k)' = HRAcks(l, k)
        <5>1. \A m \in AHRVReqs(i) : m.mtype # AppendEntriesResponse BY <1>q1005
        <5>. QED BY <5>1 DEF HRAcks
      <4>. USE <4>3
      <4>4. HRAckLog(l, k)'
        <5>. SUFFICES ASSUME NEW v \in HRAcks(l, k)'
             PROVE /\ currentTerm'[v] >= currentTerm'[l]
                   /\ \/ HRHasK(log'[v], log'[l], k)
                      \/ \E e \in electionHistory' :
                            currentTerm'[l] < e.term /\ e.term <= currentTerm'[v] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRAckLog
        <5>1. v \in HRAcks(l, k) OBVIOUS
        <5>. USE <5>1
        <5>2. v \in Server BY DEF HRAcks
        <5>. USE <5>2
        <5>3. /\ currentTerm[v] >= currentTerm[l]
              /\ \/ HRHasK(log[v], log[l], k)
                 \/ \E e \in electionHistory :
                       currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
          BY DEF HRAckLog
        <5>4. currentTerm'[v] >= currentTerm[v] BY DEF AHTermMono
        <5>5. \A e \in electionHistory : e.term \in Nat BY <1>q1016 DEF HRInv
        <5>6. currentTerm[v] \in Nat /\ currentTerm'[v] \in Nat /\ log'[v] = log[v] OBVIOUS
        <5>. QED BY <5>3, <5>4, <5>5, <5>6
      <4>5. HRVoteLog(l, k)'
        <5>. SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, currentTerm'[c] > currentTerm'[l],
                             NEW v \in HRAcks(l, k)', HRVF(v, currentTerm[c], c)'
             PROVE \/ HRHasK(log'[c], log'[l], k)
                   \/ \E e \in electionHistory' :
                         currentTerm'[l] < e.term /\ e.term <= currentTerm'[c] /\ ~HRHasK(e.entries, log'[l], k)
          BY DEF HRVoteLog
        <5>0. v \in HRAcks(l, k) /\ v \in Server BY DEF HRAcks
        <5>. USE <5>0
        <5>1. CASE c = i
          <6>1. \A tt \in {T1} : HRVF(v, tt, i)' BY <5>1
          <6>2. v = i BY <6>1, <3>5
          <6>3. \/ HRHasK(log[i], log[l], k)
                \/ \E e \in electionHistory :
                      currentTerm[l] < e.term /\ e.term <= currentTerm[i] /\ ~HRHasK(e.entries, log[l], k)
            BY <6>2 DEF HRAckLog
          <6>4. \A e \in electionHistory : e.term \in Nat BY <1>q1016 DEF HRInv
          <6>. QED BY <6>3, <6>4, <5>1
        <5>2. CASE c # i
          <6>1. state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
            BY <5>2
          <6>. USE <6>1
          <6>2. HRVF(v, currentTerm[c], c) \/ (v = i /\ currentTerm[c] = T1 /\ c = i)
            BY <3>5
          <6>. QED BY <6>2, <5>2 DEF HRVoteLog
        <5>. QED BY <5>1, <5>2
      <4>6. HRElecAck(l, k)'
        <5>1. \A x \in Server : currentTerm'[x] >= currentTerm[x] BY DEF AHTermMono
        <5>2. \A e \in electionHistory : HRCfgOf(e.entries) \in SUBSET Server
          BY <1>q1016, <1>q1007 DEF HRInv
        <5>. QED BY <5>1, <5>2 DEF HRElecAck
      <4>. QED BY <4>4, <4>5, <4>6
    <3>16. AHLeaderStable BY <1>q1005 DEF AHLeaderStable
    <3>. USE <3>16
    <3>17. HRInvLeader'
      <4>1. \A m \in DOMAIN messages' : m \in DOMAIN messages \/ ~(m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
        BY <1>q1005
      <4>2. \A s \in Server : state'[s] = Leader =>
             /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
             /\ nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]
             /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
        BY DEF AHLeaderStable
      <4>. QED BY <4>1, <4>2, <1>q1048 DEF HRInv
    <3>18. HRInvMsgOK' /\ HRInvLRef' /\ HRInvEP' /\ HRInvTU' /\ HRInvCfgE' /\ HRInvElectU' /\ HRInvLC'
      <4>1. HRAE' \subseteq HRAE BY <1>q1028, <1>q1005
      <4>2. HRLogs' = HRLogs BY <1>q1026
      <4>3. HRACH' = HRACH BY <1>q1027
      <4>4. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
               (currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server])
        <5>. SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
             PROVE currentTerm[e.server] = e.term /\ log'[e.server] = log[e.server] OBVIOUS
        <5>1. e.server \in Server /\ e.term <= currentTerm[e.server]
          BY <1>q1016 DEF HRInv, HRInvElectQ, HRElectOK
        <5>. QED BY <5>1
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <1>q1037, <1>q1041, <1>q1033, <1>q1034, <1>q1035, <1>q1038, <1>q1039 DEF HRInv
    <3>19. HRInvHist' /\ HRInvCI' /\ HRInvCRec' /\ HRInvCEP' /\ HRInvCfgL' /\ HRInvCfgS'
      <4>1. HRInvHist' BY <1>q1053 DEF HRInv
      <4>2. HRInvCI' BY <1>q1050 DEF HRInv
      <4>3. HRInvCRec' BY <1>q1040 DEF HRInv
      <4>4. HRInvCEP' BY <1>q1051 DEF HRInv
      <4>5. HRInvCfgL' BY <1>q1052 DEF HRInv, AHLeaderStable
      <4>6. HRInvCfgS' BY <1>q1054 DEF HRInv
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, <4>5, <4>6
    <3>20. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>2. CASE s # i BY <4>1, <4>2 DEF HRTermOK
      <4>3. CASE s = i BY <4>3, <1>q1005 DEF HRTermOK
      <4>. QED BY <4>2, <4>3
    <3>. QED BY <3>10, <3>11, <3>12, <3>13, <3>14, <3>15, <3>17, <3>18, <3>19, <3>20 DEF HRInv
  <2>q85.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_CPV(i)
    PROVE HRInv'
    <3>. USE <2>q85
    <3>. USE DEF GivenInvariant
    <3>. DEFINE pv == pendingVote[i]
    <3>. DEFINE R == AHRVResp(i, pv.term, TRUE, pv.candidate)
    <3>0. /\ pv \in HRPending /\ pv.term \in Nat /\ pv.candidate \in Server
          /\ pv.term <= currentTerm[i] /\ persistedVoteTerm[i] < pv.term
          /\ (pv.term = currentTerm[i] => votedFor[i] = pv.candidate)
          /\ state[i] = Follower
          /\ pv.candidate # i /\ pv.term <= currentTerm[pv.candidate]
          /\ currentTerm[i] \in Nat /\ persistedVoteTerm[i] \in Nat
      BY <1>q1005 DEF AHX_CPV, HRTypeOK, HRPending, HRInv, HRInvTerm, HRTermOK, HRInvVote
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK, AHX_CPV
    <3>. USE <3>1
    <3>2. DOMAIN messages' = DOMAIN messages \cup {R} BY DEF AHX_CPV
    <3>. USE <3>2
    <3>3. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
          PROVE HRVFSent(v, T, c) \/ (v = i /\ T = pv.term /\ c = pv.candidate)
      <4>. USE <3>3
      <4>1. CASE \E mm \in DOMAIN messages' :
                   /\ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE
                   /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = T
        BY <4>1 DEF HRVFSent, AHRVResp
      <4>2. CASE state'[c] # Follower /\ currentTerm'[c] = T /\ v \in votesGranted'[c]
        BY <4>2 DEF AHX_CPV, HRVFSent
      <4>. QED BY <3>3, <4>1, <4>2 DEF HRVFSent
    <3>4. AHVFSub
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVF(v, T, c)'
           PROVE HRVF(v, T, c) BY DEF AHVFSub
      <4>1. CASE HRVFSent(v, T, c)'
        <5>1. HRVFSent(v, T, c) \/ (v = i /\ T = pv.term /\ c = pv.candidate) BY <4>1, <3>3
        <5>. QED BY <5>1, <1>q1005 DEF HRVF, AHX_CPV, HRPending
      <4>2. CASE pendingVote'[v] # Nil /\ pendingVote'[v] = [candidate |-> c, term |-> T]
        BY <4>2 DEF AHX_CPV, HRVF, HRTypeOK
      <4>. QED BY <4>1, <4>2 DEF HRVF
    <3>. USE <3>4
    <3>5. ~(currentTerm[i] = persistedVoteTerm[i]) OBVIOUS
    <3>6. AHLockStable BY <3>5 DEF AHLockStable, AHX_CPV, HRTypeOK
    <3>. USE <3>6
    <3>7. \A mm \in {R} : HRMsgTermOK(mm)' BY <1>q1005 DEF HRMsgTermOK, AHRVResp, AHX_CPV
    <3>8. AHInPESub
      <4>1. HRLogs' = HRLogs BY <1>q1026 DEF AHX_CPV
      <4>2. HRAE' \subseteq HRAE BY <1>q1028, <1>q1005 DEF AHRVResp
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>9. AHStdFrame
      BY <3>7, <3>8, <1>q1005 DEF AHStdFrame, AHStdFrame0, AHX_CPV, AHTermMono, AHCandStable, AHPendStable, AHLeaderStable, AHElTermStable, AHNewMsgOK, HRTypeOK, AHRVResp
    <3>. USE <3>9
    <3>10. HRInvLeader' /\ HRInvAck'
      <4>1. AHLeaderStable2 BY DEF AHLeaderStable2, AHX_CPV
      <4>2. AHAcksSub BY <1>q1032, <1>q1005 DEF AHX_CPV, AHRVResp
      <4>. QED BY <4>1, <4>2, <1>q1057
    <3>11. HRInvMsgOK' /\ HRInvLRef'
      <4>1. HRAE' \subseteq HRAE BY <1>q1028, <1>q1005 DEF AHRVResp
      <4>. QED BY <4>1, <1>q1058 DEF AHStdFrame
    <3>12. HRInvTerm'
      <4>. SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)' BY DEF HRInvTerm
      <4>1. HRTermOK(s) BY DEF HRInv, HRInvTerm
      <4>. USE <4>1
      <4>2. CASE s # i BY <4>2 DEF HRTermOK, HRTypeOK, AHX_CPV
      <4>3. CASE s = i
        <5>1. /\ currentTerm'[i] = currentTerm[i] /\ persistedTerm'[i] = persistedTerm[i]
              /\ votedFor'[i] = votedFor[i] /\ state'[i] = state[i]
              /\ persistedVoteTerm'[i] = pendingVote[i].term /\ pendingVote'[i] = Nil
          BY DEF AHX_CPV, HRTypeOK
        <5>2. currentTerm[i] = persistedTerm[i] BY <4>3 DEF HRTermOK
        <5>3. state[i] # Follower => (votedFor[i] = i /\ pendingVote[i] = Nil /\ currentTerm[i] >= 1)
          BY <4>3 DEF HRTermOK
        <5>. QED BY <4>3, <5>1, <5>2, <5>3 DEF HRTermOK
      <4>. QED BY <4>2, <4>3
    <3>13. HRInvCfgS' BY <1>q1054 DEF HRInv, AHX_CPV
    <3>14. HRInvVote'
      <4>1. \A x \in Server : currentTerm'[x] = currentTerm[x] BY DEF AHX_CPV
      <4>. USE <4>1
      <4>2. ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
            PROVE /\ T <= currentTerm'[c]
                  /\ \/ currentTerm'[v] > T
                     \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                        /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
        <5>. USE <4>2
        <5>1. CASE HRVFSent(v, T, c)
          <6>1. /\ T <= currentTerm[c]
                /\ \/ currentTerm[v] > T
                   \/ /\ currentTerm[v] = T /\ votedFor[v] = c
                      /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
            BY <5>1 DEF HRInv, HRInvVote
          <6>. QED BY <6>1 DEF AHLockStable
        <5>2. CASE v = i /\ T = pv.term /\ c = pv.candidate
          BY <5>2 DEF AHX_CPV, HRTypeOK
        <5>. QED BY <4>2, <5>1, <5>2, <3>3
      <4>3. ASSUME NEW v \in Server, pendingVote'[v] # Nil
            PROVE /\ pendingVote'[v].candidate # v
                  /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
        <5>. USE <4>3
        <5>1. v # i /\ pendingVote'[v] = pendingVote[v] BY <4>3 DEF AHX_CPV, HRTypeOK
        <5>. USE <5>1
        <5>2. pendingVote[v] \in HRPending BY <4>3 DEF HRTypeOK
        <5>. QED BY <5>2, <4>3 DEF HRInv, HRInvVote, HRPending
      <4>4. \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1)' /\ HRVF(v, T, c2)' => c1 = c2
        BY DEF HRInv, HRInvVote, AHVFSub
      <4>. QED BY <4>2, <4>3, <4>4 DEF HRInvVote
    <3>. QED BY <3>10, <3>11, <3>12, <3>13, <3>14, <1>q1056 DEF HRInv
  <2>q84.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                          AHX_RRB(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q84
    <3>. USE DEF GivenInvariant
    <3>. DEFINE i == m.mdest
    <3>0. i \in Server /\ m.msource \in Server /\ m \in HRMsgAEResp BY <1>q1008 DEF AHX_RRB, AHRRPre
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK, AHX_RRB
    <3>. USE <3>1
    <3>2. AHVFSub /\ AHVFSentSub BY IsaT(90), <1>q1031 DEF AHX_RRB
    <3>. USE <3>2
    <3>3. AHInPESub
      <4>1. HRLogs' = HRLogs BY <1>q1026 DEF AHX_RRB
      <4>2. HRAE' \subseteq HRAE BY IsaT(90), <1>q1028 DEF AHX_RRB
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>4. AHStdFrame
      BY <3>3 DEF AHStdFrame, AHStdFrame0, AHX_RRB, AHTermMono, AHCandStable, AHLockStable, AHPendStable, AHLeaderStable, AHElTermStable, AHNewMsgOK, HRTypeOK
    <3>. USE <3>4
    <3>5. HRInvMsgOK' /\ HRInvLRef'
      <4>1. HRAE' \subseteq HRAE BY IsaT(90), <1>q1028 DEF AHX_RRB
      <4>. QED BY <4>1, <1>q1058 DEF AHStdFrame
    <3>6. AHAcksSub
      <4>. SUFFICES ASSUME NEW l \in Server, state'[l] = Leader, NEW k \in Nat, NEW v \in HRAcks(l, k)'
           PROVE v \in HRAcks(l, k) BY DEF AHAcksSub
      <4>1. v \in Server BY DEF HRAcks
      <4>. USE <4>1
      <4>2. CASE l # i \/ v # m.msource \/ ~m.msuccess
        <5>1. matchIndex'[l][v] = matchIndex[l][v] BY <4>2 DEF AHX_RRB, HRTypeOK
        <5>. QED BY <5>1 DEF HRAcks, AHX_RRB
      <4>3. CASE l = i /\ v = m.msource /\ m.msuccess
        <5>1. matchIndex'[i][v] = Max(matchIndex[i][v], m.mmatchIndex) BY <4>3 DEF AHX_RRB, HRTypeOK
        <5>2. matchIndex[i][v] \in Nat /\ m.mmatchIndex \in Nat BY DEF HRTypeOK, HRMsgAEResp
        <5>. USE <5>2
        <5>3. CASE matchIndex[l][v] >= k BY <5>3 DEF HRAcks
        <5>4. CASE m.mmatchIndex >= k
          BY <5>4, <4>3 DEF HRAcks, AHX_RRB, AHRRPre
        <5>5. CASE matchIndex'[l][v] >= k
          BY <5>5, <5>1, <5>3, <5>4, <4>3 DEF Max
        <5>6. CASE matchIndex'[l][v] < k
          <6>1. \E mm \in DOMAIN messages' :
                   /\ mm.mtype = AppendEntriesResponse /\ mm.msubtype = "replicate"
                   /\ mm.msuccess = TRUE /\ mm.msource = v /\ mm.mdest = l
                   /\ mm.mterm = currentTerm'[l] /\ mm.mmatchIndex >= k
            <7>1. matchIndex'[l][v] \in Nat BY DEF HRTypeOK
            <7>. QED BY <5>6, <7>1 DEF HRAcks
          <6>. QED BY <6>1 DEF HRAcks, AHX_RRB
        <5>. QED BY <5>5, <5>6 DEF HRTypeOK
      <4>. QED BY <4>2, <4>3
    <3>7. HRInvLeader'
      <4>. SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
           PROVE (HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s))'
        BY DEF HRInvLeader
      <4>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s) BY DEF AHX_RRB, HRInv, HRInvLeader
      <4>. USE <4>1
      <4>2. HRACH' = HRACH BY <1>q1027
      <4>3. HRLdrA(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
        BY <4>2 DEF AHX_RRB, HRLdrA, HRLdrC, HRLdrD, HRLdrE
      <4>4. HRLdrB(s)'
        <5>1. CASE s # i BY <5>1 DEF AHX_RRB, HRLdrB, HRTypeOK
        <5>2. CASE s = i
          <6>1. m.msuccess => m.mmatchIndex <= Len(log[i])
            BY <5>2 DEF HRLdrC, AHX_RRB, AHRRPre
          <6>2. \A jj \in Server : nextIndex[i][jj] <= Len(log[i]) + 1 /\ matchIndex[i][jj] <= Len(log[i])
            BY <5>2 DEF HRLdrB
          <6>3. m.mmatchIndex \in Nat /\ Len(log[i]) \in Nat BY DEF HRMsgAEResp, HRTypeOK
          <6>4. \A jj \in Server : nextIndex[i][jj] \in Nat /\ matchIndex[i][jj] \in Nat BY DEF HRTypeOK
          <6>. QED BY <6>1, <6>2, <6>3, <6>4, <5>2 DEF AHX_RRB, HRLdrB, HRTypeOK, Max
        <5>. QED BY <5>1, <5>2
      <4>. QED BY <4>3, <4>4
    <3>8. HRInvAck'
      <4>1. \A l \in Server : state'[l] = Leader =>
               (state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l])
        BY DEF AHX_RRB
      <4>2. \A v \in Server : log'[v] = log[v] BY DEF AHX_RRB
      <4>. QED BY <3>6, <4>1, <4>2, <1>q1045 DEF HRInv, AHStdFrame, AHStdFrame0
    <3>9. HRInvTerm' BY DEF AHX_RRB, HRInv, HRInvTerm, HRTermOK
    <3>10. HRInvCfgS' BY <1>q1054 DEF HRInv, AHX_RRB
    <3>11. HRInvVote' BY <1>q1059
    <3>. QED BY <3>5, <3>7, <3>8, <3>9, <3>10, <3>11, <1>q1056 DEF HRInv
  <2>q83.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                              AHX_RVRespB(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q83
    <3>. USE DEF GivenInvariant
    <3>. DEFINE i == m.mdest
    <3>0. i \in Server /\ m.msource \in Server BY <1>q1008 DEF AHX_RVRespB
    <3>. USE <3>0
    <3>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>q125 DEF HRTypeOK, AHX_RVRespB
    <3>. USE <3>1
    <3>2. AHVFSentSub
      <4>. SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
           PROVE HRVFSent(v, T, c) BY DEF AHVFSentSub
      <4>1. CASE \E mm \in DOMAIN messages' :
                   /\ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = TRUE
                   /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = T
        BY <4>1 DEF AHX_RVRespB, HRVFSent
      <4>2. CASE state'[c] # Follower /\ currentTerm'[c] = T /\ v \in votesGranted'[c]
        <5>1. state[c] # Follower /\ currentTerm[c] = T BY <4>2 DEF AHX_RVRespB
        <5>. USE <5>1
        <5>2. CASE v \in votesGranted[c] BY <5>2 DEF HRVFSent
        <5>3. CASE v \notin votesGranted[c]
          <6>1. c = i /\ v = m.msource /\ m.mterm = currentTerm[i] /\ m.mvoteGranted
            BY <4>2, <5>3, <3>0 DEF AHX_RVRespB, HRTypeOK
          <6>. QED BY <6>1 DEF AHX_RVRespB, HRVFSent
        <5>. QED BY <5>2, <5>3
      <4>. QED BY <4>1, <4>2 DEF HRVFSent
    <3>. USE <3>2
    <3>3. AHVFSub BY DEF AHVFSub, AHVFSentSub, HRVF, AHX_RVRespB
    <3>4. AHInPESub
      <4>1. HRLogs' = HRLogs BY <1>q1026 DEF AHX_RVRespB
      <4>2. HRAE' \subseteq HRAE BY IsaT(90), <1>q1028 DEF AHX_RVRespB
      <4>. QED BY <4>1, <4>2, <1>q1029
    <3>5. AHStdFrame
      BY <3>3, <3>4 DEF AHStdFrame, AHStdFrame0, AHX_RVRespB, AHTermMono, AHCandStable, AHLockStable, AHPendStable, AHLeaderStable, AHElTermStable, AHNewMsgOK, HRTypeOK
    <3>. USE <3>5
    <3>6. AHAcksSub BY IsaT(90), <1>q1032 DEF AHX_RVRespB
    <3>7. AHLeaderStable2 BY DEF AHLeaderStable2, AHX_RVRespB
    <3>8. HRInvLeader' /\ HRInvAck' BY <3>6, <3>7, <1>q1057
    <3>9. HRInvMsgOK' /\ HRInvLRef'
      <4>1. HRAE' \subseteq HRAE BY IsaT(90), <1>q1028 DEF AHX_RVRespB
      <4>. QED BY <4>1, <1>q1058 DEF AHStdFrame
    <3>10. HRInvTerm' BY DEF AHX_RVRespB, HRInv, HRInvTerm, HRTermOK
    <3>11. HRInvCfgS' BY <1>q1054 DEF HRInv, AHX_RVRespB
    <3>12. HRInvVote' BY <1>q1059
    <3>. QED BY <3>8, <3>9, <3>10, <3>11, <3>12, <1>q1056 DEF HRInv
  <2>q82.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, NEW j \in Server,
                          AHX_Rep(i, j)
    PROVE HRInv'
    <3>. USE <2>q82
    <3>. USE DEF GivenInvariant
    <3>. DEFINE M == AHRepMsg(i, j)
    <3>. DEFINE ni == nextIndex[i][j]
    <3>. DEFINE E == AHRepEntries(i, j)
    <3>1. ni \in Nat \ {0} /\ ni <= Len(log[i]) + 1 /\ log[i] \in Seq(HREntry)
      BY DEF HRTypeOK, AHX_Rep, HRInv, HRInvLeader, HRLdrB
    <3>. USE <3>1
    <3>2. /\ E \in Seq(HREntry)
          /\ (ni - 1) + Len(E) = Len(log[i])
          /\ \A k \in 1..Len(E) : E[k] = log[i][(ni - 1) + k]
      BY DEF AHRepEntries, LastLogIndex
    <3>. USE <3>2
    <3>3. \A k \in 1..Len(E) : HRInPE((ni - 1) + k, E[k])
      <4>1. log[i] \in HRLogs BY DEF HRLogs
      <4>. QED BY <4>1 DEF HRInPE
    <3>4. commitIndex[i] <= Len(log[i]) /\ commitIndex[i] \in Nat
      <4>1. CASE commitIndex[i] = 0 BY <4>1
      <4>2. CASE commitIndex[i] # 0
        <5>1. PICK a \in HRACH : Len(a.entries) = commitIndex[i] /\ HRPre(a.entries, log[i])
          BY <4>2 DEF HRTypeOK, HRInv, HRInvCI
        <5>. QED BY <5>1 DEF HRPre, HRTypeOK
      <4>. QED BY <4>1, <4>2
    <3>. USE <3>4
    <3>5. \A e \in electionHistory : (e.server = i /\ e.term = currentTerm[i]) => HRMsgRec(M, e)
      <4>. SUFFICES ASSUME NEW e \in electionHistory, e.server = i, e.term = currentTerm[i]
           PROVE HRMsgRec(M, e) OBVIOUS
      <4>1. /\ HRPre(e.entries, log[i])
            /\ \A k \in 1..Len(log[i]) : log[i][k].term = HRImplTerm(e, currentTerm[i], k)
            /\ \A k \in 1..Len(log[i]) : k <= Len(e.entries) => log[i][k] = e.entries[k]
        BY <2>q111
      <4>. USE <4>1
      <4>2. e.entries \in Seq(HREntry) BY <1>q1016 DEF HRInv
      <4>3. \A k \in 1..Len(E) :
              IF (ni - 1) + k <= Len(e.entries)
              THEN E[k] = e.entries[(ni - 1) + k]
              ELSE E[k].term = currentTerm[i]
        BY <4>2 DEF HRImplTerm
      <4>4. M.mprevLogTerm = IF ni - 1 = 0 THEN 0 ELSE HRImplTerm(e, currentTerm[i], ni - 1)
        BY DEF AHRepMsg, LogTerm
      <4>5. commitIndex[i] > 0 =>
              \E a \in HRACH : /\ a.term <= currentTerm[i]
                               /\ Len(a.entries) = commitIndex[i]
                               /\ a.entries[commitIndex[i]].term = HRImplTerm(e, currentTerm[i], commitIndex[i])
        <5>. SUFFICES ASSUME commitIndex[i] > 0
             PROVE \E a \in HRACH : /\ a.term <= currentTerm[i]
                                    /\ Len(a.entries) = commitIndex[i]
                                    /\ a.entries[commitIndex[i]].term = HRImplTerm(e, currentTerm[i], commitIndex[i])
          OBVIOUS
        <5>1. PICK a \in HRACH : /\ a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                                 /\ HRPre(a.entries, log[i])
          BY DEF HRTypeOK, HRInv, HRInvCI
        <5>. USE <5>1
        <5>2. a.entries[commitIndex[i]] = log[i][commitIndex[i]] BY DEF HRPre
        <5>. QED BY <5>2
      <4>. QED BY <4>3, <4>4, <4>5 DEF HRMsgRec, AHRepMsg
    <3>6. M.mtype = AppendEntriesRequest /\ M.msource = i /\ M.mterm = currentTerm[i] /\ M.mdest # i
          /\ M.mprevLogIndex = ni - 1 /\ M.mentries = E
      BY DEF AHRepMsg, AHX_Rep
    <3>. QED BY <3>3, <3>5, <3>6, <2>q112 DEF AHX_Rep
  <2>q81.
                  ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, NEW j \in Server,
                         AHX_Hb(i, j)
    PROVE HRInv'
    <3>. USE <2>q81
    <3>. USE DEF GivenInvariant
    <3>. DEFINE M == AHHbMsg(i, j)
    <3>1. \A e \in electionHistory : (e.server = i /\ e.term = currentTerm[i]) => HRMsgRec(M, e)
      BY DEF HRMsgRec, AHHbMsg
    <3>2. Len(log[i]) \in Nat BY DEF HRTypeOK
    <3>. QED BY <3>1, <3>2, <2>q112 DEF AHX_Hb, AHHbMsg
  <2>q80.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                          AHX_AEB(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q80
    <3>. DEFINE i == m.mdest
    <3>. DEFINE r == AHAEResp(i, m, m.mterm, FALSE, 0)
    <3>0. i \in Server /\ m.msource \in Server /\ m.msource # i /\ m.mterm \in Nat
      BY <1>q1008, <2>q140 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r} BY DEF AHX_AEB
    <3>2. \A rr \in {r} : HRMsgTermOK(rr)' BY <1>q1005 DEF AHX_AEB, HRMsgTermOK, AHAEResp, GivenInvariant, HRTypeOK
    <3>3. AHRespOK({r}) BY <3>2, <1>q1005 DEF AHRespOK, AHAEResp
    <3>. QED BY <3>1, <3>3, <2>q110 DEF AHX_AEB
  <2>q79.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                          AHX_RRA(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q79
    <3>. DEFINE i == m.mdest
    <3>0. i \in Server /\ m.mterm \in Nat BY <1>q1008 DEF AHX_RRA, AHRRPre, GivenInvariant
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_RRA
    <3>2. AHRespOK({}) BY DEF AHRespOK
    <3>4. /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
          /\ persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm] ELSE persistedTerm
      BY DEF AHX_RRA
    <3>. QED BY <3>0, <3>1, <3>2, <3>4, <2>q110 DEF AHX_RRA
  <2>q78.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                              AHX_RVRespA(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q78
    <3>. DEFINE i == m.mdest
    <3>0. i \in Server /\ m.mterm \in Nat BY <1>q1008 DEF AHX_RVRespA, GivenInvariant
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_RVRespA
    <3>2. AHRespOK({}) BY DEF AHRespOK
    <3>4. /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
          /\ persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm] ELSE persistedTerm
      BY DEF AHX_RVRespA
    <3>. QED BY <3>0, <3>1, <3>2, <3>4, <2>q110 DEF AHX_RVRespA
  <2>q77.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                              AHX_RVReqB1(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q77
    <3>. DEFINE i == m.mdest
    <3>. DEFINE r == AHRVResp(i, m.mterm, FALSE, m.msource)
    <3>0. i \in Server /\ m.msource \in Server /\ m.msource # i /\ m.mterm \in Nat
      BY <1>q1008, <2>q140 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r} BY DEF AHX_RVReqB1
    <3>2. \A rr \in {r} : HRMsgTermOK(rr)' BY <1>q1005 DEF AHX_RVReqB1, HRMsgTermOK, AHRVResp, GivenInvariant, HRTypeOK
    <3>3. AHRespOK({r}) BY <3>2, <1>q1005 DEF AHRespOK, AHRVResp
    <3>4. /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
          /\ persistedTerm' = IF m.mterm > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = m.mterm] ELSE persistedTerm
      BY DEF AHX_RVReqB1
    <3>. QED BY <3>1, <3>3, <3>4, <2>q110 DEF AHX_RVReqB1
  <2>q76.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                          AHX_AEA(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q76
    <3>. DEFINE i == m.mdest
    <3>. DEFINE r == AHAEResp(i, m, currentTerm[i], FALSE, 0)
    <3>0. i \in Server /\ m.msource \in Server /\ m.msource # i
      BY <1>q1008, <2>q140 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r} BY DEF AHX_AEA
    <3>2. \A rr \in {r} : HRMsgTermOK(rr)' BY <3>0, <1>q1005 DEF AHX_AEA, HRMsgTermOK, AHAEResp, GivenInvariant, HRTypeOK
    <3>3. AHRespOK({r}) BY <3>2, <1>q1005 DEF AHRespOK, AHAEResp
    <3>. QED BY <3>1, <3>3, <2>q109 DEF AHX_AEA
  <2>q75.
                       ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                              AHX_RVReqB2(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q75
    <3>. DEFINE i == m.mdest
    <3>. DEFINE r == AHRVResp(i, currentTerm[i], FALSE, m.msource)
    <3>0. i \in Server /\ m.msource \in Server /\ m.msource # i
      BY <1>q1008, <2>q140 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r} BY DEF AHX_RVReqB2
    <3>2. \A rr \in {r} : HRMsgTermOK(rr)' BY <3>0, <1>q1005 DEF AHX_RVReqB2, HRMsgTermOK, AHRVResp, GivenInvariant, HRTypeOK
    <3>3. AHRespOK({r}) BY <3>2, <1>q1005 DEF AHRespOK, AHRVResp
    <3>. QED BY <3>1, <3>3, <2>q109 DEF AHX_RVReqB2
  <2>q74.
                      ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages,
                             AHX_RVReqA(m.mdest, m)
    PROVE HRInv'
    <3>. USE <2>q74
    <3>. DEFINE i == m.mdest
    <3>. DEFINE r == AHRVResp(i, currentTerm[i], FALSE, m.msource)
    <3>0. i \in Server /\ m.msource \in Server /\ m.msource # i
      BY <1>q1008, <2>q140 DEF GivenInvariant, HRInv
    <3>. USE <3>0
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r} BY DEF AHX_RVReqA
    <3>2. \A rr \in {r} : HRMsgTermOK(rr)' BY <3>0, <1>q1005 DEF AHX_RVReqA, HRMsgTermOK, AHRVResp, GivenInvariant, HRTypeOK
    <3>3. AHRespOK({r}) BY <3>2, <1>q1005 DEF AHRespOK, AHRVResp
    <3>. QED BY <3>1, <3>3, <2>q109 DEF AHX_RVReqA
  <2>q73.
                   ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_CLL(i)
    PROVE HRInv'
    <3>. USE <2>q73
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_CLL
    <3>2. AHRespOK({}) BY DEF AHRespOK
    <3>3. \A s \in Server : state'[s] = state[s] \/ state'[s] = Follower BY DEF AHX_CLL, GivenInvariant, HRTypeOK
    <3>. QED BY <3>1, <3>2, <3>3, <2>q109 DEF AHX_CLL
  <2>q72.
                    ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW i \in Server, AHX_Disk(i)
    PROVE HRInv'
    <3>. USE <2>q72
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_Disk
    <3>2. AHRespOK({}) BY DEF AHRespOK
    <3>. QED BY <3>1, <3>2, <2>q109 DEF AHX_Disk
  <2>q71.
                    ASSUME GivenInvariant, HRTypeOK', RecordEvents, NEW m \in DOMAIN messages, AHX_Disc(m)
    PROVE HRInv'
    <3>. USE <2>q71
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {} BY DEF AHX_Disc
    <3>2. AHRespOK({}) BY DEF AHRespOK
    <3>. QED BY <3>1, <3>2, <2>q109 DEF AHX_Disc
  <2>. USE DEF GivenInvariant
  <2>1. ProtocolNext /\ RecordEvents BY DEF Next
  <2>. USE <2>1
  <2>2. AHXNext BY <1>q1010
  <2>. USE <2>2
  <2>3. HRTypeOK' BY <1>q1011
  <2>. USE <2>3
  <2>4. HRCfgInv' BY <1>q1013
  <2>5. HRInv'
    <3>1. CASE \E i \in Server : \/ AHX_Timeout(i) \/ AHX_BecomeLeader(i) \/ AHX_CPV(i) \/ AHX_CLL(i)
                                 \/ AHX_Disk(i) \/ AHX_Crash(i) \/ AHX_Adv(i)
      BY <3>1, <2>q86, <2>q89, <2>q85, <2>q73, <2>q72, <2>q90, <2>q101
    <3>2. CASE \E i \in Server, v \in Values : AHX_Client(i, v)
      BY <3>2, <2>q93
    <3>3. CASE \E i, j \in Server : AHX_Rep(i, j) \/ AHX_Hb(i, j) \/ AHX_Propose(i, j)
      BY <3>3, <2>q82, <2>q81, <2>q94
    <3>4. CASE \E m \in DOMAIN messages :
           \/ AHX_RVReqA(m.mdest, m) \/ AHX_RVReqB1(m.mdest, m) \/ AHX_RVReqB2(m.mdest, m)
           \/ AHX_RVReqC(m.mdest, m) \/ AHX_RVReqD(m.mdest, m)
           \/ AHX_RVRespA(m.mdest, m) \/ AHX_RVRespB(m.mdest, m)
           \/ AHX_AEA(m.mdest, m) \/ AHX_AEB(m.mdest, m) \/ AHX_AEC(m.mdest, m)
           \/ AHX_RRA(m.mdest, m) \/ AHX_RRB(m.mdest, m)
           \/ AHX_Disc(m)
      BY <3>4, <2>q74, <2>q77, <2>q75, <2>q91, <2>q92, <2>q78, <2>q83, <2>q76, <2>q80, <2>q100, <2>q79, <2>q84, <2>q71
    <3>. QED BY <3>1, <3>2, <3>3, <3>4 DEF AHXNext
  <2>. QED BY <2>4, <2>5
<1>q1062.
                   Init => GivenInvariant
  <2>. SUFFICES ASSUME Init PROVE GivenInvariant OBVIOUS
  <2>0. /\ electionHistory = {} /\ commitHistory = {} /\ DOMAIN messages = {}
        /\ \A s \in Server : log[s] = << >> /\ state[s] = Follower /\ currentTerm[s] = 0
                             /\ commitIndex[s] = 0 /\ pendingVote[s] = Nil
    BY <1>q1003 DEF Init, ProtocolInit
  <2>. USE <2>0
  <2>1. HRTypeOK /\ HRCfgInv BY <1>q1014 DEF AHCfgInd
  <2>2. HRLogs = {<< >>}
    <3>1. \E s \in Server : TRUE BY ServerDomain
    <3>. QED BY <3>1 DEF HRLogs
  <2>. USE <2>2
  <2>3. \A n \in Nat : \A x : ~HRInPE(n, x) BY DEF HRInPE, HRAE
  <2>. USE <2>3
  <2>4. HRACH = {} BY DEF HRACH
  <2>5. \A v, c \in Server, T \in Nat : ~HRVF(v, T, c) BY <1>q1005 DEF HRVF, HRVFSent
  <2>6. /\ HRInvHist /\ HRInvTerm /\ HRInvMsgTerm /\ HRInvVote /\ HRInvElectQ /\ HRInvElectU
        /\ HRInvLeader /\ HRInvEP /\ HRInvMsgOK /\ HRInvTU /\ HRInvLRef /\ HRInvTermBnd
    <3>1. HRInvHist /\ HRInvElectQ /\ HRInvElectU /\ HRInvLRef BY DEF HRInvHist, HRInvElectQ, HRInvElectU, HRInvLRef
    <3>2. HRInvTerm BY <1>q1005 DEF HRInvTerm, HRTermOK, Init, ProtocolInit
    <3>3. HRInvMsgTerm /\ HRInvMsgOK BY DEF HRInvMsgTerm, HRInvMsgOK, HRAE
    <3>4. HRInvVote BY <2>5 DEF HRInvVote, HRVF
    <3>5. HRInvLeader BY <1>q1005 DEF HRInvLeader
    <3>6. HRInvEP BY DEF HRInvEP
    <3>7. HRInvTU BY DEF HRInvTU
    <3>8. HRInvTermBnd BY DEF HRInvTermBnd
    <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8
  <2>7. /\ HRInvCI /\ HRInvCRec /\ HRInvLC /\ HRInvCEP /\ HRInvHolder /\ HRInvAck
        /\ HRInvCfgS /\ HRInvCfgE /\ HRInvCfgL
    <3>1. HRInvCI /\ HRInvCRec /\ HRInvLC /\ HRInvCEP /\ HRInvHolder
      BY <2>4 DEF HRInvCI, HRInvCRec, HRInvLC, HRInvCEP, HRInvHolder
    <3>2. HRInvAck /\ HRInvCfgL BY <1>q1005 DEF HRInvAck, HRTermEntry, HRInvCfgL
    <3>3. HRInvCfgE BY DEF HRInvCfgE
    <3>4. HRInvCfgS
      <4>1. LastConfigIndex(<< >>) = 0 BY DEF LastConfigIndex, ConfigIndices
      <4>. USE <4>1
      <4>2. HRCfgOf(<< >>) = Server BY DEF HRCfgOf, ConfigAt
      <4>. QED BY <4>2 DEF HRInvCfgS, Init, ProtocolInit
    <3>. QED BY <3>1, <3>2, <3>3, <3>4
  <2>. QED BY <2>1, <2>6, <2>7 DEF HRInv, GivenInvariant
<1>q1063.
                GivenInvariant /\ [Next]_vars => GivenInvariant'
  <2>q102.
                        ASSUME GivenInvariant, UNCHANGED vars PROVE GivenInvariant'
    <3>. USE <2>q102
    <3>. USE DEF GivenInvariant
    <3>1. UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                      messages, leaseContact, diskBlocked, latestConfig, committedConfigIndex,
                      latestConfigIndex, persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote,
                      electionHistory, commitHistory>>
      BY DEF vars, protocolVars, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars,
         configVars, persistVars, historyVars
    <3>. USE <3>1
    <3>2. HRTypeOK' BY DEF HRTypeOK
    <3>. USE <3>2
    <3>3. HRCfgInv' BY <1>q1012
    <3>4. DOMAIN messages' \subseteq DOMAIN messages \cup {} OBVIOUS
    <3>5. AHRespOK({}) BY DEF AHRespOK
    <3>6. HRInv' BY <3>4, <3>5, <1>q1060
    <3>. QED BY <3>3, <3>6
  <2>. QED BY <1>q1061, <2>q102
<1>. QED BY <1>q1063, <1>q1062, <1>q1061, <1>q1016, <1>q1022, <1>q1024, <1>q1025, <1>q1021, <1>q1010, <1>q1011, <1>q1013, <1>q1014

LOCAL AHFS == INSTANCE FiniteSetTheorems

LEMMA AHCardBridge == \A S : AHFS!Cardinality(S) = Cardinality(S)
  BY ZenonT(30) DEF AHFS!Cardinality, Cardinality
LEMMA AHFinBridge == \A S : AHFS!IsFiniteSet(S) = IsFiniteSet(S)
  BY SMTT("r30") DEF AHFS!IsFiniteSet, IsFiniteSet

LEMMA AHFSFacts == FSFacts
<1>. USE SMTT("r30")
<1>1. \A S : IsFiniteSet(S) =>
        \A T \in SUBSET S : IsFiniteSet(T) /\ Cardinality(T) <= Cardinality(S) /\ (Cardinality(S) = Cardinality(T) => S = T)
  <2>. SUFFICES ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S
       PROVE IsFiniteSet(T) /\ Cardinality(T) <= Cardinality(S) /\ (Cardinality(S) = Cardinality(T) => S = T)
    OBVIOUS
  <2>. QED BY AHFS!FS_Subset, AHCardBridge, AHFinBridge
<1>2. \A S : IsFiniteSet(S) => Cardinality(S) \in Nat
  <2>. SUFFICES ASSUME NEW S, IsFiniteSet(S) PROVE Cardinality(S) \in Nat OBVIOUS
  <2>. QED BY AHFS!FS_CardinalityType, AHCardBridge, AHFinBridge
<1>3. \A U, S, T : (IsFiniteSet(U) /\ S \subseteq U /\ T \subseteq U /\ Cardinality(S) + Cardinality(T) > Cardinality(U))
                    => S \cap T # {}
  <2>. SUFFICES ASSUME NEW U, NEW S, NEW T, IsFiniteSet(U), S \subseteq U, T \subseteq U,
                       Cardinality(S) + Cardinality(T) > Cardinality(U)
       PROVE S \cap T # {}
    OBVIOUS
  <2>. QED BY AHFS!FS_MajoritiesIntersect, AHCardBridge, AHFinBridge
<1>4. \A S, x : IsFiniteSet(S) =>
        (IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1)
  <2>. SUFFICES ASSUME NEW S, NEW x, IsFiniteSet(S)
       PROVE IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1
    OBVIOUS
  <2>. QED BY AHFS!FS_AddElement, AHCardBridge, AHFinBridge
<1>5. \A S, x : IsFiniteSet(S) =>
        (IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S))
  <2>. SUFFICES ASSUME NEW S, NEW x, IsFiniteSet(S)
       PROVE IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S)
    OBVIOUS
  <2>. QED BY AHFS!FS_RemoveElement, AHCardBridge, AHFinBridge
<1>6. \A x : IsFiniteSet({x}) /\ Cardinality({x}) = 1 BY AHFS!FS_Singleton, AHCardBridge, AHFinBridge
<1>7. \A S \in SUBSET Nat : S # {} => \E m \in S : \A s \in S : m <= s
  <2>. SUFFICES ASSUME NEW S \in SUBSET Nat, S # {} PROVE \E m \in S : \A s \in S : m <= s OBVIOUS
  <2>1. PICK n \in S : TRUE OBVIOUS
  <2>. DEFINE P(k) == k \in S
  <2>2. P(n) BY <2>1
  <2>. HIDE DEF P
  <2>3. \E m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
    BY IsaT(90), <2>2, AHFS!SmallestNatural
  <2>. USE DEF P
  <2>. QED BY <2>3
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF FSFacts

LEMMA AHSpecInv == Spec => []GivenInvariant
<1>. USE SMTT("r30")
<1>1. Init => GivenInvariant BY AHCore, AHFSFacts
<1>2. GivenInvariant /\ [Next]_vars => GivenInvariant' BY AHCore, AHFSFacts
<1>. QED BY <1>1, <1>2, LS4T(60) DEF Spec

\* END AGENT HELPERS

THEOREM LeaderCompletenessCorrect == /\ (Spec => []LeaderCompleteness)
    /\ (GivenInvariant => LeaderCompleteness)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q66.
                  GivenInvariant => LeaderCompleteness
  <2>. SUFFICES ASSUME GivenInvariant, NEW c \in commitHistory, NEW e \in electionHistory,
                       NEW k \in 1..Len(c.entries), c.term < e.term
       PROVE k <= Len(e.entries) /\ e.entries[k] = c.entries[k]
    BY DEF LeaderCompleteness
  <2>. USE DEF GivenInvariant, HRInv
  <2>1. PICK a \in HRACH : a.term <= c.term /\ a.entries = c.entries BY DEF HRInvCRec
  <2>. USE <2>1
  <2>2. a.term \in Nat /\ c.term \in Nat /\ e.term \in Nat /\ a.entries \in Seq(HREntry)
        /\ e.entries \in Seq(HREntry) /\ c.entries \in Seq(HREntry)
    BY AHCore
  <2>. USE <2>2
  <2>3. HRPre(a.entries, e.entries) BY DEF HRInvLC
  <2>. QED BY <2>3 DEF HRPre
<1>1. Init => GivenInvariant BY AHCore
<1>2. GivenInvariant /\ Next => GivenInvariant' BY AHCore
<1>3. GivenInvariant => LeaderCompleteness BY <1>q66
<1>. USE <1>3
<1>4. Spec => []LeaderCompleteness BY AHSpecInv, LS4T(60)
<1>5. [][GivenInvariant /\ Next => GivenInvariant']_vars BY <1>2, LS4T(60)
<1>. QED BY <1>1, <1>4, <1>5
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla

THEOREM StateMachineSafetyCorrect == /\ (Spec => []StateMachineSafety)
    /\ (GivenInvariant => StateMachineSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q68.
                   GivenInvariant => StateMachineSafety
  <2>. SUFFICES ASSUME GivenInvariant, NEW c1 \in commitHistory, NEW c2 \in commitHistory
       PROVE IsPrefix(c1.entries, c2.entries) \/ IsPrefix(c2.entries, c1.entries)
    BY DEF StateMachineSafety
  <2>. USE DEF GivenInvariant, HRInv
  <2>1. PICK a1 \in HRACH : a1.entries = c1.entries BY DEF HRInvCRec
  <2>. USE <2>1
  <2>2. PICK a2 \in HRACH : a2.entries = c2.entries BY DEF HRInvCRec
  <2>. USE <2>2
  <2>3. a1.entries \in Seq(HREntry) /\ a2.entries \in Seq(HREntry) BY AHCore
  <2>. USE <2>3
  <2>4. CASE Len(a1.entries) <= Len(a2.entries)
    BY <2>4, AHCore
  <2>5. CASE Len(a2.entries) <= Len(a1.entries)
    BY <2>5, AHCore
  <2>. QED BY <2>4, <2>5
<1>1. GivenInvariant => StateMachineSafety BY <1>q68
<1>. USE <1>1
<1>2. Spec => []StateMachineSafety BY AHSpecInv, LS4T(60)
<1>. QED BY <1>2
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla

THEOREM CommittedEntriesPreservedCorrect == /\ (Spec => []CommittedEntriesPreserved)
    /\ (GivenInvariant => CommittedEntriesPreserved)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q67.
                   GivenInvariant => CommittedEntriesPreserved
  <2>. SUFFICES ASSUME GivenInvariant, NEW c \in commitHistory PROVE IsPrefix(c.entries, log[c.server])
    BY DEF CommittedEntriesPreserved
  <2>. USE DEF GivenInvariant, HRInv
  <2>1. c.entries \in Seq(HREntry) /\ c.server \in Server BY AHCore
  <2>. USE <2>1
  <2>2. log[c.server] \in Seq(HREntry) BY DEF HRTypeOK
  <2>3. HRPre(c.entries, log[c.server]) BY DEF HRInvCEP
  <2>. QED BY <2>2, <2>3, AHCore
<1>1. GivenInvariant => CommittedEntriesPreserved BY <1>q67
<1>. USE <1>1
<1>2. Spec => []CommittedEntriesPreserved BY AHSpecInv, LS4T(60)
<1>. QED BY <1>2
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla

THEOREM LogMatchingCorrect == /\ (Spec => []LogMatching)
    /\ (GivenInvariant => LogMatching)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q69.
                  GivenInvariant => LogMatching
  <2>. SUFFICES ASSUME GivenInvariant, NEW a \in Server, NEW b \in Server,
                       NEW k \in 1..Min(Len(log[a]), Len(log[b])), log[a][k].term = log[b][k].term
       PROVE SubSeq(log[a], 1, k) = SubSeq(log[b], 1, k)
    BY DEF LogMatching
  <2>. USE DEF GivenInvariant, HRInv
  <2>1. log[a] \in HRLogs /\ log[b] \in HRLogs /\ log[a] \in Seq(HREntry) /\ log[b] \in Seq(HREntry)
    BY DEF HRLogs, HRTypeOK
  <2>. USE <2>1
  <2>2. k \in 1..Len(log[a]) /\ k \in 1..Len(log[b]) BY DEF Min
  <2>. USE <2>2
  <2>3. \A j \in 1..k : log[a][j] = log[b][j] BY AHCore
  <2>4. SubSeq(log[a], 1, k) \in Seq(HREntry) /\ Len(SubSeq(log[a], 1, k)) = k
        /\ \A j \in 1..k : SubSeq(log[a], 1, k)[j] = log[a][j]
    OBVIOUS
  <2>5. SubSeq(log[b], 1, k) \in Seq(HREntry) /\ Len(SubSeq(log[b], 1, k)) = k
        /\ \A j \in 1..k : SubSeq(log[b], 1, k)[j] = log[b][j]
    OBVIOUS
  <2>. QED BY <2>3, <2>4, <2>5
<1>1. GivenInvariant => LogMatching BY <1>q69
<1>. USE <1>1
<1>2. Spec => []LogMatching BY AHSpecInv, LS4T(60)
<1>. QED BY <1>2
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla

THEOREM ElectionSafetyCorrect == /\ (Spec => []ElectionSafety)
    /\ (GivenInvariant => ElectionSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q65.
                  GivenInvariant => ElectionSafety
  BY DEF GivenInvariant, HRInv, HRInvElectU, ElectionSafety
<1>1. GivenInvariant => ElectionSafety BY <1>q65
<1>. USE <1>1
<1>2. Spec => []ElectionSafety BY AHSpecInv, LS4T(60)
<1>. QED BY <1>2
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla

THEOREM ConfigurationSafetyCorrect == /\ (Spec => []ConfigurationSafety)
    /\ (GivenInvariant => ConfigurationSafety)
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
<1>. USE SMTT("r30")
<1>. USE AHFSFacts
<1>q58.
                         AHCfgInd => ConfigurationSafety
  <2>. SUFFICES ASSUME AHCfgInd, NEW s \in Server, state[s] = Leader
       PROVE Cardinality({k \in (Max(commitIndex[s], committedConfigIndex[s])+1)..Len(log[s]) :
                           log[s][k].type = ConfigEntry}) <= 1
    BY DEF ConfigurationSafety
  <2>. DEFINE S == {k \in (Max(commitIndex[s], committedConfigIndex[s])+1)..Len(log[s]) :
                     log[s][k].type = ConfigEntry}
  <2>1. S \subseteq {latestConfigIndex[s]}
    BY DEF AHCfgInd, HRCfgInv, HRTypeOK, Max
  <2>2. IsFiniteSet({latestConfigIndex[s]}) /\ Cardinality({latestConfigIndex[s]}) = 1
    BY AHFS!FS_Singleton, AHCardBridge, AHFinBridge
  <2>. USE <2>2
  <2>3. Cardinality(S) <= Cardinality({latestConfigIndex[s]})
    BY <2>1, AHFS!FS_Subset, AHCardBridge, AHFinBridge
  <2>. QED BY <2>3
<1>q57.
                       AHCfgInd /\ [Next]_vars => AHCfgInd'
  <2>. SUFFICES ASSUME AHCfgInd, [Next]_vars PROVE AHCfgInd' OBVIOUS
  <2>1. CASE Next
    <3>1. AHXNext BY <2>1, AHCore DEF Next, AHCfgInd
    <3>. USE <3>1
    <3>2. HRTypeOK' BY AHCore DEF AHCfgInd
    <3>3. HRCfgInv' BY AHCore DEF AHCfgInd
    <3>. QED BY <3>2, <3>3 DEF AHCfgInd
  <2>2. CASE UNCHANGED vars
    <3>1. UNCHANGED <<currentTerm, votedFor, log, state, commitIndex, nextIndex, matchIndex, votesGranted,
                      messages, leaseContact, diskBlocked, latestConfig, committedConfigIndex,
                      latestConfigIndex, persistedTerm, persistedVoteTerm, persistedVotedFor, pendingVote>>
      BY <2>2 DEF vars, protocolVars, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars,
         configVars, persistVars
    <3>. QED BY <3>1 DEF AHCfgInd, HRTypeOK, HRCfgInv
  <2>. QED BY <2>1, <2>2
<1>1. Spec => []AHCfgInd BY AHCore, <1>q57, LS4T(60) DEF Spec
<1>2. Spec => []ConfigurationSafety BY <1>1, <1>q58, LS4T(60)
<1>3. GivenInvariant => ConfigurationSafety BY <1>q58 DEF GivenInvariant, AHCfgInd
<1>. QED BY <1>2, <1>3
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
====
