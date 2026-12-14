---- MODULE etcd_raft ----
EXTENDS etcd_raftDefs

\* BEGIN AGENT HELPERS

(***************************************************************************)
(* Basic sets and typing                                                   *)
(***************************************************************************)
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

(***************************************************************************)
(* Basic lemmas                                                            *)
(***************************************************************************)
\* Library facts.  They are proved at the very end of the helpers (HLibProof)
\* because the library instances they need make every later obligation slow.
HQI == \A Q1, Q2 \in Quorum(InitServer) : Q1 \cap Q2 # {}
HMaxEx == \A n \in Nat : \A S \in SUBSET (1..n) :
             S # {} => (Max(S) \in S /\ \A y \in S : y <= Max(S))
HBagDiffOK == \A X1, X2 : (IsABag(X1) /\ IsABag(X2)) =>
                 /\ IsABag(X1 (-) X2)
                 /\ DOMAIN (X1 (-) X2) =
                       {x \in DOMAIN X1 : x \notin DOMAIN X2 \/ X1[x] > X2[x]}
HLib == HQI /\ HMaxEx /\ HBagDiffOK

LEMMA HMax2 == ASSUME NEW a \in Int, NEW b \in Int
               PROVE Max({a, b}) = IF a >= b THEN a ELSE b
  BY SMTT("r20") DEF Max

LEMMA HMin2 == ASSUME NEW a \in Int, NEW b \in Int
               PROVE Min({a, b}) = IF a <= b THEN a ELSE b
  BY SMTT("r20") DEF Min

LEMMA HQuorumFacts ==
  ASSUME NEW Q \in Quorum(InitServer)
  PROVE  Q \subseteq InitServer /\ Q \subseteq Server
  BY SMTT("r20"), InitServerSubset DEF Quorum

LEMMA HQuorumNonEmpty == HQI => \A Q \in Quorum(InitServer) : Q # {}
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME HQI, NEW Q \in Quorum(InitServer) PROVE Q # {}
    OBVIOUS
  <1>1. Q \cap Q # {}
    BY DEF HQI
  <1> QED BY <1>1

(***************************************************************************)
(* Bag lemmas                                                              *)
(***************************************************************************)
LEMMA HBagUnion ==
  ASSUME NEW X1, NEW X2, IsABag(X1), IsABag(X2)
  PROVE  /\ IsABag(X1 (+) X2)
         /\ DOMAIN (X1 (+) X2) = DOMAIN X1 \cup DOMAIN X2
  BY SMTT("r20") DEF IsABag, (+)

LEMMA HSetToBagOne ==
  ASSUME NEW mm
  PROVE  /\ IsABag(SetToBag({mm}))
         /\ DOMAIN SetToBag({mm}) = {mm}
  BY SMTT("r20") DEF IsABag, SetToBag

LEMMA HBagAdd ==
  ASSUME NEW bg, HBagOK(bg), NEW mm \in HMsgSet
  PROVE  /\ HBagOK(WithMessage(mm, bg))
         /\ DOMAIN WithMessage(mm, bg) = DOMAIN bg \cup {mm}
  BY SMTT("r20"), HSetToBagOne, HBagUnion DEF HBagOK, WithMessage

LEMMA HBagRemove ==
  ASSUME HBagDiffOK, NEW bg, HBagOK(bg), NEW mm
  PROVE  /\ HBagOK(WithoutMessage(mm, bg))
         /\ DOMAIN WithoutMessage(mm, bg) \subseteq DOMAIN bg
  <1> USE SMTT("r20")
  <1>1. IsABag(SetToBag({mm})) /\ IsABag(bg)
    BY HSetToBagOne DEF HBagOK
  <1>2. /\ IsABag(bg (-) SetToBag({mm}))
        /\ DOMAIN (bg (-) SetToBag({mm})) =
             {x \in DOMAIN bg : x \notin DOMAIN SetToBag({mm}) \/ bg[x] > SetToBag({mm})[x]}
    BY <1>1 DEF HBagDiffOK
  <1> QED BY <1>2 DEF HBagOK, WithoutMessage

LEMMA HBagSendPending ==
  ASSUME HBagDiffOK, HBagOK(messages), HBagOK(pendingMessages), NEW ii
  PROVE  /\ HBagOK(PendingMessages(ii) (+) messages)
         /\ DOMAIN (PendingMessages(ii) (+) messages) =
              DOMAIN messages \cup {mm \in DOMAIN pendingMessages : mm.msource = ii}
         /\ HBagOK(pendingMessages (-) PendingMessages(ii))
         /\ DOMAIN (pendingMessages (-) PendingMessages(ii)) =
              {mm \in DOMAIN pendingMessages : mm.msource # ii}
  <1> USE SMTT("r20")
  <1> DEFINE PM == PendingMessages(ii)
  <1>1. /\ PM = [x \in {msg \in DOMAIN pendingMessages : msg.msource = ii} |-> pendingMessages[x]]
        /\ IsABag(PM)
    BY DEF PendingMessages, HBagOK, IsABag
  <1> USE <1>1
  <1> HIDE DEF PM
  <1>2. /\ IsABag(PM (+) messages)
        /\ DOMAIN (PM (+) messages) = DOMAIN PM \cup DOMAIN messages
    BY HBagUnion DEF HBagOK
  <1>3. /\ IsABag(pendingMessages (-) PM)
        /\ DOMAIN (pendingMessages (-) PM) =
             {x \in DOMAIN pendingMessages : x \notin DOMAIN PM \/ pendingMessages[x] > PM[x]}
    BY DEF HBagOK, HBagDiffOK
  <1>4. {x \in DOMAIN pendingMessages : x \notin DOMAIN PM \/ pendingMessages[x] > PM[x]}
          = {mm \in DOMAIN pendingMessages : mm.msource # ii}
    <2>1. \A x \in DOMAIN pendingMessages : pendingMessages[x] \in Nat
      BY DEF HBagOK, IsABag
    <2> QED BY <2>1
  <1>5. DOMAIN PM = {msg \in DOMAIN pendingMessages : msg.msource = ii}
    OBVIOUS
  <1>6. HBagOK(PM (+) messages)
    BY <1>2, <1>5 DEF HBagOK
  <1>7. HBagOK(pendingMessages (-) PM)
    BY <1>3, <1>4 DEF HBagOK
  <1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF PM

(***************************************************************************)
(* Phase A: vote invariants                                                *)
(***************************************************************************)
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

(***************************************************************************)
(* Small facts                                                             *)
(***************************************************************************)
LEMMA HEntFacts == \A t \in Nat : HEnt(t) \in HEntSet /\ HEnt(t).term = t
  BY SMTT("r20") DEF HEnt, HEntSet

LEMMA HEntSetTerm == \A x \in HEntSet : x.term \in Nat /\ x = HEnt(x.term)
  BY SMTT("r20") DEF HEnt, HEntSet

LEMMA HLastTermNat == \A L \in Seq(HEntSet) : LastTerm(L) \in Nat
  BY SMTT("r20"), HEntSetTerm DEF LastTerm

LEMMA HConfigFacts ==
  ASSUME config = [i \in Server |-> HCfg]
  PROVE  \A i \in Server : GetConfig(i) = InitServer /\ GetLearners(i) = {}
  BY SMTT("r20") DEF GetConfig, GetJointConfig, GetLearners, HCfg

LEMMA HNoRecord ==
  ASSUME commitIndex \in [Server -> Nat], commitIndex' \in [Server -> Nat],
         state \in [Server -> {Follower, Candidate, Leader}],
         RecordEvents,
         \A s \in Server : commitIndex'[s] <= commitIndex[s],
         \A s \in Server : state'[s] = Leader => state[s] = Leader
  PROVE  commitHistory' = commitHistory /\ electionHistory' = electionHistory
  <1> USE SMTT("r20")
  <1>1. {i \in Server : commitIndex'[i] > commitIndex[i]} = {}
    <2>1. \A i \in Server : ~(commitIndex'[i] > commitIndex[i])
      OBVIOUS
    <2> QED BY <2>1
  <1>2. {i \in Server : state[i] # Leader /\ state'[i] = Leader} = {}
    <2>1. \A i \in Server : ~(state[i] # Leader /\ state'[i] = Leader)
      OBVIOUS
    <2> QED BY <2>1
  <1> QED BY ZenonT(60), <1>1, <1>2 DEF RecordEvents

(***************************************************************************)
(* Initial state                                                           *)
(***************************************************************************)
LEMMA HInitA == Init => HInvA
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME Init PROVE HInvA
    OBVIOUS
  <1> USE DEF Init, ProtocolInit, InitMessageVars, InitServerVars, InitCandidateVars,
              InitLeaderVars, InitLogVars, InitConfigVars, InitDurableState
  <1>1. HTypeOK
    <2>1. HBagOK(messages) /\ HBagOK(pendingMessages)
      BY DEF HBagOK, EmptyBag, SetToBag, IsABag
    <2>2. durableState \in [Server -> HDurSet]
      BY DEF HDurSet, HCfg
    <2> QED BY <2>1, <2>2, NilNotServer DEF HTypeOK, HCfg
  <1>2. HIDur
    BY DEF HIDur
  <1>3. HIRole
    BY DistinctRoles DEF HIRole
  <1>4. HIPend /\ HIMsg
    BY DEF HIPend, HIMsg, EmptyBag, SetToBag
  <1>5. HIUnique
    BY DistinctRoles DEF HIUnique, HVoteRec, HVoteMsg, HVoteVG, EmptyBag, SetToBag
  <1>6. HIElec
    BY DistinctRoles DEF HIElec
  <1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF HInvA

(***************************************************************************)
(* Generic vote lemmas                                                     *)
(***************************************************************************)






(***************************************************************************)
(* Action effects (phase independent)                                      *)
(***************************************************************************)
HAEMsg(subtype, i, j, range) ==
  LET prevLogIndex == range[1] - 1
      prevLogTerm == IF prevLogIndex > 0 /\ prevLogIndex <= Len(log[i]) THEN
                         log[i][prevLogIndex].term
                     ELSE
                         0
      lastEntry == Min({Len(log[i]), range[2]-1})
      entries == SubSeq(log[i], range[1], lastEntry)
      commit == IF subtype = "heartbeat" THEN Min({commitIndex[i], matchIndex[i][j]})
                ELSE Min({commitIndex[i], lastEntry})
  IN [mtype          |-> AppendEntriesRequest,
      msubtype       |-> subtype,
      mterm          |-> currentTerm[i],
      mprevLogIndex  |-> prevLogIndex,
      mprevLogTerm   |-> prevLogTerm,
      mentries       |-> entries,
      mcommitIndex   |-> commit,
      msource        |-> i,
      mdest          |-> j]

HSelfResp(i) == [mtype |-> AppendEntriesResponse, msubtype |-> "app",
                 mterm |-> currentTerm[i], msuccess |-> TRUE,
                 mmatchIndex |-> Len(log[i]), msource |-> i, mdest |-> i]

\* Range conditions satisfied by all three callers of AppendEntriesInRangeToPeer
HRangeOK(subtype, i, range) ==
  /\ subtype \in HSubtypes
  /\ range = <<range[1], range[2]>>
  /\ range[1] \in Nat /\ range[2] \in Nat
  /\ 1 <= range[1]
  /\ range[1] <= Len(log[i]) + 1

LEMMA HEffAE ==
  ASSUME HTypeOK, HIRole, NEW subtype, NEW i \in Server, NEW j \in Server, NEW range,
         HRangeOK(subtype, i, range),
         AppendEntriesInRangeToPeer(subtype, i, j, range)
  PROVE  /\ state[i] = Leader /\ i # j /\ i \in InitServer /\ j \in InitServer
         /\ range[1] <= range[2]
         /\ HAEMsg(subtype, i, j, range) \in HAEReq
         /\ pendingMessages' = WithMessage(HAEMsg(subtype, i, j, range), pendingMessages)
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HAEMsg(subtype, i, j, range)}
         /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                        matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                        reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ state[i] = Leader /\ i # j /\ j \in InitServer
        /\ range[1] <= range[2]
        /\ pendingMessages' = WithMessage(HAEMsg(subtype, i, j, range), pendingMessages)
        /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                       matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                       reconfigCount, durableState>>
    BY HConfigFacts DEF AppendEntriesInRangeToPeer, HAEMsg, Send, SendDirect, serverVars,
       candidateVars, leaderVars, logVars, configVars, HTypeOK
  <1> USE <1>1
  <1>2. i \in InitServer
    BY DEF HIRole
  <1>3. HAEMsg(subtype, i, j, range) \in HAEReq
    <2> DEFINE pli == range[1] - 1
               plt == IF pli > 0 /\ pli <= Len(log[i]) THEN log[i][pli].term ELSE 0
               le == Min({Len(log[i]), range[2]-1})
               ents == SubSeq(log[i], range[1], le)
               cmt == IF subtype = "heartbeat" THEN Min({commitIndex[i], matchIndex[i][j]})
                      ELSE Min({commitIndex[i], le})
    <2>0. log[i] \in Seq(HEntSet) /\ commitIndex[i] \in Nat /\ matchIndex[i][j] \in Nat
          /\ currentTerm[i] \in Nat
      BY DEF HTypeOK
    <2>1. pli \in Nat /\ pli <= Len(log[i])
      BY <2>0 DEF HRangeOK
    <2>2. plt \in Nat
      BY <2>0, <2>1, HEntSetTerm
    <2>3. le \in Nat /\ le <= Len(log[i])
      BY <2>0, HMin2 DEF HRangeOK
    <2>4. ents \in Seq(HEntSet)
      BY <2>0, <2>3, SubSeqProperties DEF HRangeOK
    <2>5. cmt \in Nat
      BY <2>0, <2>3, HMin2
    <2>6. HAEMsg(subtype, i, j, range) =
            [mtype |-> AppendEntriesRequest, msubtype |-> subtype, mterm |-> currentTerm[i],
             mprevLogIndex |-> pli, mprevLogTerm |-> plt, mentries |-> ents,
             mcommitIndex |-> cmt, msource |-> i, mdest |-> j]
      BY DEF HAEMsg
    <2> QED BY <2>0, <2>1, <2>2, <2>4, <2>5, <2>6, <1>2 DEF HAEReq, HRangeOK
  <1>4. HBagOK(pendingMessages')
        /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HAEMsg(subtype, i, j, range)}
    BY <1>3, HBagAdd DEF HTypeOK, HMsgSet
  <1> QED BY <1>2, <1>3, <1>4

LEMMA HEffSelf ==
  ASSUME HTypeOK, HIRole, NEW i \in Server, AppendEntriesToSelf(i)
  PROVE  /\ state[i] = Leader /\ i \in InitServer
         /\ HSelfResp(i) \in HAEResp
         /\ pendingMessages' = WithMessage(HSelfResp(i), pendingMessages)
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HSelfResp(i)}
         /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                        matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                        reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ state[i] = Leader
        /\ pendingMessages' = WithMessage(HSelfResp(i), pendingMessages)
        /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                       matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                       reconfigCount, durableState>>
    BY DEF AppendEntriesToSelf, HSelfResp, Send, SendDirect, serverVars,
       candidateVars, leaderVars, logVars, configVars
  <1> USE <1>1
  <1>2. i \in InitServer
    BY DEF HIRole
  <1>3. HSelfResp(i) \in HAEResp
    BY <1>2 DEF HSelfResp, HAEResp, HTypeOK, HSubtypes
  <1>4. HBagOK(pendingMessages')
        /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HSelfResp(i)}
    BY <1>3, HBagAdd DEF HTypeOK, HMsgSet
  <1> QED BY <1>2, <1>3, <1>4

LEMMA HEffBecomeLeader ==
  ASSUME HTypeOK, NEW i \in Server, BecomeLeader(i), RecordEvents
  PROVE  /\ state[i] = Candidate
         /\ votesGranted[i] \in Quorum(InitServer)
         /\ state' = [state EXCEPT ![i] = Leader]
         /\ matchIndex' = [matchIndex EXCEPT ![i] =
                              [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor,
                        pendingConfChangeIndex, votesResponded, votesGranted, log,
                        commitIndex, config, reconfigCount, durableState>>
         /\ commitHistory' = commitHistory
         /\ electionHistory' = electionHistory \cup
               {[server |-> i, term |-> currentTerm[i], entries |-> log[i]]}
  <1> USE SMTT("r20")
  <1>1. /\ state[i] = Candidate
        /\ votesGranted[i] \in Quorum(GetConfig(i))
        /\ state' = [state EXCEPT ![i] = Leader]
        /\ matchIndex' = [matchIndex EXCEPT ![i] =
                             [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]]
        /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor,
                       pendingConfChangeIndex, votesResponded, votesGranted, log,
                       commitIndex, config, reconfigCount, durableState>>
    BY DEF BecomeLeader, messageVars, candidateVars, logVars, configVars
  <1> USE <1>1
  <1>2. votesGranted[i] \in Quorum(InitServer)
    BY HConfigFacts DEF HTypeOK
  <1>3. commitHistory' = commitHistory
    <2>1. commitIndex' = commitIndex /\ commitIndex \in [Server -> Nat]
      BY DEF HTypeOK
    <2>2. \A k \in Server : ~(commitIndex'[k] > commitIndex[k])
      BY <2>1
    <2>3. {k \in Server : commitIndex'[k] > commitIndex[k]} = {}
      BY <2>2
    <2> QED BY ZenonT(60), <2>3 DEF RecordEvents
  <1>4. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {i}
    <2>1. \A k \in Server : (state[k] # Leader /\ state'[k] = Leader) <=> k = i
      BY DistinctRoles DEF HTypeOK
    <2> QED BY <2>1
  <1>5. electionHistory' = electionHistory \cup
               {[server |-> i, term |-> currentTerm[i], entries |-> log[i]]}
    <2>1. electionHistory' = electionHistory \cup
              {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] : s \in {i}}
      BY <1>4 DEF RecordEvents
    <2> QED BY <2>1
  <1> QED BY <1>2, <1>3, <1>5

LEMMA HEffClientRequest ==
  ASSUME NEW i \in Server, ClientRequest(i, 0)
  PROVE  /\ state[i] = Leader
         /\ log' = [log EXCEPT ![i] = Append(log[i], HEnt(currentTerm[i]))]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor,
                        votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                        commitIndex, config, reconfigCount, durableState>>
  BY SMTT("r20") DEF ClientRequest, Replicate, HEnt, messageVars, serverVars, candidateVars,
     leaderVars, configVars

HAgreeIdx(i) == {idx \in 1..Len(log[i]) :
                   {k \in GetConfig(i) : matchIndex[i][k] >= idx} \in Quorum(GetConfig(i))}

HNewCommit(i) == IF HAgreeIdx(i) # {} /\ log[i][Max(HAgreeIdx(i))].term = currentTerm[i]
                 THEN Max(HAgreeIdx(i))
                 ELSE commitIndex[i]

LEMMA HEffAdvance ==
  ASSUME NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  /\ state[i] = Leader
         /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({commitIndex[i], HNewCommit(i)})]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor,
                        votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                        log, config, reconfigCount, durableState>>
  BY SMTT("r20") DEF AdvanceCommitIndex, HNewCommit, HAgreeIdx, CommitTo, messageVars,
     serverVars, candidateVars, leaderVars, configVars

LEMMA HNewCommitFacts ==
  ASSUME HTypeOK, HMaxEx, NEW i \in Server
  PROVE  /\ HAgreeIdx(i) \subseteq 1..Len(log[i])
         /\ HNewCommit(i) \in Nat
         /\ HNewCommit(i) # commitIndex[i] =>
               /\ HNewCommit(i) \in HAgreeIdx(i)
               /\ log[i][HNewCommit(i)].term = currentTerm[i]
               /\ \A y \in HAgreeIdx(i) : y <= HNewCommit(i)
         /\ Max({commitIndex[i], HNewCommit(i)}) \in Nat
         /\ Max({commitIndex[i], HNewCommit(i)}) >= commitIndex[i]
         /\ Max({commitIndex[i], HNewCommit(i)}) \in {commitIndex[i], HNewCommit(i)}
  <1> USE SMTT("r20")
  <1>1. HAgreeIdx(i) \subseteq 1..Len(log[i]) /\ Len(log[i]) \in Nat
    BY DEF HAgreeIdx, HTypeOK
  <1> USE <1>1
  <1>2. HAgreeIdx(i) # {} =>
          (Max(HAgreeIdx(i)) \in HAgreeIdx(i) /\ \A y \in HAgreeIdx(i) : y <= Max(HAgreeIdx(i)))
    BY DEF HMaxEx
  <1>3. HNewCommit(i) \in Nat
    BY <1>2 DEF HNewCommit, HTypeOK
  <1>4. HNewCommit(i) # commitIndex[i] =>
               /\ HNewCommit(i) \in HAgreeIdx(i)
               /\ log[i][HNewCommit(i)].term = currentTerm[i]
               /\ \A y \in HAgreeIdx(i) : y <= HNewCommit(i)
    BY <1>2 DEF HNewCommit
  <1>5. Max({commitIndex[i], HNewCommit(i)}) =
          IF commitIndex[i] >= HNewCommit(i) THEN commitIndex[i] ELSE HNewCommit(i)
    BY <1>3, HMax2 DEF HTypeOK
  <1> QED BY <1>3, <1>4, <1>5 DEF HTypeOK

LEMMA HEffReady ==
  ASSUME HTypeOK, HBagDiffOK, NEW i \in Server, Ready(i)
  PROVE  /\ durableState' = [durableState EXCEPT ![i] =
                [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i],
                 log |-> Len(log[i]), logEntries |-> log[i],
                 commitIndex |-> commitIndex[i], config |-> config[i]]]
         /\ HBagOK(messages') /\ HBagOK(pendingMessages')
         /\ DOMAIN messages' =
              DOMAIN messages \cup {m \in DOMAIN pendingMessages : m.msource = i}
         /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
         /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted,
                        matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                        reconfigCount>>
  <1> USE SMTT("r20")
  <1>1. /\ durableState' = [durableState EXCEPT ![i] =
                [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i],
                 log |-> Len(log[i]), logEntries |-> log[i],
                 commitIndex |-> commitIndex[i], config |-> config[i]]]
        /\ messages' = PendingMessages(i) (+) messages
        /\ pendingMessages' = pendingMessages (-) PendingMessages(i)
        /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted,
                       matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                       reconfigCount>>
    BY DEF Ready, PersistState, SendPendingMessages, serverVars, leaderVars,
       candidateVars, logVars, configVars
  <1> QED BY <1>1, HBagSendPending DEF HTypeOK

LEMMA HEffTimeout ==
  ASSUME HTypeOK, NEW i \in Server, Timeout(i)
  PROVE  /\ state[i] \in {Follower, Candidate}
         /\ i \in InitServer
         /\ state' = [state EXCEPT ![i] = Candidate]
         /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
         /\ votedFor' = [votedFor EXCEPT ![i] = i]
         /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
         /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
         /\ UNCHANGED <<messages, pendingMessages, matchIndex, pendingConfChangeIndex,
                        log, commitIndex, config, reconfigCount, durableState>>
  BY SMTT("r20"), HConfigFacts DEF Timeout, messageVars, leaderVars, logVars, configVars, HTypeOK

LEMMA HEffStepDown ==
  ASSUME HTypeOK, NEW i \in Server, StepDownToFollower(i)
  PROVE  /\ state[i] \in {Leader, Candidate}
         /\ state' = [state EXCEPT ![i] = Follower]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex,
                        log, commitIndex, config, reconfigCount, durableState>>
  BY SMTT("r20") DEF StepDownToFollower, BecomeFollowerOfTerm, messageVars, candidateVars, leaderVars,
     logVars, configVars, HTypeOK

LEMMA HEffRestart ==
  ASSUME HTypeOK, HBagDiffOK, NEW i \in Server, Restart(i)
  PROVE  /\ state' = [state EXCEPT ![i] = Follower]
         /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
         /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
         /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
         /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
         /\ commitIndex' = [commitIndex EXCEPT ![i] = durableState[i].commitIndex]
         /\ votedFor' = [votedFor EXCEPT ![i] = durableState[i].votedFor]
         /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
         /\ config' = config
         /\ UNCHANGED <<messages, durableState, reconfigCount>>
  <1> USE SMTT("r20")
  <1>1. /\ state' = [state EXCEPT ![i] = Follower]
        /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
        /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
        /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
        /\ pendingMessages' = pendingMessages (-) PendingMessages(i)
        /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
        /\ commitIndex' = [commitIndex EXCEPT ![i] = durableState[i].commitIndex]
        /\ votedFor' = [votedFor EXCEPT ![i] = durableState[i].votedFor]
        /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
        /\ config' = [config EXCEPT ![i] = durableState[i].config]
        /\ UNCHANGED <<messages, durableState, reconfigCount>>
    BY DEF Restart, ClearPendingMessages
  <1>2. config' = config
    BY <1>1 DEF HTypeOK, HDurSet
  <1> QED BY <1>1, <1>2, HBagSendPending DEF HTypeOK

LEMMA HEffDuplicate ==
  ASSUME HTypeOK, NEW m, DuplicateMessage(m)
  PROVE  /\ m \in DOMAIN messages
         /\ HBagOK(messages')
         /\ DOMAIN messages' = DOMAIN messages
         /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex,
                        log, commitIndex, config, reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ m \in DOMAIN messages
        /\ messages' = WithMessage(m, messages)
        /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                       votesGranted, matchIndex, pendingConfChangeIndex,
                       log, commitIndex, config, reconfigCount, durableState>>
    BY DEF DuplicateMessage, serverVars, candidateVars, leaderVars, logVars, configVars
  <1>2. m \in HMsgSet
    BY <1>1 DEF HTypeOK, HBagOK
  <1>3. HBagOK(WithMessage(m, messages))
        /\ DOMAIN WithMessage(m, messages) = DOMAIN messages \cup {m}
    BY <1>2, HBagAdd DEF HTypeOK
  <1> QED BY <1>1, <1>3

LEMMA HEffDrop ==
  ASSUME HTypeOK, HBagDiffOK, NEW m, DropMessage(m)
  PROVE  /\ HBagOK(messages')
         /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex,
                        log, commitIndex, config, reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                       votesGranted, matchIndex, pendingConfChangeIndex,
                       log, commitIndex, config, reconfigCount, durableState>>
    BY DEF DropMessage, Discard, DiscardDirect, serverVars, candidateVars, leaderVars,
       logVars, configVars
  <1> QED BY <1>1, HBagRemove DEF HTypeOK

(***************************************************************************)
(* Receive-action effects                                                  *)
(***************************************************************************)
LEMMA HMsgTypes ==
  ASSUME NEW m \in HMsgSet
  PROVE  /\ m.mtype = RequestVoteRequest => m \in HRVReq
         /\ m.mtype = RequestVoteResponse => m \in HRVResp
         /\ m.mtype = AppendEntriesRequest => m \in HAEReq
         /\ m.mtype = AppendEntriesResponse => m \in HAEResp
         /\ m.msource \in InitServer /\ m.mdest \in InitServer /\ m.mterm \in Nat
         /\ m.msource \in Server /\ m.mdest \in Server
  BY SMTT("r20"), DistinctMessageTypes, InitServerSubset
     DEF HMsgSet, HRVReq, HRVResp, HAEReq, HAEResp

LEMMA HMsgFacts ==
  ASSUME HTypeOK
  PROVE  \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
            /\ mm \in HMsgSet
            /\ mm.msource \in Server /\ mm.mdest \in Server /\ mm.mterm \in Nat
  BY SMTT("r20"), HMsgTypes DEF HTypeOK, HBagOK

LEMMA HEffUpdateTerm ==
  ASSUME HTypeOK, NEW m \in DOMAIN messages, NEW i, NEW j, i = m.mdest, j = m.msource,
         UpdateTerm(i, j, m)
  PROVE  /\ i \in Server /\ m.mterm \in Nat
         /\ m.mterm > currentTerm[i]
         /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
         /\ state' = [state EXCEPT ![i] = Follower]
         /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
         /\ UNCHANGED <<messages, pendingMessages, votesResponded, votesGranted, matchIndex,
                        pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                        durableState>>
  <1> USE SMTT("r20")
  <1>1. i \in Server /\ m.mterm \in Nat
    BY HMsgFacts
  <1> QED BY <1>1 DEF UpdateTerm, BecomeFollowerOfTerm, messageVars,
             candidateVars, leaderVars, logVars, configVars, HTypeOK

HLogOkRV(i, m) == \/ m.mlastLogTerm > LastTerm(log[i])
                  \/ /\ m.mlastLogTerm = LastTerm(log[i])
                     /\ m.mlastLogIndex >= Len(log[i])

HGrant(i, j, m) == /\ m.mterm = currentTerm[i]
                   /\ HLogOkRV(i, m)
                   /\ votedFor[i] \in {Nil, j}

HRVRespMsg(i, j, m) == [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                        mvoteGranted |-> HGrant(i, j, m), msource |-> i, mdest |-> j]

LEMMA HEffHandleRVReq ==
  ASSUME HTypeOK, HBagDiffOK, NEW m \in DOMAIN messages, NEW i, NEW j,
         i = m.mdest, j = m.msource, m.mtype = RequestVoteRequest,
         HandleRequestVoteRequest(i, j, m)
  PROVE  /\ m \in HRVReq /\ i \in InitServer /\ j \in InitServer
         /\ i \in Server /\ j \in Server
         /\ m.mterm <= currentTerm[i]
         /\ votedFor' = IF HGrant(i, j, m) THEN [votedFor EXCEPT ![i] = j] ELSE votedFor
         /\ HRVRespMsg(i, j, m) \in HRVResp
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRVRespMsg(i, j, m)}
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<state, currentTerm, votesResponded, votesGranted, matchIndex,
                        pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                        durableState>>
  <1> USE SMTT("r20")
  <1>1. m \in HRVReq /\ i \in InitServer /\ j \in InitServer /\ i \in Server /\ j \in Server
    BY HMsgTypes, InitServerSubset DEF HTypeOK, HBagOK
  <1>2. /\ m.mterm <= currentTerm[i]
        /\ votedFor' = IF HGrant(i, j, m) THEN [votedFor EXCEPT ![i] = j] ELSE votedFor
        /\ pendingMessages' = WithMessage(HRVRespMsg(i, j, m), pendingMessages)
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<state, currentTerm, votesResponded, votesGranted, matchIndex,
                       pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                       durableState>>
    BY DEF HandleRequestVoteRequest, HGrant, HLogOkRV, HRVRespMsg, Reply,
       ReplyDirect, candidateVars, leaderVars, logVars, configVars
  <1> USE <1>2
  <1>3. HRVRespMsg(i, j, m) \in HRVResp
    BY <1>1 DEF HRVRespMsg, HRVResp, HTypeOK, HGrant
  <1>4. HBagOK(pendingMessages')
        /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRVRespMsg(i, j, m)}
    BY <1>3, HBagAdd DEF HTypeOK, HMsgSet
  <1>5. HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
    BY HBagRemove DEF HTypeOK
  <1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA HEffHandleRVResp ==
  ASSUME HTypeOK, HBagDiffOK, NEW m \in DOMAIN messages, NEW i, NEW j,
         i = m.mdest, j = m.msource, m.mtype = RequestVoteResponse,
         HandleRequestVoteResponse(i, j, m)
  PROVE  /\ m \in HRVResp /\ i \in InitServer /\ j \in InitServer
         /\ i \in Server /\ j \in Server
         /\ m.mterm = currentTerm[i]
         /\ votesResponded' = [votesResponded EXCEPT ![i] = votesResponded[i] \cup {j}]
         /\ votesGranted' = IF m.mvoteGranted
                            THEN [votesGranted EXCEPT ![i] = votesGranted[i] \cup {j}]
                            ELSE votesGranted
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, matchIndex,
                        pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                        durableState>>
  <1> USE SMTT("r20")
  <1>1. m \in HRVResp /\ i \in InitServer /\ j \in InitServer /\ i \in Server /\ j \in Server
    BY HMsgTypes, InitServerSubset DEF HTypeOK, HBagOK
  <1>2. /\ m.mterm = currentTerm[i]
        /\ votesResponded' = [votesResponded EXCEPT ![i] = votesResponded[i] \cup {j}]
        /\ votesGranted' = IF m.mvoteGranted
                           THEN [votesGranted EXCEPT ![i] = votesGranted[i] \cup {j}]
                           ELSE votesGranted
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, matchIndex,
                       pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                       durableState>>
    BY <1>1 DEF HandleRequestVoteResponse, Discard, DiscardDirect, HRVResp,
       serverVars, leaderVars, logVars, configVars
  <1>3. HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
    BY <1>2, HBagRemove DEF HTypeOK
  <1> QED BY <1>1, <1>2, <1>3

LEMMA HEffDropStale ==
  ASSUME HTypeOK, HBagDiffOK, NEW m, NEW i, NEW j, DropStaleResponse(i, j, m)
  PROVE  /\ m.mterm < currentTerm[i]
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex,
                        config, reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ m.mterm < currentTerm[i]
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                       votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex,
                       config, reconfigCount, durableState>>
    BY DEF DropStaleResponse, Discard, DiscardDirect, serverVars, candidateVars,
       leaderVars, logVars, configVars
  <1> QED BY <1>1, HBagRemove DEF HTypeOK

LEMMA HEffHandleAEResp ==
  ASSUME HTypeOK, HBagDiffOK, NEW m \in DOMAIN messages, NEW i, NEW j,
         i = m.mdest, j = m.msource, m.mtype = AppendEntriesResponse,
         HandleAppendEntriesResponse(i, j, m)
  PROVE  /\ m \in HAEResp /\ i \in InitServer /\ j \in InitServer
         /\ i \in Server /\ j \in Server
         /\ m.mterm = currentTerm[i]
         /\ matchIndex' = IF m.msuccess
                          THEN [matchIndex EXCEPT ![i][j] = Max({matchIndex[i][j], m.mmatchIndex})]
                          ELSE matchIndex
         /\ matchIndex' \in [Server -> [Server -> Nat]]
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, pendingConfChangeIndex, log, commitIndex, config,
                        reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. m \in HAEResp /\ i \in InitServer /\ j \in InitServer /\ i \in Server /\ j \in Server
    BY HMsgTypes, InitServerSubset DEF HTypeOK, HBagOK
  <1> USE <1>1
  <1>2. /\ m.mterm = currentTerm[i]
        /\ matchIndex' = IF m.msuccess
                         THEN [matchIndex EXCEPT ![i][j] = Max({matchIndex[i][j], m.mmatchIndex})]
                         ELSE matchIndex
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                       votesGranted, pendingConfChangeIndex, log, commitIndex, config,
                       reconfigCount, durableState>>
    BY DEF HandleAppendEntriesResponse, Discard, DiscardDirect, HAEResp,
       serverVars, candidateVars, leaderVars, logVars, configVars
  <1> USE <1>2
  <1>3. matchIndex' \in [Server -> [Server -> Nat]]
    <2>1. matchIndex[i][j] \in Nat /\ m.mmatchIndex \in Nat
      BY DEF HTypeOK, HAEResp
    <2>2. Max({matchIndex[i][j], m.mmatchIndex}) \in Nat
      BY <2>1, HMax2
    <2> QED BY <2>2 DEF HTypeOK
  <1>4. HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
    BY HBagRemove DEF HTypeOK
  <1> QED BY <1>3, <1>4

HAELogOk(i, m) == \/ m.mprevLogIndex = 0
                  \/ /\ m.mprevLogIndex > 0
                     /\ m.mprevLogIndex <= Len(log[i])
                     /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term

LEMMA HEffAEReqSplit ==
  ASSUME NEW i, NEW j, NEW m, HandleAppendEntriesRequest(i, j, m)
  PROVE  /\ m.mterm <= currentTerm[i]
         /\ UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                        config, reconfigCount, durableState>>
         /\ \/ RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m))
            \/ ReturnToFollowerState(i, m)
            \/ /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, m)
               /\ \/ AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m)
                  \/ ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
                  \/ NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
  BY SMTT("r20") DEF HandleAppendEntriesRequest, AcceptAppendEntriesRequest, HAELogOk,
     candidateVars, leaderVars, configVars

HRejResp(i, j) == [mtype |-> AppendEntriesResponse, msubtype |-> "app",
                   mterm |-> currentTerm[i], msuccess |-> FALSE, mmatchIndex |-> 0,
                   msource |-> i, mdest |-> j]

LEMMA HEffReject ==
  ASSUME HTypeOK, HBagDiffOK, NEW m \in DOMAIN messages, NEW i, NEW j,
         i = m.mdest, j = m.msource, m.mtype = AppendEntriesRequest,
         RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m)),
         UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                     config, reconfigCount, durableState>>
  PROVE  /\ m \in HAEReq /\ i \in InitServer /\ j \in InitServer
         /\ i \in Server /\ j \in Server
         /\ \/ m.mterm < currentTerm[i]
            \/ m.mterm = currentTerm[i] /\ state[i] = Follower /\ ~HAELogOk(i, m)
         /\ HRejResp(i, j) \in HAEResp
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRejResp(i, j)}
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex,
                        pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                        durableState>>
  <1> USE SMTT("r20")
  <1>1. m \in HAEReq /\ i \in InitServer /\ j \in InitServer /\ i \in Server /\ j \in Server
    BY HMsgTypes, InitServerSubset DEF HTypeOK, HBagOK
  <1>2. /\ \/ m.mterm < currentTerm[i]
           \/ m.mterm = currentTerm[i] /\ state[i] = Follower /\ ~HAELogOk(i, m)
        /\ pendingMessages' = WithMessage(HRejResp(i, j), pendingMessages)
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<currentTerm, state, votedFor, log, commitIndex>>
    BY DEF RejectAppendEntriesRequest, HRejResp, Reply, ReplyDirect, serverVars,
       logVars, configVars
  <1> USE <1>2
  <1>3. HRejResp(i, j) \in HAEResp
    BY <1>1 DEF HRejResp, HAEResp, HSubtypes, HTypeOK
  <1>4. HBagOK(pendingMessages')
        /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRejResp(i, j)}
    BY <1>3, HBagAdd DEF HTypeOK, HMsgSet
  <1>5. HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
    BY HBagRemove DEF HTypeOK
  <1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA HEffRTF ==
  ASSUME NEW i, NEW m, ReturnToFollowerState(i, m),
         UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                     config, reconfigCount, durableState>>
  PROVE  /\ m.mterm = currentTerm[i] /\ state[i] = Candidate
         /\ state' = [state EXCEPT ![i] = Follower]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex,
                        config, reconfigCount, durableState>>
  BY SMTT("r20") DEF ReturnToFollowerState, messageVars, logVars, configVars

HOkResp(i, j, m) ==
  [mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype,
   mterm |-> currentTerm[i], msuccess |-> TRUE,
   mmatchIndex |-> IF m.msubtype = "heartbeat" \/ m.mprevLogIndex + 1 > commitIndex[i]
                   THEN m.mprevLogIndex + Len(m.mentries)
                   ELSE commitIndex[i],
   msource |-> i, mdest |-> j]

HDoneCommit(i, m) ==
  IF m.mprevLogIndex + 1 <= commitIndex[i]
  THEN IF m.msubtype = "heartbeat" THEN Max({commitIndex[i], m.mcommitIndex})
       ELSE commitIndex[i]
  ELSE Max({commitIndex[i], Min({m.mcommitIndex, m.mprevLogIndex + Len(m.mentries)})})

LEMMA HEffDone ==
  ASSUME HTypeOK, HBagDiffOK, NEW m \in DOMAIN messages, NEW i, NEW j,
         i = m.mdest, j = m.msource, m.mtype = AppendEntriesRequest,
         AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m),
         UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                     config, reconfigCount, durableState>>
  PROVE  /\ m \in HAEReq /\ i \in InitServer /\ j \in InitServer
         /\ i \in Server /\ j \in Server
         /\ \/ m.mprevLogIndex + 1 <= commitIndex[i]
            \/ /\ m.mprevLogIndex + 1 > commitIndex[i]
               /\ \/ m.mentries = << >>
                  \/ /\ m.mentries /= << >>
                     /\ m.mprevLogIndex + Len(m.mentries) <= Len(log[i])
                     /\ HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
         /\ commitIndex' = [commitIndex EXCEPT ![i] = HDoneCommit(i, m)]
         /\ HDoneCommit(i, m) \in Nat /\ HDoneCommit(i, m) >= commitIndex[i]
         /\ HOkResp(i, j, m) \in HAEResp
         /\ HBagOK(pendingMessages')
         /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HOkResp(i, j, m)}
         /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
         /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex,
                        pendingConfChangeIndex, log, config, reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. m \in HAEReq /\ i \in InitServer /\ j \in InitServer /\ i \in Server /\ j \in Server
    BY HMsgTypes, InitServerSubset DEF HTypeOK, HBagOK
  <1> USE <1>1
  <1>2. /\ \/ m.mprevLogIndex + 1 <= commitIndex[i]
           \/ /\ m.mprevLogIndex + 1 > commitIndex[i]
              /\ \/ m.mentries = << >>
                 \/ /\ m.mentries /= << >>
                    /\ m.mprevLogIndex + Len(m.mentries) <= Len(log[i])
                    /\ HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
        /\ pendingMessages' = WithMessage(HOkResp(i, j, m), pendingMessages)
        /\ messages' = WithoutMessage(m, messages)
        /\ UNCHANGED <<currentTerm, state, votedFor, log>>
    BY DEF AppendEntriesAlreadyDone, HOkResp, Reply, ReplyDirect, serverVars,
       configVars
  <1> USE <1>2
  <1>3. commitIndex' = [commitIndex EXCEPT ![i] = HDoneCommit(i, m)]
    <2>1. commitIndex \in [Server -> Nat]
      BY DEF HTypeOK
    <2> QED BY <2>1 DEF AppendEntriesAlreadyDone, HDoneCommit, CommitTo
  <1>4. HDoneCommit(i, m) \in Nat /\ HDoneCommit(i, m) >= commitIndex[i]
    <2>1. commitIndex[i] \in Nat /\ m.mcommitIndex \in Nat /\ m.mprevLogIndex \in Nat
          /\ Len(m.mentries) \in Nat
      BY DEF HTypeOK, HAEReq
    <2>2. Min({m.mcommitIndex, m.mprevLogIndex + Len(m.mentries)}) \in Nat
      BY <2>1, HMin2
    <2>3. Max({commitIndex[i], m.mcommitIndex}) \in Nat
          /\ Max({commitIndex[i], m.mcommitIndex}) >= commitIndex[i]
      BY <2>1, HMax2
    <2>4. /\ Max({commitIndex[i], Min({m.mcommitIndex, m.mprevLogIndex + Len(m.mentries)})}) \in Nat
          /\ Max({commitIndex[i], Min({m.mcommitIndex, m.mprevLogIndex + Len(m.mentries)})})
               >= commitIndex[i]
      BY <2>1, <2>2, HMax2
    <2> QED BY <2>1, <2>3, <2>4 DEF HDoneCommit
  <1>5. HOkResp(i, j, m) \in HAEResp
    BY DEF HOkResp, HAEResp, HTypeOK, HAEReq
  <1>6. HBagOK(pendingMessages')
        /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HOkResp(i, j, m)}
    BY <1>5, HBagAdd DEF HTypeOK, HMsgSet
  <1>7. HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
    BY HBagRemove DEF HTypeOK
  <1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7

LEMMA HEffConflict ==
  ASSUME HTypeOK, NEW i \in Server, NEW m,
         ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m),
         UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                     config, reconfigCount, durableState>>
  PROVE  /\ m.mentries /= << >> /\ m.mprevLogIndex + 1 > commitIndex[i]
         /\ ~HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
         /\ log' = [log EXCEPT ![i] = SubSeq(log[i], 1, Len(log[i]) - 1)]
         /\ log' \in [Server -> Seq(HEntSet)]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex, commitIndex, config,
                        reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>1. /\ m.mentries /= << >> /\ m.mprevLogIndex + 1 > commitIndex[i]
        /\ ~HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
        /\ log' = [log EXCEPT ![i] = SubSeq(log[i], 1, Len(log[i]) - 1)]
        /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, commitIndex,
                       durableState>>
    BY DEF ConflictAppendEntriesRequest, messageVars, serverVars
  <1>2. SubSeq(log[i], 1, Len(log[i]) - 1) \in Seq(HEntSet)
    <2>1. log[i] \in Seq(HEntSet)
      BY DEF HTypeOK
    <2>2. \A k \in 1..(Len(log[i]) - 1) : log[i][k] \in HEntSet
      BY <2>1
    <2> QED BY <2>1, <2>2, SubSeqProperties
  <1> QED BY <1>1, <1>2 DEF HTypeOK

LEMMA HSubSeqTail ==
  ASSUME NEW S, NEW s \in Seq(S), NEW a \in Int, a >= 1
  PROVE  SubSeq(s, a, Len(s)) \in Seq(S)
  <1> USE SMTT("r20")
  <1>1. \A k \in a..Len(s) : s[k] \in S
    OBVIOUS
  <1> QED BY <1>1, SubSeqProperties

LEMMA HEffNoConflict ==
  ASSUME HTypeOK, NEW m \in DOMAIN messages, NEW i \in Server,
         m.mtype = AppendEntriesRequest,
         NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m),
         UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                     config, reconfigCount, durableState>>
  PROVE  /\ m \in HAEReq
         /\ m.mentries /= << >> /\ m.mprevLogIndex + 1 > commitIndex[i]
         /\ HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
         /\ log' = [log EXCEPT ![i] = log[i] \o SubSeq(m.mentries,
                        Len(log[i]) - (m.mprevLogIndex + 1) + 2, Len(m.mentries))]
         /\ log' \in [Server -> Seq(HEntSet)]
         /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                        votesGranted, matchIndex, pendingConfChangeIndex, commitIndex, config,
                        reconfigCount, durableState>>
  <1> USE SMTT("r20")
  <1>0. m \in HAEReq
    BY HMsgTypes DEF HTypeOK, HBagOK
  <1>1. /\ m.mentries /= << >> /\ m.mprevLogIndex + 1 > commitIndex[i]
        /\ HasNoConflict(i, m.mprevLogIndex + 1, m.mentries)
        /\ log' = [log EXCEPT ![i] = log[i] \o SubSeq(m.mentries,
                       Len(log[i]) - (m.mprevLogIndex + 1) + 2, Len(m.mentries))]
    BY ZenonT(60) DEF NoConflictAppendEntriesRequest
  <1> USE <1>1
  <1>9. UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, commitIndex,
                    durableState>>
    BY DEF NoConflictAppendEntriesRequest, messageVars, serverVars
  <1>2. log[i] \o SubSeq(m.mentries, Len(log[i]) - (m.mprevLogIndex + 1) + 2, Len(m.mentries))
          \in Seq(HEntSet)
    <2>1. log[i] \in Seq(HEntSet) /\ m.mentries \in Seq(HEntSet) /\ m.mprevLogIndex \in Nat
      BY <1>0 DEF HTypeOK, HAEReq
    <2>2. m.mprevLogIndex + 1 <= Len(log[i]) + 1
      BY DEF HasNoConflict
    <2>4. SubSeq(m.mentries, Len(log[i]) - (m.mprevLogIndex + 1) + 2, Len(m.mentries))
            \in Seq(HEntSet)
      BY <2>1, <2>2, HSubSeqTail
    <2> QED BY <2>1, <2>4, ConcatProperties
  <1>10. log' \in [Server -> Seq(HEntSet)]
    BY <1>2 DEF HTypeOK
  <1>11. UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                     votesGranted, matchIndex, pendingConfChangeIndex, commitIndex, config,
                     reconfigCount, durableState>>
    BY <1>9
  <1> QED BY ZenonT(60), <1>0, <1>10, <1>11

LEMMA HNoElec ==
  ASSUME state \in [Server -> {Follower, Candidate, Leader}], RecordEvents,
         \A s \in Server : state'[s] = Leader => state[s] = Leader
  PROVE  electionHistory' = electionHistory
  <1> USE SMTT("r20")
  <1>1. {i \in Server : state[i] # Leader /\ state'[i] = Leader} = {}
    <2>1. \A i \in Server : ~(state[i] # Leader /\ state'[i] = Leader)
      OBVIOUS
    <2> QED BY <2>1
  <1> QED BY ZenonT(60), <1>1 DEF RecordEvents

(***************************************************************************)
(* Phase A: action lemmas                                                  *)
(***************************************************************************)



























LEMMA HNextA ==
  ASSUME HLib, HInvA, [Next]_vars
  PROVE  HInvA'
  <1> USE SMTT("r20")
  <1>q33.
    ASSUME HInvA,
           \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t),
           \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm,
           \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]),
           durableState' \in [Server -> HDurSet], currentTerm' \in [Server -> Nat]
    PROVE  \A e \in electionHistory : HIElecRec(e)'
    <2> USE <1>q33
    <2>0. HTypeOK /\ HIDur /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2> SUFFICES ASSUME NEW e \in electionHistory PROVE HIElecRec(e)'
      OBVIOUS
    <2>1. e \in HHistSet /\ HIElecRec(e)
      BY DEF HTypeOK, HIElec
    <2> USE <2>1
    <2>2. durableState'[e.server].currentTerm >= e.term
      BY DEF HIElecRec, HHistSet, HTypeOK, HDurSet
    <2>3. state'[e.server] = Candidate => currentTerm'[e.server] > e.term
      BY DEF HIElecRec, HHistSet, HTypeOK, HDurSet, HIDur
    <2>4. \E Q \in Quorum(InitServer) : \A v \in Q : durableState'[v].currentTerm >= e.term
      <3>1. PICK Q \in Quorum(InitServer) : \A v \in Q : durableState[v].currentTerm >= e.term
        BY DEF HIElecRec
      <3>2. Q \subseteq Server
        BY HQuorumFacts
      <3>3. \A v \in Q : durableState'[v].currentTerm >= e.term
        <4> SUFFICES ASSUME NEW v \in Q PROVE durableState'[v].currentTerm >= e.term
          OBVIOUS
        <4>1. v \in Server
          BY <3>2
        <4>2. durableState[v].currentTerm \in Nat /\ durableState'[v].currentTerm \in Nat
              /\ e.term \in Nat
          BY <4>1 DEF HHistSet, HTypeOK, HDurSet
        <4>3. durableState[v].currentTerm >= e.term
          BY <3>1
        <4>4. durableState'[v].currentTerm >= durableState[v].currentTerm
          BY <4>1
        <4> QED BY <4>2, <4>3, <4>4
      <3> QED BY <3>3
    <2>5. \A c \in Server \ {e.server} :
             ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, e.term)'
      BY DEF HIElecRec, HHistSet
    <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF HIElecRec
  <1>q32.
    ASSUME HInvA,
           electionHistory' = electionHistory,
           \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t),
           \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm,
           \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]),
           \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s]),
           durableState' \in [Server -> HDurSet], currentTerm' \in [Server -> Nat]
    PROVE  HIElec'
    <2> USE <1>q32
    <2>0. HTypeOK /\ HIDur /\ HIElec
      BY DEF HInvA
    <2>1. \A e \in electionHistory' : HIElecRec(e)'
      <3>1. \A e \in electionHistory : HIElecRec(e)'
        BY <1>q33
      <3> QED BY <3>1
    <2>2. \A e1, e2 \in electionHistory' : e1.term = e2.term => e1 = e2
      BY <2>0 DEF HIElec
    <2>3. \A i \in Server : state'[i] = Leader =>
            \E e \in electionHistory' : e.server = i /\ e.term = currentTerm'[i]
      BY <2>0 DEF HIElec
    <2> QED BY <2>1, <2>2, <2>3 DEF HIElec
  <1>q31.
    ASSUME HIUnique,
           \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
    PROVE  HIUnique'
    BY <1>q31, SMTT("r20") DEF HIUnique
  <1>q30.
    ASSUME HInvA, NEW i \in Server,
           state' = [state EXCEPT ![i] = Follower],
           UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded,
                       votesGranted, matchIndex, log, commitIndex, config, durableState,
                       electionHistory>>
    PROVE  HInvA'
    <2> USE <1>q30
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2>1. HTypeOK'
      BY DEF HTypeOK
    <2>2. HIDur' /\ HIMsg' /\ HIPend'
      BY DEF HIDur, HIMsg, HIPend, HDV, HVV
    <2>3. HIRole'
      BY DistinctRoles DEF HIRole, HDV, HTypeOK
    <2>4. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DistinctRoles DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
    <2>5. HIUnique'
      BY <2>4, <1>q31
    <2>6. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>4 DEF HPV, HCanVote
    <2>7. HIElec'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>3. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <2>6, <3>1, <3>2, <3>3, <3>4, <1>q32
    <2> QED BY <2>1, <2>2, <2>3, <2>5, <2>7 DEF HInvA
  <1>q29.
    ASSUME HInvA,
           UNCHANGED <<currentTerm, state, votedFor, votesGranted, durableState, config,
                       electionHistory>>,
           HBagOK(messages'), HBagOK(pendingMessages'),
           DOMAIN messages' \subseteq DOMAIN messages,
           \A mm \in DOMAIN pendingMessages' :
              \/ mm \in DOMAIN pendingMessages
              \/ /\ durableState[mm.msource].currentTerm <= mm.mterm
                 /\ mm.mterm <= currentTerm[mm.msource]
                 /\ mm.mtype \notin {RequestVoteRequest, RequestVoteResponse},
           log' \in [Server -> Seq(HEntSet)], commitIndex' \in [Server -> Nat],
           \A s \in Server : commitIndex'[s] >= commitIndex[s],
           votesResponded' \in [Server -> SUBSET Server],
           matchIndex' \in [Server -> [Server -> Nat]],
           \A s \in Server : state[s] = Candidate => log'[s] = log[s]
    PROVE  HInvA'
    <2> USE <1>q29
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2>1. HTypeOK'
      BY DEF HTypeOK
    <2>2. HIDur'
      BY DEF HIDur, HTypeOK, HDurSet
    <2>3. HIRole'
      BY DEF HIRole, HDV
    <2>4. HIMsg'
      BY DEF HIMsg, HDV
    <2>5. HIPend'
      BY DistinctMessageTypes DEF HIPend, HVV, HGranted
    <2>6. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DistinctMessageTypes DEF HVoteRec, HVoteMsg, HVoteVG, HGranted
    <2>7. HIUnique'
      BY <2>6, <1>q31
    <2>8. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      BY <2>6 DEF HPV, HCanVote
    <2>9. HIElec'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DEF HTypeOK
      <3>3. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        OBVIOUS
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <2>8, <3>1, <3>2, <3>3, <3>4, <1>q32
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>7, <2>9 DEF HInvA
  <1>q28.
    ASSUME HInvA, NEW vv \in Server, NEW cc \in Server,
           votedFor[vv] \in {Nil, cc},
           \A v, c \in Server : \A t \in Nat :
              HVoteRec(v, c, t)' => (HVoteRec(v, c, t) \/ (v = vv /\ c = cc /\ t = currentTerm[vv]))
    PROVE  HIUnique'
    <2>q2.
      ASSUME HInvA, NEW v \in Server, NEW c \in Server, NEW t \in Nat,
             HVoteRec(v, c, t)
      PROVE  HVV(v, c, t)
      <3>q1.
        ASSUME HTypeOK, HIDur, NEW x \in Server, NEW z \in Server, NEW y \in Nat,
               HDV(x, z, y)
        PROVE  HVV(x, z, y)
        BY <3>q1, SMTT("r20"), NilNotServer DEF HDV, HVV, HIDur, HTypeOK, HDurSet
      <3> USE <2>q2
      <3>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg
        BY DEF HInvA
      <3> USE <3>0
      <3>1. CASE HVoteMsg(v, c, t)
        <4>1. PICK m \in DOMAIN messages \cup DOMAIN pendingMessages :
                     HGranted(m) /\ m.msource = v /\ m.mdest = c /\ m.mterm = t
          BY <3>1 DEF HVoteMsg
        <4>2. CASE m \in DOMAIN messages
          BY <4>1, <4>2, <3>q1 DEF HIMsg
        <4>3. CASE m \in DOMAIN pendingMessages
          BY <4>1, <4>3 DEF HIPend
        <4> QED BY <4>1, <4>2, <4>3
      <3>2. CASE HVoteVG(v, c, t)
        BY <3>2, <3>q1 DEF HVoteVG, HIRole
      <3> QED BY <3>1, <3>2 DEF HVoteRec
    <2> USE <1>q28
    <2> SUFFICES ASSUME NEW v \in Server, NEW c1 \in Server, NEW c2 \in Server, NEW t \in Nat,
                        HVoteRec(v, c1, t)', HVoteRec(v, c2, t)'
                 PROVE c1 = c2
      BY DEF HIUnique
    <2>0. HIUnique /\ HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. ASSUME NEW c \in Server, HVoteRec(vv, c, currentTerm[vv]) PROVE c = cc
      <3>1. HVV(vv, c, currentTerm[vv])
        BY <2>1, <2>q2 DEF HTypeOK
      <3> QED BY <3>1, NilNotServer DEF HVV, HTypeOK
    <2> QED BY <2>1 DEF HIUnique
  <1>q27.
    ASSUME HLib, HInvA, NEW m \in DOMAIN messages, Receive(m), RecordEvents
    PROVE  HInvA'
    <2>q25.
      ASSUME HBagDiffOK, HInvA, NEW f \in DOMAIN messages, NEW i, NEW j,
             i = f.mdest, j = f.msource, f.mtype = RequestVoteResponse,
             HandleRequestVoteResponse(i, j, f), RecordEvents
      PROVE  HInvA'
      <3> USE <2>q25
      <3>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ f \in HRVResp /\ i \in Server /\ j \in Server /\ j \in InitServer
            /\ f.mterm = currentTerm[i]
            /\ votesResponded' = [votesResponded EXCEPT ![i] = votesResponded[i] \cup {j}]
            /\ votesGranted' = IF f.mvoteGranted
                               THEN [votesGranted EXCEPT ![i] = votesGranted[i] \cup {j}]
                               ELSE votesGranted
            /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, matchIndex,
                           pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                           durableState>>
        BY HEffHandleRVResp
      <3> USE <3>1
      <3>2. electionHistory' = electionHistory
        BY HNoElec DEF HTypeOK
      <3>3. f.mvoteGranted => /\ HGranted(f)
                              /\ HDV(j, i, currentTerm[i])
                              /\ durableState[i].currentTerm = currentTerm[i]
        <4>1. f.mvoteGranted \in BOOLEAN
          BY DEF HRVResp
        <4>2. f.mvoteGranted => HGranted(f)
          BY <4>1 DEF HGranted, HRVResp
        <4>3. currentTerm[i] \in Nat /\ durableState[i].currentTerm \in Nat
              /\ durableState[i].currentTerm <= currentTerm[i]
          BY DEF HTypeOK, HIDur, HDurSet
        <4> QED BY <4>2, <4>3 DEF HIMsg
      <3>4. HTypeOK'
        BY <3>2 DEF HTypeOK
      <3>5. HIDur' /\ HIPend'
        BY DEF HIDur, HIPend, HVV
      <3>6. HIRole'
        <4>1. CASE f.mvoteGranted
          BY <4>1, <3>3 DEF HIRole, HDV, HTypeOK
        <4>2. CASE ~f.mvoteGranted
          BY <4>2 DEF HIRole, HDV, HTypeOK
        <4> QED BY <4>1, <4>2
      <3>7. HIMsg'
        BY DEF HIMsg, HDV
      <3>8. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
        <4> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HVoteRec(v, c, t)'
                     PROVE  HVoteRec(v, c, t)
          OBVIOUS
        <4>1. CASE HVoteMsg(v, c, t)'
          BY <4>1 DEF HVoteMsg, HVoteRec
        <4>2. CASE HVoteVG(v, c, t)'
          <5>1. CASE c = i /\ v = j /\ f.mvoteGranted
            <6>1. HVoteMsg(j, i, currentTerm[i])
              BY <3>3, <5>1 DEF HVoteMsg, HGranted
            <6> QED BY <6>1, <5>1, <4>2 DEF HVoteVG, HVoteRec
          <5>2. CASE ~(c = i /\ v = j /\ f.mvoteGranted)
            BY <5>2, <4>2 DEF HVoteVG, HVoteRec, HTypeOK
          <5> QED BY <5>1, <5>2
        <4> QED BY <4>1, <4>2 DEF HVoteRec
      <3>9. HIUnique'
        BY <3>8, <1>q31
      <3>10. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
        BY <3>8 DEF HPV, HCanVote
      <3>11. HIElec'
        <4>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY DEF HTypeOK, HDurSet
        <4>2. \A s \in Server : state'[s] = Candidate =>
                  /\ currentTerm'[s] >= currentTerm[s]
                  /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
          BY DEF HTypeOK
        <4>3. \A s \in Server : state'[s] = Leader =>
                  (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
          OBVIOUS
        <4>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
          BY DEF HTypeOK
        <4> QED BY <3>2, <3>10, <4>1, <4>2, <4>3, <4>4, <1>q32
      <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>9, <3>11 DEF HInvA
    <2>q24.
      ASSUME HBagDiffOK, HInvA, NEW g \in DOMAIN messages, NEW i, NEW j,
             i = g.mdest, j = g.msource, g.mtype = RequestVoteRequest,
             HandleRequestVoteRequest(i, j, g), RecordEvents
      PROVE  HInvA'
      <3> USE <2>q24
      <3>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
        BY DEF HInvA
      <3> USE <3>0
      <3> DEFINE r == HRVRespMsg(i, j, g)
      <3>1. /\ g \in HRVReq /\ i \in Server /\ j \in Server /\ j \in InitServer
            /\ g.mterm <= currentTerm[i]
            /\ votedFor' = IF HGrant(i, j, g) THEN [votedFor EXCEPT ![i] = j] ELSE votedFor
            /\ r \in HRVResp
            /\ HBagOK(pendingMessages')
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {r}
            /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<state, currentTerm, votesResponded, votesGranted, matchIndex,
                           pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                           durableState>>
        BY HEffHandleRVReq
      <3> USE <3>1
      <3>2. i # j /\ g.mterm <= durableState[j].currentTerm
        BY DEF HIMsg
      <3>3. electionHistory' = electionHistory
        BY HNoElec DEF HTypeOK
      <3>4. HGrant(i, j, g) => /\ g.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j}
                               /\ state[i] = Follower
        BY <3>2, NilNotServer DEF HGrant, HIRole, HTypeOK
      <3> USE <3>4
      <3>5. /\ r.mtype = RequestVoteResponse /\ r.mterm = currentTerm[i]
            /\ r.msource = i /\ r.mdest = j /\ (HGranted(r) <=> HGrant(i, j, g))
        BY DEF HRVRespMsg, HGranted
      <3>6. HTypeOK'
        BY <3>3 DEF HTypeOK
      <3>7. HIDur'
        BY DEF HIDur, HTypeOK
      <3>8. HIRole'
        BY DistinctRoles DEF HIRole, HDV, HTypeOK
      <3>9. HIMsg'
        BY DEF HIMsg, HDV
      <3>10. HIPend'
        <4> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                     PROVE  /\ durableState'[mm.msource].currentTerm <= mm.mterm
                            /\ mm.mterm <= currentTerm'[mm.msource]
                            /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                            /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)'
                            /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                  durableState'[mm.mdest].currentTerm >= mm.mterm
          BY DEF HIPend
        <4>1. CASE mm = r
          BY <4>1, <3>2, <3>5, DistinctMessageTypes
             DEF HIDur, HVV, HTypeOK
        <4>2. CASE mm \in DOMAIN pendingMessages
          <5>1. /\ durableState[mm.msource].currentTerm <= mm.mterm
                /\ mm.mterm <= currentTerm[mm.msource]
                /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
                /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                      durableState[mm.mdest].currentTerm >= mm.mterm
            BY <4>2 DEF HIPend
          <5>2. mm.mdest \in Server /\ mm.msource \in Server
            BY <4>2, HMsgFacts
          <5>3. HVV(mm.msource, mm.mdest, mm.mterm) => HVV(mm.msource, mm.mdest, mm.mterm)'
            BY <5>2, NilNotServer DEF HVV, HTypeOK
          <5> QED BY <5>1, <5>3
        <4> QED BY <4>1, <4>2
      <3>11. \A v, c \in Server : \A t \in Nat :
                HVoteRec(v, c, t)' =>
                  (HVoteRec(v, c, t) \/ (HGrant(i, j, g) /\ v = i /\ c = j /\ t = currentTerm[i]))
        <4> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HVoteRec(v, c, t)'
                     PROVE  HVoteRec(v, c, t) \/
                              (HGrant(i, j, g) /\ v = i /\ c = j /\ t = currentTerm[i])
          OBVIOUS
        <4>1. CASE HVoteMsg(v, c, t)'
          <5>1. PICK mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                       HGranted(mm) /\ mm.msource = v /\ mm.mdest = c /\ mm.mterm = t
            BY <4>1 DEF HVoteMsg
          <5>2. CASE mm = r
            BY <5>1, <5>2, <3>5
          <5>3. CASE mm # r
            BY <5>1, <5>3 DEF HVoteMsg, HVoteRec
          <5> QED BY <5>2, <5>3
        <4>2. CASE HVoteVG(v, c, t)'
          BY <4>2 DEF HVoteVG, HVoteRec
        <4> QED BY <4>1, <4>2 DEF HVoteRec
      <3>12. HIUnique'
        <4>1. CASE HGrant(i, j, g)
          <5>1. \A v, c \in Server : \A t \in Nat :
                   HVoteRec(v, c, t)' => (HVoteRec(v, c, t) \/ (v = i /\ c = j /\ t = currentTerm[i]))
            BY <3>11
          <5>2. votedFor[i] \in {Nil, j}
            BY <4>1
          <5> QED BY <5>1, <5>2, <1>q28
        <4>2. CASE ~HGrant(i, j, g)
          <5>1. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
            BY <4>2, <3>11
          <5> QED BY <5>1, <1>q31
        <4> QED BY <4>1, <4>2
      <3>13. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
        <4> SUFFICES ASSUME NEW c \in Server, NEW t \in Nat, NEW v \in HPV(c, t)'
                     PROVE  v \in HPV(c, t)
          OBVIOUS
        <4>1. HCanVote(v, c, t)' => HCanVote(v, c, t)
          <5>0. v \in Server /\ votedFor \in [Server -> Server \cup {Nil}]
            BY DEF HPV, HTypeOK
          <5>1. CASE HGrant(i, j, g) /\ v = i
            <6>1. votedFor'[v] = j /\ votedFor[v] \in {Nil, j}
              BY <5>0, <5>1
            <6> QED BY <6>1, <5>1, NilNotServer DEF HCanVote
          <5>2. CASE ~(HGrant(i, j, g) /\ v = i)
            <6>1. votedFor'[v] = votedFor[v]
              BY <5>0, <5>2
            <6> QED BY <6>1 DEF HCanVote
          <5> QED BY <5>1, <5>2
        <4>2. HGrant(i, j, g) => HCanVote(i, j, currentTerm[i])
          BY DEF HCanVote
        <4> QED BY <4>1, <4>2, <3>11 DEF HPV
      <3>14. HIElec'
        <4>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY DEF HTypeOK, HDurSet
        <4>2. \A s \in Server : state'[s] = Candidate =>
                  /\ currentTerm'[s] >= currentTerm[s]
                  /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
          BY DEF HTypeOK
        <4>3. \A s \in Server : state'[s] = Leader =>
                  (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
          OBVIOUS
        <4>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
          BY DEF HTypeOK
        <4> QED BY <3>3, <3>13, <4>1, <4>2, <4>3, <4>4, <1>q32
      <3> QED BY <3>6, <3>7, <3>8, <3>9, <3>10, <3>12, <3>14 DEF HInvA
    <2>q20.
      ASSUME HInvA, NEW h \in DOMAIN messages, NEW i, NEW j, i = h.mdest, j = h.msource,
             UpdateTerm(i, j, h), RecordEvents
      PROVE  HInvA'
      <3> USE <2>q20
      <3>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ i \in Server /\ h.mterm \in Nat
            /\ h.mterm > currentTerm[i]
            /\ currentTerm' = [currentTerm EXCEPT ![i] = h.mterm]
            /\ state' = [state EXCEPT ![i] = Follower]
            /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
            /\ UNCHANGED <<messages, pendingMessages, votesResponded, votesGranted, matchIndex,
                           pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                           durableState>>
        BY HEffUpdateTerm
      <3> USE <3>1
      <3>2. electionHistory' = electionHistory
        BY DistinctRoles, HNoElec DEF HTypeOK
      <3>3. currentTerm[i] \in Nat /\ durableState[i].currentTerm <= currentTerm[i]
            /\ durableState[i].currentTerm \in Nat
        BY DEF HTypeOK, HIDur, HDurSet
      <3>13. /\ currentTerm \in [Server -> Nat] /\ votedFor \in [Server -> Server \cup {Nil}]
             /\ currentTerm'[i] = h.mterm /\ votedFor'[i] = Nil
             /\ \A s \in Server \ {i} : currentTerm'[s] = currentTerm[s] /\ votedFor'[s] = votedFor[s]
        <4>1. currentTerm \in [Server -> Nat] /\ votedFor \in [Server -> Server \cup {Nil}]
          BY DEF HTypeOK
        <4> QED BY <4>1
      <3>4. HTypeOK'
        BY <3>2 DEF HTypeOK
      <3>5. HIDur'
        BY <3>3 DEF HIDur, HTypeOK
      <3>6. HIRole'
        BY DistinctRoles DEF HIRole, HDV, HTypeOK
      <3>7. HIMsg'
        BY DEF HIMsg, HDV
      <3>8. HIPend'
        <4> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                     PROVE  /\ durableState'[mm.msource].currentTerm <= mm.mterm
                            /\ mm.mterm <= currentTerm'[mm.msource]
                            /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                            /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)'
                            /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                  durableState'[mm.mdest].currentTerm >= mm.mterm
          BY DEF HIPend
        <4>1. mm \in DOMAIN pendingMessages /\ mm.msource \in Server /\ mm.mterm \in Nat
          BY HMsgFacts
        <4>2. currentTerm[mm.msource] \in Nat
          BY <4>1, <3>13
        <4>3. /\ durableState[mm.msource].currentTerm <= mm.mterm
              /\ mm.mterm <= currentTerm[mm.msource]
              /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
              /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)
              /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                    durableState[mm.mdest].currentTerm >= mm.mterm
          BY <4>1 DEF HIPend
        <4>4. /\ currentTerm'[mm.msource] \in Nat
              /\ currentTerm'[mm.msource] >= currentTerm[mm.msource]
              /\ (HVV(mm.msource, mm.mdest, mm.mterm) => HVV(mm.msource, mm.mdest, mm.mterm)')
          <5>1. CASE mm.msource = i
            BY <3>13, <4>1, <4>2, <5>1 DEF HVV
          <5>2. CASE mm.msource # i
            BY <3>13, <4>1, <4>2, <5>2 DEF HVV
          <5> QED BY <5>1, <5>2
        <4> QED BY <4>1, <4>2, <4>3, <4>4
      <3>9. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
        BY DistinctRoles DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
      <3>10. HIUnique'
        BY <3>9, <1>q31
      <3>11. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
        <4> SUFFICES ASSUME NEW c \in Server, NEW t \in Nat, NEW v \in HPV(c, t)'
                     PROVE  v \in HPV(c, t)
          OBVIOUS
        <4>1. HCanVote(v, c, t)' => HCanVote(v, c, t)
          <5>0. v \in Server
            BY DEF HPV
          <5>1. CASE v = i
            BY <3>3, <3>13, <5>1 DEF HCanVote
          <5>2. CASE v # i
            BY <3>13, <5>0, <5>2 DEF HCanVote
          <5> QED BY <5>1, <5>2
        <4> QED BY <4>1, <3>9 DEF HPV
      <3>12. HIElec'
        <4>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY DEF HTypeOK, HDurSet
        <4>2. \A s \in Server : state'[s] = Candidate =>
                  /\ currentTerm'[s] >= currentTerm[s]
                  /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
          BY DistinctRoles DEF HTypeOK
        <4>3. \A s \in Server : state'[s] = Leader =>
                  (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
          BY DistinctRoles DEF HTypeOK
        <4>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
          BY DEF HTypeOK
        <4> QED BY <3>2, <3>11, <4>1, <4>2, <4>3, <4>4, <1>q32
      <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>8, <3>10, <3>12 DEF HInvA
    <2>q18.
      ASSUME HInvA, NEW i \in Server, NEW r, ReturnToFollowerState(i, r),
             UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         config, reconfigCount, durableState>>,
             RecordEvents
      PROVE  HInvA'
      <3> USE <2>q18
      <3>0. HTypeOK
        BY DEF HInvA
      <3>1. /\ state' = [state EXCEPT ![i] = Follower]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded,
                           votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex,
                           config, reconfigCount, durableState>>
        BY HEffRTF
      <3>2. electionHistory' = electionHistory
        BY <3>0, <3>1, DistinctRoles, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q30
    <2>q14.
      ASSUME HBagDiffOK, HInvA, NEW q, NEW i, NEW j, DropStaleResponse(i, j, q), RecordEvents
      PROVE  HInvA'
      <3> USE <2>q14
      <3>0. HTypeOK
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                           votesGranted, matchIndex, pendingConfChangeIndex, log, commitIndex,
                           config, reconfigCount, durableState>>
        BY HEffDropStale
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q29 DEF HTypeOK
    <2>q13.
      ASSUME HBagDiffOK, HInvA, NEW u \in DOMAIN messages, NEW i, NEW j,
             i = u.mdest, j = u.msource, u.mtype = AppendEntriesResponse,
             HandleAppendEntriesResponse(i, j, u), RecordEvents
      PROVE  HInvA'
      <3> USE <2>q13
      <3>0. HTypeOK
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ matchIndex' \in [Server -> [Server -> Nat]]
            /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                           votesGranted, pendingConfChangeIndex, log, commitIndex, config,
                           reconfigCount, durableState>>
        BY HEffHandleAEResp
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q29 DEF HTypeOK
    <2>q12.
      ASSUME HInvA, NEW w \in DOMAIN messages, NEW i \in Server, state[i] = Follower,
             w.mtype = AppendEntriesRequest,
             NoConflictAppendEntriesRequest(i, w.mprevLogIndex + 1, w),
             UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         config, reconfigCount, durableState>>,
             RecordEvents
      PROVE  HInvA'
      <3> USE <2>q12
      <3>0. HTypeOK
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ log' \in [Server -> Seq(HEntSet)]
            /\ \A s \in Server \ {i} : log'[s] = log[s]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                           votesGranted, matchIndex, pendingConfChangeIndex, commitIndex, config,
                           reconfigCount, durableState>>
        BY HEffNoConflict
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3>3. \A s \in Server : state[s] = Candidate => log'[s] = log[s]
        BY <3>1, DistinctRoles
      <3> QED BY <3>1, <3>2, <3>3, <1>q29 DEF HTypeOK
    <2>q11.
      ASSUME HInvA, NEW i \in Server, NEW x, state[i] = Follower,
             ConflictAppendEntriesRequest(i, x.mprevLogIndex + 1, x),
             UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         config, reconfigCount, durableState>>,
             RecordEvents
      PROVE  HInvA'
      <3> USE <2>q11
      <3>0. HTypeOK
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ log' = [log EXCEPT ![i] = SubSeq(log[i], 1, Len(log[i]) - 1)]
            /\ log' \in [Server -> Seq(HEntSet)]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                           votesGranted, matchIndex, pendingConfChangeIndex, commitIndex, config,
                           reconfigCount, durableState>>
        BY HEffConflict
      <3> USE <3>1
      <3>2. electionHistory' = electionHistory
        BY HNoElec DEF HTypeOK
      <3>3. \A s \in Server : state[s] = Candidate => log'[s] = log[s]
        BY DistinctRoles
      <3> QED BY <3>2, <3>3, <1>q29 DEF HTypeOK
    <2>q10.
      ASSUME HBagDiffOK, HInvA, NEW y \in DOMAIN messages, NEW i, NEW j,
             i = y.mdest, j = y.msource, y.mtype = AppendEntriesRequest,
             AppendEntriesAlreadyDone(i, j, y.mprevLogIndex + 1, y),
             UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         config, reconfigCount, durableState>>,
             RecordEvents
      PROVE  HInvA'
      <3> USE <2>q10
      <3>0. HTypeOK /\ HIDur
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ i \in Server
            /\ commitIndex' = [commitIndex EXCEPT ![i] = HDoneCommit(i, y)]
            /\ HDoneCommit(i, y) \in Nat /\ HDoneCommit(i, y) >= commitIndex[i]
            /\ HOkResp(i, j, y) \in HAEResp
            /\ HBagOK(pendingMessages')
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HOkResp(i, j, y)}
            /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex,
                           pendingConfChangeIndex, log, config, reconfigCount, durableState>>
        BY HEffDone
      <3> USE <3>1
      <3>2. electionHistory' = electionHistory
        BY HNoElec DEF HTypeOK
      <3>3. /\ HOkResp(i, j, y).msource = i
            /\ HOkResp(i, j, y).mterm = currentTerm[i]
            /\ HOkResp(i, j, y).mtype = AppendEntriesResponse
        BY DEF HOkResp
      <3>4. durableState[i].currentTerm <= currentTerm[i]
        BY DEF HIDur
      <3>5. \A mm \in DOMAIN pendingMessages' :
                \/ mm \in DOMAIN pendingMessages
                \/ /\ durableState[mm.msource].currentTerm <= mm.mterm
                   /\ mm.mterm <= currentTerm[mm.msource]
                   /\ mm.mtype \notin {RequestVoteRequest, RequestVoteResponse}
        BY <3>3, <3>4, DistinctMessageTypes DEF HTypeOK
      <3>6. commitIndex' \in [Server -> Nat] /\ \A s \in Server : commitIndex'[s] >= commitIndex[s]
        BY DEF HTypeOK
      <3> QED BY <3>2, <3>5, <3>6, <1>q29 DEF HTypeOK
    <2>q9.
      ASSUME HBagDiffOK, HInvA, NEW z \in DOMAIN messages, NEW i, NEW j,
             i = z.mdest, j = z.msource, z.mtype = AppendEntriesRequest,
             RejectAppendEntriesRequest(i, j, z, HAELogOk(i, z)),
             UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         config, reconfigCount, durableState>>,
             RecordEvents
      PROVE  HInvA'
      <3> USE <2>q9
      <3>0. HTypeOK /\ HIDur
        BY DEF HInvA
      <3> USE <3>0
      <3>1. /\ i \in Server
            /\ HRejResp(i, j) \in HAEResp
            /\ HBagOK(pendingMessages')
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRejResp(i, j)}
            /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted, matchIndex,
                           pendingConfChangeIndex, log, commitIndex, config, reconfigCount,
                           durableState>>
        BY HEffReject
      <3> USE <3>1
      <3>2. electionHistory' = electionHistory
        BY HNoElec DEF HTypeOK
      <3>3. /\ HRejResp(i, j).msource = i
            /\ HRejResp(i, j).mterm = currentTerm[i]
            /\ HRejResp(i, j).mtype = AppendEntriesResponse
        BY DEF HRejResp
      <3>4. durableState[i].currentTerm <= currentTerm[i]
        BY DEF HIDur
      <3>5. \A mm \in DOMAIN pendingMessages' :
                \/ mm \in DOMAIN pendingMessages
                \/ /\ durableState[mm.msource].currentTerm <= mm.mterm
                   /\ mm.mterm <= currentTerm[mm.msource]
                   /\ mm.mtype \notin {RequestVoteRequest, RequestVoteResponse}
        BY <3>3, <3>4, DistinctMessageTypes DEF HTypeOK
      <3> QED BY <3>2, <3>5, <1>q29 DEF HTypeOK
    <2> USE <1>q27
    <2>0. HTypeOK /\ HBagDiffOK
      BY DEF HInvA, HLib
    <2> USE <2>0
    <2> DEFINE i == m.mdest
               j == m.msource
    <2>1. i \in Server /\ j \in Server
      BY HMsgFacts
    <2> USE <2>1
    <2>2. CASE UpdateTerm(i, j, m)
      BY <2>2, <2>q20
    <2>3. CASE m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(i, j, m)
      BY <2>3, <2>q24
    <2>4. CASE DropStaleResponse(i, j, m)
      BY <2>4, <2>q14
    <2>5. CASE m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(i, j, m)
      BY <2>5, <2>q25
    <2>6. CASE m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(i, j, m)
      <3>1. /\ UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>
            /\ \/ RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m))
               \/ ReturnToFollowerState(i, m)
               \/ /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, m)
                  /\ \/ AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m)
                     \/ ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
                     \/ NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
        BY <2>6, HEffAEReqSplit
      <3>2. CASE RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m))
        BY <2>6, <3>1, <3>2, <2>q9
      <3>3. CASE ReturnToFollowerState(i, m)
        BY <3>1, <3>3, <2>q18
      <3>4. CASE AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m)
        BY <2>6, <3>1, <3>4, <2>q10
      <3>5. CASE state[i] = Follower /\ ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
        BY <3>1, <3>5, <2>q11
      <3>6. CASE state[i] = Follower /\ NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
        BY <2>6, <3>1, <3>6, <2>q12
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
    <2>7. CASE m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(i, j, m)
      BY <2>7, <2>q13
    <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Receive, ReceiveDirect
  <1>q26.
    ASSUME HQI, HInvA, NEW i \in Server, BecomeLeader(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q26
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2> DEFINE ne == [server |-> i, term |-> currentTerm[i], entries |-> log[i]]
    <2>1. /\ state[i] = Candidate
          /\ votesGranted[i] \in Quorum(InitServer)
          /\ state' = [state EXCEPT ![i] = Leader]
          /\ matchIndex' = [matchIndex EXCEPT ![i] =
                               [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor,
                         pendingConfChangeIndex, votesResponded, votesGranted, log,
                         commitIndex, config, reconfigCount, durableState>>
          /\ electionHistory' = electionHistory \cup {ne}
      BY HEffBecomeLeader
    <2> USE <2>1
    <2>2. /\ votesGranted[i] # {}
          /\ durableState[i].currentTerm = currentTerm[i]
          /\ \A v \in votesGranted[i] : HDV(v, i, currentTerm[i])
          /\ i \in InitServer /\ votedFor[i] = i
          /\ votesGranted[i] \subseteq Server
      BY HQuorumNonEmpty, HQuorumFacts DEF HIRole
    <2>3. ne \in HHistSet /\ currentTerm[i] \in Nat
      BY DEF HHistSet, HTypeOK
    <2> USE <2>3
    <2>4. HTypeOK'
      <3>1. matchIndex' \in [Server -> [Server -> Nat]]
        BY DEF HTypeOK
      <3> QED BY <3>1 DEF HTypeOK
    <2>5. HIDur'
      BY DEF HIDur
    <2>6. HIRole'
      BY <2>2, DistinctRoles DEF HIRole, HDV, HTypeOK
    <2>7. HIMsg' /\ HIPend'
      BY DEF HIMsg, HIPend, HDV, HVV
    <2>8. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t)
      BY DistinctRoles DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
    <2>9. HIUnique'
      BY <2>8, <1>q31
    <2>10. \A c \in Server : \A t \in Nat : HPV(c, t)' = HPV(c, t)
      BY <2>8 DEF HPV, HCanVote
    <2>11. votesGranted[i] \subseteq HPV(i, currentTerm[i])
      BY <2>2 DEF HPV, HVoteRec, HVoteVG
    <2>12. \A c \in Server \ {i} :
              ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, currentTerm[i])
      <3> SUFFICES ASSUME NEW c \in Server \ {i}, NEW Q \in Quorum(InitServer),
                          Q \subseteq HPV(c, currentTerm[i])
                   PROVE  FALSE
        OBVIOUS
      <3>0. votesGranted[i] \in Quorum(InitServer)
        OBVIOUS
      <3>1. PICK v \in Q : v \in votesGranted[i]
        <4>1. Q \cap votesGranted[i] # {}
          BY <3>0 DEF HQI
        <4> QED BY <4>1
      <3>2. v \in Server
        BY <3>1, HQuorumFacts
      <3>3. HVoteRec(v, i, currentTerm[i])
        BY <3>1 DEF HVoteRec, HVoteVG
      <3>4. HDV(v, i, currentTerm[i])
        BY <3>1, <2>2
      <3>5. HVoteRec(v, c, currentTerm[i]) \/ HCanVote(v, c, currentTerm[i])
        BY <3>1, <3>2 DEF HPV
      <3>6. CASE HVoteRec(v, c, currentTerm[i])
        BY <3>2, <3>3, <3>6 DEF HIUnique
      <3>7. CASE HCanVote(v, c, currentTerm[i])
        <4>1. /\ durableState[v].currentTerm \in Nat /\ currentTerm[v] \in Nat
              /\ durableState[v].currentTerm <= currentTerm[v]
              /\ (durableState[v].currentTerm = currentTerm[v] /\ durableState[v].votedFor # Nil)
                   => votedFor[v] = durableState[v].votedFor
          BY <3>2 DEF HTypeOK, HIDur, HDurSet
        <4> QED BY <3>4, <3>7, <4>1, NilNotServer DEF HDV, HCanVote
      <3> QED BY <3>5, <3>6, <3>7
    <2>13. HIElecRec(ne)'
      <3>1. durableState'[i].currentTerm >= currentTerm[i]
        BY <2>2
      <3>2. state'[i] # Candidate
        BY DistinctRoles DEF HTypeOK
      <3>3. \A v \in votesGranted[i] : durableState'[v].currentTerm >= currentTerm[i]
        <4> SUFFICES ASSUME NEW v \in votesGranted[i]
                     PROVE  durableState'[v].currentTerm >= currentTerm[i]
          OBVIOUS
        <4>1. v \in Server /\ HDV(v, i, currentTerm[i])
          BY <2>2
        <4>2. durableState[v].currentTerm \in Nat
          BY <4>1 DEF HTypeOK, HDurSet
        <4> QED BY <4>1, <4>2 DEF HDV
      <3>4. \A c \in Server \ {i} :
              ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(c, currentTerm[i])'
        <4>1. currentTerm' = currentTerm
          OBVIOUS
        <4>2. \A c \in Server : HPV(c, currentTerm[i])' = HPV(c, currentTerm[i])
          BY <2>10, <4>1
        <4> QED BY <2>12, <4>2
      <3> QED BY <3>1, <3>2, <3>3, <3>4 DEF HIElecRec
    <2>14. \A e \in electionHistory : e.term # currentTerm[i]
      <3> SUFFICES ASSUME NEW e \in electionHistory, e.term = currentTerm[i] PROVE FALSE
        OBVIOUS
      <3>1. HIElecRec(e) /\ e \in HHistSet
        BY DEF HIElec, HTypeOK
      <3>2. CASE e.server = i
        BY <3>1, <3>2 DEF HIElecRec
      <3>3. CASE e.server # i
        <4>1. ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(i, e.term)
          BY <3>1, <3>3 DEF HIElecRec, HHistSet
        <4> QED BY <4>1, <2>11
      <3> QED BY <3>2, <3>3
    <2>15. \A e \in electionHistory : HIElecRec(e)'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>3. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
        BY <2>10
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>q33
    <2>16. HIElec'
      <3>1. \A e \in electionHistory' : HIElecRec(e)'
        BY <2>13, <2>15
      <3>2. \A e1, e2 \in electionHistory' : e1.term = e2.term => e1 = e2
        BY <2>14 DEF HIElec
      <3>3. \A k \in Server : state'[k] = Leader =>
               \E e \in electionHistory' : e.server = k /\ e.term = currentTerm'[k]
        BY DEF HIElec, HTypeOK
      <3> QED BY <3>1, <3>2, <3>3 DEF HIElec
    <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>9, <2>16 DEF HInvA
  <1>q23.
    ASSUME HBagDiffOK, HInvA, NEW i \in Server, Ready(i), RecordEvents
    PROVE  HInvA'
    <2>q22.
      ASSUME HTypeOK, HIDur, NEW v \in Server, NEW c \in Server, NEW t \in Nat, HDV(v, c, t),
             durableState'[v].currentTerm = currentTerm[v],
             durableState'[v].votedFor = votedFor[v]
      PROVE  HDV(v, c, t)'
      BY <2>q22, SMTT("r20"), NilNotServer DEF HDV, HIDur, HTypeOK, HDurSet
    <2> USE <1>q23
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2> DEFINE rec == [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i],
                       log |-> Len(log[i]), logEntries |-> log[i],
                       commitIndex |-> commitIndex[i], config |-> config[i]]
    <2>1. /\ durableState' = [durableState EXCEPT ![i] = rec]
          /\ HBagOK(messages') /\ HBagOK(pendingMessages')
          /\ DOMAIN messages' =
               DOMAIN messages \cup {m \in DOMAIN pendingMessages : m.msource = i}
          /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
          /\ UNCHANGED <<currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                         reconfigCount>>
      BY HEffReady
    <2> USE <2>1
    <2>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY HNoRecord DEF HTypeOK
    <2>3. rec \in HDurSet
      BY DEF HTypeOK, HDurSet
    <2>4. /\ durableState' \in [Server -> HDurSet]
          /\ durableState'[i] = rec
          /\ \A v \in Server \ {i} : durableState'[v] = durableState[v]
      BY <2>3 DEF HTypeOK
    <2>5. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
      BY <2>4 DEF HTypeOK, HDurSet, HIDur
    <2>6. \A v, c \in Server : \A t \in Nat : HDV(v, c, t) => HDV(v, c, t)'
      <3> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HDV(v, c, t)
                   PROVE  HDV(v, c, t)'
        OBVIOUS
      <3>1. CASE v = i
        BY <3>1, <2>4, <2>q22
      <3>2. CASE v # i
        BY <3>2, <2>4 DEF HDV
      <3> QED BY <3>1, <3>2
    <2>7. HTypeOK'
      BY <2>2, <2>4 DEF HTypeOK
    <2>8. HIDur'
      BY <2>4 DEF HIDur, HTypeOK
    <2>9. HIRole'
      <3>0. /\ state' = state /\ currentTerm' = currentTerm /\ votedFor' = votedFor
            /\ votesGranted' = votesGranted /\ log' = log
        OBVIOUS
      <3> SUFFICES ASSUME NEW s \in Server
                   PROVE  /\ state[s] \in {Candidate, Leader} => (s \in InitServer /\ votedFor[s] = s)
                          /\ (state[s] = Candidate /\ durableState'[s].currentTerm = currentTerm[s])
                                => (durableState'[s].logEntries = log[s] /\ durableState'[s].votedFor = s)
                          /\ (state[s] \in {Candidate, Leader} /\ votesGranted[s] # {})
                                => durableState'[s].currentTerm = currentTerm[s]
                          /\ state[s] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[s]
                          /\ state[s] \in {Candidate, Leader} =>
                                \A v \in votesGranted[s] : HDV(v, s, currentTerm[s])'
        BY <3>0 DEF HIRole
      <3>1. /\ state[s] \in {Candidate, Leader} => (s \in InitServer /\ votedFor[s] = s)
            /\ (state[s] = Candidate /\ durableState[s].currentTerm = currentTerm[s])
                  => (durableState[s].logEntries = log[s] /\ durableState[s].votedFor = s)
            /\ (state[s] \in {Candidate, Leader} /\ votesGranted[s] # {})
                  => durableState[s].currentTerm = currentTerm[s]
            /\ state[s] = Leader => \E Q \in Quorum(InitServer) : Q \subseteq votesGranted[s]
            /\ state[s] \in {Candidate, Leader} =>
                  \A v \in votesGranted[s] : HDV(v, s, currentTerm[s])
        BY DEF HIRole
      <3>2. votesGranted[s] \subseteq Server /\ currentTerm[s] \in Nat
        BY InitServerSubset DEF HTypeOK
      <3>3. CASE s = i
        BY <3>0, <3>1, <3>2, <3>3, <2>4, <2>6
      <3>4. CASE s # i
        BY <3>0, <3>1, <3>2, <3>4, <2>4, <2>6
      <3> QED BY <3>3, <3>4
    <2>10. HIMsg'
      <3> SUFFICES ASSUME NEW m \in DOMAIN messages'
                   PROVE  /\ m.mterm <= durableState'[m.msource].currentTerm
                          /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
                          /\ HGranted(m) => HDV(m.msource, m.mdest, m.mterm)'
                          /\ HGranted(m) => durableState'[m.mdest].currentTerm >= m.mterm
        BY DEF HIMsg
      <3>0. /\ m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat
            /\ durableState[m.msource].currentTerm \in Nat
            /\ durableState[m.mdest].currentTerm \in Nat
            /\ durableState'[m.msource].currentTerm \in Nat
            /\ durableState'[m.mdest].currentTerm \in Nat
        BY <2>4, HMsgFacts DEF HTypeOK, HDurSet
      <3>1. CASE m \in DOMAIN messages
        <4>1. /\ m.mterm <= durableState[m.msource].currentTerm
              /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
              /\ HGranted(m) => HDV(m.msource, m.mdest, m.mterm)
              /\ HGranted(m) => durableState[m.mdest].currentTerm >= m.mterm
          BY <3>1 DEF HIMsg
        <4> QED BY <4>1, <3>0, <2>5, <2>6
      <3>2. CASE m \in DOMAIN pendingMessages /\ m.msource = i
        <4>1. /\ durableState[i].currentTerm <= m.mterm
              /\ m.mterm <= currentTerm[i]
              /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
              /\ HGranted(m) => HVV(i, m.mdest, m.mterm)
              /\ (HGranted(m) /\ i # m.mdest) => durableState[m.mdest].currentTerm >= m.mterm
          BY <3>2 DEF HIPend
        <4>2. durableState'[i].currentTerm = currentTerm[i]
              /\ durableState'[i].votedFor = votedFor[i]
          BY <2>4
        <4>3. HGranted(m) => HDV(i, m.mdest, m.mterm)'
          BY <4>1, <4>2 DEF HVV, HDV
        <4>4. HGranted(m) => durableState'[m.mdest].currentTerm >= m.mterm
          BY <4>1, <4>2, <3>0, <3>2, <2>5
        <4> QED BY <3>2, <4>1, <4>2, <4>3, <4>4
      <3> QED BY <3>1, <3>2
    <2>11. HIPend'
      <3> SUFFICES ASSUME NEW m \in DOMAIN pendingMessages'
                   PROVE  /\ durableState'[m.msource].currentTerm <= m.mterm
                          /\ m.mterm <= currentTerm'[m.msource]
                          /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
                          /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)'
                          /\ (HGranted(m) /\ m.msource # m.mdest) =>
                                durableState'[m.mdest].currentTerm >= m.mterm
        BY DEF HIPend
      <3>1. m \in DOMAIN pendingMessages /\ m.msource # i
        OBVIOUS
      <3>2. /\ m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat
            /\ durableState[m.mdest].currentTerm \in Nat
            /\ durableState'[m.mdest].currentTerm \in Nat
        BY <3>1, <2>4, HMsgFacts DEF HTypeOK, HDurSet
      <3> QED BY <3>1, <3>2, <2>4, <2>5 DEF HIPend, HVV
    <2>12. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' <=> HVoteRec(v, c, t)
      <3>1. DOMAIN messages' \cup DOMAIN pendingMessages' =
              DOMAIN messages \cup DOMAIN pendingMessages
        OBVIOUS
      <3> QED BY <3>1 DEF HVoteRec, HVoteMsg, HVoteVG
    <2>13. HIUnique'
      BY <2>12, <1>q31
    <2>14. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      <3> SUFFICES ASSUME NEW c \in Server, NEW t \in Nat, NEW v \in HPV(c, t)'
                   PROVE  v \in HPV(c, t)
        OBVIOUS
      <3>0. /\ currentTerm' = currentTerm /\ votedFor' = votedFor
            /\ durableState' = [durableState EXCEPT ![i] = rec]
        OBVIOUS
      <3>1. HCanVote(v, c, t)' => HCanVote(v, c, t)
        <4>0. v \in Server
          BY DEF HPV
        <4>1. CASE v = i
          <5>1. durableState'[v].currentTerm = currentTerm[v] /\ durableState'[v].votedFor = votedFor[v]
            BY <2>4, <4>1
          <5> QED BY <3>0, <5>1 DEF HCanVote
        <4>2. CASE v # i
          <5>1. durableState'[v] = durableState[v]
            BY <2>4, <4>0, <4>2
          <5> QED BY <3>0, <5>1 DEF HCanVote
        <4> QED BY <4>1, <4>2
      <3> QED BY <3>1, <2>12 DEF HPV
    <2>15. HIElec'
      <3>1. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DEF HTypeOK
      <3>2. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        OBVIOUS
      <3>3. currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <2>2, <2>4, <2>5, <2>14, <3>1, <3>2, <3>3, <1>q32
    <2> QED BY <2>7, <2>8, <2>9, <2>10, <2>11, <2>13, <2>15 DEF HInvA
  <1>q21.
    ASSUME HBagDiffOK, HInvA, NEW i \in Server, Restart(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q21
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state' = [state EXCEPT ![i] = Follower]
          /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
          /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
          /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
          /\ HBagOK(pendingMessages')
          /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
          /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
          /\ commitIndex' = [commitIndex EXCEPT ![i] = durableState[i].commitIndex]
          /\ votedFor' = [votedFor EXCEPT ![i] = durableState[i].votedFor]
          /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
          /\ config' = config
          /\ UNCHANGED <<messages, durableState, reconfigCount>>
      BY HEffRestart
    <2> USE <2>1
    <2>2. durableState[i] \in HDurSet /\ durableState[i].commitIndex <= commitIndex[i]
      BY DEF HTypeOK, HIDur
    <2> USE <2>2
    <2>3. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      <3>1. commitIndex' \in [Server -> Nat]
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : commitIndex'[s] <= commitIndex[s]
        BY DEF HTypeOK, HDurSet
      <3>3. \A s \in Server : state'[s] = Leader => state[s] = Leader
        BY DistinctRoles DEF HTypeOK
      <3> QED BY <3>1, <3>2, <3>3, HNoRecord DEF HTypeOK
    <2>4. HTypeOK'
      <3>1. /\ currentTerm' \in [Server -> Nat]
            /\ votedFor' \in [Server -> Server \cup {Nil}]
            /\ log' \in [Server -> Seq(HEntSet)]
            /\ commitIndex' \in [Server -> Nat]
        BY DEF HTypeOK, HDurSet
      <3>2. /\ votesResponded' \in [Server -> SUBSET Server]
            /\ votesGranted' \in [Server -> SUBSET InitServer]
            /\ matchIndex' \in [Server -> [Server -> Nat]]
            /\ state' \in [Server -> {Follower, Candidate, Leader}]
        <4>1. /\ votesResponded \in [Server -> SUBSET Server]
              /\ votesGranted \in [Server -> SUBSET InitServer]
              /\ matchIndex \in [Server -> [Server -> Nat]]
              /\ state \in [Server -> {Follower, Candidate, Leader}]
          BY DEF HTypeOK
        <4>2. votesResponded' \in [Server -> SUBSET Server]
          BY <4>1
        <4>3. votesGranted' \in [Server -> SUBSET InitServer]
          BY <4>1
        <4>4. matchIndex' \in [Server -> [Server -> Nat]]
          BY <4>1
        <4>5. state' \in [Server -> {Follower, Candidate, Leader}]
          BY <4>1
        <4> QED BY <4>2, <4>3, <4>4, <4>5
      <3> QED BY <2>3, <3>1, <3>2 DEF HTypeOK
    <2>5. HIDur'
      <3>1. /\ durableState[i].currentTerm \in Nat /\ durableState[i].commitIndex \in Nat
            /\ durableState[i].votedFor \in Server \cup {Nil}
            /\ durableState[i].log = Len(durableState[i].logEntries)
        BY DEF HIDur, HDurSet
      <3> QED BY <3>1 DEF HIDur, HTypeOK
    <2>6. HIRole'
      BY DistinctRoles DEF HIRole, HDV, HTypeOK
    <2>7. HIMsg'
      BY DEF HIMsg, HDV
    <2>8. HIPend'
      <3> SUFFICES ASSUME NEW mm \in DOMAIN pendingMessages'
                   PROVE  /\ durableState'[mm.msource].currentTerm <= mm.mterm
                          /\ mm.mterm <= currentTerm'[mm.msource]
                          /\ mm.mtype = RequestVoteRequest => mm.msource # mm.mdest
                          /\ HGranted(mm) => HVV(mm.msource, mm.mdest, mm.mterm)'
                          /\ (HGranted(mm) /\ mm.msource # mm.mdest) =>
                                durableState'[mm.mdest].currentTerm >= mm.mterm
        BY DEF HIPend
      <3>1. mm \in DOMAIN pendingMessages /\ mm.msource # i /\ mm.msource \in Server
        BY HMsgFacts
      <3> QED BY <3>1 DEF HIPend, HVV, HTypeOK
    <2>9. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      <3>1. DOMAIN pendingMessages' \subseteq DOMAIN pendingMessages
        OBVIOUS
      <3> QED BY <3>1, DistinctRoles
              DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
    <2>10. HIUnique'
      BY <2>9, <1>q31
    <2>11. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      <3> SUFFICES ASSUME NEW c \in Server, NEW t \in Nat, NEW v \in HPV(c, t)'
                   PROVE  v \in HPV(c, t)
        OBVIOUS
      <3>1. HCanVote(v, c, t)' => HCanVote(v, c, t)
        <4>0. v \in Server
          BY DEF HPV
        <4>3. currentTerm \in [Server -> Nat] /\ votedFor \in [Server -> Server \cup {Nil}]
          BY DEF HTypeOK
        <4>1. CASE v = i
          <5>1. /\ currentTerm'[v] = durableState[v].currentTerm
                /\ votedFor'[v] = durableState[v].votedFor
                /\ durableState' = durableState
            BY <4>0, <4>1, <4>3
          <5> QED BY <5>1 DEF HCanVote
        <4>2. CASE v # i
          <5>1. /\ currentTerm'[v] = currentTerm[v] /\ votedFor'[v] = votedFor[v]
                /\ durableState' = durableState
            BY <4>0, <4>2, <4>3
          <5> QED BY <5>1 DEF HCanVote
        <4> QED BY <4>1, <4>2
      <3> QED BY <3>1, <2>9 DEF HPV
    <2>12. HIElec'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>3. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY <2>4 DEF HTypeOK
      <3> QED BY <2>3, <2>11, <3>1, <3>2, <3>3, <3>4, <1>q32
    <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>10, <2>12 DEF HInvA
  <1>q19.
    ASSUME HInvA, NEW i \in Server, Timeout(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q19
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state[i] \in {Follower, Candidate}
          /\ i \in InitServer
          /\ state' = [state EXCEPT ![i] = Candidate]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
          /\ votedFor' = [votedFor EXCEPT ![i] = i]
          /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
          /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
          /\ UNCHANGED <<messages, pendingMessages, matchIndex, pendingConfChangeIndex,
                         log, commitIndex, config, reconfigCount, durableState>>
      BY HEffTimeout
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY DistinctRoles, HNoElec DEF HTypeOK
    <2>3. currentTerm[i] \in Nat /\ durableState[i].currentTerm <= currentTerm[i]
          /\ durableState[i].currentTerm \in Nat
      BY DEF HTypeOK, HIDur, HDurSet
    <2> USE <2>3
    <2>4. HTypeOK'
      BY <2>2 DEF HTypeOK
    <2>5. HIDur'
      BY DEF HIDur, HTypeOK
    <2>6. HIRole'
      BY DistinctRoles DEF HIRole, HDV, HTypeOK
    <2>7. HIMsg'
      BY DEF HIMsg, HDV
    <2>8. HIPend'
      <3> SUFFICES ASSUME NEW m \in DOMAIN pendingMessages'
                   PROVE  /\ durableState'[m.msource].currentTerm <= m.mterm
                          /\ m.mterm <= currentTerm'[m.msource]
                          /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
                          /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)'
                          /\ (HGranted(m) /\ m.msource # m.mdest) =>
                                durableState'[m.mdest].currentTerm >= m.mterm
        BY DEF HIPend
      <3>1. m \in DOMAIN pendingMessages /\ m.msource \in Server /\ m.mterm \in Nat
        BY HMsgFacts
      <3>2. currentTerm[m.msource] \in Nat
        BY <3>1 DEF HTypeOK
      <3> QED BY <3>1, <3>2 DEF HIPend, HVV, HTypeOK
    <2>9. \A v, c \in Server : \A t \in Nat : HVoteRec(v, c, t)' => HVoteRec(v, c, t)
      BY DEF HVoteRec, HVoteMsg, HVoteVG, HTypeOK
    <2>10. HIUnique'
      BY <2>9, <1>q31
    <2>11. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      <3>1. \A v, c \in Server : \A t \in Nat : HCanVote(v, c, t)' => HCanVote(v, c, t)
        BY DEF HCanVote, HTypeOK
      <3> QED BY <3>1, <2>9 DEF HPV
    <2>12. HIElec'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DEF HTypeOK
      <3>3. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        BY DistinctRoles DEF HTypeOK
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <2>2, <2>11, <3>1, <3>2, <3>3, <3>4, <1>q32
    <2> QED BY <2>4, <2>5, <2>6, <2>7, <2>8, <2>10, <2>12 DEF HInvA
  <1>q17.
    ASSUME HInvA, NEW i \in Server, StepDownToFollower(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q17
    <2>0. HTypeOK
      BY DEF HInvA
    <2>1. /\ state' = [state EXCEPT ![i] = Follower]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, votedFor, votesResponded,
                         votesGranted, matchIndex, pendingConfChangeIndex,
                         log, commitIndex, config, reconfigCount, durableState>>
      BY <2>0, HEffStepDown
    <2>2. electionHistory' = electionHistory
      BY <2>0, <2>1, DistinctRoles, HNoElec DEF HTypeOK
    <2> QED BY <2>1, <2>2, <1>q30
  <1>q16.
    ASSUME HBagDiffOK, HInvA, NEW m, DropMessage(m), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q16
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ HBagOK(messages') /\ DOMAIN messages' \subseteq DOMAIN messages
          /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                         votesGranted, matchIndex, pendingConfChangeIndex,
                         log, commitIndex, config, reconfigCount, durableState>>
      BY HEffDrop
    <2>2. electionHistory' = electionHistory
      BY <2>1, HNoElec DEF HTypeOK
    <2> QED BY <2>1, <2>2, <1>q29 DEF HTypeOK
  <1>q15.
    ASSUME HInvA, NEW m, DuplicateMessage(m), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q15
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ HBagOK(messages') /\ DOMAIN messages' = DOMAIN messages
          /\ UNCHANGED <<pendingMessages, currentTerm, state, votedFor, votesResponded,
                         votesGranted, matchIndex, pendingConfChangeIndex,
                         log, commitIndex, config, reconfigCount, durableState>>
      BY HEffDuplicate
    <2>2. electionHistory' = electionHistory
      BY <2>1, HNoElec DEF HTypeOK
    <2> QED BY <2>1, <2>2, <1>q29 DEF HTypeOK
  <1>q8.
    ASSUME HInvA, NEW i \in Server, AppendEntriesToSelf(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q8
    <2>0. HTypeOK /\ HIRole /\ HIDur
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ HSelfResp(i) \in HAEResp
          /\ HBagOK(pendingMessages')
          /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HSelfResp(i)}
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                         reconfigCount, durableState>>
      BY HEffSelf
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2>3. /\ HSelfResp(i).msource = i
          /\ HSelfResp(i).mterm = currentTerm[i]
          /\ HSelfResp(i).mtype = AppendEntriesResponse
      BY DEF HSelfResp
    <2>4. durableState[i].currentTerm <= currentTerm[i]
      BY DEF HIDur
    <2>5. \A mm \in DOMAIN pendingMessages' :
              \/ mm \in DOMAIN pendingMessages
              \/ /\ durableState[mm.msource].currentTerm <= mm.mterm
                 /\ mm.mterm <= currentTerm[mm.msource]
                 /\ mm.mtype \notin {RequestVoteRequest, RequestVoteResponse}
      BY <2>3, <2>4, DistinctMessageTypes DEF HTypeOK
    <2> QED BY <2>2, <2>5, <1>q29 DEF HTypeOK
  <1>q7.
    ASSUME HInvA, NEW subtype, NEW i \in Server, NEW j \in Server, NEW range,
           HRangeOK(subtype, i, range), AppendEntriesInRangeToPeer(subtype, i, j, range),
           RecordEvents
    PROVE  HInvA'
    <2> USE <1>q7
    <2>0. HTypeOK /\ HIRole /\ HIDur
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ HAEMsg(subtype, i, j, range) \in HAEReq
          /\ HBagOK(pendingMessages')
          /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HAEMsg(subtype, i, j, range)}
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                         reconfigCount, durableState>>
      BY HEffAE
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2>3. /\ HAEMsg(subtype, i, j, range).msource = i
          /\ HAEMsg(subtype, i, j, range).mterm = currentTerm[i]
          /\ HAEMsg(subtype, i, j, range).mtype = AppendEntriesRequest
      BY DEF HAEMsg
    <2>4. durableState[i].currentTerm <= currentTerm[i]
      BY DEF HIDur
    <2>5. \A mm \in DOMAIN pendingMessages' :
              \/ mm \in DOMAIN pendingMessages
              \/ /\ durableState[mm.msource].currentTerm <= mm.mterm
                 /\ mm.mterm <= currentTerm[mm.msource]
                 /\ mm.mtype \notin {RequestVoteRequest, RequestVoteResponse}
      BY <2>3, <2>4, DistinctMessageTypes DEF HTypeOK
    <2> QED BY <2>2, <2>5, <1>q29 DEF HTypeOK
  <1>q6.
    ASSUME HMaxEx, HInvA, NEW i \in Server, AdvanceCommitIndex(i), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q6
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state[i] = Leader
          /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({commitIndex[i], HNewCommit(i)})]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor,
                         votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         log, config, reconfigCount, durableState>>
      BY HEffAdvance
    <2> USE <2>1
    <2>2. Max({commitIndex[i], HNewCommit(i)}) \in Nat
          /\ Max({commitIndex[i], HNewCommit(i)}) >= commitIndex[i]
      BY HNewCommitFacts
    <2>3. commitIndex' \in [Server -> Nat] /\ \A s \in Server : commitIndex'[s] >= commitIndex[s]
      BY <2>2 DEF HTypeOK
    <2>4. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2> QED BY <2>3, <2>4, <1>q29 DEF HTypeOK
  <1>q5.
    ASSUME HInvA, NEW i \in Server, ClientRequest(i, 0), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q5
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state[i] = Leader
          /\ log' = [log EXCEPT ![i] = Append(log[i], HEnt(currentTerm[i]))]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor,
                         votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                         commitIndex, config, reconfigCount, durableState>>
      BY HEffClientRequest
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2>3. Append(log[i], HEnt(currentTerm[i])) \in Seq(HEntSet)
      BY HEntFacts, AppendProperties DEF HTypeOK
    <2>4. log' \in [Server -> Seq(HEntSet)]
      BY <2>3 DEF HTypeOK
    <2>5. \A s \in Server : state[s] = Candidate => log'[s] = log[s]
      BY DistinctRoles DEF HTypeOK
    <2> QED BY <2>2, <2>4, <2>5, <1>q29 DEF HTypeOK
  <1>q4.
    ASSUME HInvA, UNCHANGED vars
    PROVE  HInvA'
    <2> USE <1>q4
    <2>0. HTypeOK
      BY DEF HInvA
    <2>1. UNCHANGED <<messages, pendingMessages, currentTerm, state, votedFor, votesResponded,
                      votesGranted, matchIndex, log, commitIndex, config, durableState,
                      electionHistory>>
      BY DEF vars, protocolVars, messageVars, serverVars, candidateVars,
         leaderVars, logVars, configVars, historyVars
    <2> QED BY <2>0, <2>1, <1>q29 DEF HTypeOK
  <1>q3.
    ASSUME HInvA, NEW i \in Server, NEW j \in Server, RequestVote(i, j), RecordEvents
    PROVE  HInvA'
    <2> USE <1>q3
    <2>0. HTypeOK /\ HIDur /\ HIRole /\ HIPend /\ HIMsg /\ HIUnique /\ HIElec
      BY DEF HInvA
    <2> USE <2>0
    <2> DEFINE nm == IF i # j
                     THEN [mtype |-> RequestVoteRequest, mterm |-> currentTerm[i],
                           mlastLogTerm |-> LastTerm(log[i]), mlastLogIndex |-> Len(log[i]),
                           msource |-> i, mdest |-> j]
                     ELSE [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                           mvoteGranted |-> TRUE, msource |-> i, mdest |-> i]
    <2>1. /\ state[i] = Candidate
          /\ j \in InitServer
          /\ pendingMessages' = WithMessage(nm, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, votedFor, votesResponded, votesGranted,
                         matchIndex, pendingConfChangeIndex, log, commitIndex, config,
                         reconfigCount, durableState>>
      BY HConfigFacts DEF RequestVote, Send, SendDirect, serverVars, candidateVars,
         leaderVars, logVars, configVars, HTypeOK
    <2> USE <2>1
    <2>2. i \in InitServer /\ votedFor[i] = i
      BY DEF HIRole
    <2> USE <2>2
    <2>3. nm \in HMsgSet
      BY HLastTermNat DEF HTypeOK, HMsgSet, HRVReq, HRVResp
    <2>4. HBagOK(pendingMessages') /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm}
      BY <2>3, HBagAdd DEF HTypeOK
    <2> USE <2>4
    <2>5. commitHistory' = commitHistory /\ electionHistory' = electionHistory
      BY HNoRecord DEF HTypeOK
    <2>6. HTypeOK'
      BY <2>5 DEF HTypeOK
    <2>7. HIDur'
      BY DEF HIDur
    <2>8. HIRole'
      BY DEF HIRole, HDV
    <2>9. HIMsg'
      BY DEF HIMsg, HDV
    <2>10. HIPend'
      <3> SUFFICES ASSUME NEW m \in DOMAIN pendingMessages'
                   PROVE  /\ durableState'[m.msource].currentTerm <= m.mterm
                          /\ m.mterm <= currentTerm'[m.msource]
                          /\ m.mtype = RequestVoteRequest => m.msource # m.mdest
                          /\ HGranted(m) => HVV(m.msource, m.mdest, m.mterm)'
                          /\ (HGranted(m) /\ m.msource # m.mdest) =>
                                durableState'[m.mdest].currentTerm >= m.mterm
        BY DEF HIPend
      <3>1. CASE m \in DOMAIN pendingMessages
        BY <3>1 DEF HIPend, HVV
      <3>2. CASE m = nm
        BY <3>2, DistinctMessageTypes DEF HIDur, HTypeOK, HVV, HGranted
      <3> QED BY <3>1, <3>2
    <2>11. \A v, c \in Server : \A t \in Nat :
              HVoteRec(v, c, t)' => (HVoteRec(v, c, t) \/ (v = i /\ c = i /\ t = currentTerm[i]))
      <3> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW t \in Nat, HVoteRec(v, c, t)'
                   PROVE  HVoteRec(v, c, t) \/ (v = i /\ c = i /\ t = currentTerm[i])
        OBVIOUS
      <3>1. CASE HVoteMsg(v, c, t)'
        <4>1. PICK m \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                     HGranted(m) /\ m.msource = v /\ m.mdest = c /\ m.mterm = t
          BY <3>1 DEF HVoteMsg
        <4>2. CASE m = nm
          BY <4>1, <4>2, DistinctMessageTypes DEF HGranted
        <4>3. CASE m # nm
          BY <4>1, <4>3 DEF HVoteMsg, HVoteRec
        <4> QED BY <4>2, <4>3
      <3>2. CASE HVoteVG(v, c, t)'
        BY <3>2 DEF HVoteVG, HVoteRec
      <3> QED BY <3>1, <3>2 DEF HVoteRec
    <2>12. HIUnique'
      BY <2>11, <1>q28
    <2>13. \A c \in Server : \A t \in Nat : HPV(c, t)' \subseteq HPV(c, t)
      <3> SUFFICES ASSUME NEW c \in Server, NEW t \in Nat, NEW v \in HPV(c, t)'
                   PROVE  v \in HPV(c, t)
        OBVIOUS
      <3>1. v \in Server /\ (HVoteRec(v, c, t)' \/ HCanVote(v, c, t)')
        BY DEF HPV
      <3>2. HCanVote(v, c, t)' => HCanVote(v, c, t)
        BY DEF HCanVote
      <3>3. HCanVote(i, i, currentTerm[i])
        BY DEF HCanVote
      <3> QED BY <3>1, <3>2, <3>3, <2>11 DEF HPV
    <2>14. HIElec'
      <3>1. \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HTypeOK, HDurSet
      <3>2. \A s \in Server : state'[s] = Candidate =>
                /\ currentTerm'[s] >= currentTerm[s]
                /\ (state[s] = Candidate \/ currentTerm'[s] > currentTerm[s])
        BY DEF HTypeOK
      <3>3. \A s \in Server : state'[s] = Leader =>
                (state[s] = Leader /\ currentTerm'[s] = currentTerm[s])
        OBVIOUS
      <3>4. durableState' \in [Server -> HDurSet] /\ currentTerm' \in [Server -> Nat]
        BY DEF HTypeOK
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>5, <2>13, <1>q32
    <2> QED BY <2>6, <2>7, <2>8, <2>9, <2>10, <2>12, <2>14 DEF HInvA
  <1>0. HTypeOK /\ HQI /\ HMaxEx /\ HBagDiffOK
    BY DEF HInvA, HLib
  <1> USE <1>0
  <1>1. CASE UNCHANGED vars
    BY <1>1, <1>q4
  <1>2. CASE Next
    <2>1. RecordEvents
      BY <1>2 DEF Next
    <2>2. CASE \E i, j \in Server : RequestVote(i, j)
      BY <2>1, <2>2, <1>q3
    <2>3. CASE \E i \in Server : BecomeLeader(i)
      BY <2>1, <2>3, <1>q26
    <2>4. CASE \E i \in Server : ClientRequest(i, 0)
      BY <2>1, <2>4, <1>q5
    <2>5. CASE \E i \in Server : AdvanceCommitIndex(i)
      BY <2>1, <2>5, <1>q6
    <2>6. CASE \E i, j \in Server : \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                  AppendEntries(i, j, <<b, e>>)
      <3>1. PICK i \in Server, j \in Server :
                 \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
        BY <2>6
      <3>2. PICK b \in matchIndex[i][j]+1..Len(log[i])+1, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                 AppendEntries(i, j, <<b, e>>)
        BY <3>1
      <3>3. HRangeOK("app", i, <<b, e>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>2, <3>3, <1>q7 DEF AppendEntries
    <2>7. CASE \E i \in Server : AppendEntriesToSelf(i)
      BY <2>1, <2>7, <1>q8
    <2>8. CASE \E i, j \in Server : Heartbeat(i, j)
      <3>1. PICK i \in Server, j \in Server : Heartbeat(i, j)
        BY <2>8
      <3>2. HRangeOK("heartbeat", i, <<1, 1>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>1, <3>2, <1>q7 DEF Heartbeat
    <2>9. CASE \E i, j \in Server : \E index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
      <3>1. PICK i \in Server, j \in Server : \E index \in 1..commitIndex[i] :
                 SendSnapshot(i, j, index)
        BY <2>9
      <3>2. PICK index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
        BY <3>1
      <3>3. HRangeOK("snapshot", i, <<1, index + 1>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>2, <3>3, <1>q7 DEF SendSnapshot
    <2>10. CASE \E m \in DOMAIN messages : Receive(m)
      BY <2>1, <2>10, <1>q27
    <2>11. CASE \E i \in Server : Ready(i)
      BY <2>1, <2>11, <1>q23
    <2>12. CASE \E i \in Server : Timeout(i)
      BY <2>1, <2>12, <1>q19
    <2>13. CASE \E i \in Server : StepDownToFollower(i)
      BY <2>1, <2>13, <1>q17
    <2>14. CASE \E i \in Server : Restart(i)
      BY <2>1, <2>14, <1>q21
    <2>15. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DuplicateMessage(m)
      BY <2>1, <2>15, <1>q15
    <2>16. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DropMessage(m)
      BY <2>1, <2>16, <1>q16
    <2> QED BY <1>2, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12,
               <2>13, <2>14, <2>15, <2>16
            DEF Next, ProtocolNext, NextAsync, ReplicationNext, NextCrash, NextUnreliable
  <1> QED BY <1>1, <1>2

LEMMA HSpecA == HLib => (Spec => []HInvA)
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME HLib PROVE Spec => []HInvA
    BY SMTT("r10")
  <1>1. Init => HInvA
    BY HInitA
  <1>2. HInvA /\ [Next]_vars => HInvA'
    BY HNextA
  <1> QED BY <1>1, <1>2, LS4T(60) DEF Spec

LEMMA HMTL == HInvA => MoreThanOneLeaderInv
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME HInvA, NEW i \in Server, NEW j \in Server,
                      currentTerm[i] = currentTerm[j], state[i] = Leader, state[j] = Leader
               PROVE  i = j
    BY DEF MoreThanOneLeaderInv
  <1>1. HIElec
    BY DEF HInvA
  <1> USE <1>1
  <1>2. PICK ei \in electionHistory : ei.server = i /\ ei.term = currentTerm[i]
    BY DEF HIElec
  <1>3. PICK ej \in electionHistory : ej.server = j /\ ej.term = currentTerm[j]
    BY DEF HIElec
  <1> QED BY <1>2, <1>3 DEF HIElec

(***************************************************************************)
(* Phase B: log invariants                                                 *)
(***************************************************************************)
\* HVE(e, q): the q-th entry of the log of the leader elected in record e,
\* which is e.entries extended by entries of term e.term.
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

HUniqEH == \A e1, e2 \in electionHistory : e1.term = e2.term => e1 = e2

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

LEMMA HUniqFromA == HInvA => HUniqEH
  BY SMTT("r20") DEF HInvA, HIElec, HUniqEH

LEMMA HMTLFromA ==
  ASSUME HInvA, NEW s1 \in Server, NEW s2 \in Server, state[s1] = Leader, state[s2] = Leader,
         s1 # s2
  PROVE  currentTerm[s1] # currentTerm[s2]
  BY SMTT("r20"), HMTL DEF MoreThanOneLeaderInv

LEMMA HVEFacts ==
  ASSUME NEW e \in HHistSet, NEW q \in Nat, q >= 1
  PROVE  /\ HVE(e, q) \in HEntSet
         /\ HVE(e, q).term \in Nat
         /\ q > Len(e.entries) => (HVE(e, q) = HEnt(e.term) /\ HVE(e, q).term = e.term)
         /\ q <= Len(e.entries) => HVE(e, q) = e.entries[q]
  <1> USE SMTT("r20")
  <1>1. e.entries \in Seq(HEntSet) /\ e.term \in Nat
    BY DEF HHistSet
  <1>2. q <= Len(e.entries) => e.entries[q] \in HEntSet
    BY <1>1
  <1> QED BY <1>1, <1>2, HEntFacts, HEntSetTerm DEF HVE

LEMMA HVETermLe ==
  ASSUME NEW e \in HHistSet, NEW q \in Nat, q >= 1,
         \A k \in 1..Len(e.entries) : e.entries[k].term < e.term
  PROVE  HVE(e, q).term <= e.term
  BY SMTT("r20"), HVEFacts DEF HHistSet

LEMMA HVLogFacts ==
  ASSUME NEW e \in HHistSet, NEW n \in Nat
  PROVE  /\ HVLog(e, n) \in Seq(HEntSet)
         /\ Len(HVLog(e, n)) = n
         /\ \A k \in 1..n : HVLog(e, n)[k] = HVE(e, k)
  <1> USE SMTT("r20")
  <1>1. \A k \in 1..n : HVE(e, k) \in HEntSet
    BY HVEFacts
  <1>2. HVLog(e, n) \in Seq(HEntSet)
    BY <1>1 DEF HVLog
  <1>3. Len(HVLog(e, n)) = n
    BY <1>2 DEF HVLog
  <1> QED BY <1>2, <1>3 DEF HVLog


LEMMA HVLogEP ==
  ASSUME HTypeOK, HIBEP, HIBEH, NEW e \in electionHistory, NEW n \in Nat
  PROVE  HEP(HVLog(e, n))
  <1> USE SMTT("r20")
  <1>0. /\ e \in HHistSet /\ HEP(e.entries)
        /\ \A k \in 1..Len(e.entries) : e.entries[k].term < e.term
    BY DEF HTypeOK, HIBEP, HAllLogs, HIBEH
  <1>4. Len(e.entries) \in Nat
    BY <1>0 DEF HHistSet
  <1>1. /\ HVLog(e, n) \in Seq(HEntSet) /\ Len(HVLog(e, n)) = n
        /\ \A k \in 1..n : HVLog(e, n)[k] = HVE(e, k)
    BY <1>0, HVLogFacts
  <1> SUFFICES ASSUME NEW q \in 1..n PROVE HEPAt(HVLog(e, n), q)
    BY <1>1 DEF HEP
  <1>2. CASE q <= Len(e.entries)
    <2>1. PICK e2 \in electionHistory :
             /\ e2.term = e.entries[q].term
             /\ Len(e2.entries) < q
             /\ \A k \in 1..q : e.entries[k] = HVE(e2, k)
      BY <1>0, <1>2 DEF HEP, HEPAt
    <2>2. \A k \in 1..q : HVLog(e, n)[k] = e.entries[k]
      <3> SUFFICES ASSUME NEW k \in 1..q PROVE HVLog(e, n)[k] = e.entries[k]
        OBVIOUS
      <3>1. k \in 1..n /\ k <= Len(e.entries) /\ k \in Nat /\ k >= 1
        BY <1>2, <1>4
      <3>2. HVE(e, k) = e.entries[k]
        BY <1>0, <3>1, HVEFacts
      <3> QED BY <1>1, <3>1, <3>2
    <2> QED BY <2>1, <2>2 DEF HEPAt
  <1>3. CASE q > Len(e.entries)
    <2>1. HVLog(e, n)[q] = HEnt(e.term) /\ HEnt(e.term).term = e.term
      BY <1>0, <1>1, <1>3, HVEFacts
    <2> QED BY <1>1, <1>3, <2>1 DEF HEPAt
  <1> QED BY <1>2, <1>3, <1>4

LEMMA HLM ==
  ASSUME HUniqEH, NEW L1, NEW L2, NEW n, HEPAt(L1, n), HEPAt(L2, n), L1[n].term = L2[n].term
  PROVE  \A k \in 1..n : L1[k] = L2[k]
  <1> USE SMTT("r20")
  <1>1. PICK e1 \in electionHistory : e1.term = L1[n].term /\ \A k \in 1..n : L1[k] = HVE(e1, k)
    BY DEF HEPAt
  <1>2. PICK e2 \in electionHistory : e2.term = L2[n].term /\ \A k \in 1..n : L2[k] = HVE(e2, k)
    BY DEF HEPAt
  <1>3. e1 = e2
    BY <1>1, <1>2 DEF HUniqEH
  <1> QED BY <1>1, <1>2, <1>3

LEMMA HVL2 ==
  ASSUME HTypeOK, HIBEP, HIBEH, HUniqEH,
         NEW L, HEP(L), NEW k \in Nat, 1 <= k, k <= Len(L), NEW e \in electionHistory,
         L[k].term = HVE(e, k).term
  PROVE  \A q \in 1..k : L[q] = HVE(e, q)
  <1> USE SMTT("r20")
  <1>0. e \in HHistSet
    BY DEF HTypeOK
  <1>1. /\ HEP(HVLog(e, k)) /\ Len(HVLog(e, k)) = k
        /\ \A q \in 1..k : HVLog(e, k)[q] = HVE(e, q)
    BY <1>0, HVLogEP, HVLogFacts
  <1>2. HEPAt(L, k) /\ HEPAt(HVLog(e, k), k)
    BY <1>1 DEF HEP
  <1>3. L[k].term = HVLog(e, k)[k].term
    BY <1>1
  <1>4. \A q \in 1..k : L[q] = HVLog(e, k)[q]
    BY <1>2, <1>3, HLM
  <1> QED BY <1>1, <1>4



LEMMA HNoRecTerm ==
  ASSUME HQI, HInvA, NEW i \in Server, state[i] = Candidate,
         votesGranted[i] \in Quorum(InitServer)
  PROVE  \A e \in electionHistory : e.term # currentTerm[i]
  <1> USE SMTT("r20")
  <1>0. HTypeOK /\ HIElec
    BY DEF HInvA
  <1> USE <1>0
  <1>1. votesGranted[i] \subseteq HPV(i, currentTerm[i])
    BY InitServerSubset DEF HPV, HVoteRec, HVoteVG, HTypeOK
  <1> SUFFICES ASSUME NEW e \in electionHistory, e.term = currentTerm[i] PROVE FALSE
    OBVIOUS
  <1>2. HIElecRec(e) /\ e \in HHistSet
    BY DEF HIElec, HTypeOK
  <1>3. CASE e.server = i
    BY <1>2, <1>3 DEF HIElecRec, HTypeOK
  <1>4. CASE e.server # i
    <2>1. ~ \E Q \in Quorum(InitServer) : Q \subseteq HPV(i, e.term)
      BY <1>2, <1>4 DEF HIElecRec, HHistSet
    <2> QED BY <2>1, <1>1
  <1> QED BY <1>3, <1>4

LEMMA HInitB == Init /\ HInvA => HInvB
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME Init, HInvA PROVE HInvB
    OBVIOUS
  <1> USE DEF Init, ProtocolInit, InitMessageVars, InitServerVars, InitCandidateVars,
              InitLeaderVars, InitLogVars, InitConfigVars, InitDurableState
  <1>1. \A L \in HAllLogs : L = << >>
    BY DEF HAllLogs
  <1>2. HIBEP
    BY <1>1 DEF HIBEP, HEP
  <1>3. HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader
    BY DistinctRoles DEF HIBEH, HIBTerm, HIBCand, HIBLeader
  <1>4. HIBMsg /\ HIBMax
    BY DistinctRoles DEF HIBMsg, HIBMax, EmptyBag, SetToBag
  <1> QED BY <1>2, <1>3, <1>4 DEF HInvB


LEMMA HDomWith == \A mm, bg : DOMAIN WithMessage(mm, bg) = DOMAIN bg \cup {mm}
  BY SMTT("r20") DEF WithMessage, (+), SetToBag


(***************************************************************************)
(* Frame lemma for Phase B: logs, durable state and history unchanged.     *)
(***************************************************************************)

(***************************************************************************)
(* Phase B: individual actions                                             *)
(***************************************************************************)














LEMMA HNextB ==
  ASSUME HLib, HInvA, HInvB, [Next]_vars
  PROVE  HInvB'
  <1> USE SMTT("r20")
  <1>q53.
    ASSUME electionHistory \subseteq electionHistory'
    PROVE  /\ \A L : HEP(L) => HEP(L)'
           /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
    BY <1>q53, SMTT("r20") DEF HEPAt, HEP, HAEShaped
  <1>q52.
    ASSUME HInvB, HTypeOK,
           UNCHANGED <<log, durableState, electionHistory>>,
           \A s \in Server : currentTerm'[s] \in Nat /\ currentTerm'[s] >= currentTerm[s],
           \A s \in Server : state'[s] = Candidate =>
              \/ state[s] = Candidate /\ currentTerm'[s] = currentTerm[s]
              \/ currentTerm'[s] > currentTerm[s],
           \A s \in Server : state'[s] = Leader =>
              state[s] = Leader /\ currentTerm'[s] = currentTerm[s],
           \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
              \/ mm \in DOMAIN messages \cup DOMAIN pendingMessages
              \/ mm.mtype # AppendEntriesRequest
              \/ /\ HAEShaped(mm)'
                 /\ \A s \in Server : (state'[s] = Leader /\ mm.mterm = currentTerm'[s]) =>
                       mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
    PROVE  HInvB'
    <2> USE <1>q52
    <2>0. HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DEF HInvB
    <2> USE <2>0
    <2>1. /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
      BY <1>q53
    <2>2. HAllLogs' = HAllLogs
      BY DEF HAllLogs
    <2>3. HIBEP' /\ HIBEH'
      BY <2>1, <2>2 DEF HIBEP, HIBEH
    <2>4. \A s \in Server : \A k \in 1..Len(log[s]) : log[s][k].term \in Nat
      BY HEntSetTerm DEF HTypeOK
    <2>5. HIBTerm' /\ HIBCand'
      BY <2>4 DEF HIBTerm, HIBCand, HTypeOK
    <2>6. HIBLeader' /\ HIBMsg'
      BY <2>1 DEF HIBLeader, HIBMsg
    <2>7. HIBMax'
      BY <2>2 DEF HIBMax
    <2> QED BY <2>3, <2>5, <2>6, <2>7 DEF HInvB
  <1>q51.
    ASSUME HTypeOK, HIBEP, HIBEH, NEW e \in electionHistory, NEW L, NEW n \in Nat,
           \A k \in 1..n : L[k] = HVE(e, k)
    PROVE  \A q \in 1..n : HEPAt(L, q)
    <2> USE <1>q51
    <2>1. /\ HEP(HVLog(e, n)) /\ Len(HVLog(e, n)) = n
          /\ \A k \in 1..n : HVLog(e, n)[k] = HVE(e, k)
      BY HVLogEP, HVLogFacts DEF HTypeOK
    <2> SUFFICES ASSUME NEW q \in 1..n PROVE HEPAt(L, q)
      OBVIOUS
    <2>2. HEPAt(HVLog(e, n), q)
      BY <2>1 DEF HEP
    <2> QED BY <2>1, <2>2 DEF HEPAt
  <1>q50.
    ASSUME HLib, HInvA, HInvB, NEW m \in DOMAIN messages, Receive(m), RecordEvents
    PROVE  HInvB'
    <2>q49.
      ASSUME HLib, HInvA, HInvB, NEW q \in DOMAIN messages, NEW i, NEW j,
             i = q.mdest, j = q.msource, q.mtype = AppendEntriesRequest,
             HandleAppendEntriesRequest(i, j, q), RecordEvents
      PROVE  HInvB'
      <3>q48.
        ASSUME HInvA, HInvB, NEW u \in DOMAIN messages, NEW w \in Server,
               u.mtype = AppendEntriesRequest, u.mterm = currentTerm[w], state[w] = Follower,
               HAELogOk(w, u),
               NoConflictAppendEntriesRequest(w, u.mprevLogIndex + 1, u),
               UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>,
               RecordEvents
        PROVE  HInvB'
        <4>q35.
          ASSUME NEW e \in HHistSet, NEW n \in Nat, NEW t, NEW bound \in Nat,
                 \A k \in 1..Len(e.entries) : e.entries[k].term = t => k <= bound,
                 e.term = t => n <= bound
          PROVE  \A k \in 1..n : HVE(e, k).term = t => k <= bound
          <5> USE <4>q35
          <5> SUFFICES ASSUME NEW k \in 1..n, HVE(e, k).term = t PROVE k <= bound
            OBVIOUS
          <5>0. Len(e.entries) \in Nat /\ k \in Nat /\ k >= 1
            BY DEF HHistSet
          <5> USE <5>0
          <5>1. CASE k <= Len(e.entries)
            BY <5>1, HVEFacts
          <5>2. CASE k > Len(e.entries)
            BY <5>2, HVEFacts
          <5> QED BY <5>1, <5>2
        <4> USE <3>q48
        <4>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
              /\ HUniqEH
          BY HUniqFromA DEF HInvA, HInvB
        <4> USE <4>0
        <4> DEFINE p == u.mprevLogIndex
                   ents == u.mentries
                   N == p + Len(ents)
                   st == Len(log[w]) - (p + 1) + 2
                   tl == SubSeq(ents, st, Len(ents))
                   nl == log[w] \o tl
        <4>1. /\ u \in HAEReq
              /\ HasNoConflict(w, p + 1, ents)
              /\ log' = [log EXCEPT ![w] = nl]
          BY ZenonT(60), HEffNoConflict
        <4> USE <4>1
        <4>2. UNCHANGED <<messages, pendingMessages, currentTerm, state, durableState>>
          BY HEffNoConflict
        <4> USE <4>2
        <4>3. electionHistory' = electionHistory
          BY HNoElec DEF HTypeOK
        <4> USE <4>3
        <4>4. PICK e \in electionHistory :
                 /\ e.term = u.mterm /\ e.server = u.msource
                 /\ \A k \in 1..Len(ents) : ents[k] = HVE(e, p + k)
                 /\ p >= 1 => u.mprevLogTerm = HVE(e, p).term
          BY DEF HIBMsg, HAEShaped
        <4>5. /\ p \in Nat /\ ents \in Seq(HEntSet) /\ Len(ents) \in Nat
              /\ log[w] \in Seq(HEntSet) /\ Len(log[w]) \in Nat /\ e \in HHistSet
              /\ p <= Len(log[w])
              /\ \A k \in 1..Len(ents) : p + k <= Len(log[w]) => log[w][p + k].term = ents[k].term
              /\ p >= 1 => log[w][p].term = u.mprevLogTerm
          BY DEF HTypeOK, HAEReq, HasNoConflict, HAELogOk
        <4>6. \A k \in 1..Len(log[w]) : k <= N => log[w][k] = HVE(e, k)
          <5>1. \A k \in 1..Len(log[w]) : (p < k /\ k <= N) => log[w][k] = HVE(e, k)
            <6> SUFFICES ASSUME NEW k \in 1..Len(log[w]), p < k, k <= N PROVE log[w][k] = HVE(e, k)
              OBVIOUS
            <6>1. k - p \in 1..Len(ents)
              BY <4>5
            <6>2. log[w][k].term = ents[k - p].term /\ ents[k - p] = HVE(e, k)
              BY <4>4, <4>5, <6>1
            <6>3. log[w][k] \in HEntSet /\ HVE(e, k) \in HEntSet
              BY <4>5, HVEFacts
            <6> QED BY <6>2, <6>3, HEntSetTerm
          <5>2. p >= 1 => \A k \in 1..p : log[w][k] = HVE(e, k)
            <6> SUFFICES ASSUME p >= 1 PROVE \A k \in 1..p : log[w][k] = HVE(e, k)
              OBVIOUS
            <6>1. HEP(log[w]) /\ log[w][p].term = HVE(e, p).term
              BY <4>4, <4>5 DEF HIBEP, HAllLogs
            <6> QED BY <4>5, <6>1, HVL2
          <5> QED BY <5>1, <5>2, <4>5
        <4>7. CASE N <= Len(log[w])
          <5>1. tl = << >>
            BY <4>5, <4>7, SubSeqEmpty
          <5>2. nl = log[w]
            BY <4>5, <5>1, ConcatEmptySeq
          <5>3. log' = log
            BY <5>2 DEF HTypeOK
          <5> QED BY <5>3, <1>q52 DEF HTypeOK
        <4>8. CASE N > Len(log[w])
          <5>1. /\ st \in Int /\ 1 <= st /\ st <= Len(ents)
            BY <4>5, <4>8
          <5>2. /\ tl \in Seq(HEntSet) /\ Len(tl) = Len(ents) - st + 1
                /\ \A k \in 1..Len(tl) : tl[k] = ents[st + k - 1]
            <6>1. \A k \in st..Len(ents) : ents[k] \in HEntSet
              BY <4>5, <5>1
            <6> QED BY <4>5, <5>1, <6>1, SubSeqProperties
          <5>3. /\ nl \in Seq(HEntSet) /\ Len(nl) = N
                /\ \A k \in 1..N : nl[k] = HVE(e, k)
            <6>1. /\ nl \in Seq(HEntSet) /\ Len(nl) = Len(log[w]) + Len(tl)
                  /\ \A k \in 1..Len(log[w]) + Len(tl) :
                        nl[k] = IF k <= Len(log[w]) THEN log[w][k] ELSE tl[k - Len(log[w])]
              BY <4>5, <5>2, ConcatProperties
            <6>2. Len(nl) = N
              BY <4>5, <5>1, <5>2, <6>1
            <6>3. \A k \in 1..N : k > Len(log[w]) => nl[k] = HVE(e, k)
              <7> SUFFICES ASSUME NEW k \in 1..N, k > Len(log[w]) PROVE nl[k] = HVE(e, k)
                OBVIOUS
              <7>1. nl[k] = tl[k - Len(log[w])] /\ k - Len(log[w]) \in 1..Len(tl)
                BY <4>5, <5>1, <5>2, <6>1, <6>2
              <7>2. tl[k - Len(log[w])] = ents[k - p] /\ k - p \in 1..Len(ents)
                BY <4>5, <5>1, <5>2, <7>1
              <7>3. ents[k - p] = HVE(e, p + (k - p))
                BY <4>4, <7>2
              <7>4. p + (k - p) = k
                BY <4>5
              <7> QED BY <7>1, <7>2, <7>3, <7>4
            <6>4. \A k \in 1..N : k <= Len(log[w]) => nl[k] = HVE(e, k)
              <7> SUFFICES ASSUME NEW k \in 1..N, k <= Len(log[w]) PROVE nl[k] = HVE(e, k)
                OBVIOUS
              <7>1. nl[k] = log[w][k]
                BY <4>5, <6>1, <6>2
              <7> QED BY <4>6, <7>1
            <6> QED BY <4>5, <6>1, <6>2, <6>3, <6>4
          <5>4. HEP(nl)
            BY <4>5, <5>3, <1>q51 DEF HEP
          <5>5. \A k \in 1..N : HVE(e, k).term <= currentTerm[w]
            <6>1. \A k \in 1..Len(e.entries) : e.entries[k].term < e.term
              BY DEF HIBEH
            <6> QED BY <4>4, <4>5, <6>1, HVETermLe
          <5>6. \A s \in Server : state[s] = Leader =>
                   \A k \in 1..N : HVE(e, k).term = currentTerm[s] => k <= Len(log[s])
            <6> SUFFICES ASSUME NEW s \in Server, state[s] = Leader
                         PROVE  \A k \in 1..N : HVE(e, k).term = currentTerm[s] => k <= Len(log[s])
              OBVIOUS
            <6>1. \A k \in 1..Len(e.entries) : e.entries[k].term = currentTerm[s] => k <= Len(log[s])
              <7>1. e.entries \in HAllLogs
                BY DEF HAllLogs
              <7> QED BY <7>1 DEF HIBMax
            <6>2. e.term = currentTerm[s] => N <= Len(log[s])
              BY <4>4 DEF HIBMax
            <6>3. N \in Nat /\ Len(log[s]) \in Nat /\ e \in HHistSet
              BY <4>5 DEF HTypeOK
            <6> QED BY <6>1, <6>2, <6>3, <4>q35
          <5>7. /\ \A L : HEP(L) => HEP(L)'
                /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
            BY <1>q53
          <5>8. HAllLogs' \subseteq HAllLogs \cup {nl}
            BY DEF HAllLogs, HTypeOK
          <5>9. HIBEP' /\ HIBEH' /\ HIBMsg'
            BY <5>4, <5>7, <5>8 DEF HIBEP, HIBEH, HIBMsg
          <5>10. HIBTerm'
            BY <5>3, <5>5 DEF HIBTerm, HTypeOK
          <5>11. HIBCand' /\ HIBLeader'
            BY DistinctRoles DEF HIBCand, HIBLeader, HTypeOK
          <5>12. HIBMax'
            <6> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
                         PROVE  /\ \A L \in HAllLogs' : \A n \in 1..Len(L) :
                                       L[n].term = currentTerm'[s] => n <= Len(log'[s])
                                /\ \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                                       (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm'[s]) =>
                                          mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
              BY DEF HIBMax
            <6>1. /\ state[s] = Leader /\ s # w /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
              BY DistinctRoles DEF HTypeOK
            <6>2. /\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log[s])
                  /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                        (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[s]) =>
                           mm.mprevLogIndex + Len(mm.mentries) <= Len(log[s])
              BY <6>1 DEF HIBMax
            <6>3. \A n \in 1..Len(nl) : nl[n].term = currentTerm[s] => n <= Len(log[s])
              BY <5>3, <5>6, <6>1
            <6> QED BY <5>8, <6>1, <6>2, <6>3
          <5> QED BY <5>9, <5>10, <5>11, <5>12 DEF HInvB
        <4> QED BY <4>5, <4>7, <4>8
      <3>q47.
        ASSUME HInvA, HInvB, NEW y \in Server, NEW x, state[y] = Follower,
               ConflictAppendEntriesRequest(y, x.mprevLogIndex + 1, x),
               UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>,
               RecordEvents
        PROVE  HInvB'
        <4>q34.
          ASSUME NEW L \in Seq(HEntSet), HEP(L), NEW z \in Int, z <= Len(L)
          PROVE  /\ SubSeq(L, 1, z) \in Seq(HEntSet)
                 /\ Len(SubSeq(L, 1, z)) = IF 1 <= z THEN z ELSE 0
                 /\ \A k \in 1..z : SubSeq(L, 1, z)[k] = L[k]
                 /\ HEP(SubSeq(L, 1, z))
          <5> USE <4>q34
          <5>1. /\ SubSeq(L, 1, z) \in Seq(HEntSet)
                /\ Len(SubSeq(L, 1, z)) = IF 1 <= z THEN z ELSE 0
                /\ \A k \in 1..z : SubSeq(L, 1, z)[k] = L[k]
            BY SubSeqProperties
          <5>2. HEP(SubSeq(L, 1, z))
            <6> SUFFICES ASSUME NEW n \in 1..Len(SubSeq(L, 1, z)) PROVE HEPAt(SubSeq(L, 1, z), n)
              BY DEF HEP
            <6>1. n \in 1..z /\ n \in 1..Len(L)
              BY <5>1
            <6>2. HEPAt(L, n)
              BY <6>1 DEF HEP
            <6> QED BY <5>1, <6>1, <6>2 DEF HEPAt
          <5> QED BY <5>1, <5>2
        <4> USE <3>q47
        <4>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
          BY DEF HInvA, HInvB
        <4> USE <4>0
        <4> DEFINE nl == SubSeq(log[y], 1, Len(log[y]) - 1)
        <4>1. /\ log' = [log EXCEPT ![y] = nl]
              /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, durableState>>
          BY HEffConflict
        <4> USE <4>1
        <4>2. electionHistory' = electionHistory
          BY HNoElec DEF HTypeOK
        <4> USE <4>2
        <4>3. /\ nl \in Seq(HEntSet) /\ HEP(nl)
              /\ Len(nl) <= Len(log[y])
              /\ \A k \in 1..Len(nl) : nl[k] = log[y][k]
          <5>1. log[y] \in Seq(HEntSet) /\ HEP(log[y])
            BY DEF HTypeOK, HIBEP, HAllLogs
          <5> QED BY <5>1, <4>q34
        <4>4. /\ \A L : HEP(L) => HEP(L)'
              /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
          BY <1>q53
        <4>5. HAllLogs' \subseteq HAllLogs \cup {nl}
          BY DEF HAllLogs, HTypeOK
        <4>6. HIBEP' /\ HIBEH' /\ HIBMsg'
          BY <4>3, <4>4, <4>5 DEF HIBEP, HIBEH, HIBMsg
        <4>7. HIBTerm' /\ HIBCand' /\ HIBLeader'
          BY <4>3, DistinctRoles
             DEF HIBTerm, HIBCand, HIBLeader, HTypeOK
        <4>8. HIBMax'
          <5> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
                       PROVE  /\ \A L \in HAllLogs' : \A n \in 1..Len(L) :
                                     L[n].term = currentTerm'[s] => n <= Len(log'[s])
                              /\ \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                                     (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm'[s]) =>
                                        mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
            BY DEF HIBMax
          <5>1. /\ state[s] = Leader /\ s # y /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
            BY DistinctRoles DEF HTypeOK
          <5>2. /\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log[s])
                /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                      (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[s]) =>
                         mm.mprevLogIndex + Len(mm.mentries) <= Len(log[s])
            BY <5>1 DEF HIBMax
          <5>3. \A n \in 1..Len(nl) : nl[n].term = currentTerm[s] => n <= Len(log[s])
            <6> SUFFICES ASSUME NEW n \in 1..Len(nl), nl[n].term = currentTerm[s]
                         PROVE  n <= Len(log[s])
              OBVIOUS
            <6>1. log[y] \in HAllLogs /\ Len(log[y]) \in Nat
              BY DEF HAllLogs, HTypeOK
            <6>2. n \in 1..Len(log[y]) /\ log[y][n].term = currentTerm[s]
              BY <4>3, <6>1
            <6> QED BY <5>2, <6>1, <6>2
          <5> QED BY <4>5, <5>1, <5>2, <5>3
        <4> QED BY <4>6, <4>7, <4>8 DEF HInvB
      <3> USE <2>q49
      <3>0. HTypeOK /\ HBagDiffOK /\ i \in Server
        BY HMsgFacts DEF HInvA, HLib
      <3> USE <3>0
      <3>1. /\ UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>
            /\ \/ RejectAppendEntriesRequest(i, j, q, HAELogOk(i, q))
               \/ ReturnToFollowerState(i, q)
               \/ /\ q.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, q)
                  /\ \/ AppendEntriesAlreadyDone(i, j, q.mprevLogIndex + 1, q)
                     \/ ConflictAppendEntriesRequest(i, q.mprevLogIndex + 1, q)
                     \/ NoConflictAppendEntriesRequest(i, q.mprevLogIndex + 1, q)
        BY HEffAEReqSplit
      <3> USE <3>1
      <3>2. CASE RejectAppendEntriesRequest(i, j, q, HAELogOk(i, q))
        <4>1. /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRejResp(i, j)}
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<currentTerm, state, log, durableState>>
          BY <3>2, HEffReject
        <4>2. electionHistory' = electionHistory /\ HRejResp(i, j).mtype = AppendEntriesResponse
          BY <4>1, HNoElec DEF HTypeOK, HRejResp
        <4> QED BY <4>1, <4>2, DistinctMessageTypes, <1>q52 DEF HTypeOK
      <3>3. CASE ReturnToFollowerState(i, q)
        <4>1. /\ state' = [state EXCEPT ![i] = Follower]
              /\ UNCHANGED <<messages, pendingMessages, currentTerm, log, durableState>>
          BY <3>3, HEffRTF
        <4>2. electionHistory' = electionHistory
          BY <4>1, DistinctRoles, HNoElec DEF HTypeOK
        <4> QED BY <4>1, <4>2, DistinctRoles, <1>q52 DEF HTypeOK
      <3>4. CASE AppendEntriesAlreadyDone(i, j, q.mprevLogIndex + 1, q)
        <4>1. /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HOkResp(i, j, q)}
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<currentTerm, state, log, durableState>>
          BY <3>4, HEffDone
        <4>2. electionHistory' = electionHistory /\ HOkResp(i, j, q).mtype = AppendEntriesResponse
          BY <4>1, HNoElec DEF HTypeOK, HOkResp
        <4> QED BY <4>1, <4>2, DistinctMessageTypes, <1>q52 DEF HTypeOK
      <3>5. CASE /\ q.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, q)
                 /\ ConflictAppendEntriesRequest(i, q.mprevLogIndex + 1, q)
        BY <3>5, <3>q47
      <3>6. CASE /\ q.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, q)
                 /\ NoConflictAppendEntriesRequest(i, q.mprevLogIndex + 1, q)
        BY <3>6, <3>q48
      <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6
    <2> USE <1>q50
    <2>0. HTypeOK /\ HBagDiffOK
      BY DEF HInvA, HLib
    <2> USE <2>0
    <2> DEFINE i == m.mdest
               j == m.msource
    <2>1. i \in Server /\ j \in Server
      BY HMsgFacts
    <2>2. CASE UpdateTerm(i, j, m)
      <3>1. /\ m.mterm \in Nat /\ m.mterm > currentTerm[i]
            /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
            /\ state' = [state EXCEPT ![i] = Follower]
            /\ UNCHANGED <<messages, pendingMessages, log, durableState>>
        BY <2>2, HEffUpdateTerm
      <3>2. electionHistory' = electionHistory
        BY <2>1, <3>1, DistinctRoles, HNoElec DEF HTypeOK
      <3> QED BY <2>1, <3>1, <3>2, DistinctRoles, <1>q52 DEF HTypeOK
    <2>3. CASE m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(i, j, m)
      <3>1. /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRVRespMsg(i, j, m)}
            /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<state, currentTerm, log, durableState>>
        BY <2>3, HEffHandleRVReq
      <3>2. electionHistory' = electionHistory /\ HRVRespMsg(i, j, m).mtype = RequestVoteResponse
        BY <3>1, HNoElec DEF HTypeOK, HRVRespMsg
      <3> QED BY <3>1, <3>2, DistinctMessageTypes, <1>q52 DEF HTypeOK
    <2>4. CASE DropStaleResponse(i, j, m)
      <3>1. /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, log, durableState>>
        BY <2>4, HEffDropStale
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q52 DEF HTypeOK
    <2>5. CASE m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(i, j, m)
      <3>1. /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, log, durableState>>
        BY <2>5, HEffHandleRVResp
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q52 DEF HTypeOK
    <2>6. CASE m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(i, j, m)
      BY <2>6, <2>q49
    <2>7. CASE m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(i, j, m)
      <3>1. /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, log, durableState>>
        BY <2>7, HEffHandleAEResp
      <3>2. electionHistory' = electionHistory
        BY <3>1, HNoElec DEF HTypeOK
      <3> QED BY <3>1, <3>2, <1>q52 DEF HTypeOK
    <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Receive, ReceiveDirect
  <1>q46.
    ASSUME HBagDiffOK, HInvA, HInvB, NEW i \in Server, Ready(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q46
    <2>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DEF HInvA, HInvB
    <2> USE <2>0
    <2> DEFINE rec == [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i],
                       log |-> Len(log[i]), logEntries |-> log[i],
                       commitIndex |-> commitIndex[i], config |-> config[i]]
    <2>1. /\ durableState' = [durableState EXCEPT ![i] = rec]
          /\ DOMAIN messages' = DOMAIN messages \cup {m \in DOMAIN pendingMessages : m.msource = i}
          /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
          /\ UNCHANGED <<currentTerm, state, log>>
      BY HEffReady
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2> USE <2>2
    <2>3. /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
      BY <1>q53
    <2>4. /\ HAllLogs' \subseteq HAllLogs
          /\ DOMAIN messages' \cup DOMAIN pendingMessages' =
               DOMAIN messages \cup DOMAIN pendingMessages
      BY DEF HAllLogs, HTypeOK
    <2>5. HIBEP' /\ HIBEH' /\ HIBMsg'
      BY <2>3, <2>4 DEF HIBEP, HIBEH, HIBMsg
    <2>6. HIBTerm'
      BY DEF HIBTerm, HTypeOK
    <2>7. HIBCand' /\ HIBLeader' /\ HIBMax'
      BY <2>4 DEF HIBCand, HIBLeader, HIBMax
    <2> QED BY <2>5, <2>6, <2>7 DEF HInvB
  <1>q45.
    ASSUME HBagDiffOK, HInvA, HInvB, NEW i \in Server, Restart(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q45
    <2>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DEF HInvA, HInvB
    <2> USE <2>0
    <2>1. /\ state' = [state EXCEPT ![i] = Follower]
          /\ DOMAIN pendingMessages' = {m \in DOMAIN pendingMessages : m.msource # i}
          /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
          /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
          /\ UNCHANGED <<messages, durableState>>
      BY HEffRestart
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY DistinctRoles, HNoElec DEF HTypeOK
    <2> USE <2>2
    <2>3. /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
      BY <1>q53
    <2>4. HAllLogs' \subseteq HAllLogs
      BY DEF HAllLogs, HTypeOK
    <2>5. HIBEP' /\ HIBEH' /\ HIBMsg'
      BY <2>3, <2>4 DEF HIBEP, HIBEH, HIBMsg
    <2>6. HIBTerm'
      BY DEF HIBTerm, HTypeOK
    <2>7. HIBCand' /\ HIBLeader' /\ HIBMax'
      BY <2>4, DistinctRoles
         DEF HIBCand, HIBLeader, HIBMax, HTypeOK
    <2> QED BY <2>5, <2>6, <2>7 DEF HInvB
  <1>q44.
    ASSUME HInvA, HInvB, NEW i \in Server, ClientRequest(i, 0), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q44
    <2>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DEF HInvA, HInvB
    <2> USE <2>0
    <2> DEFINE nl == Append(log[i], HEnt(currentTerm[i]))
    <2>1. /\ state[i] = Leader
          /\ log' = [log EXCEPT ![i] = nl]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, durableState>>
      BY HEffClientRequest
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2> USE <2>2
    <2>3. PICK e \in electionHistory : /\ e.server = i /\ e.term = currentTerm[i]
                                      /\ Len(e.entries) <= Len(log[i])
                                      /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(e, k)
      BY DEF HIBLeader
    <2>4. /\ nl \in Seq(HEntSet) /\ Len(nl) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : nl[k] = log[i][k]
          /\ nl[Len(log[i]) + 1] = HEnt(currentTerm[i])
          /\ HEnt(currentTerm[i]).term = currentTerm[i]
      BY HEntFacts, AppendProperties DEF HTypeOK
    <2>5. \A k \in 1..Len(nl) : nl[k] = HVE(e, k)
      <3> SUFFICES ASSUME NEW k \in 1..Len(nl) PROVE nl[k] = HVE(e, k)
        OBVIOUS
      <3>0. e \in HHistSet /\ Len(log[i]) \in Nat
        BY DEF HTypeOK
      <3>3. Len(e.entries) \in Nat
        BY <3>0 DEF HHistSet
      <3>1. CASE k <= Len(log[i])
        BY <2>3, <2>4, <3>0, <3>1
      <3>2. CASE k = Len(log[i]) + 1
        BY <2>3, <2>4, <3>0, <3>2, <3>3, HVEFacts
      <3> QED BY <2>4, <3>0, <3>1, <3>2
    <2>6. HEP(nl)
      BY <2>4, <2>5, <1>q51 DEF HEP, HTypeOK
    <2>7. /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
      BY <1>q53
    <2>8. HAllLogs' \subseteq HAllLogs \cup {nl}
      BY DEF HAllLogs, HTypeOK
    <2> USE <2>8
    <2>9. HIBEP' /\ HIBEH' /\ HIBMsg'
      BY <2>6, <2>7 DEF HIBEP, HIBEH, HIBMsg
    <2>10. HIBTerm'
      BY <2>4 DEF HIBTerm, HTypeOK
    <2>11. HIBCand'
      <3> SUFFICES ASSUME NEW s \in Server, state'[s] = Candidate
                   PROVE  \A k \in 1..Len(log'[s]) : log'[s][k].term < currentTerm'[s]
        BY DEF HIBCand
      <3>1. s # i /\ state[s] = Candidate
        BY DistinctRoles
      <3>2. log'[s] = log[s]
        BY <3>1 DEF HTypeOK
      <3> QED BY <3>1, <3>2 DEF HIBCand
    <2>13. HIBLeader'
      <3> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
                   PROVE  \E e2 \in electionHistory' :
                             /\ e2.server = s /\ e2.term = currentTerm'[s]
                             /\ Len(e2.entries) <= Len(log'[s])
                             /\ \A k \in 1..Len(log'[s]) : log'[s][k] = HVE(e2, k)
        BY DEF HIBLeader
      <3>1. CASE s = i
        <4>1. log'[s] = nl /\ Len(log[i]) \in Nat
          BY <3>1 DEF HTypeOK
        <4>2. e \in electionHistory' /\ e.server = s /\ e.term = currentTerm'[s]
          BY <2>3, <3>1
        <4>3. Len(e.entries) <= Len(log'[s])
          <5>1. e \in HHistSet
            BY DEF HTypeOK
          <5>2. Len(e.entries) \in Nat
            BY <5>1 DEF HHistSet
          <5> QED BY <2>3, <2>4, <4>1, <5>2
        <4>4. \A k \in 1..Len(log'[s]) : log'[s][k] = HVE(e, k)
          BY <2>5, <4>1
        <4> QED BY <4>2, <4>3, <4>4
      <3>2. CASE s # i
        <4>1. log'[s] = log[s] /\ state[s] = Leader
          BY <3>2 DEF HTypeOK
        <4> QED BY <4>1 DEF HIBLeader
      <3> QED BY <3>1, <3>2
    <2>12. HIBMax'
      <3> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
                   PROVE  /\ \A L \in HAllLogs' : \A n \in 1..Len(L) :
                                 L[n].term = currentTerm'[s] => n <= Len(log'[s])
                          /\ \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                                 (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm'[s]) =>
                                    mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
        BY DEF HIBMax
      <3>1. /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s]
            /\ \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term = currentTerm[s] => n <= Len(log[s])
            /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                  (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[s]) =>
                     mm.mprevLogIndex + Len(mm.mentries) <= Len(log[s])
        BY DEF HIBMax
      <3>2. CASE s = i
        <4>1. log'[s] = nl /\ currentTerm'[s] = currentTerm[s] /\ Len(log[i]) \in Nat
          BY <3>2 DEF HTypeOK
        <4>2. \A L \in HAllLogs' : \A n \in 1..Len(L) :
                 L[n].term = currentTerm'[s] => n <= Len(log'[s])
          <5> SUFFICES ASSUME NEW L \in HAllLogs', NEW n \in 1..Len(L),
                              L[n].term = currentTerm'[s]
                       PROVE  n <= Len(log'[s])
            OBVIOUS
          <5>1. CASE L = nl
            BY <2>4, <4>1, <5>1
          <5>2. CASE L \in HAllLogs
            BY <2>4, <3>1, <3>2, <4>1, <5>2
          <5> QED BY <5>1, <5>2
        <4>3. \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                 (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm'[s]) =>
                    mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
          <5> SUFFICES ASSUME NEW mm \in DOMAIN messages' \cup DOMAIN pendingMessages',
                              mm.mtype = AppendEntriesRequest, mm.mterm = currentTerm'[s]
                       PROVE  mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
            OBVIOUS
          <5>1. mm \in DOMAIN messages \cup DOMAIN pendingMessages
            OBVIOUS
          <5>2. mm \in HAEReq
            BY <5>1, HMsgTypes DEF HTypeOK, HBagOK
          <5>3. mm.mprevLogIndex + Len(mm.mentries) \in Nat
            BY <5>2 DEF HAEReq
          <5> QED BY <2>4, <3>1, <3>2, <4>1, <5>1, <5>3
        <4> QED BY <4>2, <4>3
      <3>3. CASE s # i
        <4>1. currentTerm[s] # currentTerm[i] /\ log'[s] = log[s]
          BY <3>1, <3>3, HMTLFromA DEF HTypeOK
        <4>2. \A n \in 1..Len(nl) : nl[n].term = currentTerm[s] => n <= Len(log[s])
          <5> SUFFICES ASSUME NEW n \in 1..Len(nl), nl[n].term = currentTerm[s]
                       PROVE  n <= Len(log[s])
            OBVIOUS
          <5>1. log[i] \in HAllLogs /\ Len(log[i]) \in Nat
            BY DEF HAllLogs, HTypeOK
          <5>2. n # Len(log[i]) + 1
            BY <2>4, <4>1
          <5>3. n \in 1..Len(log[i]) /\ log[i][n].term = currentTerm[s]
            BY <2>4, <5>1, <5>2
          <5> QED BY <3>1, <5>1, <5>3
        <4> QED BY <3>1, <4>1, <4>2
      <3> QED BY <3>2, <3>3
    <2> QED BY <2>9, <2>10, <2>11, <2>12, <2>13 DEF HInvB
  <1>q43.
    ASSUME HQI, HInvA, HInvB, NEW i \in Server, BecomeLeader(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q43
    <2>0. HTypeOK /\ HIBEP /\ HIBEH /\ HIBTerm /\ HIBCand /\ HIBLeader /\ HIBMsg /\ HIBMax
      BY DEF HInvA, HInvB
    <2> USE <2>0
    <2> DEFINE ne == [server |-> i, term |-> currentTerm[i], entries |-> log[i]]
    <2>1. /\ state[i] = Candidate
          /\ votesGranted[i] \in Quorum(InitServer)
          /\ state' = [state EXCEPT ![i] = Leader]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, log, durableState>>
          /\ electionHistory' = electionHistory \cup {ne}
      BY HEffBecomeLeader
    <2> USE <2>1
    <2>2. \A e \in electionHistory : e.term # currentTerm[i]
      BY HNoRecTerm
    <2>3. /\ \A L : HEP(L) => HEP(L)'
          /\ \A mm : HAEShaped(mm) => HAEShaped(mm)'
      BY <1>q53
    <2>4. HAllLogs' = HAllLogs
      <3>1. log[i] \in HAllLogs
        BY DEF HAllLogs
      <3> QED BY <3>1 DEF HAllLogs
    <2>5. HIBEP' /\ HIBEH'
      BY <2>3, <2>4 DEF HIBEP, HIBEH, HIBCand
    <2>6. HIBTerm' /\ HIBCand' /\ HIBMsg'
      BY <2>3, DistinctRoles DEF HIBTerm, HIBCand, HIBMsg, HTypeOK
    <2>7. HIBLeader'
      <3>1. /\ ne \in electionHistory' /\ ne.server = i /\ ne.term = currentTerm[i]
            /\ Len(ne.entries) <= Len(log[i])
            /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(ne, k)
        BY DEF HVE, HTypeOK
      <3> QED BY <3>1 DEF HIBLeader, HTypeOK
    <2>8. HIBMax'
      <3>1. \A L \in HAllLogs : \A n \in 1..Len(L) : L[n].term # currentTerm[i]
        <4> SUFFICES ASSUME NEW L \in HAllLogs, NEW n \in 1..Len(L), L[n].term = currentTerm[i]
                     PROVE  FALSE
          OBVIOUS
        <4>1. HEPAt(L, n)
          BY DEF HIBEP, HEP
        <4> QED BY <4>1, <2>2 DEF HEPAt
      <3>2. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                mm.mtype = AppendEntriesRequest => mm.mterm # currentTerm[i]
        BY <2>2 DEF HIBMsg, HAEShaped
      <3> QED BY <3>1, <3>2, <2>4 DEF HIBMax, HTypeOK
    <2> QED BY <2>5, <2>6, <2>7, <2>8 DEF HInvB
  <1>q42.
    ASSUME HInvA, HInvB, NEW subtype, NEW i \in Server, NEW j \in Server, NEW range,
           HRangeOK(subtype, i, range), AppendEntriesInRangeToPeer(subtype, i, j, range),
           RecordEvents
    PROVE  HInvB'
    <2>q36.
      ASSUME HTypeOK, NEW zaaaaaa, NEW z \in Server, NEW y, NEW zaaaa,
             HRangeOK(zaaaaaa, z, zaaaa)
      PROVE  /\ HAEMsg(zaaaaaa, z, y, zaaaa).mtype = AppendEntriesRequest
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).mterm = currentTerm[z]
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).msource = z
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex = zaaaa[1] - 1
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex \in Nat
             /\ Len(HAEMsg(zaaaaaa, z, y, zaaaa).mentries) \in Nat
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex
                  + Len(HAEMsg(zaaaaaa, z, y, zaaaa).mentries) <= Len(log[z])
             /\ \A k \in 1..Len(HAEMsg(zaaaaaa, z, y, zaaaa).mentries) :
                   HAEMsg(zaaaaaa, z, y, zaaaa).mentries[k] =
                      log[z][HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex + k]
             /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex >= 1 =>
                   HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogTerm =
                      log[z][HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex].term
      <3> USE <2>q36
      <3> DEFINE b == zaaaa[1]
                 le == Min({Len(log[z]), zaaaa[2] - 1})
                 ents == SubSeq(log[z], b, le)
      <3>1. /\ b \in Nat /\ 1 <= b /\ b <= Len(log[z]) + 1 /\ zaaaa[2] \in Nat
            /\ log[z] \in Seq(HEntSet) /\ Len(log[z]) \in Nat
        BY DEF HRangeOK, HTypeOK
      <3> USE <3>1
      <3>2. le \in Int /\ le <= Len(log[z])
        BY HMin2
      <3> USE <3>2
      <3>3. \A k \in b..le : log[z][k] \in HEntSet
        OBVIOUS
      <3>4. /\ Len(ents) = IF b <= le THEN le - b + 1 ELSE 0
            /\ \A k \in 1..le - b + 1 : ents[k] = log[z][b + k - 1]
        BY <3>3, SubSeqProperties
      <3>5. /\ HAEMsg(zaaaaaa, z, y, zaaaa).mentries = ents
            /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogIndex = b - 1
            /\ HAEMsg(zaaaaaa, z, y, zaaaa).mprevLogTerm =
                  IF b - 1 > 0 /\ b - 1 <= Len(log[z]) THEN log[z][b - 1].term ELSE 0
            /\ HAEMsg(zaaaaaa, z, y, zaaaa).mtype = AppendEntriesRequest
            /\ HAEMsg(zaaaaaa, z, y, zaaaa).mterm = currentTerm[z]
            /\ HAEMsg(zaaaaaa, z, y, zaaaa).msource = z
        BY DEF HAEMsg
      <3> QED BY <3>4, <3>5
    <2> USE <1>q42
    <2>0. HTypeOK /\ HIRole /\ HIBLeader
      BY DEF HInvA, HInvB
    <2> USE <2>0
    <2> DEFINE nm == HAEMsg(subtype, i, j, range)
    <2>1. /\ state[i] = Leader
          /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm}
          /\ UNCHANGED <<messages, currentTerm, state, log, durableState>>
      BY HEffAE
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY HNoElec DEF HTypeOK
    <2>3. /\ nm.mtype = AppendEntriesRequest /\ nm.mterm = currentTerm[i] /\ nm.msource = i
          /\ nm.mprevLogIndex \in Nat /\ Len(nm.mentries) \in Nat
          /\ nm.mprevLogIndex + Len(nm.mentries) <= Len(log[i])
          /\ \A k \in 1..Len(nm.mentries) : nm.mentries[k] = log[i][nm.mprevLogIndex + k]
          /\ nm.mprevLogIndex >= 1 => nm.mprevLogTerm = log[i][nm.mprevLogIndex].term
      BY <2>q36
    <2>4. PICK e \in electionHistory : /\ e.server = i /\ e.term = currentTerm[i]
                                      /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(e, k)
      BY DEF HIBLeader
    <2>5. \A mm : mm = nm => HAEShaped(mm)'
      <3>0. Len(log[i]) \in Nat
        BY DEF HTypeOK
      <3>1. \A k \in 1..Len(nm.mentries) : nm.mentries[k] = HVE(e, nm.mprevLogIndex + k)
        <4> SUFFICES ASSUME NEW k \in 1..Len(nm.mentries)
                     PROVE  nm.mentries[k] = HVE(e, nm.mprevLogIndex + k)
          OBVIOUS
        <4>1. nm.mprevLogIndex + k \in 1..Len(log[i])
          BY <2>3, <3>0
        <4>2. nm.mentries[k] = log[i][nm.mprevLogIndex + k]
          BY <2>3
        <4> QED BY <2>4, <4>1, <4>2
      <3>2. nm.mprevLogIndex >= 1 => nm.mprevLogTerm = HVE(e, nm.mprevLogIndex).term
        BY <2>3, <2>4, <3>0
      <3>3. HAEShaped(nm)
        BY <2>3, <2>4, <3>1, <3>2 DEF HAEShaped
      <3>4. \A mm : HAEShaped(mm) => HAEShaped(mm)'
        BY <2>2, <1>q53
      <3> QED BY <3>3, <3>4
    <2>6. \A s \in Server : (state[s] = Leader /\ currentTerm[s] = currentTerm[i]) => s = i
      BY HMTLFromA
    <2>8. \A s \in Server : (state'[s] = Leader /\ nm.mterm = currentTerm'[s]) =>
             nm.mprevLogIndex + Len(nm.mentries) <= Len(log'[s])
      BY <2>3, <2>6
    <2>7. \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
            \/ mm \in DOMAIN messages \cup DOMAIN pendingMessages
            \/ mm.mtype # AppendEntriesRequest
            \/ /\ HAEShaped(mm)'
               /\ \A s \in Server : (state'[s] = Leader /\ mm.mterm = currentTerm'[s]) =>
                     mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
      <3> SUFFICES ASSUME NEW mm \in DOMAIN messages' \cup DOMAIN pendingMessages',
                          mm \notin DOMAIN messages \cup DOMAIN pendingMessages
                   PROVE  /\ HAEShaped(mm)'
                          /\ \A s \in Server : (state'[s] = Leader /\ mm.mterm = currentTerm'[s]) =>
                                mm.mprevLogIndex + Len(mm.mentries) <= Len(log'[s])
        OBVIOUS
      <3>1. mm = nm
        OBVIOUS
      <3> QED BY <3>1, <2>5, <2>8
    <2> QED BY <2>2, <2>7, <1>q52 DEF HTypeOK
  <1>q41.
    ASSUME HInvA, HInvB, NEW i \in Server, StepDownToFollower(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q41
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state' = [state EXCEPT ![i] = Follower]
          /\ UNCHANGED <<messages, pendingMessages, currentTerm, log, durableState>>
      BY HEffStepDown
    <2>2. electionHistory' = electionHistory
      BY <2>1, DistinctRoles, HNoElec DEF HTypeOK
    <2> QED BY <2>1, <2>2, DistinctRoles, <1>q52 DEF HTypeOK
  <1>q40.
    ASSUME HInvA, HInvB, NEW i \in Server, Timeout(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q40
    <2>0. HTypeOK
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ state' = [state EXCEPT ![i] = Candidate]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
          /\ UNCHANGED <<messages, pendingMessages, log, durableState>>
      BY HEffTimeout
    <2>2. electionHistory' = electionHistory
      BY <2>1, DistinctRoles, HNoElec DEF HTypeOK
    <2> QED BY <2>1, <2>2, DistinctRoles, <1>q52 DEF HTypeOK
  <1>q39.
    ASSUME HInvA, HInvB, NEW i \in Server, AppendEntriesToSelf(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q39
    <2>0. HTypeOK /\ HIRole
      BY DEF HInvA
    <2> USE <2>0
    <2>1. /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HSelfResp(i)}
          /\ UNCHANGED <<messages, currentTerm, state, log, durableState>>
      BY HEffSelf
    <2>2. electionHistory' = electionHistory /\ HSelfResp(i).mtype = AppendEntriesResponse
      BY <2>1, HNoElec DEF HTypeOK, HSelfResp
    <2> QED BY <2>1, <2>2, DistinctMessageTypes, <1>q52 DEF HTypeOK
  <1>q38.
    ASSUME HInvA, HInvB, NEW i \in Server, AdvanceCommitIndex(i), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q38
    <2>0. HTypeOK
      BY DEF HInvA
    <2>1. UNCHANGED <<messages, pendingMessages, currentTerm, state, log, durableState>>
      BY HEffAdvance
    <2>2. electionHistory' = electionHistory
      BY <2>0, <2>1, HNoElec DEF HTypeOK
    <2> QED BY <2>0, <2>1, <2>2, <1>q52 DEF HTypeOK
  <1>q37.
    ASSUME HInvA, HInvB, NEW i \in Server, NEW j \in Server, RequestVote(i, j), RecordEvents
    PROVE  HInvB'
    <2> USE <1>q37
    <2>0. HTypeOK
      BY DEF HInvA
    <2> DEFINE nm == IF i # j
                     THEN [mtype |-> RequestVoteRequest, mterm |-> currentTerm[i],
                           mlastLogTerm |-> LastTerm(log[i]), mlastLogIndex |-> Len(log[i]),
                           msource |-> i, mdest |-> j]
                     ELSE [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                           mvoteGranted |-> TRUE, msource |-> i, mdest |-> i]
    <2>1. /\ pendingMessages' = WithMessage(nm, pendingMessages)
          /\ UNCHANGED <<messages, currentTerm, state, log, durableState>>
      BY DEF RequestVote, Send, SendDirect, serverVars, candidateVars,
         leaderVars, logVars, configVars
    <2> USE <2>1
    <2>2. electionHistory' = electionHistory
      BY <2>0, HNoElec DEF HTypeOK
    <2>3. DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm}
          /\ nm.mtype # AppendEntriesRequest
      BY HDomWith, DistinctMessageTypes
    <2> QED BY <2>0, <2>2, <2>3, <1>q52 DEF HTypeOK
  <1>0. HTypeOK /\ HQI /\ HBagDiffOK
    BY DEF HInvA, HLib
  <1> USE <1>0
  <1>1. CASE UNCHANGED vars
    <2>1. UNCHANGED <<messages, pendingMessages, currentTerm, state, log, durableState,
                      electionHistory>>
      BY <1>1 DEF vars, protocolVars, messageVars, serverVars, candidateVars,
         leaderVars, logVars, configVars, historyVars
    <2> QED BY <2>1, <1>q52 DEF HTypeOK
  <1>2. CASE Next
    <2>1. RecordEvents
      BY <1>2 DEF Next
    <2>2. CASE \E i, j \in Server : RequestVote(i, j)
      BY <2>1, <2>2, <1>q37
    <2>3. CASE \E i \in Server : BecomeLeader(i)
      BY <2>1, <2>3, <1>q43
    <2>4. CASE \E i \in Server : ClientRequest(i, 0)
      BY <2>1, <2>4, <1>q44
    <2>5. CASE \E i \in Server : AdvanceCommitIndex(i)
      BY <2>1, <2>5, <1>q38
    <2>6. CASE \E i, j \in Server : \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                  AppendEntries(i, j, <<b, e>>)
      <3>1. PICK i \in Server, j \in Server :
                 \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
        BY <2>6
      <3>2. PICK b \in matchIndex[i][j]+1..Len(log[i])+1, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                 AppendEntries(i, j, <<b, e>>)
        BY <3>1
      <3>3. HRangeOK("app", i, <<b, e>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>2, <3>3, <1>q42 DEF AppendEntries
    <2>7. CASE \E i \in Server : AppendEntriesToSelf(i)
      BY <2>1, <2>7, <1>q39
    <2>8. CASE \E i, j \in Server : Heartbeat(i, j)
      <3>1. PICK i \in Server, j \in Server : Heartbeat(i, j)
        BY <2>8
      <3>2. HRangeOK("heartbeat", i, <<1, 1>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>1, <3>2, <1>q42 DEF Heartbeat
    <2>9. CASE \E i, j \in Server : \E index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
      <3>1. PICK i \in Server, j \in Server : \E index \in 1..commitIndex[i] :
                 SendSnapshot(i, j, index)
        BY <2>9
      <3>2. PICK index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
        BY <3>1
      <3>3. HRangeOK("snapshot", i, <<1, index + 1>>)
        BY DEF HRangeOK, HTypeOK, HSubtypes
      <3> QED BY <2>1, <3>2, <3>3, <1>q42 DEF SendSnapshot
    <2>10. CASE \E m \in DOMAIN messages : Receive(m)
      BY <2>1, <2>10, <1>q50
    <2>11. CASE \E i \in Server : Ready(i)
      BY <2>1, <2>11, <1>q46
    <2>12. CASE \E i \in Server : Timeout(i)
      BY <2>1, <2>12, <1>q40
    <2>13. CASE \E i \in Server : StepDownToFollower(i)
      BY <2>1, <2>13, <1>q41
    <2>14. CASE \E i \in Server : Restart(i)
      BY <2>1, <2>14, <1>q45
    <2>15. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DuplicateMessage(m)
      <3>1. PICK m \in DOMAIN messages : DuplicateMessage(m)
        BY <2>15
      <3>2. /\ DOMAIN messages' = DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, log, durableState>>
        BY <3>1, HEffDuplicate
      <3>3. electionHistory' = electionHistory
        BY <2>1, <3>2, HNoElec DEF HTypeOK
      <3> QED BY <3>2, <3>3, <1>q52 DEF HTypeOK
    <2>16. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DropMessage(m)
      <3>1. PICK m \in DOMAIN messages : DropMessage(m)
        BY <2>16
      <3>2. /\ DOMAIN messages' \subseteq DOMAIN messages
            /\ UNCHANGED <<pendingMessages, currentTerm, state, log, durableState>>
        BY <3>1, HEffDrop
      <3>3. electionHistory' = electionHistory
        BY <2>1, <3>2, HNoElec DEF HTypeOK
      <3> QED BY <3>2, <3>3, <1>q52 DEF HTypeOK
    <2> QED BY <1>2, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12,
               <2>13, <2>14, <2>15, <2>16
            DEF Next, ProtocolNext, NextAsync, ReplicationNext, NextCrash, NextUnreliable
  <1> QED BY <1>1, <1>2

LEMMA HSpecB == HLib => (Spec => [](HInvA /\ HInvB))
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME HLib PROVE Spec => [](HInvA /\ HInvB)
    BY SMTT("r10")
  <1>1. Init => HInvA /\ HInvB
    BY HInitA, HInitB
  <1>2. HInvA /\ HInvB /\ [Next]_vars => (HInvA /\ HInvB)'
    BY HNextA, HNextB
  <1> QED BY <1>1, <1>2, LS4T(60) DEF Spec

LEMMA HESafe ==
  ASSUME HMaxEx, HInvA, HInvB PROVE ElectionSafetyInv
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME NEW i \in Server, state[i] = Leader, NEW j \in Server
               PROVE  MaxOrZero({n \in DOMAIN log[i] : log[i][n].term = currentTerm[i]}) >=
                      MaxOrZero({n \in DOMAIN log[j] : log[j][n].term = currentTerm[i]})
    BY ZenonT(60) DEF ElectionSafetyInv
  <1>0. HTypeOK /\ HIBEP /\ HIBLeader /\ HIBMax /\ HUniqEH
    BY HUniqFromA DEF HInvA, HInvB
  <1> USE <1>0
  <1> DEFINE Si == {n \in DOMAIN log[i] : log[i][n].term = currentTerm[i]}
             Sj == {n \in DOMAIN log[j] : log[j][n].term = currentTerm[i]}
  <1>1. /\ log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet)
        /\ Len(log[i]) \in Nat /\ Len(log[j]) \in Nat
        /\ DOMAIN log[i] = 1..Len(log[i]) /\ DOMAIN log[j] = 1..Len(log[j])
    BY DEF HTypeOK
  <1> USE <1>1
  <1>2. Si \subseteq 1..Len(log[i]) /\ Sj \subseteq 1..Len(log[j])
    OBVIOUS
  <1> USE <1>2
  <1>3. MaxOrZero(Si) \in Nat /\ MaxOrZero(Sj) \in Nat
    BY DEF MaxOrZero, HMaxEx
  <1>4. CASE Sj = {}
    BY <1>3, <1>4 DEF MaxOrZero
  <1>5. CASE Sj # {}
    <2>1. PICK n0 \in Sj : TRUE
      BY <1>5
    <2>2. \A n \in Sj : n <= Len(log[i])
      <3>1. log[j] \in HAllLogs
        BY DEF HAllLogs
      <3> QED BY <3>1 DEF HIBMax
    <2>3. PICK e \in electionHistory : /\ e.server = i /\ e.term = currentTerm[i]
                                      /\ Len(e.entries) <= Len(log[i])
                                      /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(e, k)
      BY DEF HIBLeader
    <2>4. Len(e.entries) < n0
      <3>1. HEPAt(log[j], n0)
        BY DEF HIBEP, HEP, HAllLogs
      <3>2. PICK e2 \in electionHistory : e2.term = log[j][n0].term /\ Len(e2.entries) < n0
        BY <3>1 DEF HEPAt
      <3> QED BY <3>2, <2>3 DEF HUniqEH
    <2>5. Len(log[i]) \in Si
      BY <2>1, <2>2, <2>3, <2>4, HVEFacts DEF HTypeOK
    <2>6. MaxOrZero(Si) = Len(log[i])
      BY <2>5 DEF MaxOrZero, HMaxEx
    <2>7. MaxOrZero(Sj) <= Len(log[i])
      BY <1>5, <2>2 DEF MaxOrZero, HMaxEx
    <2> QED BY <2>6, <2>7
  <1> QED BY <1>4, <1>5


LEMMA HLMatch ==
  ASSUME HInvA, HInvB PROVE LogMatchingInv
  <1> USE SMTT("r20")
  <1>q54.
    ASSUME NEW L \in Seq(HEntSet), NEW n \in 1..Len(L)
    PROVE  /\ SubSeq(L, 1, n) \in Seq(HEntSet) /\ Len(SubSeq(L, 1, n)) = n
           /\ \A k \in 1..n : SubSeq(L, 1, n)[k] = L[k]
    <2> USE <1>q54
    <2>1. \A k \in 1..n : L[k] \in HEntSet
      OBVIOUS
    <2> QED BY <2>1, SubSeqProperties
  <1> SUFFICES ASSUME NEW i \in Server, NEW j \in Server,
                      NEW n \in (1..Len(log[i])) \cap (1..Len(log[j])),
                      log[i][n].term = log[j][n].term
               PROVE  SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
    BY DEF LogMatchingInv
  <1>0. HTypeOK /\ HIBEP /\ HUniqEH
    BY HUniqFromA DEF HInvA, HInvB
  <1> USE <1>0
  <1>1. HEPAt(log[i], n) /\ HEPAt(log[j], n)
    BY DEF HIBEP, HEP, HAllLogs
  <1>2. \A k \in 1..n : log[i][k] = log[j][k]
    BY <1>1, HLM
  <1>3. /\ SubSeq(log[i], 1, n) \in Seq(HEntSet) /\ Len(SubSeq(log[i], 1, n)) = n
        /\ \A k \in 1..n : SubSeq(log[i], 1, n)[k] = log[i][k]
        /\ SubSeq(log[j], 1, n) \in Seq(HEntSet) /\ Len(SubSeq(log[j], 1, n)) = n
        /\ \A k \in 1..n : SubSeq(log[j], 1, n)[k] = log[j][k]
    BY <1>q54 DEF HTypeOK
  <1> QED BY <1>2, <1>3

(***************************************************************************)
(* Phase D: commit and leader-completeness invariants                      *)
(***************************************************************************)
HCHSet == [server : Server, term : Nat, entries : Seq(HEntSet)]

\* A is a prefix of B
HPre(A, B) == Len(A) <= Len(B) /\ \A k \in 1..Len(A) : A[k] = B[k]

\* some election after et (and not after T) lacks the first n entries of et's log
HLack(et, n, T) == \E e2 \in electionHistory :
                      /\ et.term < e2.term /\ e2.term <= T
                      /\ ~HPre(HVLog(et, n), e2.entries)

\* Evidence that server v acknowledged the first n entries of the leader of term t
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

\* What evidence says about a log L of v whose term is T
HKP(L, T, t, n) == \A et \in electionHistory :
                      et.term = t => (HPre(HVLog(et, n), L) \/ HLack(et, n, T))

HIK == \A v \in Server, t \in Nat, n \in Nat : (HEv(v, t, n) /\ n >= 1) =>
          /\ t <= currentTerm[v]
          /\ \E e \in electionHistory : e.term = t
          /\ HKP(log[v], currentTerm[v], t, n)

HIKD == \A v \in Server, t \in Nat, n \in Nat : (HSentEv(v, t, n) /\ n >= 1) =>
          /\ t <= durableState[v].currentTerm
          /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)

\* Elections versus evidence of a quorum of voters
HELOK(e, v) == \A et \in electionHistory, n \in Nat :
                 (et.term < e.term /\ n > Len(et.entries) /\ HEv(v, et.term, n)) =>
                    (HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1))
HIEL == \A e \in electionHistory : \E Q \in Quorum(InitServer) : \A v \in Q :
           durableState[v].currentTerm >= e.term /\ HELOK(e, v)

\* Votes held by a candidate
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

\* Commit records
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

\* Durability of the leader's log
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

\* least element principle (proved at the end from NaturalsInduction)
HLeast == \A S \in SUBSET Nat : S # {} => \E mn \in S : \A k \in S : mn <= k

LEMMA HPreVLog ==
  ASSUME NEW e \in HHistSet, NEW n \in Nat, NEW L
  PROVE  HPre(HVLog(e, n), L) <=> (n <= Len(L) /\ \A k \in 1..n : L[k] = HVE(e, k))
  BY SMTT("r20"), HVLogFacts DEF HPre






\* Up-to-date comparison transfers a held prefix (used for votes)
LEMMA HConv ==
  ASSUME HTypeOK, HIBEP, HIBEH, HUniqEH,
         NEW L \in Seq(HEntSet), HEP(L), NEW L2 \in Seq(HEntSet), HEP(L2),
         NEW et \in electionHistory, NEW n \in Nat, n > Len(et.entries),
         HPre(HVLog(et, n), L2),
         \/ LastTerm(L) > LastTerm(L2)
         \/ LastTerm(L) = LastTerm(L2) /\ Len(L) >= Len(L2)
  PROVE  HPre(HVLog(et, n), L) \/ HLack(et, n, LastTerm(L))
  <1> USE SMTT("r20")
  <1>q58.
    ASSUME HTypeOK, HIBEH, NEW z \in Seq(HEntSet), HEP(z), NEW k \in 1..Len(z)
    PROVE  z[k].term <= LastTerm(z) /\ LastTerm(z) = z[Len(z)].term
    <2> USE <1>q58
    <2>1. Len(z) \in Nat /\ Len(z) >= 1 /\ z # << >>
      OBVIOUS
    <2>2. PICK e \in electionHistory :
             /\ e.term = z[Len(z)].term
             /\ Len(e.entries) < Len(z)
             /\ \A q \in 1..Len(z) : z[q] = HVE(e, q)
      BY <2>1 DEF HEP, HEPAt
    <2>3. e \in HHistSet /\ \A q \in 1..Len(e.entries) : e.entries[q].term < e.term
      BY DEF HTypeOK, HIBEH
    <2>4. HVE(e, k).term <= e.term
      BY <2>3, HVETermLe
    <2> QED BY <2>1, <2>2, <2>4 DEF LastTerm
  <1>0. /\ et \in HHistSet /\ Len(et.entries) \in Nat /\ et.term \in Nat
        /\ Len(L) \in Nat /\ Len(L2) \in Nat
        /\ LastTerm(L) \in Nat /\ LastTerm(L2) \in Nat
    BY HLastTermNat DEF HTypeOK, HHistSet
  <1> USE <1>0
  <1>1. n >= 1 /\ n <= Len(L2) /\ \A k \in 1..n : L2[k] = HVE(et, k)
    BY HPreVLog
  <1>2. HVE(et, n).term = et.term
    BY <1>1, HVEFacts
  <1>3. L2[n].term <= LastTerm(L2) /\ LastTerm(L2) = L2[Len(L2)].term
    BY <1>1, <1>q58
  <1>4. LastTerm(L2) >= et.term
    BY <1>1, <1>2, <1>3
  <1>5. Len(L) >= 1 /\ LastTerm(L) = L[Len(L)].term
    <2>1. L # << >>
      <3> SUFFICES ASSUME L = << >> PROVE FALSE
        OBVIOUS
      <3>1. Len(L) = 0 /\ LastTerm(L) = 0
        BY DEF LastTerm
      <3>2. ~(Len(L) >= Len(L2))
        BY <3>1, <1>1
      <3>3. LastTerm(L) > LastTerm(L2)
        BY <3>2
      <3> QED BY <3>1, <3>3, <1>4
    <2> QED BY <2>1 DEF LastTerm
  <1> USE <1>5
  <1>6. PICK eL \in electionHistory :
           /\ eL.term = L[Len(L)].term
           /\ Len(eL.entries) < Len(L)
           /\ \A q \in 1..Len(L) : L[q] = HVE(eL, q)
    BY DEF HEP, HEPAt
  <1>7. eL \in HHistSet /\ Len(eL.entries) \in Nat
    BY DEF HTypeOK, HHistSet
  <1> USE <1>7
  <1>8. CASE LastTerm(L) = LastTerm(L2) /\ Len(L) >= Len(L2)
    <2>1. PICK e2 \in electionHistory :
             /\ e2.term = L2[Len(L2)].term
             /\ \A q \in 1..Len(L2) : L2[q] = HVE(e2, q)
      BY <1>1 DEF HEP, HEPAt
    <2>2. e2 = eL
      <3>1. e2.term = eL.term
        BY <2>1, <1>6, <1>3, <1>8
      <3> QED BY <3>1 DEF HUniqEH
    <2>3. \A k \in 1..n : L[k] = HVE(et, k)
      BY <1>1, <1>6, <2>1, <2>2, <1>8
    <2>4. n <= Len(L)
      BY <1>1, <1>8
    <2>5. HPre(HVLog(et, n), L) <=> (n <= Len(L) /\ \A k \in 1..n : L[k] = HVE(et, k))
      BY HPreVLog
    <2> QED BY <2>3, <2>4, <2>5
  <1>9. CASE LastTerm(L) > LastTerm(L2)
    <2>0. eL.term \in Nat /\ eL.term = LastTerm(L)
      BY <1>6 DEF HHistSet
    <2>1. et.term < eL.term
      BY <1>4, <2>0, <1>9
    <2>2. CASE HPre(HVLog(et, n), eL.entries)
      <3>0. HPre(HVLog(et, n), eL.entries) <=>
              (n <= Len(eL.entries) /\ \A k \in 1..n : eL.entries[k] = HVE(et, k))
        BY HPreVLog
      <3>1. n <= Len(eL.entries) /\ \A k \in 1..n : eL.entries[k] = HVE(et, k)
        BY <2>2, <3>0
      <3>2. \A k \in 1..n : L[k] = HVE(et, k)
        <4> SUFFICES ASSUME NEW k \in 1..n PROVE L[k] = HVE(et, k)
          OBVIOUS
        <4>1. k <= Len(eL.entries) /\ k \in 1..Len(L) /\ k \in Nat /\ k >= 1
          BY <3>1, <1>6
        <4>2. HVE(eL, k) = eL.entries[k]
          <5>1. k <= Len(eL.entries) => HVE(eL, k) = eL.entries[k]
            BY <4>1, HVEFacts
          <5> QED BY <5>1, <4>1
        <4>3. L[k] = HVE(eL, k)
          BY <4>1, <1>6
        <4>4. eL.entries[k] = HVE(et, k)
          BY <4>1, <3>1
        <4> QED BY <4>2, <4>3, <4>4
      <3>3. n <= Len(L)
        BY <3>1, <1>6
      <3>4. HPre(HVLog(et, n), L) <=> (n <= Len(L) /\ \A k \in 1..n : L[k] = HVE(et, k))
        BY HPreVLog
      <3> QED BY <3>2, <3>3, <3>4
    <2>3. CASE ~HPre(HVLog(et, n), eL.entries)
      <3>1. eL.term <= LastTerm(L)
        BY <2>0
      <3> QED BY <2>1, <2>3, <3>1 DEF HLack
    <2> QED BY <2>2, <2>3
  <1> QED BY <1>8, <1>9

\* A commit record of an earlier or equal term agrees with the virtual log of a later election
LEMMA HCommitAgree ==
  ASSUME HICH, HIC2, HILC, HUniqEH, HTypeOK,
         NEW c \in commitHistory, NEW E \in electionHistory, c.term <= E.term
  PROVE  \A k \in 1..Len(c.entries) : c.entries[k] = HVE(E, k)
  <1> USE SMTT("r20")
  <1>0. c \in HCHSet /\ E \in HHistSet /\ Len(c.entries) \in Nat /\ Len(E.entries) \in Nat
    BY DEF HICH, HTypeOK, HCHSet, HHistSet
  <1> USE <1>0
  <1>1. CASE c.term < E.term
    <2>1. HPre(c.entries, E.entries)
      BY <1>1 DEF HILC
    <2> SUFFICES ASSUME NEW k \in 1..Len(c.entries) PROVE c.entries[k] = HVE(E, k)
      OBVIOUS
    <2>2. k <= Len(E.entries) /\ c.entries[k] = E.entries[k]
      BY <2>1 DEF HPre
    <2> QED BY <2>2, HVEFacts
  <1>2. CASE c.term = E.term
    <2>1. PICK e \in electionHistory :
             e.term = c.term /\ \A k \in 1..Len(c.entries) : c.entries[k] = HVE(e, k)
      BY DEF HIC2
    <2>2. e = E
      BY <2>1, <1>2 DEF HUniqEH
    <2> QED BY <2>1, <2>2
  <1> QED BY <1>1, <1>2

(***************************************************************************)
(* Phase D: frames                                                         *)
(***************************************************************************)
HInert(mm) == \/ mm.mtype = AppendEntriesResponse /\ mm.msuccess = FALSE
              \/ mm.mtype = RequestVoteResponse /\ mm.mvoteGranted = FALSE

\* messages that are neither AE requests nor successful AE responses
HNE(mm) == mm.mtype # AppendEntriesRequest /\ ~(mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE)

\* L is at least as up-to-date as L2
HUTD(L, L2) == \/ LastTerm(L) > LastTerm(L2)
               \/ LastTerm(L) = LastTerm(L2) /\ Len(L) >= Len(L2)

\* a vote of v for c that may be granted in the current state
HNewVote(v, c) == currentTerm[v] = currentTerm[c] /\ HUTD(log[c], log[v])

\* new elections (if any) are in terms without earlier elections
HFresh == \A et \in electionHistory' :
             et \in electionHistory \/ \A e \in electionHistory : e.term # et.term







\* A full commit record held by L2 is held by any log at least as up-to-date
LEMMA HFullConv ==
  ASSUME HTypeOK, HIBEP, HIBEH, HUniqEH, HICH, HIC2, HILC,
         NEW c \in commitHistory, HFull(c),
         NEW L \in Seq(HEntSet), HEP(L), NEW L2 \in Seq(HEntSet), HEP(L2),
         HPre(c.entries, L2), HUTD(L, L2)
  PROVE  HPre(c.entries, L)
  <1> USE SMTT("r20")
  <1>q63.
    ASSUME HTypeOK, HICH, HIC2, HIBEH, NEW y \in commitHistory, HFull(y)
    PROVE  \E E \in electionHistory :
              /\ E.term = y.term /\ Len(y.entries) > Len(E.entries)
              /\ \A k \in 1..Len(y.entries) : y.entries[k] = HVE(E, k)
              /\ \A z : HPre(y.entries, z) <=> HPre(HVLog(E, Len(y.entries)), z)
    <2> USE <1>q63
    <2>1. PICK E \in electionHistory :
             E.term = y.term /\ \A k \in 1..Len(y.entries) : y.entries[k] = HVE(E, k)
      BY DEF HIC2
    <2>2. /\ y.entries \in Seq(HEntSet) /\ Len(y.entries) \in Nat
          /\ E \in HHistSet /\ Len(E.entries) \in Nat
          /\ Len(y.entries) >= 1 /\ y.entries[Len(y.entries)].term = y.term
          /\ \A z : HPre(HVLog(E, Len(y.entries)), z) <=>
                      (Len(y.entries) <= Len(z) /\ \A k \in 1..Len(y.entries) : z[k] = HVE(E, k))
      BY HPreVLog DEF HICH, HCHSet, HTypeOK, HHistSet, HFull
    <2>3. Len(y.entries) > Len(E.entries)
      BY <2>1, <2>2, HVEFacts DEF HIBEH
    <2> QED BY <2>1, <2>2, <2>3 DEF HPre
  <1>1. PICK E \in electionHistory :
           /\ E.term = c.term /\ Len(c.entries) > Len(E.entries)
           /\ \A LL : HPre(c.entries, LL) <=> HPre(HVLog(E, Len(c.entries)), LL)
    BY <1>q63
  <1>2. HPre(HVLog(E, Len(c.entries)), L) \/ HLack(E, Len(c.entries), LastTerm(L))
    BY <1>1, HConv DEF HUTD, HICH, HCHSet
  <1> QED BY <1>1, <1>2 DEF HLack, HILC

(***************************************************************************)
(* Frame lemmas, one per conjunct (group) of HInvC                         *)
(***************************************************************************)










(***************************************************************************)
(* Phase D: simple actions                                                 *)
(***************************************************************************)







(***************************************************************************)
(* Phase D: candidate actions and message sends                            *)
(***************************************************************************)





(***************************************************************************)
(* Phase D: elections and commits                                          *)
(***************************************************************************)



(***************************************************************************)
(* Phase D: follower log updates, restarts and persistence                 *)
(***************************************************************************)





(***************************************************************************)
(* Phase D: the inductive step of HInvC                                    *)
(***************************************************************************)




LEMMA HSpecC == HLib => (Spec => [](HInvA /\ HInvB /\ HInvC))
  <1> USE SMTT("r20")
  <1>q99.
                  Init => HInvC
    <2> SUFFICES ASSUME Init PROVE HInvC
      OBVIOUS
    <2> USE DEF Init, ProtocolInit, InitMessageVars, InitServerVars, InitCandidateVars,
                InitLeaderVars, InitLogVars, InitConfigVars, InitDurableState
    <2>1. DOMAIN messages = {} /\ DOMAIN pendingMessages = {}
      BY DEF EmptyBag, SetToBag
    <2> USE <2>1
    <2>2. /\ \A v, t, n : ~HEv(v, t, n) /\ ~HSentEv(v, t, n)
          /\ \A v, c \in Server : ~HHolds(v, c)
      BY DistinctRoles DEF HEv, HSentEv, HMIEv, HHolds
    <2>3. HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov /\ HIQC
      BY <2>2 DEF HICH, HIK, HIKD, HIEL, HIVG, HIRQ, HIC2, HILC, HICov, HIQC
    <2>4. HIC4 /\ HIAEC /\ HIHb /\ HIAck /\ HIDL
      BY DistinctRoles DEF HIC4, HCommitOK, HIAEC, HIHb, HIAck, HIDL, HIDLAt
    <2> QED BY <2>3, <2>4 DEF HInvC
  <1>q98.
    ASSUME HLib, HInvA, HInvB, HInvC, HInvA', [Next]_vars
    PROVE  HInvC'
    <2>q97.
      ASSUME HMaxEx PROVE HLeast
      <3> USE <2>q97
      <3> SUFFICES ASSUME NEW S \in SUBSET Nat, S # {}
                   PROVE  \E mn \in S : \A k \in S : mn <= k
        BY DEF HLeast
      <3>1. PICK x \in S : TRUE
        OBVIOUS
      <3> DEFINE B == {kk \in S : kk <= x}
                 T == {x + 1 - kk : kk \in B}
      <3>2. x \in Nat /\ x + 1 \in Nat /\ T \in SUBSET (1..(x + 1)) /\ T # {}
        BY <3>1
      <3> USE <3>2
      <3>3. Max(T) \in T /\ \A y \in T : y <= Max(T)
        BY DEF HMaxEx
      <3>4. PICK mn \in B : Max(T) = x + 1 - mn
        BY <3>3
      <3> USE <3>4
      <3>5. \A k \in S : mn <= k
        <4> SUFFICES ASSUME NEW k \in S PROVE mn <= k
          OBVIOUS
        <4>1. CASE k <= x
          <5>1. x + 1 - k \in T
            BY <4>1
          <5> QED BY <3>3, <5>1
        <4>2. CASE k > x
          BY <4>2
        <4> QED BY <4>1, <4>2
      <3> QED BY <3>5
    <2>q96.
      ASSUME commitIndex \in [Server -> Nat], commitIndex' \in [Server -> Nat],
             state \in [Server -> {Follower, Candidate, Leader}],
             RecordEvents, NEW i \in Server,
             \A s \in Server \ {i} : commitIndex'[s] = commitIndex[s],
             commitIndex'[i] > commitIndex[i],
             \A s \in Server : state'[s] = Leader => state[s] = Leader
      PROVE  /\ commitHistory' = commitHistory \cup
                  {[server |-> i, term |-> currentTerm'[i],
                    entries |-> SubSeq(log'[i], 1, commitIndex'[i])]}
             /\ electionHistory' = electionHistory
      <3> USE <2>q96
      <3>1. \A s \in Server : commitIndex'[s] > commitIndex[s] <=> s = i
        OBVIOUS
      <3>2. \A s \in Server : ~(state[s] # Leader /\ state'[s] = Leader)
        OBVIOUS
      <3>3. commitHistory' = commitHistory \cup
               {[server |-> i, term |-> currentTerm'[i],
                 entries |-> SubSeq(log'[i], 1, commitIndex'[i])]}
        BY <3>1 DEF RecordEvents
      <3>4. electionHistory' = electionHistory
        <4>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {}
          BY <3>2
        <4> QED BY ZenonT(60), <4>1 DEF RecordEvents
      <3> QED BY <3>3, <3>4
    <2>q95.
      ASSUME NEW A, NEW B, NEW C, Len(A) \in Nat, Len(B) \in Nat, Len(C) \in Nat,
             HPre(A, B), HPre(B, C)
      PROVE  HPre(A, C)
      BY <2>q95, SMTT("r20") DEF HPre
    <2>q94.
      ASSUME HIDL, HTypeOK, HTypeOK',
             electionHistory' = electionHistory, commitHistory \subseteq commitHistory',
             \A c \in commitHistory', l \in Server :
                (c \notin commitHistory /\ state'[l] = Leader /\ c.term = currentTerm'[l]) =>
                   Len(c.entries) <= HDLen(l),
             \A l \in Server : state'[l] = Leader =>
                /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HPre(log[l], log'[l])
                /\ durableState'[l] = durableState[l]
                /\ \/ commitIndex'[l] = commitIndex[l]
                   \/ commitIndex[l] <= commitIndex'[l] /\ commitIndex'[l] <= HDLen(l)
                /\ \A k \in Server : \/ matchIndex'[l][k] <= matchIndex[l][k]
                                     \/ matchIndex'[l][k] <= HDLen(l),
             \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HNE(mm),
             \A mm \in DOMAIN pendingMessages' :
                \/ mm \in DOMAIN pendingMessages \/ HNE(mm)
                \/ mm.mtype = AppendEntriesRequest /\ mm.mcommitIndex <= commitIndex'[mm.msource]
                \/ /\ mm.mtype = AppendEntriesResponse
                   /\ \A l \in Server : (state'[l] = Leader /\ mm.mterm = currentTerm'[l]
                                         /\ mm.mdest = l) =>
                         \/ mm.mmatchIndex <= HDLen(l)
                         \/ mm.msource = l /\ mm.mmatchIndex <= Len(log'[l])
      PROVE  HIDL'
      <3> USE <2>q94
      <3> SUFFICES ASSUME NEW l \in Server, state'[l] = Leader
                   PROVE  HIDLAt(l)'
        BY DEF HIDL, HIDLAt
      <3>1. /\ HIDLAt(l) /\ state[l] = Leader
            /\ HDLen(l)' = HDLen(l) /\ HDLen(l) \in Nat
            /\ log[l] \in Seq(HEntSet) /\ log'[l] \in Seq(HEntSet)
            /\ durableState[l].logEntries \in Seq(HEntSet)
            /\ commitIndex[l] \in Nat /\ commitIndex'[l] \in Nat
            /\ \A k \in Server : matchIndex[l][k] \in Nat /\ matchIndex'[l][k] \in Nat
            /\ \A mm \in DOMAIN pendingMessages' :
                  mm.mtype = AppendEntriesResponse => mm.mmatchIndex \in Nat
            /\ \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                  mm.mtype = AppendEntriesRequest => mm.mcommitIndex \in Nat
        BY HMsgTypes DEF HIDL, HDLen, HTypeOK, HDurSet, HBagOK, HAEResp, HAEReq
      <3>2. HPre(durableState[l].logEntries, log'[l])
        BY <3>1, <2>q95 DEF HIDLAt
      <3> QED BY <3>1, <3>2, DistinctMessageTypes DEF HIDLAt, HNE, HPre
    <2>q93.
      ASSUME HIQC, HICH, HIC2, HILC, HInvA, HInvB, HUniqEH, HTypeOK',
             commitHistory \subseteq commitHistory', durableState' = durableState,
             \A s \in Server : HPre(log[s], log'[s]),
             \A v, c \in Server : HHolds(v, c)' =>
                /\ HHolds(v, c) \/ HNewVote(v, c)
                /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
      PROVE  \A c \in commitHistory : HFull(c) =>
                \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
      <3> USE <2>q93
      <3> SUFFICES ASSUME NEW c \in commitHistory, HFull(c)
                   PROVE  \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
        OBVIOUS
      <3>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)
        BY DEF HIQC
      <3>2. ASSUME NEW k \in Q PROVE HQCOK(c, k)'
        <4>0. /\ k \in Server /\ HTypeOK /\ HIBEP /\ HIBEH
              /\ c.entries \in Seq(HEntSet) /\ c.term \in Nat
              /\ HQCOK(c, k)
          BY <3>1, HQuorumFacts DEF HInvA, HInvB, HICH, HCHSet
        <4>1. HPre(c.entries, log'[k])
          BY <4>0, <2>q95 DEF HQCOK, HTypeOK
        <4>2. ASSUME NEW c2 \in Server, HHolds(k, c2)', currentTerm'[c2] > c.term
              PROVE  HPre(c.entries, log'[c2])
          <5>1. CASE HHolds(k, c2)
            BY <4>0, <4>2, <5>1 DEF HQCOK
          <5>2. CASE HNewVote(k, c2)
            <6>1. /\ HEP(log[c2]) /\ HEP(log[k])
                  /\ log[c2] \in Seq(HEntSet) /\ log[k] \in Seq(HEntSet)
              BY <4>0 DEF HIBEP, HAllLogs, HTypeOK
            <6> QED BY <4>0, <4>2, <5>2, <6>1, HFullConv DEF HNewVote, HQCOK
          <5> QED BY <4>0, <4>2, <5>1, <5>2
        <4> QED BY <4>0, <4>1, <4>2 DEF HQCOK
      <3> QED BY <3>2
    <2>q92.
      ASSUME HIC4, HICH, HTypeOK, HTypeOK', commitHistory \subseteq commitHistory',
             durableState' = durableState,
             \A s \in Server : /\ HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
                               /\ commitIndex'[s] = commitIndex[s]
      PROVE  HIC4'
      <3> USE <2>q92
      <3> SUFFICES ASSUME NEW i \in Server
                   PROVE  /\ HCommitOK(log[i], commitIndex[i], currentTerm[i])'
                          /\ HCommitOK(durableState[i].logEntries, durableState[i].commitIndex,
                                       durableState[i].currentTerm)'
        BY DEF HIC4
      <3>1. /\ currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat /\ commitIndex[i] \in Nat
            /\ \A c \in commitHistory : c.term \in Nat
            /\ log[i] \in Seq(HEntSet) /\ log'[i] \in Seq(HEntSet)
        BY DEF HTypeOK, HICH, HCHSet
      <3> QED BY <3>1 DEF HIC4, HCommitOK, HFull, HPre
    <2>q91.
      ASSUME HIAEC, HIHb, HIAck,
             commitHistory \subseteq commitHistory', electionHistory \subseteq electionHistory',
             \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                mm \in DOMAIN messages \cup DOMAIN pendingMessages \/ HNE(mm)
      PROVE  HIAEC' /\ HIHb' /\ HIAck'
      BY <2>q91, SMTT("r20") DEF HIAEC, HIHb, HIAck, HFull, HNE
    <2>q90.
      ASSUME HIRQ, HInvA,
             \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                mm.mtype = RequestVoteRequest =>
                   \/ mm \in DOMAIN messages \cup DOMAIN pendingMessages
                   \/ /\ mm.mlastLogTerm = LastTerm(log'[mm.msource])
                      /\ mm.mlastLogIndex = Len(log'[mm.msource]),
             \A s \in Server : state'[s] = Candidate =>
                \/ state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
                \/ currentTerm'[s] > currentTerm[s]
      PROVE  HIRQ'
      <3> USE <2>q90
      <3> SUFFICES ASSUME NEW mm, mm \in DOMAIN messages' \cup DOMAIN pendingMessages',
                          mm.mtype = RequestVoteRequest, state'[mm.msource] = Candidate,
                          currentTerm'[mm.msource] = mm.mterm,
                          mm \in DOMAIN messages \cup DOMAIN pendingMessages
                   PROVE  mm.mlastLogTerm = LastTerm(log'[mm.msource])
                          /\ mm.mlastLogIndex = Len(log'[mm.msource])
        BY DEF HIRQ
      <3>1. /\ mm.msource \in Server /\ mm.mterm \in Nat
            /\ currentTerm[mm.msource] \in Nat
            /\ mm.mterm <= currentTerm[mm.msource]
        BY HMsgFacts DEF HInvA, HIMsg, HIPend, HIDur, HTypeOK, HDurSet
      <3> QED BY <3>1 DEF HIRQ
    <2>q89.
      ASSUME HIVG, HIK, HInvA, HInvB, HUniqEH, HTypeOK',
             electionHistory \subseteq electionHistory', HFresh,
             \A v, c \in Server : HHolds(v, c)' =>
                /\ HHolds(v, c) \/ HNewVote(v, c)
                /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c],
             \A v \in Server, t \in Nat, n \in Nat :
                (HEv(v, t, n)' /\ n >= 1) => (HEv(v, t, n) \/ currentTerm[v] <= t)
      PROVE  HIVG'
      <3>q62.
        ASSUME HTypeOK, HIBTerm, NEW s \in Server
        PROVE  LastTerm(log[s]) <= currentTerm[s] /\ LastTerm(log[s]) \in Nat
        BY <3>q62, SMTT("r20"), HLastTermNat DEF HTypeOK, HIBTerm, LastTerm
      <3>q61.
        ASSUME HInvA, NEW v \in Server, NEW c \in Server, HHolds(v, c)
        PROVE  currentTerm[c] <= currentTerm[v]
        <4> USE SMTT("r20") DEF HInvA
        <4> USE <3>q61
        <4>1. /\ durableState[v].currentTerm <= currentTerm[v] /\ currentTerm[v] \in Nat
              /\ currentTerm[c] \in Nat /\ durableState[v].currentTerm \in Nat
              /\ v \in votesGranted[c] => HDV(v, c, currentTerm[c])
          BY DEF HIDur, HTypeOK, HDurSet, HIRole, HHolds
        <4> QED BY <4>1 DEF HDV, HIMsg, HIPend, HHolds
      <3>q60.
        ASSUME electionHistory \subseteq HHistSet, NEW et, NEW n, NEW T \in Int, NEW T2 \in Int,
               T <= T2, HLack(et, n, T)
        PROVE  HLack(et, n, T2)
        <4> USE <3>q60
        <4>1. PICK e2 \in electionHistory : /\ et.term < e2.term /\ e2.term <= T
                                           /\ ~HPre(HVLog(et, n), e2.entries)
          BY DEF HLack
        <4>2. e2.term \in Nat
          BY <4>1 DEF HHistSet
        <4> QED BY <4>1, <4>2 DEF HLack
      <3> USE <2>q89
      <3> SUFFICES ASSUME NEW c \in Server, NEW v \in Server, HHolds(v, c)',
                          NEW et \in electionHistory', NEW n \in Nat,
                          et.term < currentTerm[c], n > Len(et.entries), HEv(v, et.term, n)'
                   PROVE  HPre(HVLog(et, n), log[c]) \/ HLack(et, n, currentTerm[c])
        BY DEF HIVG, HLack, HPre
      <3>0. /\ HTypeOK /\ et.term \in Nat /\ Len(et.entries) \in Nat
            /\ currentTerm[v] \in Nat /\ currentTerm[c] \in Nat
            /\ electionHistory \subseteq HHistSet
            /\ HHolds(v, c) \/ HNewVote(v, c)
            /\ HHolds(v, c) => currentTerm[c] <= currentTerm[v]
        BY <3>q61 DEF HInvA, HTypeOK, HHistSet
      <3> USE <3>0
      <3>1. /\ currentTerm[c] <= currentTerm[v]
            /\ HEv(v, et.term, n) /\ et \in electionHistory
        BY DEF HNewVote, HIK, HFresh
      <3> USE <3>1
      <3>2. CASE HHolds(v, c)
        BY <3>2 DEF HIVG
      <3>3. CASE HNewVote(v, c)
        <4>1. /\ currentTerm[v] = currentTerm[c] /\ HUTD(log[c], log[v])
              /\ HPre(HVLog(et, n), log[v]) \/ HLack(et, n, currentTerm[v])
          BY <3>3 DEF HNewVote, HIK, HKP
        <4>2. /\ HIBEP /\ HIBEH /\ HEP(log[c]) /\ HEP(log[v])
              /\ log[c] \in Seq(HEntSet) /\ log[v] \in Seq(HEntSet)
              /\ LastTerm(log[c]) <= currentTerm[c] /\ LastTerm(log[c]) \in Nat
          BY <3>q62 DEF HInvB, HIBEP, HAllLogs, HTypeOK
        <4>3. HPre(HVLog(et, n), log[v]) =>
                (HPre(HVLog(et, n), log[c]) \/ HLack(et, n, LastTerm(log[c])))
          BY <4>1, <4>2, HConv DEF HUTD
        <4> QED BY <4>1, <4>2, <4>3, <3>q60
      <3> QED BY <3>2, <3>3
    <2>q88.
      ASSUME HIEL, HIK, HTypeOK, HTypeOK', HIDur, electionHistory \subseteq electionHistory', HFresh,
             \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm,
             \A v \in Server, t \in Nat, n \in Nat :
                (HEv(v, t, n)' /\ n >= 1) => (HEv(v, t, n) \/ currentTerm[v] <= t)
      PROVE  \A e \in electionHistory : \E Q \in Quorum(InitServer) : \A v \in Q :
                durableState'[v].currentTerm >= e.term /\ HELOK(e, v)'
      <3> USE <2>q88
      <3> SUFFICES ASSUME NEW e \in electionHistory
                   PROVE  \E Q \in Quorum(InitServer) : \A v \in Q :
                             durableState'[v].currentTerm >= e.term /\ HELOK(e, v)'
        OBVIOUS
      <3>1. PICK Q \in Quorum(InitServer) : \A v \in Q :
               durableState[v].currentTerm >= e.term /\ HELOK(e, v)
        BY DEF HIEL
      <3>2. ASSUME NEW v \in Q
            PROVE  durableState'[v].currentTerm >= e.term /\ HELOK(e, v)'
        <4>1. /\ v \in Server /\ e.term \in Nat /\ currentTerm[v] \in Nat
              /\ durableState[v].currentTerm \in Nat /\ durableState'[v].currentTerm \in Nat
              /\ durableState[v].currentTerm <= currentTerm[v]
              /\ \A et \in electionHistory' : et.term \in Nat /\ Len(et.entries) \in Nat
          BY HQuorumFacts DEF HTypeOK, HDurSet, HHistSet, HIDur
        <4>2. ASSUME NEW et \in electionHistory', NEW n \in Nat, et.term < e.term,
                     n > Len(et.entries), HEv(v, et.term, n)'
              PROVE  (HPre(HVLog(et, n), e.entries) \/ HLack(et, n, e.term - 1))'
          <5> USE <4>2
          <5>1. HEv(v, et.term, n) /\ et \in electionHistory
            BY <3>1, <4>1 DEF HIK, HFresh
          <5> QED BY <3>1, <4>1, <5>1 DEF HELOK, HLack, HPre
        <4> QED BY <3>1, <4>1, <4>2 DEF HELOK
      <3> QED BY <3>2
    <2>q87.
      ASSUME HIKD, HIK, HTypeOK, electionHistory \subseteq electionHistory', HFresh,
             \A v \in Server, t \in Nat, n \in Nat : (HSentEv(v, t, n)' /\ n >= 1) =>
                \/ HSentEv(v, t, n) /\ durableState'[v] = durableState[v]
                \/ /\ t <= durableState'[v].currentTerm
                   /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)'
      PROVE  HIKD'
      <3> USE <2>q87
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HSentEv(v, t, n)', n >= 1,
                          HSentEv(v, t, n), durableState'[v] = durableState[v]
                   PROVE  /\ t <= durableState'[v].currentTerm
                          /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)'
        BY DEF HIKD
      <3>1. /\ t <= durableState[v].currentTerm
            /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)
            /\ HSentEv(v, t, n) => HEv(v, t, n)
        BY DEF HIKD, HEv
      <3> USE <3>1
      <3>2. \E e \in electionHistory : e.term = t
        BY DEF HIK
      <3>3. ASSUME NEW et \in electionHistory', et.term = t
            PROVE  (HPre(HVLog(et, n), durableState[v].logEntries)
                    \/ HLack(et, n, durableState[v].currentTerm))'
        <4> USE <3>3
        <4>1. et \in electionHistory
          BY <3>2 DEF HFresh
        <4> QED BY <4>1 DEF HKP, HLack, HPre
      <3> QED BY <3>3 DEF HKP
    <2>q86.
      ASSUME HIK, HTypeOK, HTypeOK', electionHistory \subseteq electionHistory', HFresh,
             \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s],
             \A v \in Server, t \in Nat, n \in Nat : (HEv(v, t, n)' /\ n >= 1) =>
                \/ HEv(v, t, n)
                \/ /\ t <= currentTerm'[v] /\ \E e \in electionHistory' : e.term = t
                   /\ HKP(log[v], currentTerm[v], t, n)'
      PROVE  HIK'
      <3>q57.
        ASSUME electionHistory \subseteq HHistSet,
               electionHistory \subseteq electionHistory', NEW et, NEW n, NEW T, NEW T2,
               T \in Int, T2 \in Int, T <= T2, HLack(et, n, T)
        PROVE  HLack(et, n, T2)'
        <4> USE <3>q57
        <4>1. PICK e2 \in electionHistory : /\ et.term < e2.term /\ e2.term <= T
                                           /\ ~HPre(HVLog(et, n), e2.entries)
          BY DEF HLack
        <4> USE <4>1
        <4>2. e2 \in electionHistory' /\ e2.term <= T2
          <5>1. e2.term \in Nat
            BY DEF HHistSet
          <5> QED BY <5>1
        <4> QED BY ZenonT(60), <4>2 DEF HLack
      <3> USE <2>q86
      <3> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1,
                          HEv(v, t, n)
                   PROVE  /\ t <= currentTerm'[v]
                          /\ \E e \in electionHistory' : e.term = t
                          /\ HKP(log[v], currentTerm[v], t, n)'
        BY DEF HIK
      <3>1. /\ t <= currentTerm[v] /\ \E e \in electionHistory : e.term = t
            /\ HKP(log[v], currentTerm[v], t, n)
            /\ currentTerm[v] \in Nat /\ currentTerm'[v] \in Nat
            /\ log[v] \in Seq(HEntSet) /\ log'[v] \in Seq(HEntSet)
        BY DEF HIK, HTypeOK
      <3>2. ASSUME NEW et \in electionHistory', et.term = t
            PROVE  (HPre(HVLog(et, n), log[v]) \/ HLack(et, n, currentTerm[v]))'
        <4> USE <3>2
        <4>1. et \in electionHistory /\ HVLog(et, n) \in Seq(HEntSet)
          BY <3>1, HVLogFacts DEF HTypeOK, HFresh
        <4>2. HLack(et, n, currentTerm[v]) => HLack(et, n, currentTerm[v])'
          BY <3>1, <3>q57 DEF HTypeOK
        <4> QED BY <3>1, <4>1, <4>2, <2>q95 DEF HKP
      <3> QED BY <3>1, <3>2 DEF HKP
    <2>q85.
      ASSUME HInvC, HInvA, HInvB, HTypeOK', HUniqEH,
             UNCHANGED <<durableState, electionHistory, commitHistory, commitIndex>>,
             \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s],
             \A l \in Server : state'[l] = Leader =>
                /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l]
                /\ \A k \in Server : \/ matchIndex'[l][k] <= matchIndex[l][k]
                                     \/ matchIndex'[l][k] <= HDLen(l),
             \A v, c \in Server : HHolds(v, c)' =>
                /\ HHolds(v, c) \/ HNewVote(v, c)
                /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c],
             \A s \in Server : state'[s] = Candidate =>
                \/ state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
                \/ currentTerm'[s] > currentTerm[s],
             \A v \in Server, t \in Nat, n \in Nat :
                (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n)),
             \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HNE(mm),
             \A mm \in DOMAIN pendingMessages' : mm \in DOMAIN pendingMessages \/ HNE(mm),
             \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                mm.mtype = RequestVoteRequest =>
                   \/ mm \in DOMAIN messages \cup DOMAIN pendingMessages
                   \/ /\ mm.mlastLogTerm = LastTerm(log'[mm.msource])
                      /\ mm.mlastLogIndex = Len(log'[mm.msource])
      PROVE  HInvC'
      <3> USE <2>q85
      <3>0. /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
            /\ HTypeOK /\ HIDur /\ HFresh
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HInvC, HInvA, HTypeOK, HDurSet, HFresh
      <3> USE <3>0
      <3>1. HICH' /\ HIC2' /\ HILC' /\ HICov' /\ HIAEC' /\ HIHb' /\ HIAck' /\ HIRQ'
        BY <2>q91, <2>q90 DEF HICH, HIC2, HILC, HICov, HFull, HPre
      <3>2. HIK' /\ HIKD' /\ HIVG'
        BY <2>q86, <2>q87, <2>q89
      <3>3. HIEL'
        BY <2>q88 DEF HIEL
      <3>4. HIC4' /\ HIQC' /\ HIDL'
        BY <2>q92, <2>q93, <2>q94 DEF HIQC
      <3> QED BY <3>1, <3>2, <3>3, <3>4 DEF HInvC
    <2>q84.
      ASSUME \A l \in Server : state'[l] = Leader =>
                /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l]
                /\ matchIndex'[l] = matchIndex[l],
             \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HNE(mm),
             \A mm \in DOMAIN pendingMessages' : mm \in DOMAIN pendingMessages \/ HNE(mm)
      PROVE  \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                          /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
      <3> USE <2>q84
      <3> SUFFICES ASSUME NEW v, NEW t, NEW n
                   PROVE  /\ HEv(v, t, n)' => HEv(v, t, n)
                          /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
        OBVIOUS
      <3>1. /\ HMIEv(v, t, n)' => HMIEv(v, t, n)
            /\ (\E m \in DOMAIN messages' : HAckMsg(m, v, t, n)) =>
                  \E m \in DOMAIN messages : HAckMsg(m, v, t, n)
            /\ (\E m \in DOMAIN messages' \cup DOMAIN pendingMessages' : HHbMsg(m, v, t, n)) =>
                  \E m \in DOMAIN messages \cup DOMAIN pendingMessages : HHbMsg(m, v, t, n)
            /\ (\E m \in DOMAIN pendingMessages' : HAckMsg(m, v, t, n)) =>
                  \E m \in DOMAIN pendingMessages : HAckMsg(m, v, t, n)
        BY DEF HMIEv, HNE, HAckMsg, HHbMsg
      <3> QED BY ZenonT(60), <3>1 DEF HEv, HSentEv
    <2>q83.
      ASSUME HInvC, HInvA, HInvB, HTypeOK', HUniqEH, NEW i \in Server, state[i] # Candidate,
             HPre(log[i], log'[i]), \A s \in Server \ {i} : log'[s] = log[s],
             UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                         commitIndex, durableState, electionHistory, commitHistory>>
      PROVE  HInvC'
      <3> USE <2>q83
      <3>1. /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
            /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ log'[c] = log[c])
        BY DEF HInvA, HTypeOK, HPre, HHolds
      <3>2. \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                         /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
        BY <2>q84
      <3> QED BY <3>1, <3>2, <2>q85
    <2>q82.
      ASSUME HInvC, HInvA, HInvB, HTypeOK', HUniqEH, NEW i \in Server,
             state' = [state EXCEPT ![i] = Follower],
             currentTerm'[i] >= currentTerm[i],
             \A s \in Server \ {i} : currentTerm'[s] = currentTerm[s],
             UNCHANGED <<messages, pendingMessages, votesGranted, matchIndex, log, durableState,
                         commitIndex, electionHistory, commitHistory>>
      PROVE  HInvC'
      <3> USE <2>q82
      <3>1. /\ \A l \in Server : state'[l] = Leader =>
                  state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ matchIndex'[l] = matchIndex[l]
            /\ \A s \in Server : state'[s] = Candidate =>
                  state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
        BY DistinctRoles DEF HInvA, HTypeOK, HPre
      <3>2. /\ \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                            /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
            /\ \A v, c \in Server : HHolds(v, c)' =>
                  (HHolds(v, c) /\ currentTerm'[c] = currentTerm[c])
        BY <3>1, <2>q84 DEF HHolds
      <3> QED BY <3>1, <3>2, <2>q85
    <2>q81.
      ASSUME HInvC, HInvA, HInvB, HTypeOK', HUniqEH,
             UNCHANGED <<state, currentTerm, votesGranted, matchIndex, log, durableState,
                         commitIndex, electionHistory, commitHistory>>,
             \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HInert(mm),
             \A mm \in DOMAIN pendingMessages' : mm \in DOMAIN pendingMessages \/ HInert(mm)
      PROVE  HInvC'
      <3>q59.
        ASSUME NEW mm, HInert(mm)
        PROVE  /\ mm.mtype # RequestVoteRequest /\ ~HGranted(mm) /\ HNE(mm)
        BY <3>q59, SMTT("r20"), DistinctMessageTypes DEF HInert, HGranted, HNE
      <3> USE <2>q81
      <3>1. /\ \A mm \in DOMAIN messages' : mm \in DOMAIN messages \/ HNE(mm)
            /\ \A mm \in DOMAIN pendingMessages' : mm \in DOMAIN pendingMessages \/ HNE(mm)
            /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
            /\ \A mm \in DOMAIN messages' \cup DOMAIN pendingMessages' :
                  mm.mtype = RequestVoteRequest => mm \in DOMAIN messages \cup DOMAIN pendingMessages
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
        BY <3>q59 DEF HHolds, HInvA, HTypeOK, HPre
      <3>2. \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                         /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
        BY <3>1, <2>q84
      <3> QED BY <3>1, <3>2, <2>q85
    <2>q80.
      ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW m \in DOMAIN messages, Receive(m),
             RecordEvents
      PROVE  HInvC'
      <3>q77.
        ASSUME HInvA, HInvA', HInvB, HInvC, NEW q \in DOMAIN messages, NEW i \in Server,
               q.mtype = AppendEntriesRequest, q.mterm = currentTerm[i], state[i] = Follower,
               HAELogOk(i, q), ConflictAppendEntriesRequest(i, q.mprevLogIndex + 1, q),
               UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>, RecordEvents
        PROVE  HInvC'
        <4> USE <3>q77
        <4>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HInvB /\ HIDur
              /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
              /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
              /\ q \in HAEReq
          BY HUniqFromA, HMsgTypes DEF HInvA, HInvC, HTypeOK, HBagOK, HMsgSet
        <4> USE <4>0
        <4>1. /\ q.mentries /= << >> /\ q.mprevLogIndex + 1 > commitIndex[i]
              /\ ~HasNoConflict(i, q.mprevLogIndex + 1, q.mentries)
              /\ log' = [log EXCEPT ![i] = SubSeq(log[i], 1, Len(log[i]) - 1)]
              /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                             commitIndex, durableState>>
          BY HEffConflict
        <4> USE <4>1
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY HNoRecord DEF HTypeOK
        <4> USE <4>2
        <4>3. PICK E \in electionHistory :
                 /\ E.term = currentTerm[i]
                 /\ \A k \in 1..Len(q.mentries) : q.mentries[k] = HVE(E, q.mprevLogIndex + k)
          BY DEF HInvB, HIBMsg, HAEShaped
        \* the conflict position p
        <4>4. PICK p \in Nat : /\ q.mprevLogIndex < p /\ p <= Len(log[i]) /\ p >= 1
                               /\ log[i][p].term # HVE(E, p).term
                               /\ commitIndex[i] < p
          <5>1. PICK k \in 1..Len(q.mentries) :
                   /\ q.mprevLogIndex + k <= Len(log[i])
                   /\ log[i][q.mprevLogIndex + k].term # q.mentries[k].term
            BY DEF HasNoConflict, HAELogOk, HTypeOK, HAEReq
          <5> QED BY <4>3, <5>1 DEF HTypeOK, HAEReq
        <4> USE <4>4
        <4>5. /\ log[i] \in Seq(HEntSet) /\ E \in HHistSet /\ currentTerm[i] \in Nat
              /\ log'[i] \in Seq(HEntSet) /\ Len(log'[i]) = Len(log[i]) - 1
              /\ \A k \in 1..Len(log[i]) - 1 : log'[i][k] = log[i][k]
              /\ \A s \in Server \ {i} : log'[s] = log[s]
          BY <4>3, SubSeqProperties DEF HTypeOK
        <4>6. \A n \in Nat : n >= p => ~HPre(HVLog(E, n), log[i])
          BY <4>5, HPreVLog
        \* earlier elections whose virtual log reaches p are lacked by E
        <4>7. \A et \in electionHistory, n \in Nat :
                 (n >= p /\ et.term < currentTerm[i] /\ HPre(HVLog(et, n), log[i])) =>
                    HLack(et, n, currentTerm[i])
          <5> SUFFICES ASSUME NEW et \in electionHistory, NEW n \in Nat, n >= p,
                              et.term < currentTerm[i], HPre(HVLog(et, n), log[i])
                       PROVE  HLack(et, n, currentTerm[i])
            OBVIOUS
          <5>1. ~HPre(HVLog(et, n), E.entries)
            <6> SUFFICES ASSUME HPre(HVLog(et, n), E.entries) PROVE FALSE
              OBVIOUS
            <6>0. et \in HHistSet
              BY DEF HTypeOK
            <6>a. HPre(HVLog(et, n), E.entries) <=>
                     (n <= Len(E.entries) /\ \A k \in 1..n : E.entries[k] = HVE(et, k))
              BY <6>0, HPreVLog
            <6>b. HPre(HVLog(et, n), log[i]) <=>
                     (n <= Len(log[i]) /\ \A k \in 1..n : log[i][k] = HVE(et, k))
              BY <6>0, HPreVLog
            <6>1. /\ et \in HHistSet /\ p <= Len(E.entries)
                  /\ E.entries[p] = HVE(et, p) /\ log[i][p] = HVE(et, p)
              BY <4>5, <6>0, <6>a, <6>b DEF HHistSet
            <6>2. HVE(E, p) = E.entries[p]
              BY <4>5, <6>1, HVEFacts
            <6> QED BY <6>1, <6>2
          <5> QED BY <4>3, <4>5, <5>1 DEF HLack
        <4>8. \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                           /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
          BY <2>q84
        <4>9. HIK'
          <5> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                       PROVE  /\ t <= currentTerm'[v] /\ \E e \in electionHistory' : e.term = t
                              /\ HKP(log[v], currentTerm[v], t, n)'
            BY DEF HIK
          <5>1. /\ t <= currentTerm[v] /\ \E e \in electionHistory : e.term = t
                /\ HKP(log[v], currentTerm[v], t, n)
            BY <4>8 DEF HIK
          <5>2. CASE v # i
            BY <4>5, <5>1, <5>2 DEF HKP, HLack
          <5>3. CASE v = i
            <6> SUFFICES ASSUME NEW et \in electionHistory, et.term = t
                         PROVE  HPre(HVLog(et, n), log'[i]) \/ HLack(et, n, currentTerm[i])
              BY <5>1, <5>3 DEF HKP, HLack
            <6>1. HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i])
              BY <5>1, <5>3 DEF HKP
            <6>2. CASE HLack(et, n, currentTerm[i])
              BY <6>2
            <6>3. CASE HPre(HVLog(et, n), log[i]) /\ n < p
              <7>1. HVLog(et, n) \in Seq(HEntSet) /\ Len(HVLog(et, n)) = n
                BY HVLogFacts DEF HTypeOK
              <7> QED BY <4>5, <6>3, <7>1 DEF HPre
            <6>4. CASE HPre(HVLog(et, n), log[i]) /\ n >= p
              <7>1. et.term < currentTerm[i]
                BY <4>3, <4>5, <4>6, <5>1, <5>3, <6>4 DEF HUniqEH
              <7> QED BY <4>7, <6>4, <7>1
            <6> QED BY <6>1, <6>2, <6>3, <6>4
          <5> QED BY <5>2, <5>3
        <4>10. HIC4'
          <5> SUFFICES ASSUME NEW s \in Server
                       PROVE  /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                              /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                                           durableState[s].currentTerm)'
            BY DEF HIC4
          <5>1. CASE s # i
            BY <4>5, <5>1 DEF HIC4, HCommitOK
          <5>2. CASE s = i
            BY <4>5, <5>2 DEF HIC4, HCommitOK, HTypeOK
          <5> QED BY <5>1, <5>2
        <4>11. /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
               /\ \A l \in Server : state'[l] = Leader => (l # i /\ HPre(log[l], log'[l]))
               /\ \A s \in Server : state'[s] = Candidate => (state[s] = Candidate /\ log'[s] = log[s])
               /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
               /\ HFresh
               /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY <4>5, DistinctRoles DEF HHolds, HPre, HTypeOK, HFresh, HDurSet
        <4>12. HIQC'
          <5> SUFFICES ASSUME NEW c \in commitHistory, HFull(c)
                       PROVE  \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
            BY DEF HIQC
          <5>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)
            BY DEF HIQC
          <5>2. HQCOK(c, i) => Len(c.entries) < p
            <6> SUFFICES ASSUME HQCOK(c, i), Len(c.entries) >= p PROVE FALSE
              BY DEF HICH, HCHSet
            <6>1. c.term <= currentTerm[i] /\ HPre(c.entries, log[i])
              BY DEF HQCOK, HIDur, HTypeOK, HDurSet, HICH, HCHSet
            <6>2. \A k \in 1..Len(c.entries) : c.entries[k] = HVE(E, k)
              BY <4>3, <6>1, HCommitAgree
            <6> QED BY <4>5, <6>1, <6>2 DEF HPre, HICH, HCHSet
          <5>3. ASSUME NEW k \in Q PROVE HQCOK(c, k)'
            <6>1. k \in Server /\ HQCOK(c, k)
              BY <5>1, HQuorumFacts
            <6>2. HPre(c.entries, log'[k])
              <7>1. HPre(c.entries, log[k]) /\ Len(c.entries) \in Nat
                BY <6>1 DEF HQCOK, HICH, HCHSet
              <7>2. CASE k # i
                BY <4>5, <6>1, <7>1, <7>2
              <7>3. CASE k = i
                <8>1. Len(c.entries) < p
                  BY <5>2, <6>1, <7>3
                <8> QED BY <4>5, <7>1, <7>3, <8>1 DEF HPre
              <7> QED BY <7>2, <7>3
            <6> QED BY <4>5, <4>11, <6>1, <6>2 DEF HQCOK
          <5> QED BY <5>1, <5>3
        <4>13. HIKD' /\ HIVG' /\ HIEL'
          BY <4>5, <4>8, <4>11, <2>q87, <2>q89, <2>q88 DEF HIEL
        <4>14. HIRQ' /\ HIDL'
          BY <4>8, <4>11, <2>q90, <2>q94
        <4>15. HIAEC' /\ HIHb' /\ HIAck' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
          BY <2>q91 DEF HICH, HIC2, HILC, HICov
        <4> QED BY <4>9, <4>10, <4>12, <4>13, <4>14, <4>15 DEF HInvC
      <3>q76.
        ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW u \in DOMAIN messages, NEW i, NEW j,
               i = u.mdest, j = u.msource, u.mtype = AppendEntriesRequest,
               u.mterm = currentTerm[i], state[i] = Follower, HAELogOk(i, u),
               AppendEntriesAlreadyDone(i, j, u.mprevLogIndex + 1, u),
               UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>, RecordEvents
        PROVE  HInvC'
        <4>q75.
          ASSUME HInvA, HInvB, HInvC, HUniqEH, NEW cn, NEW c \in commitHistory, HFull(c),
                 NEW E \in electionHistory, cn.term = E.term, c.term <= cn.term,
                 cn \in HCHSet, HPre(cn.entries, c.entries)
          PROVE  /\ \A k \in 1..Len(cn.entries) : cn.entries[k] = HVE(E, k)
                 /\ \A e \in electionHistory : cn.term < e.term => HPre(cn.entries, e.entries)
                 /\ HFull(cn) => \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cn, k)
          <5> USE <4>q75
          <5>0. /\ HTypeOK /\ HICH /\ HIC2 /\ HILC /\ HIQC /\ HIBEH
                /\ c \in HCHSet /\ Len(c.entries) \in Nat /\ Len(cn.entries) \in Nat /\ E \in HHistSet
                /\ Len(cn.entries) <= Len(c.entries)
                /\ \A k \in 1..Len(cn.entries) : cn.entries[k] = c.entries[k]
            BY DEF HInvA, HInvB, HInvC, HICH, HCHSet, HTypeOK, HPre
          <5>1. \A k \in 1..Len(c.entries) : c.entries[k] = HVE(E, k)
            BY <5>0, HCommitAgree
          <5>2. \A e \in electionHistory : cn.term < e.term => HPre(cn.entries, e.entries)
            <6> SUFFICES ASSUME NEW e \in electionHistory, cn.term < e.term
                         PROVE  HPre(cn.entries, e.entries)
              OBVIOUS
            <6>1. HPre(c.entries, e.entries) /\ Len(e.entries) \in Nat
              BY <5>0 DEF HILC, HCHSet, HTypeOK, HHistSet
            <6> QED BY <5>0, <6>1, <2>q95
          <5>3. ASSUME HFull(cn) PROVE \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cn, k)
            <6>1. c.term = cn.term
              <7>1. PICK ec \in electionHistory :
                       ec.term = c.term /\ \A k \in 1..Len(c.entries) : c.entries[k] = HVE(ec, k)
                BY <5>0 DEF HIC2
              <7>2. HVE(ec, Len(cn.entries)).term <= ec.term
                BY <5>0, <5>3, <7>1, HVETermLe DEF HFull, HTypeOK, HIBEH
              <7> QED BY <5>0, <5>3, <7>1, <7>2 DEF HFull, HCHSet
            <6>2. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)
              BY <5>0 DEF HIQC
            <6>3. ASSUME NEW k \in Q PROVE HQCOK(cn, k)
              <7>1. k \in Server /\ HQCOK(c, k)
                BY <6>2, HQuorumFacts
              <7> QED BY <5>0, <6>1, <7>1, <2>q95 DEF HQCOK, HCHSet, HTypeOK, HDurSet
            <6> QED BY <6>2, <6>3
          <5> QED BY <5>0, <5>1, <5>2, <5>3
        <4> USE <3>q76
        <4> DEFINE rp == HOkResp(i, j, u)
        <4>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK /\ HInvB /\ HIDur
              /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
              /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
          BY HUniqFromA DEF HInvA, HInvC, HLib
        <4> USE <4>0
        <4>1. /\ u \in HAEReq /\ i \in Server /\ j \in Server
              /\ \/ u.mprevLogIndex + 1 <= commitIndex[i]
                 \/ /\ u.mprevLogIndex + 1 > commitIndex[i]
                    /\ \/ u.mentries = << >>
                       \/ /\ u.mentries /= << >>
                          /\ u.mprevLogIndex + Len(u.mentries) <= Len(log[i])
                          /\ HasNoConflict(i, u.mprevLogIndex + 1, u.mentries)
              /\ commitIndex' = [commitIndex EXCEPT ![i] = HDoneCommit(i, u)]
              /\ HDoneCommit(i, u) \in Nat /\ HDoneCommit(i, u) >= commitIndex[i]
              /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {rp}
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<currentTerm, state, votesGranted, matchIndex, log, durableState>>
          BY HEffDone
        <4> USE <4>1
        \* the request comes from the leader of its term, whose election is E
        <4>2. PICK E \in electionHistory :
                 /\ E.term = currentTerm[i] /\ E.server = j
                 /\ \A k \in 1..Len(u.mentries) : u.mentries[k] = HVE(E, u.mprevLogIndex + k)
                 /\ u.mprevLogIndex >= 1 => u.mprevLogTerm = HVE(E, u.mprevLogIndex).term
          BY DEF HIBMsg, HAEShaped, HInvB
        <4>3. /\ E \in HHistSet /\ currentTerm[i] \in Nat /\ log[i] \in Seq(HEntSet)
              /\ HEP(log[i]) /\ HIBEP /\ HIBEH /\ commitIndex[i] \in Nat
              /\ u.mprevLogIndex \in Nat /\ u.mentries \in Seq(HEntSet) /\ u.mcommitIndex \in Nat
              /\ \A e \in electionHistory : e.term \in Nat
          BY <4>2 DEF HTypeOK, HAEReq, HInvB, HIBEP, HAllLogs, HHistSet
        \* KF: the acknowledged prefix agrees with the virtual log of E
        <4>4. /\ rp.mmatchIndex \in Nat /\ rp.mmatchIndex <= Len(log[i])
              /\ \A k \in 1..rp.mmatchIndex : log[i][k] = HVE(E, k)
          <5>1. CASE u.msubtype = "heartbeat"
            BY <4>3, <5>1 DEF HIHb, HOkResp
          <5>2. CASE u.msubtype # "heartbeat" /\ u.mprevLogIndex + 1 > commitIndex[i]
                     /\ u.mentries = << >>
            <6>1. rp.mmatchIndex = u.mprevLogIndex
              BY <4>3, <5>2 DEF HOkResp
            <6>2. CASE u.mprevLogIndex = 0
              BY <4>3, <6>1, <6>2
            <6>3. CASE u.mprevLogIndex # 0
              <7>1. /\ u.mprevLogIndex <= Len(log[i])
                    /\ log[i][u.mprevLogIndex].term = HVE(E, u.mprevLogIndex).term
                BY <4>2, <4>3, <6>3 DEF HAELogOk
              <7> QED BY <4>2, <4>3, <6>1, <6>3, <7>1, HVL2
            <6> QED BY <6>2, <6>3
          <5>3. CASE u.msubtype # "heartbeat" /\ u.mprevLogIndex + 1 > commitIndex[i]
                     /\ u.mentries # << >>
            <6>1. /\ rp.mmatchIndex = u.mprevLogIndex + Len(u.mentries)
                  /\ u.mprevLogIndex + Len(u.mentries) <= Len(log[i])
                  /\ Len(u.mentries) >= 1
                  /\ log[i][u.mprevLogIndex + Len(u.mentries)].term
                        = HVE(E, u.mprevLogIndex + Len(u.mentries)).term
              BY <4>2, <4>3, <5>3, EmptySeq DEF HOkResp, HasNoConflict
            <6> QED BY <4>2, <4>3, <6>1, HVL2
          <5>4. CASE u.msubtype # "heartbeat" /\ u.mprevLogIndex + 1 <= commitIndex[i]
            <6>1. rp.mmatchIndex = commitIndex[i] /\ commitIndex[i] <= Len(log[i])
              BY <4>3, <5>4 DEF HOkResp, HIC4, HCommitOK
            <6>2. CASE commitIndex[i] = 0
              BY <4>3, <6>1, <6>2
            <6>3. CASE commitIndex[i] >= 1
              <7>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= currentTerm[i]
                                               /\ commitIndex[i] <= Len(c.entries)
                                               /\ \A k \in 1..commitIndex[i] : log[i][k] = c.entries[k]
                BY <6>3 DEF HIC4, HCommitOK
              <7>2. \A k \in 1..Len(c.entries) : c.entries[k] = HVE(E, k)
                BY <4>2, <7>1, HCommitAgree
              <7> QED BY <4>3, <6>1, <7>1, <7>2 DEF HICH, HCHSet
            <6> QED BY <4>3, <6>2, <6>3
          <5> QED BY <4>3, <5>1, <5>2, <5>3, <5>4
        \* CF: a commit increase is covered by a full record
        <4>5. ASSUME HDoneCommit(i, u) > commitIndex[i]
              PROVE  /\ HDoneCommit(i, u) <= Len(log[i]) /\ HDoneCommit(i, u) <= u.mcommitIndex
                     /\ \E c \in commitHistory :
                           /\ HFull(c) /\ c.term <= currentTerm[i]
                           /\ HDoneCommit(i, u) <= Len(c.entries)
                           /\ \A k \in 1..HDoneCommit(i, u) : log[i][k] = c.entries[k]
          <5> USE <4>5
          <5>1. /\ HDoneCommit(i, u) <= u.mcommitIndex /\ u.mcommitIndex >= 1
                /\ HDoneCommit(i, u) <= Len(log[i])
                /\ \A k \in 1..HDoneCommit(i, u) : log[i][k] = HVE(E, k)
            <6>1. CASE u.mprevLogIndex + 1 <= commitIndex[i]
              <7>1. u.msubtype = "heartbeat" /\ HDoneCommit(i, u) = u.mcommitIndex
                BY <4>3, <6>1, HMax2 DEF HDoneCommit
              <7>2. HEv(i, currentTerm[i], u.mcommitIndex)
                BY <7>1 DEF HEv, HSentEv, HHbMsg
              <7>3. HPre(HVLog(E, u.mcommitIndex), log[i])
                    \/ HLack(E, u.mcommitIndex, currentTerm[i])
                BY <4>2, <4>3, <7>1, <7>2 DEF HIK, HKP
              <7>4. ~HLack(E, u.mcommitIndex, currentTerm[i])
                BY <4>2, <4>3 DEF HLack
              <7> QED BY <4>2, <4>3, <7>1, <7>3, <7>4, HPreVLog
            <6>2. CASE u.mprevLogIndex + 1 > commitIndex[i]
              <7>1. /\ HDoneCommit(i, u) <= u.mcommitIndex
                    /\ HDoneCommit(i, u) <= u.mprevLogIndex + Len(u.mentries)
                BY <4>3, <6>2, HMax2, HMin2 DEF HDoneCommit
              <7>2. rp.mmatchIndex = u.mprevLogIndex + Len(u.mentries)
                BY <6>2 DEF HOkResp
              <7> QED BY <4>3, <4>4, <7>1, <7>2
            <6> QED BY <4>3, <6>1, <6>2
          <5>2. PICK c \in commitHistory :
                   HFull(c) /\ c.term <= u.mterm /\ u.mcommitIndex <= Len(c.entries)
            BY <5>1 DEF HIAEC
          <5>3. \A k \in 1..Len(c.entries) : c.entries[k] = HVE(E, k)
            BY <4>2, <5>2, HCommitAgree
          <5> QED BY <4>3, <5>1, <5>2, <5>3 DEF HICH, HCHSet
        <4>6. PICK cn : /\ cn = [server |-> i, term |-> currentTerm[i],
                                 entries |-> SubSeq(log[i], 1, HDoneCommit(i, u))]
                        /\ commitHistory \subseteq commitHistory'
                        /\ \A c \in commitHistory' :
                              c \in commitHistory \/ (c = cn /\ HDoneCommit(i, u) > commitIndex[i])
                        /\ electionHistory' = electionHistory
          <5>1. CASE HDoneCommit(i, u) = commitIndex[i]
            BY <5>1, HNoRecord DEF HTypeOK
          <5>2. CASE HDoneCommit(i, u) > commitIndex[i]
            BY <5>2, <2>q96 DEF HTypeOK
          <5> QED BY <4>3, <5>1, <5>2
        <4> USE <4>6
        <4>7. ASSUME HDoneCommit(i, u) > commitIndex[i]
              PROVE  /\ cn \in HCHSet /\ cn.term = E.term /\ Len(cn.entries) = HDoneCommit(i, u)
                     /\ \E c \in commitHistory :
                           HFull(c) /\ c.term <= cn.term /\ HPre(cn.entries, c.entries)
                     /\ HCommitOK(log[i], HDoneCommit(i, u), currentTerm[i])
          <5> USE <4>7
          <5>1. PICK c \in commitHistory : /\ HFull(c) /\ c.term <= currentTerm[i]
                                           /\ HDoneCommit(i, u) <= Len(c.entries)
                                           /\ \A k \in 1..HDoneCommit(i, u) : log[i][k] = c.entries[k]
            BY <4>5
          <5>2. /\ HDoneCommit(i, u) <= Len(log[i])
                /\ cn.entries \in Seq(HEntSet) /\ Len(cn.entries) = HDoneCommit(i, u)
                /\ \A k \in 1..HDoneCommit(i, u) : cn.entries[k] = log[i][k]
            BY <4>3, <4>5, SubSeqProperties
          <5> QED BY <4>2, <4>3, <5>1, <5>2 DEF HCHSet, HPre, HCommitOK, HICH
        <4>8. ASSUME HDoneCommit(i, u) > commitIndex[i]
              PROVE  /\ \A k \in 1..Len(cn.entries) : cn.entries[k] = HVE(E, k)
                     /\ \A e \in electionHistory : cn.term < e.term => HPre(cn.entries, e.entries)
                     /\ HFull(cn) => \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cn, k)
          <5>1. PICK c \in commitHistory :
                   HFull(c) /\ c.term <= cn.term /\ HPre(cn.entries, c.entries)
            BY <4>7, <4>8
          <5> QED BY <4>2, <4>7, <4>8, <5>1, <4>q75
        <4>9. HIC4'
          <5> SUFFICES ASSUME NEW s \in Server
                       PROVE  /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                              /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                                           durableState[s].currentTerm)'
            BY DEF HIC4
          <5>1. CASE s = i /\ HDoneCommit(i, u) > commitIndex[i]
            BY <4>7, <5>1 DEF HIC4, HCommitOK, HTypeOK
          <5>2. CASE ~(s = i /\ HDoneCommit(i, u) > commitIndex[i])
            BY <4>3, <5>2 DEF HIC4, HCommitOK, HTypeOK
          <5> QED BY <5>1, <5>2
        \* evidence: the only new evidence is the acknowledgement rp, explained by KF
        <4>10. /\ \A v \in Server, t \in Nat, n \in Nat :
                     HEv(v, t, n)' =>
                        (HEv(v, t, n) \/ (v = i /\ t = currentTerm[i] /\ n <= rp.mmatchIndex))
               /\ \A v \in Server, t \in Nat, n \in Nat : HSentEv(v, t, n)' => HSentEv(v, t, n)
               /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
          BY DistinctMessageTypes
             DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HHolds, HGranted, HOkResp, HTypeOK
        <4>11. \A n \in Nat : (n >= 1 /\ n <= rp.mmatchIndex) =>
                  HKP(log[i], currentTerm[i], currentTerm[i], n)'
          <5> SUFFICES ASSUME NEW n \in Nat, n >= 1, n <= rp.mmatchIndex,
                              NEW et \in electionHistory, et.term = currentTerm[i]
                       PROVE  HPre(HVLog(et, n), log[i])
            BY DEF HKP
          <5>1. et = E
            BY <4>2 DEF HUniqEH
          <5> QED BY <4>3, <4>4, <5>1, HPreVLog
        <4>12. /\ HFresh
               /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
               /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
               /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY DEF HFresh, HTypeOK, HPre, HDurSet
        <4>13. HIK' /\ HIKD' /\ HIVG'
          BY <4>2, <4>10, <4>11, <4>12, <2>q86, <2>q87, <2>q89
        <4>14. HIEL' /\ HIRQ'
          BY <4>10, <4>12, DistinctMessageTypes, <2>q88, <2>q90 DEF HIEL, HOkResp
        <4>15. HIQC'
          <5>1. \A c \in commitHistory : HFull(c) =>
                   \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
            BY <4>10, <4>12, <2>q93
          <5>2. ASSUME HDoneCommit(i, u) > commitIndex[i], HFull(cn)
                PROVE  \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cn, k)'
            <6>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(cn, k)
              BY <4>8, <5>2
            <6>2. \A k \in Q : HQCOK(cn, k)'
              BY <4>10, <6>1, HQuorumFacts DEF HQCOK
            <6> QED BY <6>1, <6>2
          <5> QED BY <5>1, <5>2 DEF HIQC
        <4>16. HIDL'
          <5>1. ASSUME NEW l \in Server, state[l] = Leader, currentTerm[l] = currentTerm[i]
                PROVE  /\ rp.mmatchIndex <= HDLen(l) /\ u.mcommitIndex <= HDLen(l)
            <6> USE <5>1
            <6>1. l = j /\ HIDLAt(j)
              BY <4>2 DEF HInvA, HIElec, HUniqEH, HIDL
            <6>2. /\ u.mprevLogIndex + Len(u.mentries) <= HDLen(j)
                  /\ u.mcommitIndex <= HDLen(j)
              <7>1. /\ u.mprevLogIndex + Len(u.mentries) <= HDLen(j)
                    /\ u.mcommitIndex <= commitIndex[j] /\ commitIndex[j] <= HDLen(j)
                BY <6>1 DEF HIDLAt
              <7>2. commitIndex[j] \in Nat /\ HDLen(j) \in Nat
                BY DEF HTypeOK, HDLen, HDurSet
              <7> QED BY <4>3, <7>1, <7>2
            <6>3. commitIndex[i] <= HDLen(j)
              <7>1. CASE commitIndex[i] = 0
                BY <7>1 DEF HDLen, HTypeOK, HDurSet
              <7>2. CASE commitIndex[i] >= 1
                <8>1. PICK c \in commitHistory :
                         HFull(c) /\ c.term <= currentTerm[i] /\ commitIndex[i] <= Len(c.entries)
                  BY <7>2 DEF HIC4, HCommitOK
                <8>2. Len(c.entries) <= HDLen(j)
                  <9>0. /\ Len(c.entries) \in Nat /\ Len(E.entries) \in Nat /\ HDLen(j) \in Nat
                        /\ Len(E.entries) <= HDLen(j) /\ c.term \in Nat
                    BY <4>2, <4>3, <6>1, <8>1 DEF HICH, HCHSet, HHistSet, HIDLAt, HDLen, HTypeOK, HDurSet
                  <9>1. CASE c.term = currentTerm[i]
                    BY <6>1, <8>1, <9>1 DEF HIDLAt
                  <9>2. CASE c.term < currentTerm[i]
                    <10>1. HPre(c.entries, E.entries)
                      BY <4>2, <8>1, <9>2 DEF HILC
                    <10> QED BY <9>0, <10>1 DEF HPre
                  <9> QED BY <4>3, <8>1, <9>0, <9>1, <9>2
                <8> QED BY <8>1, <8>2 DEF HICH, HCHSet, HDLen, HTypeOK, HDurSet
              <7> QED BY <4>3, <7>1, <7>2
            <6> QED BY <6>1, <6>2, <6>3 DEF HOkResp
          <5>2. \A c \in commitHistory', l \in Server :
                   (c \notin commitHistory /\ state'[l] = Leader /\ c.term = currentTerm'[l]) =>
                      Len(c.entries) <= HDLen(l)
            <6> SUFFICES ASSUME NEW c \in commitHistory', NEW l \in Server, c \notin commitHistory,
                                state'[l] = Leader, c.term = currentTerm'[l]
                         PROVE  Len(c.entries) <= HDLen(l)
              OBVIOUS
            <6>1. c = cn /\ HDoneCommit(i, u) > commitIndex[i]
              OBVIOUS
            <6>2. /\ Len(cn.entries) = HDoneCommit(i, u) /\ cn.term = E.term
                  /\ HDoneCommit(i, u) <= u.mcommitIndex
              BY <4>5, <4>7, <6>1
            <6>3. u.mcommitIndex <= HDLen(l) /\ HDLen(l) \in Nat
              BY <4>2, <5>1, <6>1, <6>2 DEF HDLen, HTypeOK, HDurSet
            <6> QED BY <4>3, <6>1, <6>2, <6>3
          <5>3. \A mm \in DOMAIN pendingMessages' :
                   \/ mm \in DOMAIN pendingMessages
                   \/ /\ mm.mtype = AppendEntriesResponse
                      /\ \A l \in Server : (state'[l] = Leader /\ mm.mterm = currentTerm'[l]
                                            /\ mm.mdest = l) =>
                            \/ mm.mmatchIndex <= HDLen(l)
                            \/ mm.msource = l /\ mm.mmatchIndex <= Len(log'[l])
            BY <5>1 DEF HOkResp
          <5>4. \A l \in Server : state'[l] = Leader =>
                  /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HPre(log[l], log'[l])
                  /\ durableState'[l] = durableState[l]
                  /\ \/ commitIndex'[l] = commitIndex[l]
                     \/ commitIndex[l] <= commitIndex'[l] /\ commitIndex'[l] <= HDLen(l)
                  /\ \A k \in Server : \/ matchIndex'[l][k] <= matchIndex[l][k]
                                       \/ matchIndex'[l][k] <= HDLen(l)
            BY <4>12, DistinctRoles DEF HTypeOK
          <5> QED BY <5>2, <5>3, <5>4, <2>q94
        <4>17. HIAEC' /\ HIHb' /\ HIAck'
          BY <4>2, DistinctMessageTypes DEF HIAEC, HIHb, HIAck, HOkResp
        <4>18. HICH' /\ HIC2' /\ HILC' /\ HICov'
          BY <4>2, <4>7, <4>8 DEF HICH, HIC2, HILC, HICov, HPre
        <4> QED BY <4>9, <4>13, <4>14, <4>15, <4>16, <4>17, <4>18 DEF HInvC
      <3>q70.
        ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW w \in DOMAIN messages, NEW i, NEW j,
               i = w.mdest, j = w.msource, w.mtype = RequestVoteRequest,
               HandleRequestVoteRequest(i, j, w), RecordEvents
        PROVE  HInvC'
        <4> USE <3>q70
        <4>0. HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK /\ HIRQ
          BY HUniqFromA DEF HInvA, HLib, HInvC
        <4>1. /\ w \in HRVReq /\ i \in Server /\ j \in Server
              /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRVRespMsg(i, j, w)}
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<state, currentTerm, votesGranted, matchIndex, log, commitIndex,
                             durableState>>
          BY <4>0, HEffHandleRVReq
        <4> USE <4>0, <4>1
        <4>2. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
              /\ HRVRespMsg(i, j, w).mtype = RequestVoteResponse /\ HNE(HRVRespMsg(i, j, w))
          BY HNoRecord, DistinctMessageTypes DEF HTypeOK, HRVRespMsg, HNE
        <4> USE <4>2
        <4>3. \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) \/ HNewVote(v, c))
          <5> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, HHolds(v, c)', ~HHolds(v, c)
                       PROVE  HNewVote(v, c)
            OBVIOUS
          <5>1. /\ v = i /\ c = j /\ HGrant(i, j, w) /\ currentTerm[i] = currentTerm[j]
                /\ state[j] = Candidate
            BY DEF HHolds, HRVRespMsg, HGranted
          <5> QED BY <5>1 DEF HIRQ, HGrant, HLogOkRV, HNewVote, HUTD
        <4>4. /\ \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                              /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
              /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
              /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
          BY <2>q84 DEF HTypeOK, HPre
        <4> QED BY <4>3, <4>4, DistinctMessageTypes, <2>q85
      <3>q67.
        ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW x \in DOMAIN messages, NEW i, NEW j,
               i = x.mdest, j = x.msource, x.mtype = AppendEntriesResponse,
               HandleAppendEntriesResponse(i, j, x), RecordEvents
        PROVE  HInvC'
        <4> USE <3>q67
        <4>0. HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK /\ HIDL
          BY HUniqFromA DEF HInvA, HLib, HInvC
        <4>1. /\ x \in HAEResp /\ i \in Server /\ j \in Server
              /\ x.mterm = currentTerm[i]
              /\ matchIndex' = IF x.msuccess
                               THEN [matchIndex EXCEPT ![i][j] = Max({matchIndex[i][j], x.mmatchIndex})]
                               ELSE matchIndex
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<pendingMessages, currentTerm, state, votesGranted, log, commitIndex,
                             durableState>>
          BY <4>0, HEffHandleAEResp
        <4> USE <4>0, <4>1
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY HNoRecord DEF HTypeOK
        <4>3. \A l \in Server, k \in Server :
                 \/ matchIndex'[l][k] <= matchIndex[l][k]
                 \/ /\ l = i /\ k = j /\ x.msuccess = TRUE
                    /\ matchIndex'[l][k] = x.mmatchIndex
          <5>1. CASE x.msuccess = TRUE
            <6>1. /\ matchIndex[i][j] \in Nat /\ x.mmatchIndex \in Nat
                  /\ matchIndex' = [matchIndex EXCEPT ![i][j] = Max({matchIndex[i][j], x.mmatchIndex})]
              BY <5>1 DEF HTypeOK, HAEResp
            <6>2. \/ Max({matchIndex[i][j], x.mmatchIndex}) = matchIndex[i][j]
                  \/ Max({matchIndex[i][j], x.mmatchIndex}) = x.mmatchIndex
              BY <6>1, HMax2
            <6> QED BY <5>1, <6>1, <6>2 DEF HTypeOK
          <5>2. CASE x.msuccess # TRUE
            <6>1. matchIndex' = matchIndex
              BY <5>2 DEF HAEResp
            <6> QED BY <6>1 DEF HTypeOK
          <5> QED BY <5>1, <5>2
        <4>4. \A l \in Server : state'[l] = Leader =>
                  \A k \in Server : \/ matchIndex'[l][k] <= matchIndex[l][k]
                                    \/ matchIndex'[l][k] <= HDLen(l)
          <5>1. (x.msuccess = TRUE /\ state[i] = Leader) => x.mmatchIndex <= HDLen(i)
            BY DEF HIDL, HIDLAt
          <5> QED BY <4>3, <5>1
        <4>5. \A v \in Server, t \in Nat, n \in Nat :
                 /\ HEv(v, t, n)' => HEv(v, t, n)
                 /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
          <5> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat
                       PROVE  /\ HEv(v, t, n)' => HEv(v, t, n)
                              /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
            OBVIOUS
          <5>1. HMIEv(v, t, n)' => HSentEv(v, t, n)
            BY <4>3 DEF HMIEv, HSentEv, HAckMsg, HTypeOK, HAEResp
          <5> QED BY <5>1 DEF HEv, HSentEv, HAckMsg, HHbMsg
        <4>6. /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
              /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
          BY DEF HHolds, HTypeOK, HPre
        <4> QED BY <4>2, <4>4, <4>5, <4>6, <2>q85
      <3>q66.
        ASSUME HInvA, HInvA', HInvB, HInvC, NEW y \in DOMAIN messages, NEW i \in Server,
               y.mtype = AppendEntriesRequest, state[i] = Follower,
               NoConflictAppendEntriesRequest(i, y.mprevLogIndex + 1, y),
               UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                           config, reconfigCount, durableState>>, RecordEvents
        PROVE  HInvC'
        <4>q56.
          ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), NEW T \in Seq(HEntSet), HPre(A, L)
          PROVE  HPre(A, L \o T)
          <5> USE <4>q56
          <5>1. Len(L \o T) = Len(L) + Len(T) /\ \A k \in 1..Len(L) : (L \o T)[k] = L[k]
            BY ConcatProperties
          <5> QED BY <5>1 DEF HPre
        <4> USE <3>q66
        <4>0. HTypeOK /\ HTypeOK' /\ HUniqEH
          BY HUniqFromA DEF HInvA
        <4> USE <4>0
        <4>1. /\ y \in HAEReq /\ HasNoConflict(i, y.mprevLogIndex + 1, y.mentries)
              /\ log' = [log EXCEPT ![i] = log[i] \o SubSeq(y.mentries,
                             Len(log[i]) - (y.mprevLogIndex + 1) + 2, Len(y.mentries))]
              /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                             commitIndex, durableState>>
          BY HEffNoConflict
        <4> USE <4>1
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY HNoRecord DEF HTypeOK
        <4>3. HPre(log[i], log'[i]) /\ \A s \in Server \ {i} : log'[s] = log[s]
          <5>1. SubSeq(y.mentries, Len(log[i]) - (y.mprevLogIndex + 1) + 2, Len(y.mentries))
                  \in Seq(HEntSet)
            BY HSubSeqTail DEF HTypeOK, HAEReq, HasNoConflict
          <5> QED BY <5>1, <4>q56 DEF HTypeOK, HPre
        <4> QED BY <4>2, <4>3, DistinctRoles, <2>q83
      <3>q64.
        ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW z \in DOMAIN messages, NEW i, NEW j,
               i = z.mdest, j = z.msource, z.mtype = RequestVoteResponse,
               HandleRequestVoteResponse(i, j, z), RecordEvents
        PROVE  HInvC'
        <4> USE <3>q64
        <4>0. HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK
          BY HUniqFromA DEF HInvA, HLib
        <4>1. /\ z \in HRVResp /\ i \in Server /\ j \in Server
              /\ z.mterm = currentTerm[i]
              /\ votesGranted' = IF z.mvoteGranted
                                 THEN [votesGranted EXCEPT ![i] = votesGranted[i] \cup {j}]
                                 ELSE votesGranted
              /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<pendingMessages, currentTerm, state, matchIndex, log, commitIndex,
                             durableState>>
          BY <4>0, HEffHandleRVResp
        <4> USE <4>0, <4>1
        <4>2. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
              /\ \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                              /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
          BY HNoRecord, <2>q84 DEF HTypeOK
        <4>3. /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
              /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
              /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
          BY DEF HHolds, HGranted, HRVResp, HTypeOK, HPre
        <4> QED BY <4>2, <4>3, <2>q85
      <3> USE <2>q80
      <3>0. HTypeOK /\ HTypeOK' /\ HBagDiffOK /\ HUniqEH
        BY HUniqFromA DEF HInvA, HLib
      <3> USE <3>0
      <3> DEFINE i == m.mdest
                 j == m.msource
      <3>1. i \in Server /\ j \in Server
        BY HMsgFacts
      <3> USE <3>1
      <3>2. CASE UpdateTerm(i, j, m)
        <4>1. /\ m.mterm > currentTerm[i]
              /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
              /\ state' = [state EXCEPT ![i] = Follower]
              /\ UNCHANGED <<messages, pendingMessages, votesGranted, matchIndex, log,
                             commitIndex, durableState>>
          BY <3>2, HEffUpdateTerm
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <4>1, DistinctRoles, HNoRecord DEF HTypeOK
        <4> QED BY <4>1, <4>2, <2>q82 DEF HTypeOK
      <3>3. CASE m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(i, j, m)
        BY <3>3, <3>q70
      <3>4. CASE DropStaleResponse(i, j, m)
        <4>1. /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<pendingMessages, currentTerm, state, votesGranted, matchIndex, log,
                             commitIndex, durableState>>
          BY <3>4, HEffDropStale
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <4>1, HNoRecord DEF HTypeOK
        <4> QED BY <4>1, <4>2, <2>q81
      <3>5. CASE m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(i, j, m)
        BY <3>5, <3>q64
      <3>6. CASE m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(i, j, m)
        <4>1. /\ UNCHANGED <<votesResponded, votesGranted, matchIndex, pendingConfChangeIndex,
                             config, reconfigCount, durableState>>
              /\ \/ RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m))
                 \/ ReturnToFollowerState(i, m)
                 \/ /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, m)
                    /\ \/ AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m)
                       \/ ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
                       \/ NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
          BY <3>6, HEffAEReqSplit
        <4>2. CASE RejectAppendEntriesRequest(i, j, m, HAELogOk(i, m))
          <5>1. /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {HRejResp(i, j)}
                /\ DOMAIN messages' \subseteq DOMAIN messages
                /\ UNCHANGED <<currentTerm, state, votesGranted, matchIndex, log, commitIndex,
                               durableState>>
            BY <3>6, <4>1, <4>2, HEffReject
          <5>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
            BY <5>1, HNoRecord DEF HTypeOK
          <5>3. HInert(HRejResp(i, j))
            BY DEF HInert, HRejResp
          <5> QED BY <5>1, <5>2, <5>3, <2>q81
        <4>3. CASE ReturnToFollowerState(i, m)
          <5>1. /\ state' = [state EXCEPT ![i] = Follower]
                /\ UNCHANGED <<messages, pendingMessages, currentTerm, votesGranted, matchIndex,
                               log, commitIndex, durableState>>
            BY <4>1, <4>3, HEffRTF
          <5>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
            BY <5>1, DistinctRoles, HNoRecord DEF HTypeOK
          <5> QED BY <5>1, <5>2, <2>q82 DEF HTypeOK
        <4>4. CASE /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, m)
                   /\ AppendEntriesAlreadyDone(i, j, m.mprevLogIndex + 1, m)
          BY <3>6, <4>1, <4>4, <3>q76
        <4>5. CASE /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ HAELogOk(i, m)
                   /\ ConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
          BY <3>6, <4>1, <4>5, <3>q77
        <4>6. CASE /\ state[i] = Follower
                   /\ NoConflictAppendEntriesRequest(i, m.mprevLogIndex + 1, m)
          BY <3>6, <4>1, <4>6, <3>q66
        <4> QED BY <4>1, <4>2, <4>3, <4>4, <4>5, <4>6
      <3>7. CASE m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(i, j, m)
        BY <3>7, <3>q67
      <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6, <3>7 DEF Receive, ReceiveDirect
    <2>q79.
      ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW i \in Server, Ready(i), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q79
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK /\ HIDur /\ HInvB
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
        BY HUniqFromA DEF HInvA, HInvC, HLib
      <3> USE <3>0
      <3>1. /\ durableState' = [durableState EXCEPT ![i] =
                    [currentTerm |-> currentTerm[i], votedFor |-> votedFor[i],
                     log |-> Len(log[i]), logEntries |-> log[i],
                     commitIndex |-> commitIndex[i], config |-> config[i]]]
            /\ DOMAIN messages' =
                  DOMAIN messages \cup {mm \in DOMAIN pendingMessages : mm.msource = i}
            /\ DOMAIN pendingMessages' = {mm \in DOMAIN pendingMessages : mm.msource # i}
            /\ UNCHANGED <<currentTerm, state, votesGranted, matchIndex, log, commitIndex>>
        BY HEffReady
      <3> USE <3>1
      <3>2. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
            /\ durableState'[i].currentTerm = currentTerm[i]
            /\ durableState'[i].logEntries = log[i]
            /\ durableState'[i].commitIndex = commitIndex[i]
            /\ \A s \in Server \ {i} : durableState'[s] = durableState[s]
        BY HNoRecord DEF HTypeOK
      <3> USE <3>2
      <3>3. /\ \A v \in Server, t \in Nat, n \in Nat :
                  /\ HEv(v, t, n)' => HEv(v, t, n)
                  /\ HSentEv(v, t, n)' => (HSentEv(v, t, n) \/ (v = i /\ HEv(v, t, n)))
            /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
        BY DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HHolds
      <3>4. HIKD'
        <4> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HSentEv(v, t, n)', n >= 1
                     PROVE  /\ t <= durableState'[v].currentTerm
                            /\ HKP(durableState[v].logEntries, durableState[v].currentTerm, t, n)'
          BY DEF HIKD
        <4>1. CASE v = i
          <5>1. HEv(i, t, n)
            BY <3>3, <4>1 DEF HEv
          <5> QED BY <4>1, <5>1 DEF HIK, HKP, HLack
        <4>2. CASE v # i
          BY <3>3, <4>2 DEF HIKD, HKP, HLack
        <4> QED BY <4>1, <4>2
      <3>5. HIC4'
        <4> SUFFICES ASSUME NEW s \in Server
                     PROVE  /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                                         durableState[s].currentTerm)'
          BY DEF HIC4
        <4>1. CASE s = i
          BY <4>1 DEF HIC4, HCommitOK
        <4>2. CASE s # i
          BY <4>2 DEF HIC4, HCommitOK
        <4> QED BY <4>1, <4>2
      <3>6. HIQC'
        <4> SUFFICES ASSUME NEW c \in commitHistory, HFull(c)
                     PROVE  \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
          BY DEF HIQC
        <4>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)
          BY DEF HIQC
        <4>2. ASSUME NEW k \in Q PROVE HQCOK(c, k)'
          <5>1. /\ k \in Server /\ HQCOK(c, k)
                /\ durableState[k].currentTerm <= currentTerm[k] /\ currentTerm[k] \in Nat
                /\ durableState[k].currentTerm \in Nat /\ c.term \in Nat
            BY <4>1, HQuorumFacts DEF HIDur, HTypeOK, HDurSet, HICH, HCHSet
          <5> QED BY <3>3, <5>1 DEF HQCOK
        <4> QED BY <4>2
      <3>7. HIDL'
        <4> SUFFICES ASSUME NEW l \in Server, state[l] = Leader PROVE HIDLAt(l)'
          BY DEF HIDL, HIDLAt
        <4>1. HIDLAt(l)
          BY DEF HIDL
        <4>2. CASE l = i
          <5>0. /\ HDLen(i) <= Len(log[i]) /\ HDLen(i) \in Nat /\ Len(log[i]) \in Nat
                /\ commitIndex[i] \in Nat
                /\ HDLen(i)' = Len(log[i])
                /\ durableState'[i].currentTerm = currentTerm'[i]
                /\ HPre(durableState[i].logEntries, log[i])'
            BY <4>1, <4>2 DEF HIDLAt, HPre, HDLen, HTypeOK, HDurSet
          <5>1. /\ commitIndex[i] <= Len(log[i])
                /\ \A k \in Server : matchIndex[i][k] <= Len(log[i])
                /\ \A c \in commitHistory : c.term = currentTerm[i] => Len(c.entries) <= Len(log[i])
                /\ \A e \in electionHistory : e.term = currentTerm[i] => Len(e.entries) <= Len(log[i])
            BY <4>1, <4>2, <5>0 DEF HIDLAt, HTypeOK, HICH, HCHSet, HHistSet
          <5>2. /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                     (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[i]) =>
                        mm.mprevLogIndex + Len(mm.mentries) <= Len(log[i])
                /\ \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                     (mm.mtype = AppendEntriesRequest /\ mm.mterm = currentTerm[i]
                      /\ mm.msource = i) => mm.mcommitIndex <= commitIndex[i]
            BY <4>1, <4>2 DEF HInvB, HIBMax, HIDLAt
          <5>3. \A mm \in DOMAIN messages \cup DOMAIN pendingMessages :
                   (/\ mm.mtype = AppendEntriesResponse /\ mm.msuccess = TRUE
                    /\ mm.mterm = currentTerm[i] /\ mm.mdest = i) => mm.mmatchIndex <= Len(log[i])
            <6> SUFFICES ASSUME NEW mm \in DOMAIN messages \cup DOMAIN pendingMessages,
                                mm.mtype = AppendEntriesResponse, mm.msuccess = TRUE,
                                mm.mterm = currentTerm[i], mm.mdest = i
                         PROVE  mm.mmatchIndex <= Len(log[i])
              OBVIOUS
            <6>1. mm.mmatchIndex \in Nat
              BY HMsgFacts, HMsgTypes DEF HAEResp
            <6> QED BY <4>1, <4>2, <5>0, <6>1 DEF HIDLAt
          <5> QED BY <4>2, <5>0, <5>1, <5>2, <5>3 DEF HIDLAt
        <4>3. CASE l # i
          BY <4>1, <4>3 DEF HIDLAt, HDLen
        <4> QED BY <4>2, <4>3
      <3>8. /\ HFresh
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY DEF HFresh, HTypeOK, HPre, HIDur, HDurSet
      <3>9. HIK' /\ HIVG' /\ HIEL'
        BY <3>3, <3>8, <2>q86, <2>q89, <2>q88 DEF HIEL
      <3>10. HIRQ' /\ HIAEC' /\ HIHb' /\ HIAck'
        BY <2>q90, <2>q91
      <3>11. HICH' /\ HIC2' /\ HILC' /\ HICov'
        BY DEF HICH, HIC2, HILC, HICov
      <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>9, <3>10, <3>11 DEF HInvC
    <2>q78.
      ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW i \in Server, Restart(i), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q78
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HBagDiffOK /\ HIDur
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
        BY HUniqFromA DEF HInvA, HInvC, HLib
      <3> USE <3>0
      <3>1. /\ state' = [state EXCEPT ![i] = Follower]
            /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
            /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
            /\ DOMAIN pendingMessages' = {mm \in DOMAIN pendingMessages : mm.msource # i}
            /\ currentTerm' = [currentTerm EXCEPT ![i] = durableState[i].currentTerm]
            /\ commitIndex' = [commitIndex EXCEPT ![i] = durableState[i].commitIndex]
            /\ log' = [log EXCEPT ![i] = durableState[i].logEntries]
            /\ UNCHANGED <<messages, durableState>>
        BY HEffRestart
      <3> USE <3>1
      <3>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
        <4>1. /\ commitIndex \in [Server -> Nat] /\ commitIndex' \in [Server -> Nat]
              /\ state \in [Server -> {Follower, Candidate, Leader}]
          BY DEF HTypeOK
        <4>2. \A s \in Server : commitIndex'[s] <= commitIndex[s]
          BY <4>1 DEF HIDur
        <4>3. \A s \in Server : state'[s] = Leader => state[s] = Leader
          BY <4>1, DistinctRoles
        <4> QED BY <4>1, <4>2, <4>3, HNoRecord
      <3> USE <3>2
      <3>3. /\ \A v \in Server, t \in Nat, n \in Nat :
                  /\ HEv(v, t, n)' => (HEv(v, t, n) /\ (v = i => HSentEv(v, t, n)))
                  /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
            /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
        BY DistinctRoles DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HHolds, HTypeOK
      <3>4. HIK'
        <4> SUFFICES ASSUME NEW v \in Server, NEW t \in Nat, NEW n \in Nat, HEv(v, t, n)', n >= 1
                     PROVE  /\ t <= currentTerm'[v] /\ \E e \in electionHistory' : e.term = t
                            /\ HKP(log[v], currentTerm[v], t, n)'
          BY DEF HIK
        <4>1. CASE v = i
          <5>1. HSentEv(i, t, n) /\ HEv(i, t, n)
            BY <3>3, <4>1
          <5> QED BY <4>1, <5>1 DEF HIKD, HIK, HKP, HLack, HTypeOK
        <4>2. CASE v # i
          BY <3>3, <4>2 DEF HIK, HKP, HLack, HTypeOK
        <4> QED BY <4>1, <4>2
      <3>5. HIC4'
        <4> SUFFICES ASSUME NEW s \in Server
                     PROVE  /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                            /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                                         durableState[s].currentTerm)'
          BY DEF HIC4
        <4>1. CASE s = i
          BY <4>1 DEF HIC4, HCommitOK, HTypeOK
        <4>2. CASE s # i
          BY <4>2 DEF HIC4, HCommitOK, HTypeOK
        <4> QED BY <4>1, <4>2
      <3>6. HIQC'
        <4> SUFFICES ASSUME NEW c \in commitHistory, HFull(c)
                     PROVE  \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
          BY DEF HIQC
        <4>1. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)
          BY DEF HIQC
        <4>2. ASSUME NEW k \in Q PROVE HQCOK(c, k)'
          <5>1. k \in Server /\ HQCOK(c, k)
            BY <4>1, HQuorumFacts
          <5> QED BY <3>3, <5>1 DEF HQCOK, HTypeOK
        <4> QED BY <4>2
      <3>7. /\ \A l \in Server : state'[l] = Leader =>
                  /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l]
                  /\ HPre(log[l], log'[l]) /\ commitIndex'[l] = commitIndex[l]
                  /\ \A k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
            /\ \A s \in Server : state'[s] = Candidate =>
                  state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
            /\ \A v, c \in Server : HHolds(v, c)' => (currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c])
            /\ HFresh
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY <3>3, DistinctRoles DEF HTypeOK, HPre, HFresh, HDurSet
      <3>8. HIKD' /\ HIVG' /\ HIEL'
        BY <3>3, <3>7, <2>q87, <2>q89, <2>q88 DEF HIEL
      <3>9. HIRQ' /\ HIDL'
        BY <3>7, <2>q90, <2>q94
      <3>10. HIAEC' /\ HIHb' /\ HIAck' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
        BY <2>q91 DEF HICH, HIC2, HILC, HICov
      <3> QED BY <3>4, <3>5, <3>6, <3>8, <3>9, <3>10 DEF HInvC
    <2>q74.
      ASSUME HLib, HLeast, HInvA, HInvA', HInvB, HInvC, NEW i \in Server, AdvanceCommitIndex(i),
             RecordEvents
      PROVE  HInvC'
      <3> USE <2>q74
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HQI /\ HMaxEx /\ HIDur /\ HIBLeader /\ HIBEH
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
        BY HUniqFromA DEF HInvA, HInvB, HInvC, HLib
      <3> USE <3>0
      <3>1. /\ state[i] = Leader
            /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({commitIndex[i], HNewCommit(i)})]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                           log, durableState>>
        BY HEffAdvance
      <3> USE <3>1
      <3>2. GetConfig(i) = InitServer /\ commitIndex[i] \in Nat
        BY DEF GetConfig, GetJointConfig, HTypeOK, HCfg
      <3> USE <3>2
      <3>3. PICK N \in Nat : /\ N = HNewCommit(i)
                             /\ N # commitIndex[i] =>
                                   N \in HAgreeIdx(i) /\ log[i][N].term = currentTerm[i]
        BY HNewCommitFacts
      <3> USE <3>3
      <3>4. CASE N <= commitIndex[i]
        <4>1. commitIndex' = commitIndex
          BY <3>4, HMax2 DEF HTypeOK
        <4>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <4>1, HNoRecord DEF HTypeOK
        <4> QED BY <4>1, <4>2, <2>q81
      <3>5. CASE N > commitIndex[i]
        <4>0. /\ N \in 1..Len(log[i]) /\ log[i][N].term = currentTerm[i]
              /\ {k \in GetConfig(i) : matchIndex[i][k] >= N} \in Quorum(GetConfig(i))
              /\ commitIndex' = [commitIndex EXCEPT ![i] = N]
              /\ N > commitIndex[i]
          <5>1. N \in HAgreeIdx(i) /\ log[i][N].term = currentTerm[i] /\ N > commitIndex[i]
            BY <3>5
          <5>2. N \in 1..Len(log[i])
                /\ {k \in GetConfig(i) : matchIndex[i][k] >= N} \in Quorum(GetConfig(i))
            BY <5>1, ZenonT(30) DEF HAgreeIdx
          <5>3. commitIndex' = [commitIndex EXCEPT ![i] = N]
            BY <5>1, HMax2 DEF HTypeOK
          <5> QED BY <5>1, <5>2, <5>3
        <4>1. PICK QA \in Quorum(InitServer) : QA = {k \in GetConfig(i) : matchIndex[i][k] >= N}
          <5>1. {k \in GetConfig(i) : matchIndex[i][k] >= N} \in Quorum(InitServer)
            BY <4>0
          <5> QED BY <5>1
        <4>1b. QA \in Quorum(InitServer) /\ \A k \in QA : k \in Server /\ matchIndex[i][k] >= N
          BY <4>1, InitServerSubset
        <4>2. PICK cn : cn = [server |-> i, term |-> currentTerm[i], entries |-> SubSeq(log[i], 1, N)]
          OBVIOUS
        <4>2b. commitHistory' = commitHistory \cup {cn} /\ electionHistory' = electionHistory
          BY <4>0, <4>2, <2>q96 DEF HTypeOK
        <4> USE <4>0, <4>1b, <4>2, <4>2b
        <4>3. PICK E \in electionHistory : /\ E.server = i /\ E.term = currentTerm[i]
                                          /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(E, k)
          BY DEF HIBLeader
        <4>4. E \in HHistSet /\ N > Len(E.entries) /\ currentTerm[i] \in Nat
          BY <4>3, HVEFacts DEF HTypeOK, HIBEH, HHistSet
        <4>5. /\ cn.entries \in Seq(HEntSet) /\ Len(cn.entries) = N /\ cn \in HCHSet
              /\ \A k \in 1..N : cn.entries[k] = log[i][k] /\ log[i][k] = HVE(E, k)
              /\ HFull(cn)
          BY <4>3, <4>4, SubSeqProperties DEF HTypeOK, HCHSet, HFull
        <4>6. \A X : HPre(cn.entries, X) <=> HPre(HVLog(E, N), X)
          BY <4>4, <4>5, HVLogFacts DEF HPre
        \* least-counterexample argument: no later election lacks the new commit
        <4>7. \A e \in electionHistory : currentTerm[i] < e.term => HPre(HVLog(E, N), e.entries)
          <5> DEFINE S == {x \in Nat : \E e \in electionHistory :
                              e.term = x /\ currentTerm[i] < x /\ ~HPre(HVLog(E, N), e.entries)}
          <5>0. \A e \in electionHistory :
                   (currentTerm[i] < e.term /\ ~HPre(HVLog(E, N), e.entries)) => e.term \in S
            BY DEF HTypeOK, HHistSet
          <5>1. S \in SUBSET Nat
            OBVIOUS
          <5> SUFFICES ASSUME S # {} PROVE FALSE
            BY <5>0
          <5> HIDE DEF S
          <5>2. PICK mn \in S : \A k \in S : mn <= k
            BY <5>1 DEF HLeast
          <5>2b. ~HLack(E, N, mn - 1)
            <6> SUFFICES ASSUME NEW e2 \in electionHistory, E.term < e2.term, e2.term <= mn - 1,
                                ~HPre(HVLog(E, N), e2.entries)
                         PROVE  FALSE
              BY DEF HLack
            <6>1. e2.term \in S /\ e2.term \in Nat /\ mn \in Nat
              BY <4>3, <5>0, <5>1, <5>2 DEF HTypeOK, HHistSet
            <6> QED BY <5>2, <6>1
          <5> USE DEF S
          <5>3. PICK em \in electionHistory : /\ em.term = mn /\ currentTerm[i] < mn
                                             /\ ~HPre(HVLog(E, N), em.entries)
            BY <5>2
          <5>4. PICK Qe \in Quorum(InitServer) : \A v \in Qe : HELOK(em, v)
            BY <5>3 DEF HIEL
          <5>5. PICK v \in Qe : v \in QA
            <6>1. Qe \cap QA # {}
              BY <5>4 DEF HQI
            <6> QED BY <6>1
          <5>6. v \in Server /\ HEv(v, currentTerm[i], N)
            BY <5>5 DEF HEv, HSentEv, HMIEv
          <5>7. HPre(HVLog(E, N), em.entries) \/ HLack(E, N, mn - 1)
            BY <4>3, <4>4, <5>3, <5>4, <5>5, <5>6 DEF HELOK
          <5> QED BY <5>2b, <5>3, <5>7
        <4>8. \A T : ~HLack(E, N, T)
          BY <4>3, <4>7 DEF HLack
        <4>9. /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
              /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
              /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
              /\ \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                              /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
              /\ HFresh
              /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
          BY <2>q84 DEF HTypeOK, HPre, HHolds, HFresh, HDurSet
        <4>10. \A k \in QA : HQCOK(cn, k)'
          <5> SUFFICES ASSUME NEW k \in QA PROVE HQCOK(cn, k)
            BY DEF HQCOK, HHolds
          <5>1. k \in Server /\ HSentEv(k, currentTerm[i], N) /\ HEv(k, currentTerm[i], N)
            BY DEF HSentEv, HEv, HMIEv
          <5>2. /\ currentTerm[i] <= durableState[k].currentTerm
                /\ HKP(durableState[k].logEntries, durableState[k].currentTerm, currentTerm[i], N)
                /\ HKP(log[k], currentTerm[k], currentTerm[i], N)
            BY <4>4, <5>1 DEF HIKD, HIK
          <5>3. \A c2 \in Server : (HHolds(k, c2) /\ currentTerm[c2] > currentTerm[i]) =>
                   (HPre(HVLog(E, N), log[c2]) \/ HLack(E, N, currentTerm[c2]))
            BY <4>3, <4>4, <5>1 DEF HIVG
          <5> QED BY <4>3, <4>6, <4>8, <5>2, <5>3 DEF HQCOK, HKP
        <4>11. HIQC'
          <5>1. \A c \in commitHistory : HFull(c) =>
                   \E Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c, k)'
            BY <4>9, <2>q93
          <5> QED BY <4>5, <4>10, <5>1 DEF HIQC
        <4>12. HIK' /\ HIKD' /\ HIVG'
          BY <4>9, <2>q86, <2>q87, <2>q89
        <4>13. HIEL' /\ HIRQ'
          BY <4>9, <2>q88, <2>q90 DEF HIEL
        <4>14. HIC4'
          <5> SUFFICES ASSUME NEW s \in Server
                       PROVE  /\ HCommitOK(log[s], commitIndex[s], currentTerm[s])'
                              /\ HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                                           durableState[s].currentTerm)'
            BY DEF HIC4
          <5>1. HCommitOK(durableState[s].logEntries, durableState[s].commitIndex,
                          durableState[s].currentTerm)'
            BY DEF HIC4, HCommitOK
          <5>2. CASE s # i
            BY <5>1, <5>2 DEF HIC4, HCommitOK, HTypeOK
          <5>3. CASE s = i
            BY <4>5, <5>1, <5>3 DEF HCommitOK, HTypeOK
          <5> QED BY <5>2, <5>3
        <4>15. HIDL'
          <5>1. N <= HDLen(i)
            <6>1. PICK k \in QA : TRUE
              BY HQuorumNonEmpty
            <6> QED BY <6>1 DEF HIDL, HIDLAt, HTypeOK, HDLen, HDurSet
          <5>2. \A l \in Server : (state[l] = Leader /\ currentTerm[l] = currentTerm[i]) => l = i
            BY HMTLFromA
          <5>3. \A l \in Server : state'[l] = Leader =>
                   /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HPre(log[l], log'[l])
                   /\ durableState'[l] = durableState[l]
                   /\ \/ commitIndex'[l] = commitIndex[l]
                      \/ commitIndex[l] <= commitIndex'[l] /\ commitIndex'[l] <= HDLen(l)
                   /\ \A k \in Server : \/ matchIndex'[l][k] <= matchIndex[l][k]
                                        \/ matchIndex'[l][k] <= HDLen(l)
            BY <4>9, <5>1 DEF HTypeOK
          <5>4. \A c \in commitHistory', l \in Server :
                   (c \notin commitHistory /\ state'[l] = Leader /\ c.term = currentTerm'[l]) =>
                      Len(c.entries) <= HDLen(l)
            BY <4>5, <5>1, <5>2
          <5> QED BY <5>3, <5>4, <2>q94
        <4>16. HICH' /\ HIC2' /\ HICov'
          BY <4>3, <4>4, <4>5 DEF HICH, HIC2, HICov, HPre
        <4>17. HILC'
          BY <4>6, <4>7 DEF HILC
        <4>18. HIAEC' /\ HIHb' /\ HIAck'
          BY <2>q91
        <4> QED BY <4>11, <4>12, <4>13, <4>14, <4>15, <4>16, <4>17, <4>18 DEF HInvC
      <3> QED BY <3>4, <3>5
    <2>q73.
      ASSUME HLib, HInvA, HInvA', HInvB, HInvC, NEW i \in Server, BecomeLeader(i), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q73
      <3> DEFINE ne == [server |-> i, term |-> currentTerm[i], entries |-> log[i]]
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HQI /\ HIRole /\ HIDur
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
        BY HUniqFromA DEF HInvA, HInvC, HLib
      <3> USE <3>0
      <3>1. /\ state[i] = Candidate
            /\ votesGranted[i] \in Quorum(InitServer)
            /\ state' = [state EXCEPT ![i] = Leader]
            /\ matchIndex' = [matchIndex EXCEPT ![i] =
                                 [j \in Server |-> IF j = i THEN Len(log[i]) ELSE 0]]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, votesGranted, log,
                           commitIndex, durableState>>
            /\ commitHistory' = commitHistory
            /\ electionHistory' = electionHistory \cup {ne}
        BY HEffBecomeLeader
      <3> USE <3>1
      <3>2. /\ \A e \in electionHistory : e.term # currentTerm[i]
            /\ durableState[i].currentTerm = currentTerm[i]
            /\ durableState[i].logEntries = log[i]
            /\ \A v \in votesGranted[i] : HDV(v, i, currentTerm[i])
            /\ currentTerm[i] \in Nat /\ log[i] \in Seq(HEntSet) /\ ne \in HHistSet
        BY HNoRecTerm, HQuorumNonEmpty DEF HIRole, HTypeOK, HHistSet
      <3> USE <3>2
      <3>3. /\ HFresh
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
            /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ c # i)
            /\ \A s \in Server : state'[s] = Candidate =>
                  state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
        BY DistinctRoles DEF HFresh, HTypeOK, HPre, HDurSet, HHolds
      <3>4. \A v \in Server, t \in Nat, n \in Nat :
               /\ HEv(v, t, n)' =>
                     (HEv(v, t, n) \/ n = 0 \/ (v = i /\ t = currentTerm[i] /\ n <= Len(log[i])))
               /\ HSentEv(v, t, n)' =>
                     (HSentEv(v, t, n) \/ n = 0 \/ (v = i /\ t = currentTerm[i] /\ n <= Len(log[i])))
        BY DistinctRoles DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HTypeOK
      \* the new leader's own evidence is explained by the new election
      <3>5. \A n \in Nat : n <= Len(log[i]) => HKP(log[i], currentTerm[i], currentTerm[i], n)'
        <4> SUFFICES ASSUME NEW n \in Nat, n <= Len(log[i]),
                            NEW et \in electionHistory', et.term = currentTerm[i]
                     PROVE  HPre(HVLog(et, n), log[i])
          BY DEF HKP
        <4>1. et = ne
          OBVIOUS
        <4> QED BY <4>1, HPreVLog DEF HVE
      <3>6. HIK' /\ HIKD' /\ HIVG'
        BY <3>3, <3>4, <3>5, <2>q86, <2>q87, <2>q89
      <3>7. HIEL'
        <4>1. \A e \in electionHistory : \E Q \in Quorum(InitServer) : \A v \in Q :
                 durableState'[v].currentTerm >= e.term /\ HELOK(e, v)'
          BY <3>3, <3>4, <2>q88
        <4>2. ASSUME NEW v \in votesGranted[i]
              PROVE  durableState'[v].currentTerm >= ne.term /\ HELOK(ne, v)'
          <5> USE <4>2
          <5>1. /\ v \in Server /\ HHolds(v, i) /\ durableState[v].currentTerm >= currentTerm[i]
            BY InitServerSubset DEF HHolds, HDV, HTypeOK, HDurSet
          <5>2. ASSUME NEW et \in electionHistory', NEW n \in Nat, et.term < currentTerm[i],
                       n > Len(et.entries), HEv(v, et.term, n)'
                PROVE  (HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i] - 1))'
            <6> USE <5>2
            <6>1. /\ et \in electionHistory /\ HEv(v, et.term, n)
                  /\ et.term \in Nat /\ Len(et.entries) \in Nat
              BY <3>4, <5>1 DEF HTypeOK, HHistSet
            <6>2. HPre(HVLog(et, n), log[i]) \/ HLack(et, n, currentTerm[i])
              BY <5>1, <6>1 DEF HIVG
            <6>3. HLack(et, n, currentTerm[i]) => HLack(et, n, currentTerm[i] - 1)'
              BY DEF HLack, HTypeOK, HHistSet
            <6> QED BY <6>2, <6>3
          <5> QED BY <5>1, <5>2 DEF HELOK
        <4> QED BY <4>1, <4>2 DEF HIEL
      <3>8. HIRQ' /\ HIC4' /\ HIQC'
        BY <3>3, <2>q90, <2>q92, <2>q93 DEF HIQC
      <3>9. HILC'
        <4> SUFFICES ASSUME NEW c \in commitHistory, c.term < currentTerm[i]
                     PROVE  HPre(c.entries, log[i])
          BY DEF HILC
        <4>0. c \in HCHSet /\ Len(c.entries) \in Nat
          BY DEF HICH, HCHSet
        <4>1. CASE Len(c.entries) = 0
          BY <4>0, <4>1 DEF HPre
        <4>2. CASE Len(c.entries) >= 1
          <5>1. PICK c2 \in commitHistory :
                   HFull(c2) /\ c2.term <= c.term /\ HPre(c.entries, c2.entries)
            BY <4>2 DEF HICov
          <5>2. PICK Q \in Quorum(InitServer) : \A k \in Q : HQCOK(c2, k)
            BY <5>1 DEF HIQC
          <5>3. PICK k \in Q : k \in votesGranted[i]
            <6>1. Q \cap votesGranted[i] # {}
              BY <5>2 DEF HQI
            <6> QED BY <6>1
          <5>4. HPre(c2.entries, log[i])
            BY <5>1, <5>2, <5>3, InitServerSubset DEF HQCOK, HHolds, HICH, HCHSet
          <5> QED BY <4>0, <5>1, <5>4, <2>q95 DEF HICH, HCHSet
        <4> QED BY <4>0, <4>1, <4>2
      <3>10. HIDL'
        <4> SUFFICES ASSUME NEW l \in Server, state'[l] = Leader PROVE HIDLAt(l)'
          BY DEF HIDL, HIDLAt
        <4>1. CASE l = i
          <5>1. /\ \A c \in commitHistory : c.term # currentTerm[i]
                /\ \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
                      m.mtype = AppendEntriesRequest => m.mterm # currentTerm[i]
                /\ \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
                      (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE) =>
                         m.mterm # currentTerm[i]
            BY DEF HIC2, HIAck, HInvB, HIBMsg, HAEShaped
          <5> QED BY <4>1, <5>1 DEF HIDLAt, HDLen, HIC4, HCommitOK, HTypeOK, HPre
        <4>2. CASE l # i
          <5>1. state[l] = Leader /\ currentTerm[l] # currentTerm[i] /\ HIDLAt(l)
            BY <4>2, DistinctRoles DEF HInvA, HIElec, HIDL, HTypeOK
          <5> QED BY <4>2, <5>1 DEF HIDLAt, HDLen, HTypeOK
        <4> QED BY <4>1, <4>2
      <3>11. HIAEC' /\ HIHb' /\ HIAck' /\ HICH' /\ HIC2' /\ HICov'
        BY DEF HIAEC, HIHb, HIAck, HICH, HIC2, HICov, HFull, HPre
      <3> QED BY <3>6, <3>7, <3>8, <3>9, <3>10, <3>11 DEF HInvC
    <2>q72.
      ASSUME HInvA, HInvA', HInvB, HInvC, NEW i \in Server, AppendEntriesToSelf(i), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q72
      <3> DEFINE nm == HSelfResp(i)
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HIRole /\ HIDur /\ HIBLeader
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
            /\ state[i] = Leader
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm}
            /\ UNCHANGED <<messages, currentTerm, state, votesGranted, matchIndex, log,
                           commitIndex, durableState>>
        BY HUniqFromA, HEffSelf DEF HInvA, HInvB, HInvC
      <3> USE <3>0
      <3>1. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
            /\ nm.mtype = AppendEntriesResponse /\ nm.msuccess = TRUE
            /\ nm.mterm = currentTerm[i] /\ nm.mmatchIndex = Len(log[i])
            /\ nm.msource = i /\ nm.mdest = i
            /\ HFresh /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY HNoRecord DEF HTypeOK, HSelfResp, HFresh, HPre, HDurSet
      <3> USE <3>1
      <3>2. PICK E \in electionHistory : /\ E.server = i /\ E.term = currentTerm[i]
                                        /\ \A k \in 1..Len(log[i]) : log[i][k] = HVE(E, k)
        BY DEF HIBLeader
      <3>3. /\ \A v \in Server, t \in Nat, n \in Nat :
                  HEv(v, t, n)' => (HEv(v, t, n) \/ (v = i /\ t = currentTerm[i] /\ n <= Len(log[i])))
            /\ \A v \in Server, t \in Nat, n \in Nat : HSentEv(v, t, n)' => HSentEv(v, t, n)
            /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
        BY DistinctMessageTypes DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HHolds, HGranted, HTypeOK
      <3>4. \A n \in Nat : n <= Len(log[i]) => HKP(log[i], currentTerm[i], currentTerm[i], n)'
        BY <3>2, HPreVLog DEF HKP, HUniqEH, HTypeOK
      <3>5. HIK' /\ HIKD' /\ HIVG'
        BY <3>2, <3>3, <3>4, <2>q86, <2>q87, <2>q89 DEF HTypeOK
      <3>6. HIEL' /\ HIDL' /\ HIRQ'
        BY <3>3, DistinctMessageTypes, <2>q88, <2>q94, <2>q90 DEF HIEL, HNE, HTypeOK
      <3>7. HIC4' /\ HIQC'
        BY <3>3, <2>q92, <2>q93 DEF HIQC
      <3>8. HIAEC' /\ HIHb' /\ HIAck' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
        BY <3>2, DistinctMessageTypes DEF HIAEC, HIHb, HIAck, HICH, HIC2, HILC, HICov, HFull, HPre
      <3> QED BY <3>5, <3>6, <3>7, <3>8 DEF HInvC
    <2>q71.
      ASSUME HInvA, HInvA', HInvB, HInvC, NEW subtype, NEW i \in Server, NEW j \in Server,
             NEW range, HRangeOK(subtype, i, range),
             subtype = "heartbeat" => range = <<1, 1>>,
             AppendEntriesInRangeToPeer(subtype, i, j, range), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q71
      <3> DEFINE nm == HAEMsg(subtype, i, j, range)
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HIRole /\ HIDur
            /\ HICH /\ HIK /\ HIKD /\ HIEL /\ HIVG /\ HIRQ /\ HIC2 /\ HILC /\ HICov
            /\ HIC4 /\ HIAEC /\ HIHb /\ HIQC /\ HIAck /\ HIDL
            /\ state[i] = Leader /\ range[1] <= range[2] /\ nm \in HAEReq
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm}
            /\ UNCHANGED <<messages, currentTerm, state, votesGranted, matchIndex, log,
                           commitIndex, durableState>>
        BY HUniqFromA, HEffAE DEF HInvA, HInvC
      <3> USE <3>0
      <3>1. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
            /\ HFresh /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
            /\ \A v \in Server : durableState'[v].currentTerm >= durableState[v].currentTerm
        BY HNoRecord DEF HTypeOK, HFresh, HPre, HDurSet
      <3>2. /\ nm.mtype = AppendEntriesRequest /\ nm.mterm = currentTerm[i] /\ nm.msource = i
            /\ nm.mdest = j /\ nm.msubtype = subtype /\ nm.mcommitIndex <= commitIndex[i]
            /\ subtype = "heartbeat" => nm.mcommitIndex <= matchIndex[i][j]
            /\ subtype = "heartbeat" => (nm.mprevLogIndex = 0 /\ Len(nm.mentries) = 0)
        BY HMin2, SubSeqProperties DEF HTypeOK, HAEMsg, HRangeOK
      <3> USE <3>1, <3>2
      \* evidence: a heartbeat only reports what matchIndex already records
      <3>3. /\ \A v \in Server, t \in Nat, n \in Nat :
                  (HEv(v, t, n)' => HEv(v, t, n)) /\ (HSentEv(v, t, n)' => HSentEv(v, t, n))
            /\ \A v, c \in Server : HHolds(v, c)' => HHolds(v, c)
        BY DistinctMessageTypes
           DEF HEv, HSentEv, HMIEv, HAckMsg, HHbMsg, HHolds, HGranted, HTypeOK, HAEReq
      <3>4. HIK' /\ HIKD' /\ HIVG'
        BY <3>3, <2>q86, <2>q87, <2>q89
      <3>5. HIEL' /\ HIDL' /\ HIRQ'
        BY <3>3, DistinctMessageTypes, <2>q88, <2>q94, <2>q90 DEF HIEL, HNE
      <3>6. HIC4' /\ HIQC'
        BY <3>3, <2>q92, <2>q93 DEF HIQC
      <3>7. HIAEC'
        <4>1. nm.mcommitIndex >= 1 =>
                 \E c \in commitHistory :
                    HFull(c) /\ c.term <= nm.mterm /\ nm.mcommitIndex <= Len(c.entries)
          BY DEF HIC4, HCommitOK, HTypeOK, HAEReq, HICH, HCHSet
        <4> QED BY <4>1 DEF HIAEC
      <3>8. HIHb' /\ HIAck' /\ HICH' /\ HIC2' /\ HILC' /\ HICov'
        BY DistinctMessageTypes DEF HIHb, HIAck, HICH, HIC2, HILC, HICov, HFull, HPre
      <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>8 DEF HInvC
    <2>q69.
      ASSUME HInvA, HInvA', HInvB, HInvC, NEW i \in Server, Timeout(i), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q69
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH /\ HIDur /\ HIMsg /\ HIPend
            /\ state[i] \in {Follower, Candidate}
            /\ state' = [state EXCEPT ![i] = Candidate]
            /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
            /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
            /\ UNCHANGED <<messages, pendingMessages, matchIndex, log, commitIndex, durableState>>
        BY HUniqFromA, HEffTimeout DEF HInvA
      <3> USE <3>0
      <3>1. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
            /\ \A l \in Server : state'[l] = Leader =>
                  state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ matchIndex'[l] = matchIndex[l]
            /\ \A s \in Server : state'[s] = Candidate =>
                  \/ state[s] = Candidate /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
                  \/ currentTerm'[s] > currentTerm[s]
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
        BY DistinctRoles, HNoRecord DEF HTypeOK, HPre
      \* granted votes for i are in terms up to currentTerm[i]
      <3>2. \A m \in DOMAIN messages \cup DOMAIN pendingMessages :
               (HGranted(m) /\ m.mdest = i) => m.mterm <= currentTerm[i]
        BY HMsgFacts DEF HIMsg, HIPend, HIDur, HTypeOK, HDurSet
      <3>3. /\ \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                            /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
            /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) /\ currentTerm'[c] = currentTerm[c])
        BY <3>1, <3>2, <2>q84 DEF HHolds, HTypeOK
      <3> QED BY <3>1, <3>3, <2>q85
    <2>q68.
      ASSUME HInvA, HInvA', HInvB, HInvC, NEW i \in Server, NEW j \in Server,
             RequestVote(i, j), RecordEvents
      PROVE  HInvC'
      <3> USE <2>q68
      <3> DEFINE nm == IF i # j
                       THEN [mtype |-> RequestVoteRequest, mterm |-> currentTerm[i],
                             mlastLogTerm |-> LastTerm(log[i]), mlastLogIndex |-> Len(log[i]),
                             msource |-> i, mdest |-> j]
                       ELSE [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                             mvoteGranted |-> TRUE, msource |-> i, mdest |-> i]
      <3>0. /\ HTypeOK /\ HTypeOK' /\ HUniqEH
            /\ state[i] = Candidate
            /\ pendingMessages' = WithMessage(nm, pendingMessages)
            /\ UNCHANGED <<messages, currentTerm, state, votesGranted, matchIndex, log,
                           commitIndex, durableState>>
        BY HUniqFromA DEF HInvA, RequestVote, Send, SendDirect, serverVars, candidateVars,
           leaderVars, logVars, configVars
      <3> USE <3>0
      <3>1. /\ commitHistory' = commitHistory /\ electionHistory' = electionHistory
            /\ DOMAIN pendingMessages' = DOMAIN pendingMessages \cup {nm} /\ HNE(nm)
            /\ Len(log[i]) \in Nat /\ LastTerm(log[i]) \in Nat
        BY HNoRecord, HDomWith, DistinctMessageTypes, HLastTermNat DEF HTypeOK, HNE
      <3> USE <3>1
      <3>2. \A v, t, n : /\ HEv(v, t, n)' => HEv(v, t, n)
                         /\ HSentEv(v, t, n)' => HSentEv(v, t, n)
        BY <2>q84
      <3>3. /\ \A v, c \in Server : HHolds(v, c)' => (HHolds(v, c) \/ HNewVote(v, c))
            /\ \A s \in Server : HPre(log[s], log'[s]) /\ currentTerm'[s] >= currentTerm[s]
            /\ \A l, k \in Server : matchIndex'[l][k] <= matchIndex[l][k]
        BY DistinctMessageTypes DEF HHolds, HGranted, HNewVote, HUTD, HTypeOK, HPre
      <3> QED BY <3>2, <3>3, DistinctMessageTypes, <2>q85
    <2>q65.
      ASSUME HInvA, HInvA', HInvB, HInvC, NEW i \in Server, ClientRequest(i, 0), RecordEvents
      PROVE  HInvC'
      <3>q55.
        ASSUME NEW A \in Seq(HEntSet), NEW L \in Seq(HEntSet), NEW x \in HEntSet, HPre(A, L)
        PROVE  HPre(A, Append(L, x))
        <4> USE <3>q55
        <4>1. Len(Append(L, x)) = Len(L) + 1 /\ \A k \in 1..Len(L) : Append(L, x)[k] = L[k]
          BY AppendProperties
        <4> QED BY <4>1 DEF HPre
      <3> USE <2>q65
      <3>0. HTypeOK /\ HTypeOK' /\ HUniqEH
        BY HUniqFromA DEF HInvA
      <3> USE <3>0
      <3>1. /\ state[i] = Leader
            /\ log' = [log EXCEPT ![i] = Append(log[i], HEnt(currentTerm[i]))]
            /\ UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                           commitIndex, durableState>>
        BY HEffClientRequest
      <3> USE <3>1
      <3>2. commitHistory' = commitHistory /\ electionHistory' = electionHistory
        BY HNoRecord DEF HTypeOK
      <3>3. HPre(log[i], log'[i]) /\ \A s \in Server \ {i} : log'[s] = log[s]
        BY HEntFacts, <3>q55 DEF HTypeOK, HPre
      <3> QED BY <3>2, <3>3, DistinctRoles, <2>q83
    <2> USE <1>q98
    <2>0. HTypeOK /\ HTypeOK' /\ HUniqEH /\ HLeast /\ HBagDiffOK
      BY HUniqFromA, <2>q97 DEF HInvA, HLib
    <2> USE <2>0
    <2>1. CASE UNCHANGED vars
      <3>1. UNCHANGED <<messages, pendingMessages, currentTerm, state, votesGranted, matchIndex,
                        log, commitIndex, durableState, electionHistory, commitHistory>>
        BY <2>1 DEF vars, protocolVars, messageVars, serverVars, candidateVars,
           leaderVars, logVars, configVars, historyVars
      <3> QED BY <3>1, <2>q81
    <2>2. CASE Next
      <3>1. RecordEvents
        BY <2>2 DEF Next
      <3>2. CASE \E i, j \in Server : RequestVote(i, j)
        BY <3>1, <3>2, <2>q68
      <3>3. CASE \E i \in Server : BecomeLeader(i)
        BY <3>1, <3>3, <2>q73
      <3>4. CASE \E i \in Server : ClientRequest(i, 0)
        BY <3>1, <3>4, <2>q65
      <3>5. CASE \E i \in Server : AdvanceCommitIndex(i)
        BY <3>1, <3>5, <2>q74
      <3>6. CASE \E i, j \in Server : \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                    AppendEntries(i, j, <<b, e>>)
        <4>1. PICK i \in Server, j \in Server :
                   \E b, e \in matchIndex[i][j]+1..Len(log[i])+1 : AppendEntries(i, j, <<b, e>>)
          BY <3>6
        <4>2. PICK b \in matchIndex[i][j]+1..Len(log[i])+1, e \in matchIndex[i][j]+1..Len(log[i])+1 :
                   AppendEntries(i, j, <<b, e>>)
          BY <4>1
        <4>3. HRangeOK("app", i, <<b, e>>)
          BY DEF HRangeOK, HTypeOK, HSubtypes
        <4> QED BY <3>1, <4>2, <4>3, <2>q71 DEF AppendEntries
      <3>7. CASE \E i \in Server : AppendEntriesToSelf(i)
        BY <3>1, <3>7, <2>q72
      <3>8. CASE \E i, j \in Server : Heartbeat(i, j)
        <4>1. PICK i \in Server, j \in Server : Heartbeat(i, j)
          BY <3>8
        <4>2. HRangeOK("heartbeat", i, <<1, 1>>)
          BY DEF HRangeOK, HTypeOK, HSubtypes
        <4> QED BY <3>1, <4>1, <4>2, <2>q71 DEF Heartbeat
      <3>9. CASE \E i, j \in Server : \E index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
        <4>1. PICK i \in Server, j \in Server : \E index \in 1..commitIndex[i] :
                   SendSnapshot(i, j, index)
          BY <3>9
        <4>2. PICK index \in 1..commitIndex[i] : SendSnapshot(i, j, index)
          BY <4>1
        <4>3. HRangeOK("snapshot", i, <<1, index + 1>>)
          BY DEF HRangeOK, HTypeOK, HSubtypes
        <4> QED BY <3>1, <4>2, <4>3, <2>q71 DEF SendSnapshot
      <3>10. CASE \E m \in DOMAIN messages : Receive(m)
        BY <3>1, <3>10, <2>q80
      <3>11. CASE \E i \in Server : Ready(i)
        BY <3>1, <3>11, <2>q79
      <3>12. CASE \E i \in Server : Timeout(i)
        BY <3>1, <3>12, <2>q69
      <3>13. CASE \E i \in Server : StepDownToFollower(i)
        <4>1. PICK i \in Server : StepDownToFollower(i)
          BY <3>13
        <4>2. /\ state' = [state EXCEPT ![i] = Follower]
              /\ UNCHANGED <<messages, pendingMessages, currentTerm, votesGranted, matchIndex,
                             log, commitIndex, durableState>>
          BY <4>1, HEffStepDown
        <4>3. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <3>1, <4>2, DistinctRoles, HNoRecord DEF HTypeOK
        <4> QED BY <4>2, <4>3, <2>q82 DEF HTypeOK
      <3>14. CASE \E i \in Server : Restart(i)
        BY <3>1, <3>14, <2>q78
      <3>15. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DuplicateMessage(m)
        <4>1. PICK m \in DOMAIN messages : DuplicateMessage(m)
          BY <3>15
        <4>2. /\ DOMAIN messages' = DOMAIN messages
              /\ UNCHANGED <<pendingMessages, currentTerm, state, votesGranted, matchIndex, log,
                             commitIndex, durableState>>
          BY <4>1, HEffDuplicate
        <4>3. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <3>1, <4>2, HNoRecord DEF HTypeOK
        <4> QED BY <4>2, <4>3, <2>q81
      <3>16. CASE \E m \in DOMAIN messages : messages[m] = 1 /\ DropMessage(m)
        <4>1. PICK m \in DOMAIN messages : DropMessage(m)
          BY <3>16
        <4>2. /\ DOMAIN messages' \subseteq DOMAIN messages
              /\ UNCHANGED <<pendingMessages, currentTerm, state, votesGranted, matchIndex, log,
                             commitIndex, durableState>>
          BY <4>1, HEffDrop
        <4>3. commitHistory' = commitHistory /\ electionHistory' = electionHistory
          BY <3>1, <4>2, HNoRecord DEF HTypeOK
        <4> QED BY <4>2, <4>3, <2>q81
      <3> QED BY <2>2, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12,
                 <3>13, <3>14, <3>15, <3>16
              DEF Next, ProtocolNext, NextAsync, ReplicationNext, NextCrash, NextUnreliable
    <2> QED BY <2>1, <2>2
  <1> SUFFICES ASSUME HLib PROVE Spec => [](HInvA /\ HInvB /\ HInvC)
    BY SMTT("r10")
  <1>1. Init => HInvA /\ HInvB /\ HInvC
    BY HInitA, HInitB, <1>q99
  <1>2. HInvA /\ HInvB /\ HInvC /\ [Next]_vars => (HInvA /\ HInvB /\ HInvC)'
    BY HNextA, HNextB, <1>q98
  <1> QED BY <1>1, <1>2, LS4T(60) DEF Spec

(***************************************************************************)
(* Phase D: the targets from HInvC                                         *)
(***************************************************************************)
LEMMA HPreIsP ==
  ASSUME NEW s \in Seq(HEntSet), NEW t \in Seq(HEntSet), HPre(s, t)
  PROVE  IsPrefix(s, t)
  <1> USE SMTT("r20")
  <1>0. Len(s) \in Nat /\ Len(s) <= Len(t)
    BY DEF HPre
  <1> USE <1>0
  <1>1. /\ \A k \in 1..Len(s) : s[k] \in HEntSet
        /\ \A k \in 1..Len(s) : t[k] \in HEntSet
    OBVIOUS
  <1>2. /\ SubSeq(s, 1, Len(s)) \in Seq(HEntSet) /\ Len(SubSeq(s, 1, Len(s))) = Len(s)
        /\ \A k \in 1..Len(s) : SubSeq(s, 1, Len(s))[k] = s[k]
    BY <1>1, SubSeqProperties
  <1>3. /\ SubSeq(t, 1, Len(s)) \in Seq(HEntSet) /\ Len(SubSeq(t, 1, Len(s))) = Len(s)
        /\ \A k \in 1..Len(s) : SubSeq(t, 1, Len(s))[k] = t[k]
    BY <1>1, SubSeqProperties
  <1> QED BY <1>2, <1>3, SeqEqual DEF HPre, IsPrefix

LEMMA HLCInv ==
  ASSUME HInvA, HInvC PROVE LeaderCompletenessInv
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME NEW c \in commitHistory, NEW e \in electionHistory, c.term < e.term
               PROVE  IsPrefix(c.entries, e.entries)
    BY DEF LeaderCompletenessInv
  <1>0. HTypeOK /\ HICH /\ HILC
    BY DEF HInvA, HInvC
  <1>1. c.entries \in Seq(HEntSet) /\ e.entries \in Seq(HEntSet) /\ HPre(c.entries, e.entries)
    BY <1>0 DEF HTypeOK, HHistSet, HICH, HCHSet, HILC
  <1> QED BY <1>1, HPreIsP

LEMMA HCIDInv ==
  ASSUME HInvA, HInvC PROVE CommittedIsDurableInv
  <1> USE SMTT("r20")
  <1>1. HIDur /\ HIDL
    BY DEF HInvA, HInvC
  <1> QED BY <1>1 DEF CommittedIsDurableInv, HIDur, HIDL, HIDLAt, HDLen


LEMMA HLogInvC ==
  ASSUME HInvA, HInvC, HUniqEH PROVE LogInv
  <1> USE SMTT("r20")
  <1>q100.
    ASSUME HInvA, HInvC, HUniqEH, NEW i \in Server, NEW j \in Server,
           commitIndex[i] >= 1, commitIndex[j] >= 1
    PROVE  \E E \in electionHistory :
              /\ \A k \in 1..commitIndex[i] : log[i][k] = HVE(E, k)
              /\ \A k \in 1..commitIndex[j] : log[j][k] = HVE(E, k)
    <2> USE <1>q100
    <2>0. HTypeOK /\ HICH /\ HIC2 /\ HILC /\ HIC4
      BY DEF HInvA, HInvC
    <2> USE <2>0
    <2>1. PICK ci \in commitHistory : /\ HFull(ci) /\ commitIndex[i] <= Len(ci.entries)
                                      /\ \A k \in 1..commitIndex[i] : log[i][k] = ci.entries[k]
      BY DEF HIC4, HCommitOK
    <2>2. PICK cj \in commitHistory : /\ HFull(cj) /\ commitIndex[j] <= Len(cj.entries)
                                      /\ \A k \in 1..commitIndex[j] : log[j][k] = cj.entries[k]
      BY DEF HIC4, HCommitOK
    <2>3. ci.term \in Nat /\ cj.term \in Nat
      BY <2>1, <2>2 DEF HICH, HCHSet
    <2> DEFINE cb == IF ci.term <= cj.term THEN cj ELSE ci
    <2>4. PICK E \in electionHistory :
             E.term = cb.term /\ \A k \in 1..Len(cb.entries) : cb.entries[k] = HVE(E, k)
      BY <2>1, <2>2 DEF HIC2
    <2>5. /\ \A k \in 1..Len(ci.entries) : ci.entries[k] = HVE(E, k)
          /\ \A k \in 1..Len(cj.entries) : cj.entries[k] = HVE(E, k)
      BY <2>1, <2>2, <2>3, <2>4, HCommitAgree
    <2>6. /\ commitIndex[i] \in Nat /\ commitIndex[j] \in Nat
          /\ Len(ci.entries) \in Nat /\ Len(cj.entries) \in Nat
      BY <2>1, <2>2 DEF HTypeOK, HICH, HCHSet
    <2> QED BY <2>1, <2>2, <2>4, <2>5, <2>6
  <1> SUFFICES ASSUME NEW i \in Server, NEW j \in Server
               PROVE  IsPrefix(Committed(i), Committed(j)) \/ IsPrefix(Committed(j), Committed(i))
    BY DEF LogInv
  <1>0. HTypeOK /\ HIC4
    BY DEF HInvA, HInvC
  <1>1. /\ commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
        /\ commitIndex[j] \in Nat /\ commitIndex[j] <= Len(log[j])
        /\ log[i] \in Seq(HEntSet) /\ log[j] \in Seq(HEntSet)
    BY <1>0 DEF HTypeOK, HIC4, HCommitOK
  <1> USE <1>1
  <1>2. /\ Committed(i) \in Seq(HEntSet) /\ Len(Committed(i)) = commitIndex[i]
        /\ \A k \in 1..commitIndex[i] : Committed(i)[k] = log[i][k]
        /\ Committed(j) \in Seq(HEntSet) /\ Len(Committed(j)) = commitIndex[j]
        /\ \A k \in 1..commitIndex[j] : Committed(j)[k] = log[j][k]
    BY SubSeqProperties DEF Committed
  <1>3. HPre(Committed(i), Committed(j)) \/ HPre(Committed(j), Committed(i))
    <2>1. CASE commitIndex[i] = 0 \/ commitIndex[j] = 0
      BY <1>2, <2>1 DEF HPre
    <2>2. CASE commitIndex[i] >= 1 /\ commitIndex[j] >= 1
      <3>1. PICK E \in electionHistory :
               /\ \A k \in 1..commitIndex[i] : log[i][k] = HVE(E, k)
               /\ \A k \in 1..commitIndex[j] : log[j][k] = HVE(E, k)
        BY <2>2, <1>q100
      <3> QED BY <1>2, <3>1 DEF HPre
    <2> QED BY <2>1, <2>2
  <1> QED BY <1>2, <1>3, HPreIsP

LEMMA HMUTDInv ==
  ASSUME HInvA, HInvB, HInvC, HQI, HUniqEH PROVE MoreUpToDateCorrectInv
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME NEW i \in Server, NEW Q \in Quorum(GetConfig(i)),
                      \A q \in Q : HUTD(log[i], log[q]),
                      NEW j \in Server
               PROVE  IsPrefix(Committed(j), log[i])
    BY DEF MoreUpToDateCorrectInv, HUTD
  <1>0. /\ HTypeOK /\ HIBEP /\ HIBEH /\ HICH /\ HIC2 /\ HILC /\ HIC4 /\ HIQC
        /\ GetConfig(i) = InitServer
    BY HConfigFacts DEF HInvA, HInvB, HInvC, HTypeOK
  <1> USE <1>0
  <1>1. /\ commitIndex[j] \in Nat /\ commitIndex[j] <= Len(log[j])
        /\ log[j] \in Seq(HEntSet) /\ log[i] \in Seq(HEntSet)
        /\ Committed(j) \in Seq(HEntSet) /\ Len(Committed(j)) = commitIndex[j]
        /\ \A k \in 1..commitIndex[j] : Committed(j)[k] = log[j][k]
    BY SubSeqProperties DEF HTypeOK, HIC4, HCommitOK, Committed
  <1>2. HPre(Committed(j), log[i])
    <2>1. CASE commitIndex[j] = 0
      BY <1>1, <2>1 DEF HPre
    <2>2. CASE commitIndex[j] >= 1
      <3>1. PICK c \in commitHistory : /\ HFull(c) /\ commitIndex[j] <= Len(c.entries)
                                       /\ \A k \in 1..commitIndex[j] : log[j][k] = c.entries[k]
        BY <2>2 DEF HIC4, HCommitOK
      <3>2. PICK Qc \in Quorum(InitServer) : \A k \in Qc : HQCOK(c, k)
        BY <3>1 DEF HIQC
      <3>3. PICK k \in Q : k \in Qc
        <4>1. Q \cap Qc # {}
          BY <3>2 DEF HQI
        <4> QED BY <4>1
      <3>4. k \in Server /\ HPre(c.entries, log[k]) /\ HUTD(log[i], log[k])
        BY <3>2, <3>3, HQuorumFacts DEF HQCOK
      <3>5. HPre(c.entries, log[i])
        BY <3>1, <3>4, HFullConv DEF HTypeOK, HIBEP, HAllLogs
      <3> QED BY <1>1, <3>1, <3>5 DEF HPre, HICH, HCHSet
    <2> QED BY <1>1, <2>1, <2>2
  <1> QED BY <1>1, <1>2, HPreIsP

LEMMA HQLInv ==
  ASSUME HInvA, HInvC, HQI PROVE QuorumLogInv
  <1> USE SMTT("r20")
  <1> SUFFICES ASSUME NEW i \in Server, NEW S \in Quorum(GetConfig(i))
               PROVE  \E j \in S : IsPrefix(Committed(i), log[j])
    BY DEF QuorumLogInv
  <1>0. /\ HTypeOK /\ HICH /\ HIC4 /\ HIQC /\ GetConfig(i) = InitServer
    BY HConfigFacts DEF HInvA, HInvC, HTypeOK
  <1> USE <1>0
  <1>1. /\ commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i]) /\ log[i] \in Seq(HEntSet)
        /\ Committed(i) \in Seq(HEntSet) /\ Len(Committed(i)) = commitIndex[i]
        /\ \A k \in 1..commitIndex[i] : Committed(i)[k] = log[i][k]
        /\ S \subseteq Server
    BY SubSeqProperties, HQuorumFacts DEF HTypeOK, HIC4, HCommitOK, Committed
  <1>2. PICK j \in S : HPre(Committed(i), log[j])
    <2>1. CASE commitIndex[i] = 0
      <3>1. PICK jj \in S : TRUE
        BY HQuorumNonEmpty
      <3>2. HPre(Committed(i), log[jj])
        BY <1>1, <2>1, <3>1 DEF HPre, HTypeOK
      <3> QED BY <3>1, <3>2
    <2>2. CASE commitIndex[i] >= 1
      <3>1. PICK c \in commitHistory : /\ HFull(c) /\ commitIndex[i] <= Len(c.entries)
                                       /\ \A k \in 1..commitIndex[i] : log[i][k] = c.entries[k]
        BY <2>2 DEF HIC4, HCommitOK
      <3>2. PICK Qc \in Quorum(InitServer) : \A k \in Qc : HQCOK(c, k)
        BY <3>1 DEF HIQC
      <3>3. PICK jj \in S : jj \in Qc
        <4>1. S \cap Qc # {}
          BY <3>2 DEF HQI
        <4> QED BY <4>1
      <3>4. jj \in Server /\ HPre(c.entries, log[jj]) /\ c \in HCHSet
        BY <1>1, <3>2, <3>3 DEF HQCOK, HICH
      <3>5. HPre(Committed(i), log[jj])
        BY <1>1, <3>1, <3>4 DEF HPre, HCHSet, HTypeOK
      <3> QED BY <3>3, <3>5
    <2> QED BY <1>1, <2>1, <2>2
  <1>3. j \in Server /\ log[j] \in Seq(HEntSet)
    BY <1>1, <1>2 DEF HTypeOK
  <1> QED BY <1>1, <1>2, <1>3, HPreIsP

(***************************************************************************)
(* Library facts.  The instances are placed last so that only the few      *)
(* obligations after them pay for the larger proof context.                *)
(***************************************************************************)
LOCAL HFSE == INSTANCE FiniteSetsExtTheorems
LOCAL HFST == INSTANCE FiniteSetTheorems
LOCAL HBT == INSTANCE BagsTheorems









LEMMA HLibProof == HLib
  <1>q108.
                         HBagDiffOK
    <2> USE SMTT("r20")
    <2>q105.
                           \A x : HBT!IsABag(x) <=> IsABag(x)
      BY SMTT("r20") DEF HBT!IsABag, IsABag
    <2>q104.
                          \A x, y : HBT!(-)(x, y) = x (-) y
      BY ZenonT(60) DEF HBT!(-), (-)
    <2> SUFFICES ASSUME NEW X1, NEW X2, IsABag(X1), IsABag(X2)
                 PROVE  /\ IsABag(X1 (-) X2)
                        /\ DOMAIN (X1 (-) X2) =
                             {x \in DOMAIN X1 : x \notin DOMAIN X2 \/ X1[x] > X2[x]}
      BY DEF HBagDiffOK
    <2>1. /\ HBT!IsABag(HBT!(-)(X1, X2))
          /\ DOMAIN (HBT!(-)(X1, X2)) =
               {x \in DOMAIN X1 : x \notin DOMAIN X2 \/ X1[x] > X2[x]}
      BY HBT!Bags_Difference, <2>q105
    <2> QED BY <2>1, <2>q104, <2>q105
  <1>q107.
                       HMaxEx
    <2> USE SMTT("r20")
    <2>q101.
                        \A S : HFSE!Max(S) = Max(S)
      BY ZenonT(60) DEF HFSE!Max, Max
    <2> SUFFICES ASSUME NEW n \in Nat, NEW S \in SUBSET (1..n), S # {}
                 PROVE  Max(S) \in S /\ \A y \in S : y <= Max(S)
      BY DEF HMaxEx
    <2>1. /\ HFSE!Max(S) \in S
          /\ \A y \in S : HFSE!Max(S) >= y
      BY HFSE!MaxIntBounded
    <2> QED BY <2>1, <2>q101
  <1>q106.
                    HQI
    <2> USE SMTT("r20")
    <2>q103.
                         \A S : HFST!Cardinality(S) = Cardinality(S)
      BY ZenonT(60) DEF HFST!Cardinality, Cardinality
    <2>q102.
                        \A S : HFST!IsFiniteSet(S) <=> IsFiniteSet(S)
      BY SMTT("r20") DEF HFST!IsFiniteSet, IsFiniteSet
    <2> SUFFICES ASSUME NEW Q1 \in Quorum(InitServer), NEW Q2 \in Quorum(InitServer)
                 PROVE Q1 \cap Q2 # {}
      BY DEF HQI
    <2>1. /\ Q1 \subseteq InitServer /\ Q2 \subseteq InitServer
          /\ Cardinality(Q1) * 2 > Cardinality(InitServer)
          /\ Cardinality(Q2) * 2 > Cardinality(InitServer)
      BY DEF Quorum
    <2> USE <2>1
    <2>2. /\ HFST!IsFiniteSet(InitServer)
          /\ HFST!IsFiniteSet(Q1) /\ HFST!IsFiniteSet(Q2)
      BY FiniteServers, HFST!FS_Subset, <2>q102
    <2>3. /\ Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat
          /\ Cardinality(InitServer) \in Nat
      BY <2>2, HFST!FS_CardinalityType, <2>q103
    <2>4. Cardinality(Q1) + Cardinality(Q2) > Cardinality(InitServer)
      BY <2>3
    <2> QED BY <2>2, <2>4, HFST!FS_MajoritiesIntersect, <2>q103
  <1> QED BY SMTT("r20"), <1>q106, <1>q107, <1>q108 DEF HLib

\* END AGENT HELPERS

THEOREM Spec => []LogInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogInv.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB /\ HInvC)
  BY <1>1, HSpecC, LS4T(60)
<1>3. HInvA /\ HInvB /\ HInvC => LogInv
  BY HLogInvC, HUniqFromA
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_LogInv.tla

THEOREM CommittedIsDurable == Spec => []CommittedIsDurableInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB /\ HInvC)
  BY <1>1, HSpecC, LS4T(60)
<1>3. HInvA /\ HInvB /\ HInvC => CommittedIsDurableInv
  BY HCIDInv
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_CommittedIsDurable.tla

THEOREM ElectionSafety == Spec => []ElectionSafetyInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB)
  BY <1>1, HSpecB, LS4T(60)
<1>3. HInvA /\ HInvB => ElectionSafetyInv
  BY <1>1, HESafe DEF HLib
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_ElectionSafety.tla

THEOREM LeaderCompleteness == Spec => []LeaderCompletenessInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB /\ HInvC)
  BY <1>1, HSpecC, LS4T(60)
<1>3. HInvA /\ HInvB /\ HInvC => LeaderCompletenessInv
  BY HLCInv
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_LeaderCompleteness.tla

THEOREM LogMatching == Spec => []LogMatchingInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB)
  BY <1>1, HSpecB, LS4T(60)
<1>3. HInvA /\ HInvB => LogMatchingInv
  BY HLMatch
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_LogMatching.tla

THEOREM MoreThanOneLeader == Spec => []MoreThanOneLeaderInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => []HInvA
  BY <1>1, HSpecA, LS4T(60)
<1>3. HInvA => MoreThanOneLeaderInv
  BY HMTL
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_MoreThanOneLeader.tla

THEOREM MoreUpToDate == Spec => []MoreUpToDateCorrectInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB /\ HInvC)
  BY <1>1, HSpecC, LS4T(60)
<1>3. HInvA /\ HInvB /\ HInvC => MoreUpToDateCorrectInv
  BY <1>1, HMUTDInv, HUniqFromA DEF HLib
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_MoreUpToDate.tla

THEOREM QuorumLog == Spec => []QuorumLogInv
\* BEGIN AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla
<1> USE SMTT("r20")
<1>1. HLib
  BY HLibProof
<1>2. Spec => [](HInvA /\ HInvB /\ HInvC)
  BY <1>1, HSpecC, LS4T(60)
<1>3. HInvA /\ HInvB /\ HInvC => QuorumLogInv
  BY <1>1, HQLInv DEF HLib
<1> QED BY <1>2, <1>3, LS4T(60)
\* END AGENT PROOF etcd_raft/etcd_raft_QuorumLog.tla
====
