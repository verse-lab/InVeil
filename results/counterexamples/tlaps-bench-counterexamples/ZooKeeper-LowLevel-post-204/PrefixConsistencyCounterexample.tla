---- MODULE PrefixConsistencyCounterexample ----
EXTENDS ZkV3_7_0

CONSTANTS B, C, D, E, T
VARIABLE pc

RequestValues == {0}

\* Five voters ordered B > C > D > E > T by FastLeaderElection.IdTable.
\* Names used in the concern: B=L, C=g, D=f, E=k, T=h.
ElectB(k) ==
    CASE k = 1 -> FLEHandleNotmsg(B)
      [] k = 2 -> FLEReceiveNotmsg(C, B)
      [] k = 3 -> FLEHandleNotmsg(C)
      [] k = 4 -> FLEReceiveNotmsg(D, B)
      [] k = 5 -> FLEHandleNotmsg(D)
      [] k = 6 -> FLEReceiveNotmsg(D, C)
      [] k = 7 -> FLEHandleNotmsg(D)
      [] k = 8 -> FLEReceiveNotmsg(B, C)
      [] k = 9 -> FLEHandleNotmsg(B)
      [] k = 10 -> FLEReceiveNotmsg(B, D)
      [] k = 11 -> FLEHandleNotmsg(B)
      [] k = 12 -> FLEWaitNewNotmsg(B)
      [] k = 13 -> FLEReceiveNotmsg(C, D)
      [] k = 14 -> FLEHandleNotmsg(C)
      [] k = 15 -> FLEWaitNewNotmsg(C)
      [] k = 16 -> FLEWaitNewNotmsg(D)
      [] k = 17 -> ConnectAndFollowerSendFOLLOWERINFO(B, C)
      [] k = 18 -> ConnectAndFollowerSendFOLLOWERINFO(B, D)
      [] k = 19 -> LeaderProcessFOLLOWERINFO(B, C)
      [] k = 20 -> LeaderProcessFOLLOWERINFO(B, D)
      [] k = 21 -> FollowerProcessLEADERINFO(C, B)
      [] k = 22 -> FollowerProcessLEADERINFO(D, B)
      [] k = 23 -> LeaderProcessACKEPOCH(B, C)
      [] k = 24 -> LeaderProcessACKEPOCH(B, D)
      [] OTHER -> FALSE

EstablishB(k) ==
    CASE k = 0 -> FLENotmsgTimeout(B)
      [] k \in 1..24 -> ElectB(k)
      [] k = 25 -> LeaderSyncFollower(B, C)
      [] k = 26 -> LeaderSyncFollower(B, D)
      [] k = 27 -> FollowerProcessSyncMessage(C, B)
      [] k = 28 -> FollowerProcessNEWLEADER(C, B)
      [] k = 29 -> FollowerProcessSyncMessage(D, B)
      [] k = 30 -> FollowerProcessNEWLEADER(D, B)
      [] k = 31 -> LeaderProcessACKLD(B, C)
      [] k = 32 -> LeaderProcessACKLD(B, D)
      [] k = 33 -> FollowerProcessUPTODATE(C, B)
      [] k = 34 -> FollowerProcessUPTODATE(D, B)
      [] OTHER -> FALSE

\* Let a previously idle server join the already active B epoch.
JoinB(s, k) ==
    CASE k = 0 -> FLEReceiveNotmsg(s, B)
      [] k = 1 -> FLEHandleNotmsg(s)
      [] k = 2 -> FLEReceiveNotmsg(s, C)
      [] k = 3 -> FLEHandleNotmsg(s)
      [] k = 4 -> FLEWaitNewNotmsg(s)
      [] k = 5 -> ConnectAndFollowerSendFOLLOWERINFO(B, s)
      [] k = 6 -> LeaderProcessFOLLOWERINFO(B, s)
      [] k = 7 -> FollowerProcessLEADERINFO(s, B)
      [] k = 8 -> LeaderProcessACKEPOCH(B, s)
      [] k = 9 -> LeaderSyncFollower(B, s)
      [] OTHER -> FALSE

\* T joins while B has only the bootstrap entry.  It later leaves p queued,
\* so B's shutdown returns T to election with history [bootstrap].
JoinT(k) ==
    CASE k \in 35..44 -> JoinB(T, k - 35)
      [] k = 45 -> FollowerProcessSyncMessage(T, B)
      [] k = 46 -> FollowerProcessNEWLEADER(T, B)
      [] k = 47 -> LeaderProcessACKLD(B, T)
      [] k = 48 -> FollowerProcessUPTODATE(T, B)
      [] k = 49 -> LeaderProcessRequest(B)
      [] OTHER -> FALSE

\* E joins after p=(1,1) exists.  Sync sends DIFF, PROPOSAL(p), NEWLEADER.
\* E's ACK is recorded in B.history[2].ackSid but is not a quorum yet.
JoinEAndAckP(k) ==
    CASE k \in 50..59 -> JoinB(E, k - 50)
      [] k = 60 -> FollowerProcessSyncMessage(E, B)
      [] k = 61 -> FollowerProcessPROPOSALInSync(E, B)
      [] k = 62 -> FollowerProcessNEWLEADER(E, B)
      [] k = 63 -> LeaderProcessACKLD(B, E)
      [] k = 64 -> FollowerProcessUPTODATE(E, B)
      [] k = 65 -> LeaderProcessACK(B, E)
      [] k = 66 -> PartitionStart(B, E)
      [] OTHER -> FALSE

\* The old round-0 notification from E is still FIFO-ahead of E's round-1
\* shutdown notification.  B, C and D reply with B's established vote;
\* that out-of-election quorum makes E follow B again.
RejoinEAndCommitP(k) ==
    CASE k = 67 -> FLEReceiveNotmsg(B, E)
      [] k = 68 -> FLEReceiveNotmsg(C, E)
      [] k = 69 -> FLEReceiveNotmsg(D, E)
      [] k = 70 -> FLEReceiveNotmsg(E, B)
      [] k = 71 -> FLEHandleNotmsg(E)
      [] k = 72 -> FLEReceiveNotmsg(E, C)
      [] k = 73 -> FLEHandleNotmsg(E)
      [] k = 74 -> FLEReceiveNotmsg(E, D)
      [] k = 75 -> FLEHandleNotmsg(E)
      [] k = 76 -> FLEReceiveNotmsg(E, D)
      [] k = 77 -> FLEHandleNotmsg(E)
      [] k = 78 -> ConnectAndFollowerSendFOLLOWERINFO(B, E)
      [] k = 79 -> LeaderProcessFOLLOWERINFO(B, E)
      [] k = 80 -> FollowerProcessLEADERINFO(E, B)
      [] k = 81 -> LeaderProcessACKEPOCH(B, E)
      [] k = 82 -> LeaderSyncFollower(B, E)
      [] k = 83 -> FollowerProcessSyncMessage(E, B)
      [] k = 84 -> FollowerProcessPROPOSAL(D, B)
      [] k = 85 -> LeaderProcessACK(B, D)
      \* Drain E's stale round-1 notification while C and T still follow B.
      [] k = 86 -> FLEReceiveNotmsg(C, E)
      [] k = 87 -> FLEReceiveNotmsg(T, E)
      [] k = 88 -> FLEReceiveNotmsg(T, E)
      [] k = 89 -> NodeCrash(B)
      [] OTHER -> FALSE

\* C, E and T all have only the bootstrap log.  Drain old FIFO election
\* messages, elect C, activate epoch 2, and commit q=(2,1).
ElectCAndCommitQ(k) ==
    CASE k = 90 -> FLEHandleNotmsg(C)
      [] k = 91 -> FLEReceiveNotmsg(E, C)
      [] k = 92 -> FLEHandleNotmsg(E)
      [] k = 93 -> FLEReceiveNotmsg(E, C)
      [] k = 94 -> FLEHandleNotmsg(E)
      [] k = 95 -> FLEReceiveNotmsg(T, C)
      [] k = 96 -> FLEHandleNotmsg(T)
      [] k = 97 -> FLEReceiveNotmsg(C, E)
      [] k = 98 -> FLEHandleNotmsg(C)
      [] k = 99 -> FLEReceiveNotmsg(C, T)
      [] k = 100 -> FLEHandleNotmsg(C)
      [] k = 101 -> FLEReceiveNotmsg(C, T)
      [] k = 102 -> FLEHandleNotmsg(C)
      [] k = 103 -> FLEWaitNewNotmsg(C)
      [] k = 104 -> FLEReceiveNotmsg(T, E)
      [] k = 105 -> FLEHandleNotmsg(T)
      [] k = 106 -> FLEWaitNewNotmsg(T)
      [] k = 107 -> FLEReceiveNotmsg(E, T)
      [] k = 108 -> FLEHandleNotmsg(E)
      [] k = 109 -> FLEReceiveNotmsg(E, T)
      [] k = 110 -> FLEHandleNotmsg(E)
      [] k = 111 -> FLEReceiveNotmsg(E, T)
      [] k = 112 -> FLEHandleNotmsg(E)
      [] k = 113 -> FLEReceiveNotmsg(E, T)
      [] k = 114 -> FLEHandleNotmsg(E)
      [] k = 115 -> FLEWaitNewNotmsg(E)
      [] k = 116 -> ConnectAndFollowerSendFOLLOWERINFO(C, E)
      [] k = 117 -> ConnectAndFollowerSendFOLLOWERINFO(C, T)
      [] k = 118 -> LeaderProcessFOLLOWERINFO(C, E)
      [] k = 119 -> LeaderProcessFOLLOWERINFO(C, T)
      [] k = 120 -> FollowerProcessLEADERINFO(E, C)
      [] k = 121 -> FollowerProcessLEADERINFO(T, C)
      [] k = 122 -> LeaderProcessACKEPOCH(C, E)
      [] k = 123 -> LeaderProcessACKEPOCH(C, T)
      [] k = 124 -> LeaderSyncFollower(C, E)
      [] k = 125 -> LeaderSyncFollower(C, T)
      [] k = 126 -> FollowerProcessSyncMessage(E, C)
      [] k = 127 -> FollowerProcessNEWLEADER(E, C)
      [] k = 128 -> FollowerProcessSyncMessage(T, C)
      [] k = 129 -> FollowerProcessNEWLEADER(T, C)
      [] k = 130 -> LeaderProcessACKLD(C, E)
      [] k = 131 -> LeaderProcessACKLD(C, T)
      [] k = 132 -> FollowerProcessUPTODATE(E, C)
      [] k = 133 -> FollowerProcessUPTODATE(T, C)
      [] k = 134 -> LeaderProcessRequest(C)
      [] k = 135 -> FollowerProcessPROPOSAL(E, C)
      [] k = 136 -> FollowerProcessPROPOSAL(T, C)
      [] k = 137 -> LeaderProcessACK(C, E)
      [] k = 138 -> LeaderProcessACK(C, T)
      [] OTHER -> FALSE

Step ==
    IF pc <= 34 THEN EstablishB(pc)
    ELSE IF pc <= 49 THEN JoinT(pc)
    ELSE IF pc <= 66 THEN JoinEAndAckP(pc)
    ELSE IF pc <= 89 THEN RejoinEAndCommitP(pc)
    ELSE ElectCAndCommitQ(pc)

TraceInit == Init /\ pc = 0
TraceNext == Step /\ pc' = pc + 1
TraceVars == <<vars, pc>>
TraceSpec == TraceInit /\ [][TraceNext]_TraceVars /\ WF_TraceVars(TraceNext)

Completed == <>(pc = 139)

PrefixCheckpoint ==
    pc = 67 =>
        /\ state[B] = LEADING
        /\ state[E] = LOOKING
        /\ Len(history[B]) = 2
        /\ history[B][2].zxid = <<1, 1>>
        /\ history[B][2].ackSid = {B, E}
        /\ history[E][2].zxid = <<1, 1>>
        /\ lastCommitted[B].index = 1
        /\ confirmedHistory[B] = <<[zxid |-> BootstrapZxid, value |-> 0]>>

CommittedPCheckpoint ==
    pc = 90 =>
        /\ status[B] = OFFLINE
        /\ confirmedHistory[B] =
             <<[zxid |-> BootstrapZxid, value |-> 0],
               [zxid |-> <<1, 1>>, value |-> 0]>>
        /\ history[E] = <<BootstrapTxn>>
        /\ confirmedHistory[E] = <<[zxid |-> BootstrapZxid, value |-> 0]>>
        /\ history[C] = <<BootstrapTxn>>
        /\ history[T] = <<BootstrapTxn>>
====
