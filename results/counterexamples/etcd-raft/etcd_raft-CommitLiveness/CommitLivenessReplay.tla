---- MODULE CommitLivenessReplay ----
\* Replays a counterexample to etcd_raft's CommitLiveness with l = s0,
\* Q = {s0, s1}, n = 2. A 15-step prefix is followed by a 6-step loop body.
\* The loop runs MaxLoops times. Each iteration leaves every variable
\* unchanged except for one more copy of the accepted request G in `messages`.
EXTENDS etcd_raftDefs, TLC

CONSTANTS s0, s1, MaxLoops

VARIABLES pc, k, snap

l == s0
Q == {s0, s1}
n == 2
LoopStart == 15
LoopEnd == 21

FullVars == <<pc, k, snap, vars>>

\* Every variable of the original spec except `messages`.
Rest == <<pendingMessages, serverVars, candidateVars, leaderVars, logVars,
          configVars, durableState, historyVars>>

Recv(t, i, j, P(_), H(_, _, _)) ==
    \E m \in DOMAIN messages :
        /\ m.mtype = t /\ m.mdest = i /\ m.msource = j /\ P(m)
        /\ H(i, j, m)

AnyMsg(m) == TRUE
PrevIsOne(m) == m.mprevLogIndex = 1

Step == CASE
       pc = 0  -> Timeout(s0)
    [] pc = 1  -> RequestVote(s0, s0)
    [] pc = 2  -> RequestVote(s0, s1)
    [] pc = 3  -> Ready(s0)
    [] pc = 4  -> \E m \in DOMAIN messages :
                      m.mtype = RequestVoteRequest /\ UpdateTerm(s1, s0, m)
    [] pc = 5  -> Recv(RequestVoteRequest, s1, s0, AnyMsg, HandleRequestVoteRequest)
    [] pc = 6  -> Ready(s1)
    [] pc = 7  -> Recv(RequestVoteResponse, s0, s0, AnyMsg, HandleRequestVoteResponse)
    [] pc = 8  -> Recv(RequestVoteResponse, s0, s1, AnyMsg, HandleRequestVoteResponse)
    [] pc = 9  -> BecomeLeader(s0)
    [] pc = 10 -> ClientRequest(s0, 0)
    [] pc = 11 -> ClientRequest(s0, 0)
    [] pc = 12 -> AppendEntriesToSelf(s0)
    [] pc = 13 -> Ready(s0)
    [] pc = 14 -> Recv(AppendEntriesResponse, s0, s0, AnyMsg, HandleAppendEntriesResponse)
    \* Loop body.
    \* (a) The request SendThrough(s0, s1, 2) sends: prevLogIndex 0, entries 1..2.
    [] pc = 15 -> AppendEntries(s0, s1, <<1, 3>>)
    \* (b) A request that also covers index 2: prevLogIndex 1, entry 2.
    [] pc = 16 -> AppendEntries(s0, s1, <<2, 3>>)
    [] pc = 17 -> Ready(s0)
    \* (d) s1 has an empty log, so it rejects (b).
    [] pc = 18 -> Recv(AppendEntriesRequest, s1, s0, PrevIsOne, HandleAppendEntriesRequest)
    [] pc = 19 -> Ready(s1)
    [] pc = 20 -> Recv(AppendEntriesResponse, s0, s1, AnyMsg, HandleAppendEntriesResponse)
    [] OTHER   -> FALSE

InitReplay == Init /\ pc = 0 /\ k = 0 /\ snap = <<>>

NextReplay ==
    /\ \/ pc < LoopStart
       \/ pc >= LoopStart /\ k < MaxLoops
    /\ Step
    /\ RecordEvents
    /\ IF pc + 1 = LoopEnd
         THEN pc' = LoopStart /\ k' = k + 1
         ELSE pc' = pc + 1 /\ k' = k
    \* Remember the loop entry state (without `messages`) on first arrival.
    /\ snap' = IF pc + 1 = LoopStart THEN Rest' ELSE snap

SpecReplay == InitReplay /\ [][NextReplay]_FullVars

-----------------------------------------------------------------------------
\* Checks.

\* 1. Every replay step is a step of the benchmark's Next.
StepsAreNext == [][Next]_vars

\* 2. Inside the loop, every step satisfies StableReplicationNext(l, Q) and
\*    changes the protocol variables.
StableInLoop ==
    [][pc >= LoopStart => StableReplicationNext(l, Q) /\ vars' /= vars]_FullVars

\* 3. The loop steps that discharge WF/SF obligations.
LoopObligations ==
    [][ /\ pc = 15 => SendThrough(l, s1, n)
        /\ pc = 17 => Ready(s0) /\ RecordEvents
        /\ pc = 18 => ReceiveThrough(l, s1, n)
        /\ pc = 19 => Ready(s1) /\ RecordEvents ]_FullVars

\* 4. Every state of the loop: the antecedent of CommitProgress holds, the
\*    commit index has not reached n, the leader is stable, and every
\*    fairness conjunct that is not taken in the loop is disabled.
LoopState ==
    pc >= LoopStart =>
        /\ CurrentTermEntry(l, n)
        /\ commitIndex[l] < n
        /\ state[l] = Leader /\ \A j \in Q : currentTerm[j] <= currentTerm[l]
        /\ ~ENABLED <<matchIndex[l][l] < n /\ AppendEntriesToSelf(l) /\ RecordEvents>>_vars
        /\ ~ENABLED <<AdvanceCommitIndex(l) /\ RecordEvents>>_vars
        /\ \A j \in Q : ~ENABLED <<ReceiveAckThrough(l, j, n)>>_vars

\* 5. At each return to the loop entry, the state equals the first loop
\*    entry except that `messages` holds k copies of the request from (a).
G == [mtype |-> AppendEntriesRequest, msubtype |-> "app", mterm |-> 1,
      mprevLogIndex |-> 0, mprevLogTerm |-> 0,
      mentries |-> SubSeq(log[s0], 1, 2), mcommitIndex |-> 0,
      msource |-> s0, mdest |-> s1]
LoopEntry ==
    (pc = LoopStart /\ k > 0) =>
        /\ Rest = snap
        /\ messages = [m \in {G} |-> k]

\* Prints the loop entry state, for the record.
ShowEntry ==
    (pc = LoopStart) => PrintT(<<"loop entry", k, messages, matchIndex, commitIndex, log>>)

====
