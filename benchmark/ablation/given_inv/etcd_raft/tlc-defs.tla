CONSTANTS s1, s2, s3

\* Last state (state 53) of ../etcd_raft/tlc-seed-snapshot.trace.txt.
InVeil_SeedSnapshot ==
    /\ config = ( s1 :> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}] @@
      s2 :> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}] )
    /\ votesResponded = (s1 :> {} @@ s2 :> {s1, s2})
    /\ reconfigCount = 0
    /\ commitHistory = { [ term |-> 4,
        entries |->
            << [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]],
               [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]] >>,
        server |-> s2 ] }
    /\ currentTerm = (s1 :> 4 @@ s2 :> 4)
    /\ votedFor = (s1 :> s2 @@ s2 :> s2)
    /\ pendingMessages = ( [ mtype |-> AppendEntriesRequest,
        mterm |-> 4,
        mdest |-> s1,
        msource |-> s2,
        msubtype |-> "heartbeat",
        mprevLogIndex |-> 0,
        mprevLogTerm |-> 0,
        mentries |-> <<>>,
        mcommitIndex |-> 0 ] :>
          3 )
    /\ matchIndex = (s1 :> (s1 :> 0 @@ s2 :> 0) @@ s2 :> (s1 :> 2 @@ s2 :> 2))
    /\ commitIndex = (s1 :> 0 @@ s2 :> 2)
    /\ pendingConfChangeIndex = (s1 :> 0 @@ s2 :> 0)
    /\ durableState = ( s1 :>
          [ config |-> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}],
            currentTerm |-> 4,
            votedFor |-> s2,
            commitIndex |-> 0,
            log |-> 2,
            logEntries |->
                << [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]],
                   [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]] >> ] @@
      s2 :>
          [ config |-> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}],
            currentTerm |-> 4,
            votedFor |-> s2,
            commitIndex |-> 0,
            log |-> 2,
            logEntries |->
                << [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]],
                   [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]] >> ] )
    /\ state = (s1 :> Follower @@ s2 :> Leader)
    /\ electionHistory = {[term |-> 4, entries |-> <<>>, server |-> s2]}
    /\ messages = ( [ mtype |-> AppendEntriesResponse,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s1,
        msubtype |-> "heartbeat",
        msuccess |-> TRUE,
        mmatchIndex |-> 0 ] :>
          1 @@
      [ mtype |-> AppendEntriesResponse,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s1,
        msubtype |-> "app",
        msuccess |-> FALSE,
        mmatchIndex |-> 0 ] :>
          1 @@
      [ mtype |-> AppendEntriesResponse,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s1,
        msubtype |-> "app",
        msuccess |-> TRUE,
        mmatchIndex |-> 2 ] :>
          1 @@
      [ mtype |-> AppendEntriesRequest,
        mterm |-> 4,
        mdest |-> s1,
        msource |-> s2,
        msubtype |-> "app",
        mprevLogIndex |-> 2,
        mprevLogTerm |-> 4,
        mentries |-> <<>>,
        mcommitIndex |-> 0 ] :>
          2 )
    /\ log = ( s1 :>
          << [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]],
             [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]] >> @@
      s2 :>
          << [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]],
             [term |-> 4, type |-> ValueEntry, value |-> [val |-> 0]] >> )
    /\ votesGranted = (s1 :> {} @@ s2 :> {s1, s2})
InVeil_SeedSnapshotSpec == InVeil_SeedSnapshot /\ [][Next]_vars
\* Last state (state 21) of ../etcd_raft/tlc-seed-return-to-follower-3s.trace.txt.
InVeil_SeedReturnToFollower ==
    /\ config = ( s1 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] @@
      s2 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] @@
      s3 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] )
    /\ votesResponded = (s1 :> {s1, s2} @@ s2 :> {} @@ s3 :> {})
    /\ reconfigCount = 0
    /\ commitHistory = {}
    /\ currentTerm = (s1 :> 1 @@ s2 :> 2 @@ s3 :> 1)
    /\ votedFor = (s1 :> s1 @@ s2 :> s2 @@ s3 :> s3)
    /\ pendingMessages = << >>
    /\ matchIndex = ( s1 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) @@
      s2 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) @@
      s3 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) )
    /\ commitIndex = (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0)
    /\ pendingConfChangeIndex = (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0)
    /\ durableState = ( s1 :>
          [ currentTerm |-> 1,
            log |-> 1,
            commitIndex |-> 0,
            votedFor |-> s1,
            config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            logEntries |->
                <<[term |-> 1, type |-> ValueEntry, value |-> [val |-> 0]]>> ] @@
      s2 :>
          [ currentTerm |-> 1,
            log |-> 0,
            commitIndex |-> 0,
            votedFor |-> s1,
            config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            logEntries |-> <<>> ] @@
      s3 :>
          [ currentTerm |-> 0,
            log |-> 0,
            commitIndex |-> 0,
            votedFor |-> Nil,
            config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            logEntries |-> <<>> ] )
    /\ state = (s1 :> Leader @@ s2 :> Candidate @@ s3 :> Candidate)
    /\ electionHistory = {[term |-> 1, entries |-> <<>>, server |-> s1]}
    /\ messages = ( [ mtype |-> RequestVoteResponse,
        mterm |-> 1,
        mdest |-> s1,
        msource |-> s1,
        mvoteGranted |-> TRUE ] :>
          1 @@
      [ mtype |-> RequestVoteRequest,
        mterm |-> 1,
        mdest |-> s3,
        msource |-> s1,
        mlastLogTerm |-> 0,
        mlastLogIndex |-> 0 ] :>
          2 @@
      [ mtype |-> AppendEntriesRequest,
        mterm |-> 1,
        mdest |-> s2,
        msource |-> s1,
        msubtype |-> "app",
        mprevLogIndex |-> 0,
        mentries |-> <<>>,
        mprevLogTerm |-> 0,
        mcommitIndex |-> 0 ] :>
          1 @@
      [ mtype |-> AppendEntriesRequest,
        mterm |-> 1,
        mdest |-> s3,
        msource |-> s1,
        msubtype |-> "app",
        mprevLogIndex |-> 0,
        mentries |-> <<>>,
        mprevLogTerm |-> 0,
        mcommitIndex |-> 0 ] :>
          1 )
    /\ log = ( s1 :> <<[term |-> 1, type |-> ValueEntry, value |-> [val |-> 0]]>> @@
      s2 :> <<>> @@
      s3 :> <<>> )
    /\ votesGranted = (s1 :> {s1, s2} @@ s2 :> {} @@ s3 :> {})
InVeil_SeedReturnToFollowerSpec == InVeil_SeedReturnToFollower /\ [][Next]_vars
\* Last state (state 4) of ../etcd_raft/tlc-seed-conflict-3s.trace.txt.
InVeil_SeedConflict ==
    /\ config = ( s1 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] @@
      s2 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] @@
      s3 :> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}] )
    /\ votesResponded = (s1 :> {} @@ s2 :> {s2, s3} @@ s3 :> {})
    /\ reconfigCount = 0
    /\ commitHistory = {}
    /\ currentTerm = (s1 :> 3 @@ s2 :> 3 @@ s3 :> 4)
    /\ votedFor = (s1 :> s1 @@ s2 :> s2 @@ s3 :> s3)
    /\ pendingMessages = ( [ mtype |-> RequestVoteResponse,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s3,
        mvoteGranted |-> FALSE ] :>
          2 @@
      [ mtype |-> RequestVoteResponse,
        mterm |-> 4,
        mdest |-> s3,
        msource |-> s3,
        mvoteGranted |-> TRUE ] :>
          2 @@
      [ mtype |-> RequestVoteRequest,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s3,
        mlastLogTerm |-> 0,
        mlastLogIndex |-> 0 ] :>
          2 )
    /\ matchIndex = ( s1 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) @@
      s2 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) @@
      s3 :> (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0) )
    /\ commitIndex = (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0)
    /\ pendingConfChangeIndex = (s1 :> 0 @@ s2 :> 0 @@ s3 :> 0)
    /\ durableState = ( s1 :>
          [ config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            currentTerm |-> 3,
            votedFor |-> s1,
            commitIndex |-> 0,
            log |-> 1,
            logEntries |->
                <<[term |-> 1, type |-> ValueEntry, value |-> [val |-> 0]]>> ] @@
      s2 :>
          [ config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            currentTerm |-> 3,
            votedFor |-> s2,
            commitIndex |-> 0,
            log |-> 1,
            logEntries |->
                <<[term |-> 3, type |-> ValueEntry, value |-> [val |-> 0]]>> ] @@
      s3 :>
          [ config |-> [jointConfig |-> <<{s1, s2, s3}, {}>>, learners |-> {}],
            currentTerm |-> 4,
            votedFor |-> s3,
            commitIndex |-> 0,
            log |-> 0,
            logEntries |-> <<>> ] )
    /\ state = (s1 :> Follower @@ s2 :> Leader @@ s3 :> Follower)
    /\ electionHistory = { [term |-> 1, entries |-> <<>>, server |-> s1],
      [term |-> 3, entries |-> <<>>, server |-> s2] }
    /\ messages = ( [ mtype |-> RequestVoteResponse,
        mterm |-> 3,
        mdest |-> s1,
        msource |-> s2,
        mvoteGranted |-> FALSE ] :>
          1 @@
      [ mtype |-> RequestVoteRequest,
        mterm |-> 3,
        mdest |-> s1,
        msource |-> s2,
        mlastLogTerm |-> 0,
        mlastLogIndex |-> 0 ] :>
          2 @@
      [ mtype |-> RequestVoteRequest,
        mterm |-> 3,
        mdest |-> s3,
        msource |-> s2,
        mlastLogTerm |-> 0,
        mlastLogIndex |-> 0 ] :>
          1 @@
      [ mtype |-> AppendEntriesRequest,
        mterm |-> 3,
        mdest |-> s1,
        msource |-> s2,
        mprevLogIndex |-> 0,
        mprevLogTerm |-> 0,
        msubtype |-> "app",
        mentries |-> <<[term |-> 3, type |-> ValueEntry, value |-> [val |-> 0]]>>,
        mcommitIndex |-> 0 ] :>
          1 )
    /\ log = ( s1 :> <<[term |-> 1, type |-> ValueEntry, value |-> [val |-> 0]]>> @@
      s2 :> <<[term |-> 3, type |-> ValueEntry, value |-> [val |-> 0]]>> @@
      s3 :> <<>> )
    /\ votesGranted = (s1 :> {} @@ s2 :> {s2, s3} @@ s3 :> {})
InVeil_SeedConflictSpec == InVeil_SeedConflict /\ [][Next]_vars

\* State 41 of ../etcd_raft/tlc-seed-already-done.trace.txt; BecomeLeader is enabled.
InVeil_SeedElection ==
    /\ config = ( s1 :> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}] @@
      s2 :> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}] )
    /\ votesResponded = (s1 :> {} @@ s2 :> {s1, s2})
    /\ reconfigCount = 0
    /\ commitHistory = {}
    /\ currentTerm = (s1 :> 4 @@ s2 :> 4)
    /\ votedFor = (s1 :> s2 @@ s2 :> s2)
    /\ pendingMessages = ( [ mtype |-> RequestVoteResponse,
        mterm |-> 4,
        mdest |-> s2,
        msource |-> s2,
        mvoteGranted |-> TRUE ] :>
          1 @@
      [ mtype |-> RequestVoteRequest,
        mterm |-> 4,
        mdest |-> s1,
        msource |-> s2,
        mlastLogTerm |-> 0,
        mlastLogIndex |-> 0 ] :>
          1 )
    /\ matchIndex = (s1 :> (s1 :> 0 @@ s2 :> 0) @@ s2 :> (s1 :> 0 @@ s2 :> 0))
    /\ commitIndex = (s1 :> 0 @@ s2 :> 0)
    /\ pendingConfChangeIndex = (s1 :> 0 @@ s2 :> 0)
    /\ durableState = ( s1 :>
          [ currentTerm |-> 4,
            log |-> 0,
            commitIndex |-> 0,
            votedFor |-> s2,
            config |-> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}],
            logEntries |-> <<>> ] @@
      s2 :>
          [ currentTerm |-> 4,
            log |-> 0,
            commitIndex |-> 0,
            votedFor |-> s2,
            config |-> [jointConfig |-> <<{s1, s2}, {}>>, learners |-> {}],
            logEntries |-> <<>> ] )
    /\ state = (s1 :> Follower @@ s2 :> Candidate)
    /\ electionHistory = {}
    /\ messages = << >>
    /\ log = (s1 :> <<>> @@ s2 :> <<>>)
    /\ votesGranted = (s1 :> {} @@ s2 :> {s1, s2})
InVeil_SeedElectionSpec == InVeil_SeedElection /\ [][Next]_vars
