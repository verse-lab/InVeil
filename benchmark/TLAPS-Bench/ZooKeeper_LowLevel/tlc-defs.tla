CONSTANTS s1, s2
ASSUME Server = {s1, s2}
\* The seed: state 18 of TLC's breadth-first search trace from seed request (4 workers), the first to enable \E i, j \in Server : FollowerProcessPROPOSALInSync(i, j).
InVeil_Seed ==
    /\ connectInfo = ( s1 :>
          [ sid |-> NullPoint,
            syncMode |-> "NONE",
            nlRcv |-> FALSE,
            backup |->
                [ history |->
                      << [ zxid |-> <<0, 1>>,
                           value |-> 0,
                           epoch |-> 0,
                           ackSid |-> {s1, s2} ] >>,
                  committed |-> [zxid |-> <<0, 1>>, index |-> 1] ] ] @@
      s2 :>
          [ sid |-> s1,
            syncMode |-> "DIFF",
            nlRcv |-> FALSE,
            backup |->
                [ history |->
                      << [ zxid |-> <<0, 1>>,
                           value |-> 0,
                           epoch |-> 0,
                           ackSid |-> {s1, s2} ] >>,
                  committed |-> [zxid |-> <<0, 1>>, index |-> 1] ] ] )
    /\ electionMsgs = (s1 :> (s1 :> <<>> @@ s2 :> <<>>) @@ s2 :> (s1 :> <<>> @@ s2 :> <<>>))
    /\ forwarding = (s1 :> {s2} @@ s2 :> {})
    /\ msgs = ( s1 :>
          ( s1 :> <<>> @@
            s2 :>
                << [mtype |-> "PROPOSAL", mzxid |-> <<1, 2>>, mdata |-> 0],
                   [mtype |-> "COMMIT", mzxid |-> <<1, 2>>],
                   [mtype |-> "NEWLEADER", mzxid |-> <<2, 0>>] >> ) @@
      s2 :> (s1 :> <<>> @@ s2 :> <<>>) )
    /\ history = ( s1 :>
          << [zxid |-> <<0, 1>>, value |-> 0, epoch |-> 0, ackSid |-> {s1, s2}],
             [zxid |-> <<1, 1>>, value |-> 0, epoch |-> 1, ackSid |-> {s1, s2}],
             [zxid |-> <<1, 2>>, value |-> 0, epoch |-> 1, ackSid |-> {s1}] >> @@
      s2 :>
          << [zxid |-> <<0, 1>>, value |-> 0, epoch |-> 0, ackSid |-> {s1, s2}],
             [zxid |-> <<1, 1>>, value |-> 0, epoch |-> 1, ackSid |-> {}] >> )
    /\ electing = ( s1 :>
          { [sid |-> s1, peerLastZxid |-> <<-1, -1>>, inQuorum |-> TRUE],
            [sid |-> s2, peerLastZxid |-> <<-1, -1>>, inQuorum |-> TRUE] } @@
      s2 :> {} )
    /\ zabState = (s1 :> "SYNCHRONIZATION" @@ s2 :> "SYNCHRONIZATION")
    /\ recvQueue = (s1 :> <<>> @@ s2 :> <<>>)
    /\ waitNotmsg = (s1 :> TRUE @@ s2 :> TRUE)
    /\ lastProcessed = ( s1 :> [zxid |-> <<1, 2>>, index |-> 3] @@
      s2 :> [zxid |-> <<1, 1>>, index |-> 2] )
    /\ initialHistory = ( s1 :>
          << [zxid |-> <<0, 1>>, value |-> 0, epoch |-> 0, ackSid |-> {s1}],
             [zxid |-> <<1, 1>>, value |-> 0, epoch |-> 1, ackSid |-> {s1}],
             [zxid |-> <<1, 2>>, value |-> 0, epoch |-> 1, ackSid |-> {s1}] >> @@
      s2 :>
          << [zxid |-> <<0, 1>>, value |-> 0, epoch |-> 0, ackSid |-> {s1, s2}],
             [zxid |-> <<1, 1>>, value |-> 0, epoch |-> 1, ackSid |-> {}] >> )
    /\ acceptedEpoch = (s1 :> 2 @@ s2 :> 2)
    /\ connecting = ( s1 :> {[sid |-> s1, connected |-> TRUE], [sid |-> s2, connected |-> TRUE]} @@
      s2 :> {} )
    /\ proposalMsgsLog = { [zxid |-> <<0, 1>>, epoch |-> 0, data |-> 0, source |-> s1],
      [zxid |-> <<0, 1>>, epoch |-> 0, data |-> 0, source |-> s2],
      [zxid |-> <<1, 1>>, epoch |-> 1, data |-> 0, source |-> s1],
      [zxid |-> <<1, 2>>, epoch |-> 1, data |-> 0, source |-> s1],
      [zxid |-> <<1, 2>>, epoch |-> 2, data |-> 0, source |-> s1] }
    /\ leadingVoteSet = (s1 :> {s1, s2} @@ s2 :> {})
    /\ lastCommitted = ( s1 :> [zxid |-> <<0, 1>>, index |-> 1] @@
      s2 :> [zxid |-> <<0, 1>>, index |-> 1] )
    /\ currentEpoch = (s1 :> 2 @@ s2 :> 1)
    /\ receiveVotes = ( s1 :>
          ( s1 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] @@
            s2 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> s1,
                        proposedZxid |-> <<1, 2>>,
                        proposedEpoch |-> 1 ],
                  round |-> 1,
                  version |-> 1 ] ) @@
      s2 :>
          ( s1 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> s1,
                        proposedZxid |-> <<1, 2>>,
                        proposedEpoch |-> 1 ],
                  round |-> 1,
                  version |-> 1 ] @@
            s2 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] ) )
    /\ logicalClock = (s1 :> 1 @@ s2 :> 1)
    /\ learners = (s1 :> {s1, s2} @@ s2 :> {})
    /\ tempMaxEpoch = (s1 :> 2 @@ s2 :> 0)
    /\ lastSnapshot = ( s1 :> [zxid |-> <<0, 1>>, index |-> 1] @@
      s2 :> [zxid |-> <<0, 0>>, index |-> 0] )
    /\ currentVote = ( s1 :>
          [proposedLeader |-> s1, proposedZxid |-> <<1, 2>>, proposedEpoch |-> 1] @@
      s2 :>
          [proposedLeader |-> s1, proposedZxid |-> <<1, 2>>, proposedEpoch |-> 1] )
    /\ status = (s1 :> "ONLINE" @@ s2 :> "ONLINE")
    /\ state = (s1 :> "LEADING" @@ s2 :> "FOLLOWING")
    /\ partition = (s1 :> (s1 :> FALSE @@ s2 :> TRUE) @@ s2 :> (s1 :> TRUE @@ s2 :> FALSE))
    /\ packetsSync = ( s1 :> [committed |-> <<>>, notCommitted |-> <<>>] @@
      s2 :> [committed |-> <<>>, notCommitted |-> <<>>] )
    /\ ackldRecv = (s1 :> {[sid |-> s1, connected |-> TRUE]} @@ s2 :> {})
    /\ outOfElection = ( s1 :>
          ( s1 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] @@
            s2 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] ) @@
      s2 :>
          ( s1 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] @@
            s2 :>
                [ state |-> "LOOKING",
                  vote |->
                      [ proposedLeader |-> NullPoint,
                        proposedZxid |-> <<0, 0>>,
                        proposedEpoch |-> 0 ],
                  round |-> 0,
                  version |-> 0 ] ) )
    /\ epochLeader = <<{s1}, {s1}, {}, {}, {}, {}, {}, {}, {}, {}>>
\* The spec from the seed: upstream's Spec with the seed for Init.
InVeil_SeedSpec == InVeil_Seed /\ [][Next]_vars

\* The instance's request values: upstream's `Value == Nat` makes `CHOOSE v \in Value : TRUE` unbounded; the model's `RequestValue` is 0.
MCValue == {0}
