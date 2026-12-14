\* `LeaderProcessRequest` with upstream's unbounded `CHOOSE v : TRUE` fixed at 1, the model's `RequestValue` (any fixed value is a model of the CHOOSE); otherwise verbatim.
InVeil_LeaderProcessRequest(i) ==
        /\ IsLeader(i)
        /\ zabState[i] = BROADCAST
        /\ LET request_value == 1
               newTxn == [ zxid   |-> IncZxid(i, LastZxid(i)),
                           value  |-> request_value,
                           ackSid |-> {i},
                           epoch  |-> currentEpoch[i] ]
           IN history' = [history EXCEPT ![i] = Append(@, newTxn) ]
        /\ UNCHANGED <<state, zabState, acceptedEpoch, currentEpoch, lastCommitted,
                    leaderVars, followerVars, electionVars, msgVars, verifyVars>>
