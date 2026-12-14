CONSTANTS w1, w2, w3, g1, v1
WitnessBoot(w) ==
    \/ StartWriter(w)
    \/ FindNextWalId(w)
    \/ ClaimEpoch(w)
    \/ CheckBoundary(w)
    \/ WriteFenceWalEntry(w)
    \/ ValidateEpochBeforeWalFenceRetry(w)
    \/ ValidateEpochBeforeReplay(w)
    \/ LoadSnapshot(w)
    \/ ValidateEpochAfterReplay(w)

WitnessNext ==
    IF wState[w1] # READY THEN WitnessBoot(w1) \/ ReplayWAL(w1)
    ELSE IF auxUsedValues = {} THEN AppendEntryToWAL(w1, v1)
    ELSE IF wState[w2] \notin {REPLAY_WAL, VALIDATE_BEFORE_NOT_FOUND} THEN WitnessBoot(w2)
    ELSE IF wState[w3] # READY /\ wState[w3] # COMMIT_SNAPSHOT THEN WitnessBoot(w3) \/ ReplayWAL(w3)
    ELSE IF ReadLastManifest.replayAfterWalId <= 2 THEN WriteSnapshot(w3) \/ CommitSnapshot(w3)
    ELSE IF 2 \in DOMAIN wal THEN
      \/ StartGC(g1) /\ gcType'[g1] = WAL_GC
      \/ LoadGcBoundary(g1)
      \/ FindLastWalId(g1)
      \/ DeleteWalEntry(g1)
    ELSE ReplayWAL(w2)

WitnessSpec == Init /\ [][WitnessNext]_vars

\* Replay seed reached by WitnessSpec using fixed Next disjuncts.
ReplaySeed ==
    /\ gcState = (g1 :> DELETE)
    /\ auxWrittenEntries = <<[value |-> v1, walId |-> 2]>>
    /\ gcType = (g1 :> WAL_GC)
    /\ wReplayId = (w1 :> 0 @@ w2 :> 2 @@ w3 :> 0)
    /\ boundary = [manifestId |-> 0, version |-> 0]
    /\ wEpoch = (w1 :> 1 @@ w2 :> 2 @@ w3 :> 3)
    /\ gcBoundary = (g1 :> [manifestId |-> 0, version |-> 0])
    /\ wManifestLoad = ( w1 :> [loaded |-> FALSE, checked |-> FALSE, valid |-> FALSE] @@
      w2 :> [loaded |-> FALSE, checked |-> FALSE, valid |-> FALSE] @@
      w3 :> [loaded |-> FALSE, checked |-> FALSE, valid |-> FALSE] )
    /\ wManifest = ( w1 :> [replayAfterWalId |-> 1, id |-> 2, writerEpoch |-> 1] @@
      w2 :> [replayAfterWalId |-> 1, id |-> 3, writerEpoch |-> 2] @@
      w3 :> [replayAfterWalId |-> 5, id |-> 5, writerEpoch |-> 3] )
    /\ wMachineData = (w1 :> <<v1>> @@ w2 :> <<>> @@ w3 :> <<v1>>)
    /\ auxUsedValues = {v1}
    /\ manifest = ( 0 :> [replayAfterWalId |-> 1, id |-> 1, writerEpoch |-> 0] @@
      2 :> [replayAfterWalId |-> 1, id |-> 2, writerEpoch |-> 1] @@
      3 :> [replayAfterWalId |-> 1, id |-> 3, writerEpoch |-> 2] @@
      4 :> [replayAfterWalId |-> 1, id |-> 4, writerEpoch |-> 3] @@
      5 :> [replayAfterWalId |-> 5, id |-> 5, writerEpoch |-> 3] )
    /\ gcLastWalId = (g1 :> 4)
    /\ wState = (w1 :> READY @@ w2 :> VALIDATE_BEFORE_NOT_FOUND @@ w3 :> READY)
    /\ wal = ( 1 :> [kind |-> FENCE, epoch |-> 1] @@
      3 :> [kind |-> FENCE, epoch |-> 2] @@
      4 :> [kind |-> FENCE, epoch |-> 3] )
    /\ gcManifest = (g1 :> [replayAfterWalId |-> 5, id |-> 5, writerEpoch |-> 3])
    /\ snapshot = (4 :> <<v1>>)
    /\ wNextWalId = (w1 :> 3 @@ w2 :> 4 @@ w3 :> 5)

ReplaySeedSpec == ReplaySeed /\ [][Next]_vars
SeedNotReached == ~ReplaySeed
