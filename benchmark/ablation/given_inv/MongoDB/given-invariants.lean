invariant [AgTypeOK_2]
  ∀ (r : router) (k : key), rCatalog r k = catalog k

-- AgTypeOK_5, split: each clause below is one conjunct of the source clause.
invariant [AgTypeOK_5_ts]
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    0 ≤ logTs (TSeq.nth (log s) i)

invariant [AgTypeOK_5_durable]
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    logKind (TSeq.nth (log s) i) = LogKind.commitDurable → 0 ≤ logDurableTs (TSeq.nth (log s) i)

-- AgTypeOK_7, split: each clause below is one conjunct of the source clause.
invariant [AgTypeOK_7_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapTs s t

invariant [AgTypeOK_7_prepare_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapPrepareTs s t

invariant [AgTypeOK_10]
  ∀ (s : shard) (t : txid),
    TSeq.len (shardTxnReqs s t) = 0 ∨
    (TSeq.len (shardTxnReqs s t) = 1 ∧
      (isCoordEntry (TSeq.nth (shardTxnReqs s t) 1) ∨
        ((reqOp (TSeq.nth (shardTxnReqs s t) 1) = ReqOp.read ∨
          reqOp (TSeq.nth (shardTxnReqs s t) 1) = ReqOp.write) ∧
         0 ≤ reqReadTs (TSeq.nth (shardTxnReqs s t) 1))))

invariant [AgTypeOK_11]
  ∀ (r : router) (t : txid), rTxnReadTs r t ≠ noCommitStamp → Timestamps (stampValue (rTxnReadTs r t))

invariant [AgTypeOK_12]
  ∀ (r : router) (t : txid) (i : Int), 1 ≤ i → i ≤ participantsLen (rParticipants r t) →
    (participantOps (rParticipants r t) i).hasCoordCommit = false

invariant [AgTypeOK_15]
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → 0 ≤ v

-- AgS1, split: each clause below is one conjunct of the source clause.
invariant [AgS1_txn]
  ∀ (s : shard) (t : txid), shardTxns s t → snapActive s t

invariant [AgS1_active]
  ∀ (s : shard) (t : txid), snapActive s t → shardTxns s t

invariant [AgS2]
  ∀ s : shard, ∃ q : txnOrder,
    ∀ t : txid, shardTxns s t ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ TSeq.len q ∧ TSeq.nth q n = t

-- AgS3, split: each clause below is one conjunct of the source clause.
invariant [AgS3_not_active]
  ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapActive s t

invariant [AgS3_not_aborted]
  ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapAborted s t

invariant [AgS4]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) → snapCommitted s (logTxn (TSeq.nth (log s) i))

invariant [AgS5]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (t : txid), snapCommitted s t →
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ agIsCE (TSeq.nth (log s) i) ∧ logTxn (TSeq.nth (log s) i) = t

invariant [AgS6]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) ∧ agIsCE (TSeq.nth (log s) j) ∧
      logTxn (TSeq.nth (log s) i) = logTxn (TSeq.nth (log s) j) → i = j

invariant [AgS7]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agIsPE (e : logEntry) : Prop := logKind e = LogKind.prepare
  ∀ (s : shard) (t : txid), agStarted s t ∧ snapPrepared s t →
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ agIsPE (TSeq.nth (log s) i) ∧ logTxn (TSeq.nth (log s) i) = t

invariant [AgS8]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) → logTs (TSeq.nth (log s) i) > snapTs s (logTxn (TSeq.nth (log s) i))

invariant [AgS9]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t ∧ snapPrepared s t → snapPrepareTs s t > snapTs s t

-- AgS10, split: each clause below is one conjunct of the source clause.
invariant [AgS10_has]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, FinMap.has k (logData e) → snapshotHasWrite (snapValues s (logTxn e)) k

invariant [AgS10_write]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, snapshotHasWrite (snapValues s (logTxn e)) k → FinMap.has k (logData e)

invariant [AgS10_version]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, FinMap.has k (logData e) → FinMap.lookup (logData e) k = txnVersion (logTxn e)

invariant [AgS11]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t →
    ∀ k : key, snapshotHasWrite (snapValues s t) k → snapshotAt (snapValues s t) k = txnVersion t

invariant [AgS12]
  ∀ (s : shard) (t1 t2 : txid) (k : key),
    t1 ≠ t2 ∧ snapActive s t1 ∧ snapActive s t2 ∧ snapshotHasWrite (snapValues s t1) k →
      ¬ snapshotHasWrite (snapValues s t2) k

invariant [AgS13]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (t : txid) (k : key), snapActive s t ∧ snapshotHasWrite (snapValues s t) k →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log s) →
      agIsCE (TSeq.nth (log s) i) ∧ FinMap.has k (logData (TSeq.nth (log s) i)) →
        logTs (TSeq.nth (log s) i) ≤ snapTs s t

invariant [AgS14]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (k : key) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (log s) →
    i < j ∧ agIsCE (TSeq.nth (log s) i) ∧ FinMap.has k (logData (TSeq.nth (log s) i)) ∧
      agIsCE (TSeq.nth (log s) j) ∧ FinMap.has k (logData (TSeq.nth (log s) j)) →
        logTs (TSeq.nth (log s) i) ≤ snapTs s (logTxn (TSeq.nth (log s) j))

invariant [AgS15]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  let agTrig (s : shard) (t : txid) (k : key) : Prop :=
    ∃ tOther : txid, tOther ≠ t ∧
      ∃ pmind : Int, 1 ≤ pmind ∧ pmind ≤ TSeq.len (log s) ∧
        ∃ cmind : Int, 1 ≤ cmind ∧ cmind ≤ TSeq.len (log s) ∧
          logKind (TSeq.nth (log s) pmind) = LogKind.prepare ∧
          logTxn (TSeq.nth (log s) pmind) = tOther ∧
          logKind (TSeq.nth (log s) cmind) ≠ LogKind.prepare ∧
          logTxn (TSeq.nth (log s) cmind) = tOther ∧
          logTs (TSeq.nth (log s) cmind) ≤ snapTs s t ∧
          FinMap.has k (logData (TSeq.nth (log s) cmind)) ∧
          ¬ snapshotHasWrite (snapValues s t) k
  ∀ (s : shard) (t : txid) (k : key),
    snapActive s t ∧ ¬ snapshotHasWrite (snapValues s t) k ∧ ¬ agTrig s t k →
      snapshotAt (snapValues s t) k = agSRV s k (snapTs s t)

invariant [AgO1]
  ∀ (s : shard) (t : txid), ¬ snapActive s t ∧ ¬ snapCommitted s t → shardOps s t = TSeq.empty

-- AgO2, split: each clause below is one conjunct of the source clause.
invariant [AgO2_shard]
  ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
    catalog (operationKey (TSeq.nth (shardOps s t) i)) = s

invariant [AgO2_version]
  ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
    operationKind (TSeq.nth (shardOps s t) i) = OpKind.write →
      operationValue (TSeq.nth (shardOps s t) i) = txnVersion t

-- AgO3, split: each clause below is one conjunct of the source clause.
invariant [AgO3_op]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agWK (sq : opSeq) (k : key) : Prop :=
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
      operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
  ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
    ∀ k : key, snapshotHasWrite (snapValues s t) k → agWK (shardOps s t) k

invariant [AgO3_snap]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agWK (sq : opSeq) (k : key) : Prop :=
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
      operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
  ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
    ∀ k : key, agWK (shardOps s t) k → snapshotHasWrite (snapValues s t) k

-- AgO4, split: each clause below is one conjunct of the source clause.
invariant [AgO4_own]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (s : shard) (t : txid), ¬ snapAborted s t →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      let o := TSeq.nth (shardOps s t) i
      operationKind o = OpKind.read →
        (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
            operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
          operationValue o = txnVersion t

invariant [AgO4_srv]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (s : shard) (t : txid), ¬ snapAborted s t →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      let o := TSeq.nth (shardOps s t) i
      operationKind o = OpKind.read →
        (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
            operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
          operationValue o = agSRV s (operationKey o) (snapTs s t)

invariant [AgO5]
  ∀ (s : shard) (t t2 : txid) (k : key),
    t ≠ t2 ∧
    (∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (shardOps s t) ∧
      operationKind (TSeq.nth (shardOps s t) i) = OpKind.read ∧ operationKey (TSeq.nth (shardOps s t) i) = k) ∧
    snapActive s t2 ∧ snapPrepared s t2 ∧ snapshotHasWrite (snapValues s t2) k →
      snapPrepareTs s t2 > snapTs s t

-- AgC1, split: each clause below is one conjunct of the source clause.
invariant [AgC1_committed]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    snapCommitted (catalog (operationKey o)) t

invariant [AgC1_shard_op]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    ∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len (shardOps (catalog (operationKey o)) t) ∧
      TSeq.nth (shardOps (catalog (operationKey o)) t) j = o

invariant [AgC1_version]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.write → operationValue o = txnVersion t

invariant [AgC2]
  ∀ (s : shard) (t : txid), snapCommitted s t →
    ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (shardOps s t) →
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (ops t) ∧ TSeq.nth (ops t) i = TSeq.nth (shardOps s t) j

-- AgC3, split: each clause below is one conjunct of the source clause.
invariant [AgC3_own]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.read →
      (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
          operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
        operationValue o = txnVersion t

invariant [AgC3_srv]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.read →
      (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
          operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
        operationValue o =
          agSRV (catalog (operationKey o)) (operationKey o) (snapTs (catalog (operationKey o)) t)

invariant [AgC4]
  ∃ q : txnOrder,
    ∀ t : txid, ops t ≠ TSeq.empty ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ TSeq.len q ∧ TSeq.nth q n = t

invariant [AgR1]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (t : txid) (r1 r2 : router), agRtr r1 t ∧ agRtr r2 t → r1 = r2

-- AgR2, split: each clause below is one conjunct of the source clause.
invariant [AgR2_participants]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (r : router) (t : txid), ¬ agRtr r t → rParticipants r t = participantsEmpty

invariant [AgR2_commit]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (r : router) (t : txid), ¬ agRtr r t → ¬ rInCommit r t

invariant [AgR3]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), agStarted s t →
    ∃ r : router, agRtr r t ∧ hasParticipant (rParticipants r t) s ∧
      snapTs s t = stampValue (rTxnReadTs r t)

invariant [AgR4]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), agStarted s t ∧ (∃ k : key, snapshotHasWrite (snapValues s t) k) →
    ∃ r : router, agRtr r t ∧
      ∃ i : Int, 1 ≤ i ∧ i ≤ participantsLen (rParticipants r t) ∧
        participantShard (rParticipants r t) i = s ∧ (participantOps (rParticipants r t) i).hasWrite = true

invariant [AgR5]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agReqOK (s : shard) (t : txid) (r : router) (q : request) : Prop :=
    (¬ isCoordEntry q ∧ (reqOp q = ReqOp.read ∨ reqOp q = ReqOp.write) ∧ 0 ≤ reqReadTs q ∧
      reqShard q = s ∧ catalog (reqKey q) = s ∧ reqReadTs q = stampValue (rTxnReadTs r t) ∧
      ∃ j : Int, 1 ≤ j ∧ j ≤ participantsLen (rParticipants r t) ∧
        participantShard (rParticipants r t) j = s ∧
        ((reqOp q = ReqOp.read ∧ (participantOps (rParticipants r t) j).hasRead = true) ∨
         (reqOp q = ReqOp.write ∧ (participantOps (rParticipants r t) j).hasWrite = true) ∨
         (reqOp q = ReqOp.coordCommit ∧ (participantOps (rParticipants r t) j).hasCoordCommit = true))) ∨
    (isCoordEntry q ∧ rInCommit r t ∧ reqParticipants q = participantShards (rParticipants r t))
  ∀ (s : shard) (t : txid), shardTxnReqs s t ≠ TSeq.empty →
    ∃ r : router, agRtr r t ∧ agReqOK s t r (TSeq.nth (shardTxnReqs s t) 1)

-- AgK1, split: each clause below is one conjunct of the source clause.
invariant [AgK1_votes]
  ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
    ∀ (p : shard) (v : Int), ¬ coordCommitVotes s t p v

invariant [AgK1_self]
  ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
    coordSelf s t → coordParticipants s t = TSeq.append TSeq.empty s

-- AgK2, split: each clause below is one conjunct of the source clause.
invariant [AgK2_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), coordCommitting s t → agStarted s t

invariant [AgK2_router]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), coordCommitting s t →
    ∃ r : router, agRtr r t ∧ rInCommit r t ∧ coordParticipants s t = participantShards (rParticipants r t)

-- AgK3, split: each clause below is one conjunct of the source clause.
invariant [AgK3_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → agStarted s t

invariant [AgK3_prepared]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → snapPrepared s t

invariant [AgK3_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → v = snapPrepareTs s t

-- AgK4, split: each clause below is one conjunct of the source clause.
invariant [AgK4_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → agStarted p t

invariant [AgK4_prepared]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → snapPrepared p t

invariant [AgK4_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → v = snapPrepareTs p t

invariant [AgK5]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agOnePC (rp : participantSeq) : Prop :=
    participantsLen rp = 1 ∨
      ∀ i : Int, 1 ≤ i → i ≤ participantsLen rp → participantOps rp i = OpSet.singleton ReqOp.read
  let agAllPrep (rp : participantSeq) (t : txid) : Prop :=
    ∀ p : shard, hasParticipant rp p → agStarted p t ∧ snapPrepared p t
  let agTwoPCTs (rp : participantSeq) (t : txid) (m : Int) : Prop :=
    IsTimestampMaximum (fun ts => ∃ p : shard, hasParticipant rp p ∧ snapPrepareTs p t = ts) emptyMaxChoice m
  ∀ (s : shard) (t : txid) (c : commitStamp), msgsCommit s t c →
    ∃ r : router, agRtr r t ∧ rInCommit r t ∧ hasParticipant (rParticipants r t) s ∧
      ((c = noCommitStamp ∧ agOnePC (rParticipants r t)) ∨
       (agAllPrep (rParticipants r t) t ∧
        ∃ m : Int, agTwoPCTs (rParticipants r t) t m ∧
          c = (if timestamped m = noValueTs then noCommitStamp else timestamped m) ∧ 0 ≤ m))

invariant [AgK6]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agOnePC (rp : participantSeq) : Prop :=
    participantsLen rp = 1 ∨
      ∀ i : Int, 1 ≤ i → i ≤ participantsLen rp → participantOps rp i = OpSet.singleton ReqOp.read
  let agAllPrep (rp : participantSeq) (t : txid) : Prop :=
    ∀ p : shard, hasParticipant rp p → agStarted p t ∧ snapPrepared p t
  let agTwoPCTs (rp : participantSeq) (t : txid) (m : Int) : Prop :=
    IsTimestampMaximum (fun ts => ∃ p : shard, hasParticipant rp p ∧ snapPrepareTs p t = ts) emptyMaxChoice m
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∃ r : router, agRtr r (logTxn e) ∧ rInCommit r (logTxn e) ∧
        (snapPrepared s (logTxn e) →
          agAllPrep (rParticipants r (logTxn e)) (logTxn e) ∧
          ∃ m : Int, agTwoPCTs (rParticipants r (logTxn e)) (logTxn e) m ∧ logTs e = m) ∧
        (¬ snapPrepared s (logTxn e) → agOnePC (rParticipants r (logTxn e)))
