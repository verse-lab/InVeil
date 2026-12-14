import VeilRefinement.TLA
import VeilRefinement.TLA.FinMap
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract (its enumerations copied): the equivalences
are propositional, so they hold for every model. -/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

inductive OpKind where
  | read
  | write

inductive LogKind where
  | prepare
  | commit
  | commitDurable

variable {key txid router shard operation opSeq commitStamp versionValue participantSeq shardSeq : Type}
variable {logEntry logSeq writeMap snapshotMap : Type}
variable [TLA.TSeq logEntry logSeq] [TLA.TSeq operation opSeq] [TLA.TSeq shard shardSeq]
variable [TLA.FinMap key versionValue writeMap]
variable (log : shard → logSeq) (logTs logDurableTs : logEntry → Int) (logKind : logEntry → LogKind)
variable (logTxn : logEntry → txid) (logData : logEntry → writeMap)
variable (snapActive snapCommitted snapAborted snapPrepared shardTxns coordCommitting coordSelf : shard → txid → Prop)
variable (snapTs snapPrepareTs : shard → txid → Int) (snapValues : shard → txid → snapshotMap)
variable (snapshotHasWrite : snapshotMap → key → Prop) (txnVersion : txid → versionValue)
variable (shardOps : shard → txid → opSeq) (ops : txid → opSeq) (catalog : key → shard)
variable (operationKey : operation → key) (operationKind : operation → OpKind) (operationValue : operation → versionValue)
variable (logReadPrefix : logSeq → key → Int → Int → versionValue)
variable (rParticipants : router → txid → participantSeq) (participantsEmpty : participantSeq)
variable (rInCommit : router → txid → Prop) (rTxnReadTs : router → txid → commitStamp) (noCommitStamp : commitStamp)
variable (coordCommitVotes msgsVoteCommit : shard → txid → shard → Int → Prop)
variable (coordParticipants : shard → txid → shardSeq) (participantShards : participantSeq → shardSeq)


theorem split_AgTypeOK_5 :
  (    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      0 ≤ logTs (TSeq.nth (log s) i) ∧
      (logKind (TSeq.nth (log s) i) = LogKind.commitDurable → 0 ≤ logDurableTs (TSeq.nth (log s) i))) ↔
  ((    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      0 ≤ logTs (TSeq.nth (log s) i)) ∧
  (    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      logKind (TSeq.nth (log s) i) = LogKind.commitDurable → 0 ≤ logDurableTs (TSeq.nth (log s) i))) := by
  grind

theorem split_AgTypeOK_7 :
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapTs s t ∧ 0 ≤ snapPrepareTs s t) ↔
  ((    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapTs s t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapPrepareTs s t)) := by
  grind

theorem split_AgS1 :
  (    ∀ (s : shard) (t : txid), shardTxns s t ↔ snapActive s t) ↔
  ((    ∀ (s : shard) (t : txid), shardTxns s t → snapActive s t) ∧
  (    ∀ (s : shard) (t : txid), snapActive s t → shardTxns s t)) := by
  grind

theorem split_AgS3 :
  (    ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapActive s t ∧ ¬ snapAborted s t) ↔
  ((    ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapActive s t) ∧
  (    ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapAborted s t)) := by
  grind

theorem split_AgS10 :
  (    let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      let e := TSeq.nth (log s) i
      agIsCE e →
        (∀ k : key, FinMap.has k (logData e) ↔ snapshotHasWrite (snapValues s (logTxn e)) k) ∧
        (∀ k : key, FinMap.has k (logData e) → FinMap.lookup (logData e) k = txnVersion (logTxn e))) ↔
  ((    let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      let e := TSeq.nth (log s) i
      agIsCE e →
        ∀ k : key, FinMap.has k (logData e) → snapshotHasWrite (snapValues s (logTxn e)) k) ∧
  (    let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      let e := TSeq.nth (log s) i
      agIsCE e →
        ∀ k : key, snapshotHasWrite (snapValues s (logTxn e)) k → FinMap.has k (logData e)) ∧
  (    let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
    ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
      let e := TSeq.nth (log s) i
      agIsCE e →
        ∀ k : key, FinMap.has k (logData e) → FinMap.lookup (logData e) k = txnVersion (logTxn e))) := by
  grind

theorem split_AgO2 :
  (    ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      catalog (operationKey (TSeq.nth (shardOps s t) i)) = s ∧
      (operationKind (TSeq.nth (shardOps s t) i) = OpKind.write →
        operationValue (TSeq.nth (shardOps s t) i) = txnVersion t)) ↔
  ((    ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      catalog (operationKey (TSeq.nth (shardOps s t) i)) = s) ∧
  (    ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      operationKind (TSeq.nth (shardOps s t) i) = OpKind.write →
        operationValue (TSeq.nth (shardOps s t) i) = txnVersion t)) := by
  grind

theorem split_AgO3 :
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agWK (sq : opSeq) (k : key) : Prop :=
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
        operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
    ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
      ∀ k : key, snapshotHasWrite (snapValues s t) k ↔ agWK (shardOps s t) k) ↔
  ((    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agWK (sq : opSeq) (k : key) : Prop :=
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
        operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
    ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
      ∀ k : key, snapshotHasWrite (snapValues s t) k → agWK (shardOps s t) k) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agWK (sq : opSeq) (k : key) : Prop :=
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
        operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
    ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
      ∀ k : key, agWK (shardOps s t) k → snapshotHasWrite (snapValues s t) k)) := by
  grind

theorem split_AgO4 :
  (    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (s : shard) (t : txid), ¬ snapAborted s t →
      ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
        let o := TSeq.nth (shardOps s t) i
        operationKind o = OpKind.read →
          ((∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
              operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
              operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
            operationValue o = txnVersion t) ∧
          ((¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
              operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
              operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
            operationValue o = agSRV s (operationKey o) (snapTs s t))) ↔
  ((    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (s : shard) (t : txid), ¬ snapAborted s t →
      ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
        let o := TSeq.nth (shardOps s t) i
        operationKind o = OpKind.read →
          (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
              operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
              operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
            operationValue o = txnVersion t) ∧
  (    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (s : shard) (t : txid), ¬ snapAborted s t →
      ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
        let o := TSeq.nth (shardOps s t) i
        operationKind o = OpKind.read →
          (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
              operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
              operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
            operationValue o = agSRV s (operationKey o) (snapTs s t))) := by
  grind

theorem split_AgC1 :
  (    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      snapCommitted (catalog (operationKey o)) t ∧
      (∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len (shardOps (catalog (operationKey o)) t) ∧
        TSeq.nth (shardOps (catalog (operationKey o)) t) j = o) ∧
      (operationKind o = OpKind.write → operationValue o = txnVersion t)) ↔
  ((    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      snapCommitted (catalog (operationKey o)) t) ∧
  (    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      ∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len (shardOps (catalog (operationKey o)) t) ∧
        TSeq.nth (shardOps (catalog (operationKey o)) t) j = o) ∧
  (    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      operationKind o = OpKind.write → operationValue o = txnVersion t)) := by
  grind

theorem split_AgC3 :
  (    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      operationKind o = OpKind.read →
        ((∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
          operationValue o = txnVersion t) ∧
        ((¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
          operationValue o =
            agSRV (catalog (operationKey o)) (operationKey o) (snapTs (catalog (operationKey o)) t))) ↔
  ((    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      operationKind o = OpKind.read →
        (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
          operationValue o = txnVersion t) ∧
  (    let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
    ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
      let o := TSeq.nth (ops t) i
      operationKind o = OpKind.read →
        (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
          operationValue o =
            agSRV (catalog (operationKey o)) (operationKey o) (snapTs (catalog (operationKey o)) t))) := by
  grind

theorem split_AgR2 :
  (    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (r : router) (t : txid), ¬ agRtr r t → rParticipants r t = participantsEmpty ∧ ¬ rInCommit r t) ↔
  ((    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (r : router) (t : txid), ¬ agRtr r t → rParticipants r t = participantsEmpty) ∧
  (    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (r : router) (t : txid), ¬ agRtr r t → ¬ rInCommit r t)) := by
  grind

theorem split_AgK1 :
  (    ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
      (∀ (p : shard) (v : Int), ¬ coordCommitVotes s t p v) ∧
      (coordSelf s t → coordParticipants s t = TSeq.append TSeq.empty s)) ↔
  ((    ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
      ∀ (p : shard) (v : Int), ¬ coordCommitVotes s t p v) ∧
  (    ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
      coordSelf s t → coordParticipants s t = TSeq.append TSeq.empty s)) := by
  grind

theorem split_AgK2 :
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (s : shard) (t : txid), coordCommitting s t →
      agStarted s t ∧
      ∃ r : router, agRtr r t ∧ rInCommit r t ∧ coordParticipants s t = participantShards (rParticipants r t)) ↔
  ((    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (s : shard) (t : txid), coordCommitting s t → agStarted s t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
    ∀ (s : shard) (t : txid), coordCommitting s t →
      ∃ r : router, agRtr r t ∧ rInCommit r t ∧ coordParticipants s t = participantShards (rParticipants r t))) := by
  grind

theorem split_AgK3 :
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v →
      agStarted s t ∧ snapPrepared s t ∧ v = snapPrepareTs s t) ↔
  ((    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → agStarted s t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → snapPrepared s t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → v = snapPrepareTs s t)) := by
  grind

theorem split_AgK4 :
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v →
      agStarted p t ∧ snapPrepared p t ∧ v = snapPrepareTs p t) ↔
  ((    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → agStarted p t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → snapPrepared p t) ∧
  (    let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
    ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → v = snapPrepareTs p t)) := by
  grind
