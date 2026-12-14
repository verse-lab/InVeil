import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V1
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V2
import VeilChain.Audit
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false

set_option chain.relativeProofNames true in
open MongoDBData in
open TLA in
#chain_step DeclareTsCoupling : MongoDB_v1 => MongoDB_v2
  preserve [SnapshotIsolation] from [SnapshotIsolation]
  kind modify_action
  state_map s => {
      rtxn := s.rtxn,
      rTxnReadTs := s.rTxnReadTs,
      rInCommit := s.rInCommit,
      rParticipants := s.rParticipants,
      rCatalog := s.rCatalog,
      shardTxnReqs := s.shardTxnReqs,
      shardTxns := s.shardTxns,
      shardPreparedTxns := s.shardPreparedTxns,
      coordVotes := s.coordVotes,
      aborted := s.aborted,
      coordSelf := s.coordSelf,
      coordParticipants := s.coordParticipants,
      coordCommitting := s.coordCommitting,
      msgsPrepare := s.msgsPrepare,
      voteMessages := s.voteMessages,
      msgsAbort := s.msgsAbort,
      commitMessages := s.commitMessages,
      shardOps := s.shardOps,
      ops := s.ops,
      catalog := s.catalog,
      log := s.log,
      commitIndex := s.commitIndex,
      snapActive := s.snapActive,
      snapCommitted := s.snapCommitted,
      snapAborted := s.snapAborted,
      snapPrepared := s.snapPrepared,
      snapTs := s.snapTs,
      snapPrepareTs := s.snapPrepareTs,
      snapValues := s.snapValues,
      snapReadSet := s.snapReadSet,
      txnStatus := s.txnStatus,
      stableTs := s.stableTs,
      oldestTs := s.oldestTs,
      allDurableTs := s.allDurableTs,
      gRt := s.gRt,
      gCt := s.gCt,
      gDone := s.gDone,
      gOff := s.gOff }
  theory_map th => {
      noVersion := th.noVersion,
      txnVersion := th.txnVersion,
      participantsEmpty := th.participantsEmpty,
      participantsLen := th.participantsLen,
      participantShard := th.participantShard,
      participantOps := th.participantOps,
      hasParticipant := th.hasParticipant,
      updateParticipants := th.updateParticipants,
      participantShards := th.participantShards,
      hasShard := th.hasShard,
      makeRequest := th.makeRequest,
      makeCoordRequest := th.makeCoordRequest,
      isCoordEntry := th.isCoordEntry,
      reqKey := th.reqKey,
      reqOp := th.reqOp,
      reqShard := th.reqShard,
      reqCoord := th.reqCoord,
      reqStart := th.reqStart,
      reqReadTs := th.reqReadTs,
      reqParticipants := th.reqParticipants,
      makePrepare := th.makePrepare,
      makeCommit := th.makeCommit,
      makeDurableCommit := th.makeDurableCommit,
      logKind := th.logKind,
      logTs := th.logTs,
      logTxn := th.logTxn,
      logData := th.logData,
      logDurableTs := th.logDurableTs,
      snapshotEmpty := th.snapshotEmpty,
      readSnapshot := th.readSnapshot,
      snapshotAt := th.snapshotAt,
      snapshotHasWrite := th.snapshotHasWrite,
      snapshotPut := th.snapshotPut,
      snapshotWrites := th.snapshotWrites,
      logReadPrefix := th.logReadPrefix,
      makeOperation := th.makeOperation,
      operationKind := th.operationKind,
      operationKey := th.operationKey,
      operationValue := th.operationValue,
      noCommitStamp := th.noCommitStamp,
      timestamped := th.timestamped,
      stampValue := th.stampValue,
      allowedTimestamps := th.allowedTimestamps,
      noValueTs := th.noValueTs,
      emptyMaxChoice := th.emptyMaxChoice,
      maxCommittedTimestamp := th.maxCommittedTimestamp }
  action_map
    RouterTxnStart r tid => RouterTxnStart r tid
    RouterTxnOp r s tid k op => RouterTxnOp r s tid k op
    RouterTxnCoordinateCommit r s tid op => RouterTxnCoordinateCommit r s tid op
    RouterTxnCommitReadOnly r s tid => RouterTxnCommitReadOnly r s tid
    RouterTxnCommitSingleShard r s tid => RouterTxnCommitSingleShard r s tid
    ShardTxnStart s tid => ShardTxnStart s tid
    ShardTxnRead s tid k => ShardTxnRead s tid k
    ShardTxnWrite s tid k => ShardTxnWrite s tid k
    ShardTxnCoordinateCommit s tid _k => ShardTxnCoordinateCommit s tid _k
    ShardTxnCoordinatorRecvCommitVote s tid frm _k => ShardTxnCoordinatorRecvCommitVote s tid frm _k
    ShardTxnCoordinatorDecideCommit s tid _k => ShardTxnCoordinatorDecideCommit s tid _k
    ShardTxnPrepare s tid _k => ShardTxnPrepare s tid _k
    ShardTxnCommit s tid _k => ShardTxnCommit s tid _k
    ShardTxnAbort s tid _k => ShardTxnAbort s tid _k

end
