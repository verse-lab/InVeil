import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V2
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V3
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
#chain_step DropBagsConfig : etcd_raft_v2 => etcd_raft_v3
  preserve [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains] from [LogInv, MoreThanOneLeaderInv, ElectionSafetyInv, LogMatchingInv, QuorumLogInv, MoreUpToDateCorrectInv, LeaderCompletenessInv, CommittedIsDurableInv, NumericDomains]
  kind delete_field
  state_map s => {
      sentMsg := s.sentMsg,
      pendMsg := s.pendMsg,
      currentTerm := s.currentTerm,
      pcRole := s.pcRole,
      votedFor := s.votedFor,
      votedForDef := s.votedForDef,
      logs := s.logs,
      commitIndex := s.commitIndex,
      votesGranted := s.votesGranted,
      matchIndex := s.matchIndex,
      durTerm := s.durTerm,
      durVotedFor := s.durVotedFor,
      durVotedForDef := s.durVotedForDef,
      durLogLen := s.durLogLen,
      durLogEntries := s.durLogEntries,
      durCommitIndex := s.durCommitIndex,
      commits := s.commits,
      elections := s.elections }
  theory_map th => {
      makeMessage := th.makeMessage,
      mtype := th.mtype,
      msubtype := th.msubtype,
      mterm := th.mterm,
      mlastLogTerm := th.mlastLogTerm,
      mlastLogIndex := th.mlastLogIndex,
      mvoteGranted := th.mvoteGranted,
      mprevLogIndex := th.mprevLogIndex,
      mprevLogTerm := th.mprevLogTerm,
      mentries := th.mentries,
      mcommitIndex := th.mcommitIndex,
      msuccess := th.msuccess,
      mmatchIndex := th.mmatchIndex,
      msource := th.msource,
      mdest := th.mdest,
      makeCommit := th.makeCommit,
      cserver := th.cserver,
      cterm := th.cterm,
      centries := th.centries,
      makeElection := th.makeElection,
      eserver := th.eserver,
      eterm := th.eterm,
      eentries := th.eentries,
      setIndex := th.setIndex,
      setAt := th.setAt,
      termAt := th.termAt,
      lastTermOf := th.lastTermOf,
      initServer := th.initServer,
      nilServer := th.nilServer }
  action_map
    Timeout i => Timeout i
    RequestVote i j => RequestVote i j
    AppendEntries i j => AppendEntries i j
    Heartbeat i j => Heartbeat i j
    SendSnapshot i j => SendSnapshot i j
    AppendEntriesToSelf i => AppendEntriesToSelf i
    BecomeLeader i => BecomeLeader i
    ClientRequest i => ClientRequest i
    AdvanceCommitIndex i => AdvanceCommitIndex i
    Ready i => Ready i
    StepDownToFollower i => StepDownToFollower i
    Restart i => Restart i
    Receive_UpdateTerm => Receive_UpdateTerm
    Receive_HandleRequestVoteRequest => Receive_HandleRequestVoteRequest
    Receive_HandleRequestVoteResponse => Receive_HandleRequestVoteResponse
    Receive_DropStaleResponse => stutter
    Receive_HandleAppendEntriesResponse => Receive_HandleAppendEntriesResponse
    Receive_RejectAppendEntriesRequest => Receive_RejectAppendEntriesRequest
    Receive_ReturnToFollowerState => Receive_ReturnToFollowerState
    Receive_AppendEntriesAlreadyDone => Receive_AppendEntriesAlreadyDone
    Receive_ConflictAppendEntriesRequest => Receive_ConflictAppendEntriesRequest
    Receive_NoConflictAppendEntriesRequest => Receive_NoConflictAppendEntriesRequest
    DuplicateMessage => stutter
    DropMessage => stutter

end
