import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V4
import results.«TLAPS-Bench».proofs.«hashicorp-raft-chain».V5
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
set_option chain.leafSeconds 480
set_option chain.nativeSeconds 180

set_option chain.relativeProofNames true in
#chain_step ReadSent : HashicorpRaft_v4 => HashicorpRaft_v5
  preserve [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains] from [ElectionSafety, LogMatching, LeaderCompleteness, StateMachineSafety, CommittedEntriesPreserved, ConfigurationSafety, NumericDomains]
  kind modify_action
  state_map s => {
      currentTerm := s.currentTerm,
      votedFor := s.votedFor,
      votedForDef := s.votedForDef,
      logs := s.logs,
      pcRole := s.pcRole,
      commitIndex := s.commitIndex,
      nextIndex := s.nextIndex,
      matchIndex := s.matchIndex,
      votesGranted := s.votesGranted,
      networkMessages := s.networkMessages,
      leaseContact := s.leaseContact,
      diskBlocked := s.diskBlocked,
      committedConfig := s.committedConfig,
      committedConfigIndex := s.committedConfigIndex,
      latestConfigIndex := s.latestConfigIndex,
      latestConfig := s.latestConfig,
      persistedTerm := s.persistedTerm,
      persistedVoteTerm := s.persistedVoteTerm,
      persistedVotedFor := s.persistedVotedFor,
      persistedVotedForDef := s.persistedVotedForDef,
      pendingVoteDef := s.pendingVoteDef,
      pendingVoteCand := s.pendingVoteCand,
      pendingVoteTerm := s.pendingVoteTerm,
      elections := s.elections,
      commits := s.commits,
      sent := s.sent,
      leaderLog := s.leaderLog,
      candLog := s.candLog,
      elecVotes := s.elecVotes,
      elecCfg := s.elecCfg,
      acc := s.acc }
  theory_map th => {
      makeEntry := th.makeEntry,
      entryTerm := th.entryTerm,
      entryKind := th.entryKind,
      entryConfig := th.entryConfig,
      entryValue := th.entryValue,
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
      makeElection := th.makeElection,
      eserver := th.eserver,
      eterm := th.eterm,
      eentries := th.eentries,
      makeCommit := th.makeCommit,
      cserver := th.cserver,
      cterm := th.cterm,
      centries := th.centries,
      setIndex := th.setIndex,
      setAt := th.setAt,
      firstNew := th.firstNew,
      latestConfigIdxIn := th.latestConfigIdxIn,
      allServers := th.allServers,
      isValue := th.isValue,
      NilValue := th.NilValue,
      nilServer := th.nilServer,
      emptyBag := th.emptyBag,
      insertMessage := th.insertMessage,
      removeMessage := th.removeMessage,
      multiplicity := th.multiplicity,
      sendVoteRequests := th.sendVoteRequests }
  coupled_by [NetSent, PersistedTermEq]
  action_map
    Timeout i => Timeout i
    HandleRequestVoteRequest_FollowerReject => HandleRequestVoteRequest_FollowerReject
    HandleRequestVoteRequest_Reject => HandleRequestVoteRequest_Reject
    HandleRequestVoteRequest_GrantSameTerm => HandleRequestVoteRequest_GrantSameTerm
    HandleRequestVoteRequest_GrantHigherTerm => HandleRequestVoteRequest_GrantHigherTerm
    CompletePersistVote i => CompletePersistVote i
    HandleRequestVoteResponse => HandleRequestVoteResponse
    BecomeLeader i => BecomeLeader i
    ClientRequest i v => ClientRequest i v
    ProposeConfigChange i s => ProposeConfigChange i s
    ReplicateEntries i j => ReplicateEntries i j
    SendHeartbeat i j => SendHeartbeat i j
    HandleAppendEntriesRequest => HandleAppendEntriesRequest
    HandleReplicateResponse => HandleReplicateResponse
    HandleHeartbeatResponse => HandleHeartbeatResponse
    AdvanceCommitIndex i => AdvanceCommitIndex i
    CheckLeaderLease i => CheckLeaderLease i
    DiskBlock i => DiskBlock i
    DiskUnblock i => DiskUnblock i
    Crash i => Crash i
    LoseMessage => LoseMessage
    DropStaleMessage => DropStaleMessage

end
