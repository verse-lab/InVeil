import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V1
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V2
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
#chain_step DropPrevoteBranches : CCF_v1 => CCF_v2
  preserve [LogInv, CommittedLogAppendOnlyProp] from [LogInv, CommittedLogAppendOnlyProp]
  kind modify_action
  state_map s => {
      preVoteStatus := s.preVoteStatus,
      messages := s.messages,
      configurations := s.configurations,
      hasJoined := s.hasJoined,
      retirementCompleted := s.retirementCompleted,
      currentTerm := s.currentTerm,
      leadershipState := s.leadershipState,
      membershipState := s.membershipState,
      votedFor := s.votedFor,
      votedForNil := s.votedForNil,
      isNewFollower := s.isNewFollower,
      logs := s.logs,
      commitIndex := s.commitIndex,
      votesGranted := s.votesGranted,
      sentIndex := s.sentIndex,
      matchIndex := s.matchIndex,
      committedLogViolated := s.committedLogViolated }
  theory_map th => {
      makeEntry := th.makeEntry,
      entryTerm := th.entryTerm,
      entryKind := th.entryKind,
      entryConfig := th.entryConfig,
      entryRetired := th.entryRetired,
      makeMsg := th.makeMsg,
      mtype := th.mtype,
      mterm := th.mterm,
      mlastCommittableTerm := th.mlastCommittableTerm,
      mlastCommittableIndex := th.mlastCommittableIndex,
      misPreVote := th.misPreVote,
      mvoteGranted := th.mvoteGranted,
      mprevLogIndex := th.mprevLogIndex,
      mprevLogTerm := th.mprevLogTerm,
      mentries := th.mentries,
      mcommitIndex := th.mcommitIndex,
      msuccess := th.msuccess,
      mlastLogIndex := th.mlastLogIndex,
      msource := th.msource,
      mdest := th.mdest,
      allServers := th.allServers,
      nilServer := th.nilServer,
      setUnion := th.setUnion,
      setDifference := th.setDifference,
      setIndex := th.setIndex,
      setAt := th.setAt,
      zeroAcks := th.zeroAcks,
      ack := th.ack,
      putAck := th.putAck,
      matching := th.matching,
      maxCommittableIndex := th.maxCommittableIndex,
      lastTermAtMost := th.lastTermAtMost,
      maxConfigIndex := th.maxConfigIndex,
      multipleConfigs := th.multipleConfigs,
      nextConfigIndex := th.nextConfigIndex,
      lastConfigToIndex := th.lastConfigToIndex,
      restrictConfigLower := th.restrictConfigLower,
      restrictConfigUpper := th.restrictConfigUpper,
      configUnion := th.configUnion,
      highestConfigWithNode := th.highestConfigWithNode,
      mergeReconfigs := th.mergeReconfigs,
      retirementIndexLog := th.retirementIndexLog,
      calcMembershipState := th.calcMembershipState,
      allRetired := th.allRetired,
      allRetiredCommittedTxns := th.allRetiredCommittedTxns,
      isRetiredCommittedLog := th.isRetiredCommittedLog,
      finishRetirements := th.finishRetirements,
      hasConsensusWatermark := th.hasConsensusWatermark,
      highestCommittableIndex := th.highestCommittableIndex,
      firstFrom := th.firstFrom,
      hasMessage := th.hasMessage,
      eraseFirst := th.eraseFirst,
      isPrefixSeq := th.isPrefixSeq,
      canBecomeCandidate := th.canBecomeCandidate,
      hasVotes := th.hasVotes,
      termsAgree := th.termsAgree,
      hasConflict := th.hasConflict,
      entriesAgree := th.entriesAgree }
  coupled_by [prevote_disabled, no_prevote_candidate]
  action_map
    Timeout i => Timeout i
    BecomeCandidateFromPreVoteCandidate i => BecomeCandidateFromPreVoteCandidate i
    BecomeLeader i => BecomeLeader i
    ClientRequest i => ClientRequest i
    SignCommittableMessages i => SignCommittableMessages i
    ChangeConfiguration i newConfiguration => ChangeConfiguration i newConfiguration
    AppendRetiredCommitted i => AppendRetiredCommitted i
    AdvanceCommitIndex i j => AdvanceCommitIndex i j
    CheckQuorum i => CheckQuorum i
    SigTermProposeVote i j => SigTermProposeVote i j
    RequestVote i j => RequestVote i j
    AppendEntries i j => AppendEntries i j
    RcvDropIgnoredMessage i j => RcvDropIgnoredMessage i j
    RcvUpdateTerm i j => RcvUpdateTerm i j
    RcvRequestVoteRequest i j => RcvRequestVoteRequest i j
    RcvRequestVoteResponse i j d => RcvRequestVoteResponse i j d
    RcvAppendEntriesRequest i j d => RcvAppendEntriesRequest i j d
    RcvAppendEntriesResponse i j d => RcvAppendEntriesResponse i j d
    RcvProposeVoteRequest i j => RcvProposeVoteRequest i j

end
