import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Original
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V2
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
set_option chain.leafSeconds 240
set_option chain.nativeSeconds 60

namespace Step_2

#chain_prove "StartWriteMayBlock/2/guard.6" by
  chain_prepare
  rw [wait_graph_reachability] at hguard7
  unfold CahillEvents.hasPath at hguard7
  obtain ⟨p, hlen, h1, hN, hedge⟩ := hguard7
  have h := hedge (TLA.TSeq.len p - 1) (by omega) (by omega)
  have e : TLA.TSeq.len p - 1 + 1 = TLA.TSeq.len p := by omega
  rw [e, hN] at h
  have key : ∃ k', TLA.FinSet.mem x_3 (activeOwners history locks k') = true := by
    obtain ⟨_, h2⟩ := h
    by_cases hx : TLA.TSeq.nth p (TLA.TSeq.len p - 1) = t
    · rw [if_pos hx] at h2
      exact ⟨k, h2.1⟩
    · rw [if_neg hx] at h2
      exact ⟨_, h2.2.1⟩
  obtain ⟨k', hk'⟩ := key
  exact ((active_owners _ _ _ _).1 hk').1.1

#chain_prove "StartWriteMayBlock/2/guard.7" by
  chain_prepare
  rw [wait_graph_reachability] at hguard7
  unfold CahillEvents.hasPath at hguard7
  obtain ⟨p, hlen, h1, hN, hedge⟩ := hguard7
  have h := hedge (TLA.TSeq.len p - 1) (by omega) (by omega)
  have e : TLA.TSeq.len p - 1 + 1 = TLA.TSeq.len p := by omega
  rw [e, hN] at h
  have key : ∃ k', TLA.FinSet.mem x_3 (activeOwners history locks k') = true := by
    obtain ⟨_, h2⟩ := h
    by_cases hx : TLA.TSeq.nth p (TLA.TSeq.len p - 1) = t
    · rw [if_pos hx] at h2
      exact ⟨k, h2.1⟩
    · rw [if_neg hx] at h2
      exact ⟨_, h2.2.1⟩
  obtain ⟨k', hk'⟩ := key
  have hh := ((active_owners _ _ _ _).1 hk').1.2
  exact ⟨fun hc => hh (Or.inl hc), fun ha => hh (Or.inr ha)⟩
end Step_2
open Step_2

set_option chain.useDerivedTransitions true in
set_option chain.pruneCoupledBranches false in
set_option chain.relativeProofNames true in
#chain_step AbstractDeadlock : CahillSSI_v0 => CahillSSI_v2
  preserve [CahillSerializable] from [CahillSerializable]
  kind modify_action
  state_map s => {
      history := s.history,
      locks := s.locks,
      waits := s.waits,
      inConflict := s.inConflict,
      outConflict := s.outConflict,
      holdingSIREADlocks := s.holdingSIREADlocks }
  theory_map th => {
      beginEvent := th.beginEvent,
      commitEvent := th.commitEvent,
      abortEvent := th.abortEvent,
      readEvent := th.readEvent,
      writeEvent := th.writeEvent,
      eventKind := th.eventKind,
      eventTxn := th.eventTxn,
      eventReason := th.eventReason,
      eventKey := th.eventKey,
      eventVersion := th.eventVersion,
      selectHistory := th.selectHistory,
      historyRank := th.historyRank,
      chooseIndex := th.chooseIndex,
      containsEvent := th.containsEvent,
      activeOrFinalized := th.activeOrFinalized,
      aborted := th.aborted,
      readKeys := th.readKeys,
      noTxnChoice := th.noTxnChoice,
      chooseTxn := th.chooseTxn,
      abortLosers := th.abortLosers,
      abortSeq := th.abortSeq,
      locksEmpty := th.locksEmpty,
      locksHold := th.locksHold,
      grantLock := th.grantLock,
      releaseLocks := th.releaseLocks,
      releaseCommitLocks := th.releaseCommitLocks,
      waitsEmpty := th.waitsEmpty,
      hasWait := th.hasWait,
      waitKey := th.waitKey,
      setWait := th.setWait,
      clearWait := th.clearWait,
      clearLoserWaits := th.clearLoserWaits,
      reachesInSerializationGraph := th.reachesInSerializationGraph }
  action_map
    Begin t => Begin t
    Commit t => Commit t
    ChooseToAbort t => ChooseToAbort t
    Read t k => Read t k
    StartWriteMayBlock t k => StartWriteMayBlock t k
    FinishBlockedWrite t => FinishBlockedWrite t
    LegitimateTermination => stutter

end
