import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V4
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V5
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
#chain_step DropHistory : CahillSSI_v4 => CahillSSI_v5
  preserve [CahillSerializable] from [CahillSerializable]
  kind delete_field
  state_map s => {
      locks := s.locks,
      waits := s.waits,
      inConflict := s.inConflict,
      outConflict := s.outConflict,
      holdingSIREADlocks := s.holdingSIREADlocks,
      clk := s.clk,
      bt := s.bt,
      ct := s.ct,
      abd := s.abd,
      rd := s.rd,
      wt := s.wt }
  theory_map th => {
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
      clearLoserWaits := th.clearLoserWaits }
  action_map
    Begin t => Begin t
    Commit t => Commit t
    ChooseToAbort t => ChooseToAbort t
    Read t k => Read t k
    StartWriteMayBlock t k => StartWriteMayBlock t k
    FinishBlockedWrite t => FinishBlockedWrite t

end
