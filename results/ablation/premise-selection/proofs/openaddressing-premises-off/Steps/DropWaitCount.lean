import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V3
import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».V4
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
#chain_step DropWaitCount : OpenAddress_v3 => OpenAddress_v4
  preserve [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted] from [CompleteAsSafety, Consistent, Contains, Duplicates, Sorted]
  kind delete_field
  state_map s => {
      tableVal := s.tableVal,
      tableEmpty := s.tableEmpty,
      external := s.external,
      newexternal := s.newexternal,
      evict := s.evict,
      history := s.history,
      pcOf := s.pcOf,
      stackFull := s.stackFull,
      savedEi := s.savedEi,
      savedEj := s.savedEj,
      savedLo := s.savedLo,
      savedLoEmpty := s.savedLoEmpty,
      ei := s.ei,
      ej := s.ej,
      lo := s.lo,
      loEmpty := s.loEmpty,
      fpOf := s.fpOf,
      idxOfW := s.idxOfW,
      idxEmpty := s.idxEmpty,
      resultOf := s.resultOf,
      expectedOf := s.expectedOf,
      expectedEmpty := s.expectedEmpty }
  theory_map th => {
      seqSelect := th.seqSelect,
      seqRank := th.seqRank,
      tblK := th.tblK,
      capL := th.capL,
      minFp := th.minFp,
      maxFp := th.maxFp,
      cardWriter := th.cardWriter,
      cardReader := th.cardReader,
      writerIdx := th.writerIdx,
      inFps := th.inFps,
      hm := th.hm,
      probe := th.probe,
      md := th.md,
      wrp := th.wrp,
      ab := th.ab,
      mn := th.mn,
      monoHomes := th.monoHomes }
  action_map
    PickDone w => PickDone w
    PickChoose w => PickChoose w
    Put w => Put w
    WaitEv w => WaitEv w
    EndWEv w => EndWEv w
    ChkSnc w => ChkSnc w
    Cntns w => Cntns w
    OnSnc w => OnSnc w
    Insrt w => Insrt w
    IsMth w => IsMth w
    Cas w => Cas w
    TryEv w => TryEv w
    WaitIns w => WaitIns w
    EndEv w => EndEv w
    StrIns w => StrIns w
    NestedIns w => NestedIns w
    SetCell w => SetCell w
    Flush w => Flush w
    Rtrn w => Rtrn w

end
