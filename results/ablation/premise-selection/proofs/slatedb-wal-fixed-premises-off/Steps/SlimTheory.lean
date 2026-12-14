import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«slatedb-wal-fixed-premises-off».Original
import results.ablation.«premise-selection».proofs.«slatedb-wal-fixed-premises-off».V1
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
open TLA in
#chain_step SlimTheory : SlateDBWAL_v0 => SlateDBWAL_v1
  preserve [TypeOK, ValidWriters, ConsistentMachineData, ManifestRepresentsCommittedLog] from [TypeOK, ValidWriters, ConsistentMachineData, ManifestRepresentsCommittedLog]
  kind modify_action
  state_map s => {
      manifests := s.manifests,
      bMid := s.bMid,
      bVer := s.bVer,
      wal := s.wal,
      snapshots := s.snapshots,
      wState := s.wState,
      wEpoch := s.wEpoch,
      wmNil := s.wmNil,
      wmId := s.wmId,
      wmEpoch := s.wmEpoch,
      wmReplay := s.wmReplay,
      wmlLoaded := s.wmlLoaded,
      wmlChecked := s.wmlChecked,
      wmlValid := s.wmlValid,
      wNext := s.wNext,
      machineData := s.machineData,
      wReplay := s.wReplay,
      gcType := s.gcType,
      gcState := s.gcState,
      gcLastWal := s.gcLastWal,
      gcbNil := s.gcbNil,
      gcbMid := s.gcbMid,
      gcbVer := s.gcbVer,
      gcmNil := s.gcmNil,
      gcmId := s.gcmId,
      gcmEpoch := s.gcmEpoch,
      gcmReplay := s.gcmReplay,
      used := s.used,
      history := s.history }
  theory_map th => {
      nilL := th.nilL,
      caseNoArm := th.caseNoArm,
      nilMan := th.nilMan,
      nilBnd := th.nilBnd,
      nilWal := th.nilWal,
      numWriters := th.numWriters,
      writerIdx := th.writerIdx,
      numGcols := th.numGcols,
      inGC := th.inGC,
      gcolIdx := th.gcolIdx,
      numValues := th.numValues,
      inValue := th.inValue,
      valueIdx := th.valueIdx,
      dIx := th.dIx,
      dVal := th.dVal,
      nlId := th.nlId,
      nlEpoch := th.nlEpoch,
      nlReplay := th.nlReplay,
      nbMid := th.nbMid,
      nbVer := th.nbVer,
      nilAfterClaim := th.nilAfterClaim,
      nilAfterCommit := th.nilAfterCommit,
      nilAfterBoundaryId := th.nilAfterBoundaryId,
      nilAfterBoundaryVersion := th.nilAfterBoundaryVersion,
      noIntChoice := th.noIntChoice,
      greatestManifest := th.greatestManifest,
      precedingManifest := th.precedingManifest,
      greatestWal := th.greatestWal,
      manifestOutsideNil := th.manifestOutsideNil,
      manifestOutsideId := th.manifestOutsideId,
      manifestOutsideEpoch := th.manifestOutsideEpoch,
      manifestOutsideReplay := th.manifestOutsideReplay,
      snapshotOutside := th.snapshotOutside,
      walOutsideKind := th.walOutsideKind,
      walOutsideValue := th.walOutsideValue,
      useKeyBounds := th.useKeyBounds,
      manifestKeyLo := th.manifestKeyLo,
      manifestKeyHi := th.manifestKeyHi,
      walKeyLo := th.walKeyLo,
      walKeyHi := th.walKeyHi,
      snapshotKeyLo := th.snapshotKeyLo,
      snapshotKeyHi := th.snapshotKeyHi,
      hasWalEntries := th.hasWalEntries,
      hasEarlierManifest := th.hasEarlierManifest,
      manifestKeysTyped := th.manifestKeysTyped,
      walKeysTyped := th.walKeysTyped,
      snapshotKeysTyped := th.snapshotKeysTyped,
      committedLogOK := th.committedLogOK,
      walEmpty := th.walEmpty,
      walHas := th.walHas,
      walEntryKind := th.walEntryKind,
      walEntryEpoch := th.walEntryEpoch,
      walEntryValue := th.walEntryValue,
      walPut := th.walPut,
      walErase := th.walErase }
  action_map
    StartWriter w => StartWriter w
    FindNextWalId w => FindNextWalId w
    ClaimEpoch w => ClaimEpoch w
    CheckBoundary w => CheckBoundary w
    WriteFenceWalEntry w => WriteFenceWalEntry w
    ValidateEpochBeforeWalFenceRetry w => ValidateEpochBeforeWalFenceRetry w
    ValidateEpochBeforeReplay w => ValidateEpochBeforeReplay w
    LoadSnapshot w => LoadSnapshot w
    ReplayWAL w => ReplayWAL w
    ValidateEpochAfterReplay w => ValidateEpochAfterReplay w
    ValidateBeforeNotFound w => ValidateBeforeNotFound w
    AppendEntryToWAL w v => AppendEntryToWAL w v
    WriteSnapshot w => WriteSnapshot w
    CommitSnapshot w => CommitSnapshot w
    StartGC g => StartGC g
    LoadGcBoundary g => LoadGcBoundary g
    ComputeMaxManifestId g => ComputeMaxManifestId g
    AdvanceGcBoundary g => AdvanceGcBoundary g
    DeleteManifest g => DeleteManifest g
    FindLastWalId g => FindLastWalId g
    DeleteWalEntry g => DeleteWalEntry g
    DeleteSnapshot g => DeleteSnapshot g

end
