import results.«TLAPS-Bench».proofs.«oswald-wal-chain».Original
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
import VeilRefinement
import VeilChain
import ShrinkVCPremises

veil module OSWALD_v1

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type writer
type gc
type value
type valueSeq
instantiate vs : TLA.TSeq value valueSeq
open TLA

type snapshotMap
instantiate sm : TLA.FinMap Int valueSeq snapshotMap
type chunkMap
instantiate chunks : TLA.FinMap Int value chunkMap
type lsnSet
instantiate lsns : TLA.FinSet Int lsnSet
type observedMap

enum WriterState = {snapshotRecovery, catchupRecovery, validate, ready, updateManifest}
enum GCState = {gcReady, gcDelete}

export OSWALD_v0 (Manifest)
namespace Manifest
export OSWALD_v0.Manifest (mk snapshotLsn gcWatermark version)
end Manifest

immutable individual numWriters : Int
immutable function writerIdx : writer → Int
immutable individual numGcs : Int
immutable function gcIdx : gc → Int
immutable individual numValues : Int
immutable function valueIdx : value → Int
immutable function indexValue : Int → value
immutable individual defaultValue : value
immutable function unspecSnapshot : snapshotMap → Int → valueSeq
immutable individual emptyObserved : observedMap
immutable relation hasObservation : observedMap → Int → valueSeq → Bool
immutable function addObservation : observedMap → Int → valueSeq → observedMap
immutable function unspecObserved : observedMap → Int → valueSeq → Bool
immutable relation observationsConsistent : observedMap → Bool
immutable function chunkKeyExtent : chunkMap → Int
immutable function snapshotKeyExtent : snapshotMap → Int

individual manifest : Manifest
individual chunk : chunkMap
individual snapshots : snapshotMap
function wState : writer → WriterState
function wManifestVersion : writer → Int
function wSafeLsn : writer → Int
function wNextLsn : writer → Int
function wMachineData : writer → valueSeq
function wWritten : writer → lsnSet
function wPendingApply : writer → valueSeq
function gcState : gc → GCState
function gcWm : gc → Int
relation auxUsedValues : value → Bool
individual auxObsSnapshots : observedMap
function auxLog : Int → value
individual auxLogLen : Int

#gen_state

assumption [writers_finite_range] ∀ w : writer, 0 ≤ writerIdx w ∧ writerIdx w < numWriters
assumption [writers_finite_injective] ∀ w1 w2 : writer, writerIdx w1 = writerIdx w2 → w1 = w2
assumption [gcs_finite_range] ∀ g : gc, 0 ≤ gcIdx g ∧ gcIdx g < numGcs
assumption [gcs_finite_injective] ∀ g1 g2 : gc, gcIdx g1 = gcIdx g2 → g1 = g2
-- Bijection onto 0..numValues-1 makes numValues exactly Cardinality(Values).
assumption [values_finite_range] ∀ v : value, 0 ≤ valueIdx v ∧ valueIdx v < numValues
assumption [values_index_inverse] ∀ v : value, indexValue (valueIdx v) = v
assumption [values_index_onto] ∀ i : Int, 0 ≤ i → i < numValues → valueIdx (indexValue i) = i

assumption [seq_length_nonneg] ∀ s : valueSeq, 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : valueSeq) = 0
assumption [seq_extensional] ∀ s t : valueSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ s : valueSeq, ∀ x : value, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ s : valueSeq, ∀ x : value, ∀ i : Int,
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ s : valueSeq, ∀ x : value, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_concat_length] ∀ s t : valueSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ s t : valueSeq, ∀ i : Int,
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [seq_concat_right] ∀ s t : valueSeq, ∀ i : Int,
  TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)

-- An absent entry contributes no value to the identity of a TLA+ function.
assumption [snapshots_ext] ∀ m n : snapshotMap,
  (∀ i : Int, FinMap.has i m ↔ FinMap.has i n) →
  (∀ i : Int, FinMap.has i m → FinMap.lookup m i = FinMap.lookup n i) → m = n
assumption [snapshots_empty] ∀ i : Int, ¬ FinMap.has i (FinMap.empty : snapshotMap)
assumption [snapshots_put_domain] ∀ (m : snapshotMap) (i j : Int) (s : valueSeq),
  FinMap.has j (FinMap.put m i s) ↔ j = i ∨ FinMap.has j m
assumption [snapshots_put_here] ∀ (m : snapshotMap) (i : Int) (s : valueSeq),
  FinMap.lookup (FinMap.put m i s) i = s
assumption [snapshots_put_other] ∀ (m : snapshotMap) (i j : Int) (s : valueSeq),
  j ≠ i → FinMap.has j m → FinMap.lookup (FinMap.put m i s) j = FinMap.lookup m j
assumption [snapshots_erase_domain] ∀ (m : snapshotMap) (i j : Int),
  FinMap.has j (FinMap.erase m i) ↔ j ≠ i ∧ FinMap.has j m
assumption [snapshots_erase_other] ∀ (m : snapshotMap) (i j : Int),
  j ≠ i → FinMap.has j m → FinMap.lookup (FinMap.erase m i) j = FinMap.lookup m j

-- The chunk function and the per-writer set are sparse. Their member
-- formulas are the fields of the original relational encoding.
assumption [chunk_empty] ∀ i : Int, ¬ FinMap.has i (FinMap.empty : chunkMap)
assumption [chunk_put_domain] ∀ (m : chunkMap) (i j : Int) (v : value),
  FinMap.has j (FinMap.put m i v) ↔ j = i ∨ FinMap.has j m
assumption [chunk_put_here] ∀ (m : chunkMap) (i : Int) (v : value),
  FinMap.lookup (FinMap.put m i v) i = v
assumption [chunk_put_other] ∀ (m : chunkMap) (i j : Int) (v : value),
  j ≠ i → FinMap.lookup (FinMap.put m i v) j = FinMap.lookup m j
assumption [chunk_erase_domain] ∀ (m : chunkMap) (i j : Int),
  FinMap.has j (FinMap.erase m i) ↔ j ≠ i ∧ FinMap.has j m
assumption [chunk_erase_other] ∀ (m : chunkMap) (i j : Int),
  j ≠ i → FinMap.lookup (FinMap.erase m i) j = FinMap.lookup m j
assumption [written_empty] ∀ i : Int, ¬ FinSet.mem i (FinSet.empty : lsnSet)
assumption [written_insert] ∀ (s : lsnSet) (i j : Int),
  FinSet.mem j (FinSet.insert i s) ↔ j = i ∨ FinSet.mem j s

-- The outer observation function has the fixed domain WritableLsns.
assumption [observed_range] ∀ (m : observedMap) (i : Int) (s : valueSeq),
  hasObservation m i s → 0 ≤ i ∧ i ≤ numValues
assumption [observed_ext] ∀ m n : observedMap,
  (∀ (i : Int) (s : valueSeq), hasObservation m i s ↔ hasObservation n i s) → m = n
assumption [observed_empty] ∀ (i : Int) (s : valueSeq), ¬ hasObservation emptyObserved i s
assumption [observed_add] ∀ (m : observedMap) (i j : Int) (s t : valueSeq),
  hasObservation (addObservation m i s) j t ↔
    hasObservation m j t ∨ (0 ≤ i ∧ i ≤ numValues ∧ j = i ∧ t = s)

assumption [observations_consistent] ∀ m : observedMap,
  observationsConsistent m ↔
    (∀ i : Int, ∀ s t : valueSeq, hasObservation m i s → hasObservation m i t → s = t) ∧
    (∀ i : Int, ∀ s : valueSeq, hasObservation m i s → TSeq.len s = i) ∧
    (∀ i j : Int, i ≤ j → ∀ s t : valueSeq, hasObservation m i s → hasObservation m j t →
      TSeq.len s ≤ TSeq.len t ∧
        ∀ k : Int, 1 ≤ k → k ≤ TSeq.len s → TSeq.nth s k = TSeq.nth t k)

-- The executable choices scan an interval computed from the current domain.
-- These laws guarantee the interval never excludes a member of the domain.
assumption [chunk_keys_in_extent] ∀ (m : chunkMap) (i : Int),
  FinMap.has i m → -(chunkKeyExtent m) ≤ i ∧ i ≤ chunkKeyExtent m
assumption [snapshot_keys_in_extent] ∀ (m : snapshotMap) (i : Int),
  FinMap.has i m → -(snapshotKeyExtent m) ≤ i ∧ i ≤ snapshotKeyExtent m

ghost relation chunkDef (i : Int) := FinMap.has i chunk
ghost function chunkVal (i : Int) : value := if FinMap.has i chunk then FinMap.lookup chunk i else defaultValue
ghost relation wSnapshottedLsns (w : writer) (i : Int) := FinSet.mem i (wWritten w)

ghost relation SeqPrefixOf (s t : valueSeq) :=
  TSeq.len s ≤ TSeq.len t ∧ ∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i

ghost relation ObservedAt (lsn : Int) (s : valueSeq) :=
  if 0 ≤ lsn ∧ lsn ≤ numValues then hasObservation auxObsSnapshots lsn s
  else unspecObserved auxObsSnapshots lsn s

after_init {
  manifest := { snapshotLsn := 0, gcWatermark := 0, version := 0 }
  chunk := FinMap.empty
  snapshots := FinMap.empty
  wState WW := snapshotRecovery
  wManifestVersion WW := (0 : Int)
  wSafeLsn WW := (0 : Int)
  wNextLsn WW := (1 : Int)
  wMachineData WW := TSeq.empty
  wWritten WW := FinSet.empty
  wPendingApply WW := TSeq.empty
  gcState G := gcReady
  gcWm G := (0 : Int)
  auxUsedValues V := false
  auxObsSnapshots := emptyObserved
  auxLog LL := defaultValue
  auxLogLen := (0 : Int)
}

action SnapshotRecovery (w : writer) {
  require wState w = snapshotRecovery
  wManifestVersion w := manifest.version
  wSafeLsn w := manifest.snapshotLsn
  wNextLsn w := (manifest.snapshotLsn + 1 : Int)
  wMachineData w := if manifest.snapshotLsn = 0 then TSeq.empty else
    if FinMap.has manifest.snapshotLsn snapshots then FinMap.lookup snapshots manifest.snapshotLsn else
      unspecSnapshot snapshots manifest.snapshotLsn
  wPendingApply w := TSeq.empty
  wState w := catchupRecovery
}

action CatchupRecovery (w : writer) {
  require wState w = catchupRecovery
  if FinMap.has (wNextLsn w) chunk then
    wPendingApply w := TSeq.append (wPendingApply w) (FinMap.lookup chunk (wNextLsn w))
    wNextLsn w := (wNextLsn w + 1 : Int)
  else
    wState w := validate
}

procedure ObserveSnapshot (w : writer) {
  let lsn := wNextLsn w - 1
  let snap := TSeq.concat (wMachineData w) (wPendingApply w)
  -- EXCEPT preserves the domain WritableLsns, including at lsn=-1.
  if 0 ≤ lsn ∧ lsn ≤ numValues then
    auxObsSnapshots := addObservation auxObsSnapshots lsn snap
}

action Validate (w : writer) {
  require wState w = validate
  if wManifestVersion w ≠ manifest.version ∧ wSafeLsn w ≤ manifest.gcWatermark then
    wState w := snapshotRecovery
    wPendingApply w := TSeq.empty
  else
    ObserveSnapshot w
    wState w := ready
    wSafeLsn w := wNextLsn w
    wMachineData w := TSeq.concat (wMachineData w) (wPendingApply w)
    wPendingApply w := TSeq.empty
}

action AppendChunk (w : writer) (v : value) {
  require wState w = ready
  require wPendingApply w = TSeq.empty
  require ¬ auxUsedValues v
  if FinMap.has (wNextLsn w) chunk then
    wState w := catchupRecovery
  else
    if wNextLsn w = auxLogLen + 1 then
      auxLog LL := if LL = wNextLsn w then v else auxLog LL
      auxLogLen := auxLogLen + 1
    chunk := FinMap.put chunk (wNextLsn w) v
    wNextLsn w := (wNextLsn w + 1 : Int)
    wPendingApply w := TSeq.append TSeq.empty v
    wState w := validate
    auxUsedValues v := true
}

action WriteSnapshot (w : writer) {
  require wState w = ready
  require wPendingApply w = TSeq.empty
  require wNextLsn w > 1
  let lsn := wNextLsn w - 1
  require ¬ FinMap.has lsn snapshots
  require ¬ wSnapshottedLsns w lsn
  snapshots := FinMap.put snapshots lsn (wMachineData w)
  wState w := updateManifest
  wWritten w := FinSet.insert lsn (wWritten w)
}

action UpdateManifest (w : writer) {
  require wState w = updateManifest
  let lsn := wNextLsn w - 1
  if manifest.snapshotLsn < lsn then
    manifest := { manifest with snapshotLsn := lsn, version := manifest.version + 1 }
  wState w := ready
}

action AdvanceGcWatermark (g : gc) {
  require gcState g = gcReady ∨ (gcState g = gcDelete ∧
    (¬ ∃ lsn : Int, FinMap.has lsn chunk ∧ lsn ≤ gcWm g) ∧
    (¬ ∃ lsn : Int, FinMap.has lsn snapshots ∧ lsn ≤ gcWm g))
  require manifest.snapshotLsn ≠ manifest.gcWatermark
  let newWm := manifest.snapshotLsn
  manifest := { manifest with gcWatermark := newWm, version := manifest.version + 1 }
  gcState g := gcDelete
  gcWm g := newWm
}

action DeleteChunk (g : gc) {
  require gcState g = gcDelete
  let extent := chunkKeyExtent chunk
  let lsn : Int :| -extent ≤ lsn ∧ lsn ≤ extent ∧ FinMap.has lsn chunk ∧ lsn ≤ gcWm g
  chunk := FinMap.erase chunk lsn
}

action DeleteSnapshot (g : gc) {
  require gcState g = gcDelete
  let extent := snapshotKeyExtent snapshots
  let lsn : Int :| -extent ≤ lsn ∧ lsn ≤ extent ∧ FinMap.has lsn snapshots ∧ lsn < gcWm g
  snapshots := FinMap.erase snapshots lsn
}

safety [TypeOK]
  manifest.snapshotLsn ≥ 0 ∧ manifest.gcWatermark ≥ 0 ∧ manifest.version ≥ 0 ∧
  (∀ lsn : Int, FinMap.has lsn chunk → 0 ≤ lsn ∧ lsn ≤ numValues) ∧
  (∀ lsn : Int, FinMap.has lsn snapshots → 0 ≤ lsn ∧ lsn ≤ numValues) ∧
  (∀ w : writer, wManifestVersion w ≥ 0 ∧ wSafeLsn w ≥ 0 ∧ wNextLsn w ≥ 0 ∧
    ∀ lsn : Int, FinSet.mem lsn (wWritten w) → 0 ≤ lsn ∧ lsn ≤ numValues) ∧
  (∀ g : gc, gcWm g ≥ 0)

safety [ConsistentWriterSnapshots]
  (∀ w : writer, wState w = ready →
    TSeq.len (wMachineData w) = wNextLsn w - 1 ∧ ObservedAt (wNextLsn w - 1) (wMachineData w)) ∧
  (∀ w1 w2 : writer, wState w1 = ready ∧ wState w2 = ready ∧
    wNextLsn w1 ≤ wNextLsn w2 → SeqPrefixOf (wMachineData w1) (wMachineData w2))

safety [ConsistentObservedSnapshots] observationsConsistent auxObsSnapshots

-- lemma module Pigeonhole
section
theorem pigeonhole_int_range (g : Int → Int) (n N : Int) (hN : 0 ≤ N)
    (hmap : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ g k ∧ g k < N)
    (hinj : ∀ j k, 1 ≤ j → j ≤ n → 1 ≤ k → k ≤ n → g j = g k → j = k) : n ≤ N := by
  by_cases hn : n ≤ 0
  · omega
  · have h := Finset.card_le_card_of_injOn (s := Finset.Icc (1:Int) n) (t := Finset.Ico (0:Int) N) g
      (by
        intro k hk
        simp only [Finset.coe_Icc, Set.mem_Icc] at hk
        have := hmap k hk.1 hk.2
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact this)
      (by
        intro j hj k hk hjk
        simp only [Finset.coe_Icc, Set.mem_Icc] at hj hk
        exact hinj j k hj.1 hj.2 hk.1 hk.2 hjk)
    simp only [Int.card_Icc, Int.card_Ico] at h
    omega
end

-- The build's draft invariant
-- Draft invariant for the head (v1: ghost log auxLog[1..auxLogLen]).
-- Notation in comments: S = manifest.snapshotLsn, G = manifest.gcWatermark, V = manifest.version,
-- L = auxLog, N = auxLogLen. A catchup/validate writer is "doomed" when
-- wManifestVersion w ≠ V ∧ wSafeLsn w ≤ G (Validate will send it back to recovery).

-- Manifest and GC order.
invariant [gc_le_snap] manifest.gcWatermark ≤ manifest.snapshotLsn
invariant [snap_le_log] manifest.snapshotLsn ≤ auxLogLen
invariant [log_bound] auxLogLen ≤ numValues
invariant [gcwm_le] ∀ g : gc, gcWm g ≤ manifest.gcWatermark

-- Writers.
invariant [wmv_le] ∀ w : writer, wManifestVersion w ≤ manifest.version
invariant [wmv_cur] ∀ w : writer, wManifestVersion w = manifest.version → manifest.snapshotLsn < wNextLsn w
invariant [next_pos] ∀ w : writer, (1 : Int) ≤ wNextLsn w
invariant [next_le_log] ∀ w : writer, wNextLsn w ≤ auxLogLen + 1
invariant [safe_le_next] ∀ w : writer, wState w ≠ snapshotRecovery → wSafeLsn w ≤ wNextLsn w
invariant [ready_safe] ∀ w : writer, (wState w = ready ∨ wState w = updateManifest) → wSafeLsn w = wNextLsn w
invariant [ready_nopend] ∀ w : writer, (wState w = ready ∨ wState w = updateManifest) → wPendingApply w = TSeq.empty
invariant [len_md_pend] ∀ w : writer, wState w ≠ snapshotRecovery →
  TSeq.len (wMachineData w) + TSeq.len (wPendingApply w) = wNextLsn w - 1
invariant [ready_obs] ∀ w : writer, (wState w = ready ∨ wState w = updateManifest) →
  hasObservation auxObsSnapshots (wNextLsn w - 1) (wMachineData w)
invariant [md_len] ∀ w : writer, TSeq.len (wMachineData w) ≤ auxLogLen
invariant [md_log] ∀ (w : writer) (k : Int), (1 : Int) ≤ k → k ≤ TSeq.len (wMachineData w) →
  TSeq.nth (wMachineData w) k = auxLog k
invariant [pend_log] ∀ (w : writer) (j : Int), (wState w = catchupRecovery ∨ wState w = validate) →
  (wManifestVersion w = manifest.version ∨ manifest.gcWatermark < wSafeLsn w) →
  (1 : Int) ≤ j → j ≤ TSeq.len (wPendingApply w) →
  TSeq.nth (wPendingApply w) j = auxLog (TSeq.len (wMachineData w) + j)

-- Snapshots.
invariant [snap_at_S] (0 : Int) < manifest.snapshotLsn → FinMap.has manifest.snapshotLsn snapshots
invariant [snap_um] ∀ w : writer, wState w = updateManifest → manifest.snapshotLsn < wNextLsn w - 1 →
  FinMap.has (wNextLsn w - 1) snapshots
invariant [snap_range] ∀ k : Int, FinMap.has k snapshots → (1 : Int) ≤ k ∧ k ≤ auxLogLen
invariant [snap_len] ∀ k : Int, FinMap.has k snapshots → TSeq.len (FinMap.lookup snapshots k) = k
invariant [snap_log] ∀ (j k : Int), FinMap.has j snapshots → (1 : Int) ≤ k → k ≤ j →
  TSeq.nth (FinMap.lookup snapshots j) k = auxLog k

-- Chunks: present on (G, N], equal to the log above G.
invariant [chunk_range] ∀ k : Int, FinMap.has k chunk → (1 : Int) ≤ k ∧ k ≤ auxLogLen
invariant [chunk_present] ∀ k : Int, manifest.gcWatermark < k → k ≤ auxLogLen → FinMap.has k chunk
invariant [chunk_log] ∀ k : Int, FinMap.has k chunk → manifest.gcWatermark < k → FinMap.lookup chunk k = auxLog k

-- Observations.
invariant [obs_len] ∀ (i : Int) (s : valueSeq), hasObservation auxObsSnapshots i s → TSeq.len s = i
invariant [obs_range] ∀ (i : Int) (s : valueSeq), hasObservation auxObsSnapshots i s → i ≤ auxLogLen
invariant [obs_log] ∀ (i : Int) (s : valueSeq) (k : Int), hasObservation auxObsSnapshots i s →
  (1 : Int) ≤ k → k ≤ i → TSeq.nth s k = auxLog k

-- The log's values are used and distinct; pigeonhole gives room for a fresh value.
invariant [log_used] ∀ k : Int, (1 : Int) ≤ k → k ≤ auxLogLen → auxUsedValues (auxLog k)
invariant [log_inj] ∀ (j k : Int), (1 : Int) ≤ j → j < k → k ≤ auxLogLen → auxLog j ≠ auxLog k
invariant [log_fresh] ∀ v : value, ¬ auxUsedValues v → auxLogLen + 1 ≤ numValues

derive [log_fresh] from [log_used, log_inj]
derive [ConsistentObservedSnapshots] from [obs_len, obs_log]
derive [ConsistentWriterSnapshots] from [md_log, len_md_pend, ready_nopend, ready_obs, next_pos, next_le_log, log_bound]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem log_fresh_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (gc : Type) [gc_dec_eq : DecidableEq.{1} gc]
    [gc_inhabited : Inhabited.{1} gc] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (valueSeq : Type) [valueSeq_dec_eq : DecidableEq.{1} valueSeq]
    [valueSeq_inhabited : Inhabited.{1} valueSeq] [vs : TLA.TSeq value valueSeq] (snapshotMap : Type)
    [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap] [snapshotMap_inhabited : Inhabited.{1} snapshotMap]
    [sm : TLA.FinMap Int valueSeq snapshotMap] (chunkMap : Type) [chunkMap_dec_eq : DecidableEq.{1} chunkMap]
    [chunkMap_inhabited : Inhabited.{1} chunkMap] [chunks : TLA.FinMap Int value chunkMap] (lsnSet : Type)
    [lsnSet_dec_eq : DecidableEq.{1} lsnSet] [lsnSet_inhabited : Inhabited.{1} lsnSet] [lsns : TLA.FinSet Int lsnSet]
    (observedMap : Type) [observedMap_dec_eq : DecidableEq.{1} observedMap]
    [observedMap_inhabited : Inhabited.{1} observedMap] (WriterState : Type)
    [WriterState_dec_eq : DecidableEq.{1} WriterState] [WriterState_inhabited : Inhabited.{1} WriterState]
    [WriterState_Enum : @WriterState_EnumClass WriterState] (GCState : Type) [GCState_dec_eq : DecidableEq.{1} GCState]
    [GCState_inhabited : Inhabited.{1} GCState] [GCState_Enum : @GCState_EnumClass GCState] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState
            __veil_f)
          (State.Label.toCodomain writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState
            __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState
            __veil_f)
          (State.Label.toCodomain writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState
            __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited gc gc_dec_eq gc_inhabited value value_dec_eq value_inhabited
          valueSeq valueSeq_dec_eq valueSeq_inhabited vs snapshotMap snapshotMap_dec_eq snapshotMap_inhabited sm
          chunkMap chunkMap_dec_eq chunkMap_inhabited chunks lsnSet lsnSet_dec_eq lsnSet_inhabited lsns observedMap
          observedMap_dec_eq observedMap_inhabited WriterState WriterState_dec_eq WriterState_inhabited WriterState_Enum
          GCState GCState_dec_eq GCState_inhabited GCState_Enum ρ_sub th) →
        (@log_used ρ σ writer writer_dec_eq writer_inhabited gc gc_dec_eq gc_inhabited value value_dec_eq
            value_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited vs snapshotMap snapshotMap_dec_eq
            snapshotMap_inhabited sm chunkMap chunkMap_dec_eq chunkMap_inhabited chunks lsnSet lsnSet_dec_eq
            lsnSet_inhabited lsns observedMap observedMap_dec_eq observedMap_inhabited WriterState WriterState_dec_eq
            WriterState_inhabited WriterState_Enum GCState GCState_dec_eq GCState_inhabited GCState_Enum χ χ_rep
            χ_rep_lawful σ_sub ρ_sub th st) →
          (@log_inj ρ σ writer writer_dec_eq writer_inhabited gc gc_dec_eq gc_inhabited value value_dec_eq
              value_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited vs snapshotMap snapshotMap_dec_eq
              snapshotMap_inhabited sm chunkMap chunkMap_dec_eq chunkMap_inhabited chunks lsnSet lsnSet_dec_eq
              lsnSet_inhabited lsns observedMap observedMap_dec_eq observedMap_inhabited WriterState WriterState_dec_eq
              WriterState_inhabited WriterState_Enum GCState GCState_dec_eq GCState_inhabited GCState_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@log_fresh ρ σ writer writer_dec_eq writer_inhabited gc gc_dec_eq gc_inhabited value value_dec_eq
              value_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited vs snapshotMap snapshotMap_dec_eq
              snapshotMap_inhabited sm chunkMap chunkMap_dec_eq chunkMap_inhabited chunks lsnSet lsnSet_dec_eq
              lsnSet_inhabited lsns observedMap observedMap_dec_eq observedMap_inhabited WriterState WriterState_dec_eq
              WriterState_inhabited WriterState_Enum GCState GCState_dec_eq GCState_inhabited GCState_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hv
  have hr : ∀ (v : value), 0 ≤ th.valueIdx v ∧ th.valueIdx v < th.numValues := has.2.2.2.2.1
  have hi : ∀ (v : value), th.indexValue (th.valueIdx v) = v := has.2.2.2.2.2.1
  have hinj : ∀ a b : value, th.valueIdx a = th.valueIdx b → a = b := by
    intro a b h
    rw [← hi a, ← hi b, h]
  have hne : ∀ k, 1 ≤ k → k ≤ st.auxLogLen → st.auxLog k ≠ v := by
    intro k h1 h2 he
    have := h_log_used k h1 h2
    rw [he, hv] at this
    exact absurd this (by decide)
  have key := pigeonhole_int_range (fun k => if k = st.auxLogLen + 1 then th.valueIdx v else th.valueIdx (st.auxLog k)) (st.auxLogLen + 1) th.numValues (by have := hr v; omega) ?_ ?_
  · exact key
  · intro k hk1 hk2
    by_cases h : k = st.auxLogLen + 1
    · simp [h]; exact hr v
    · simp [h]; exact hr _
  · intro j k hj1 hj2 hk1 hk2 hjk
    by_cases hj : j = st.auxLogLen + 1 <;> by_cases hk : k = st.auxLogLen + 1
    · omega
    · simp [hj, hk] at hjk
      exact absurd (hinj _ _ hjk).symm (hne k hk1 (by omega))
    · simp [hj, hk] at hjk
      exact absurd (hinj _ _ hjk) (hne j hj1 (by omega))
    · simp [hj, hk] at hjk
      have := hinj _ _ hjk
      by_contra hjne
      rcases lt_or_gt_of_ne hjne with h | h
      · exact h_log_inj j k hj1 h (by omega) this
      · exact h_log_inj k j hk1 h (by omega) this.symm
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/oswald-wal-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end OSWALD_v1
