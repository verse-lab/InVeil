import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! Revised symbolic port of OSWALD/OswaldProof/Oswald.tla, pinned by
inference.json. Sequence values are finite functions on 1..TSeq.len, with
unbounded Int lengths and arithmetic. Maps and sets retain explicit domains.
Missing snapshot reads are a fixed theory function of the complete map and key.
All source actions, safety targets, and simultaneous updates are retained. -/

veil module OSWALD_v0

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

@[veil_decl]
structure Manifest where
  snapshotLsn : Int
  gcWatermark : Int
  version : Int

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

#gen_spec

#register_module

end OSWALD_v0
