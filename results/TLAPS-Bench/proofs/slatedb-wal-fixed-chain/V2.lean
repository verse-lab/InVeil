import VeilChain
import VeilRefinement
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Original

/-! ## 2. Track the latest manifest and WAL entry -/

veil module SlateDBWAL_v2

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 200000

type writer
type gcol
type value
type manifestMap
type walMap
type snapshotMap
type valueSeq
type historySeq
instantiate historyOps : TLA.TSeq (Int × value) historySeq
instantiate values : TLA.TSeq value valueSeq
instantiate snapshotMaps : TLA.FinMap Int valueSeq snapshotMap
open TLA

open SlateDBWAL_v0 (ManifestReading BoundaryFields BoundaryReading)

instantiate manifestMaps : TLA.FinMap Int ManifestReading manifestMap

enum slabel = {LIdle, LFindNextWalId, LClaimEpoch, LCheckBoundary, LWriteFence,
               LValidateBeforeRetry, LValidateBeforeReplay,
               LValidateAfterReplay, LValidateBeforeNotFound, LLoadSnapshot, LReplayWal, LReady,
               LCommitSnapshot, LFenced, LNotFound, LManifestGc, LWalGc,
               LLoadBoundary, LComputeBoundary, LAdvanceBoundary,
               LFindLastWalId, LDelete, LDone, LData, LFence, LIllegalState,
               LNotALabel}

-- `NIL`, as a value `gcType` can hold
immutable individual nilL : slabel
-- Fixed Boolean interpretation of an action CASE with no applicable arm.
immutable individual caseNoArm : Bool
-- `NIL` as a record, if it is one (`SentinelDomain` excludes source `Nat`-field
-- records): `nilMan i e rp` iff `NIL = [id |-> i, writerEpoch |-> e,
-- replayAfterWalId |-> rp]`, `nilBnd m v` iff `NIL = [manifestId |-> m,
-- version |-> v]`, `nilWal k e x` iff `NIL` is the WAL object of kind `k`,
-- epoch `e` (and value `x`; a FENCE object has no value).
immutable relation nilMan : Int → Int → Int → Bool
immutable relation nilBnd : Int → Int → Bool
immutable relation nilWal : slabel → Int → value → Bool
-- `IsFiniteSet(Writers/GarbageCollectors/Values)` (`ASSUME FiniteDomains`):
-- each sort injects into `0 .. n-1`. These are theory constants, so every
-- verification condition quantifies over them: `IsFiniteSet` with its
-- existentials Skolemized.
immutable individual numWriters : Int
immutable function writerIdx : writer → Int
immutable individual numGcols : Int
immutable relation inGC : gcol → Bool
immutable function gcolIdx : gcol → Int
immutable individual numValues : Int
immutable relation inValue : value → Bool
immutable function valueIdx : value → Int

-- manifest : id ⇀ [id, writerEpoch, replayAfterWalId]
individual manifests : manifestMap
-- boundary : [manifestId, version]
individual bMid : Int
individual bVer : Int
-- wal : id ⇀ [kind, epoch, value] (FENCE objects have no `value`)
individual wal : walMap
-- snapshot : id ⇀ Seq(Values)
individual snapshots : snapshotMap

-- writerVars
function wState : writer → slabel
function wEpoch : writer → Int
relation wmNil : writer → Bool
function wmId : writer → Int
function wmEpoch : writer → Int
function wmReplay : writer → Int
relation wmlLoaded : writer → Bool
relation wmlChecked : writer → Bool
relation wmlValid : writer → Bool
function wNext : writer → Int
function machineData : writer → valueSeq
function wReplay : writer → Int

-- gcVars
function gcType : gcol → slabel
function gcState : gcol → slabel
function gcLastWal : gcol → Int
relation gcbNil : gcol → Bool
function gcbMid : gcol → Int
function gcbVer : gcol → Int
relation gcmNil : gcol → Bool
function gcmId : gcol → Int
function gcmEpoch : gcol → Int
function gcmReplay : gcol → Int

-- auxVars
relation used : value → Bool
individual history : historySeq

-- Ghost: the greatest manifest key and the greatest WAL position (0 for an empty WAL).
individual lastM : Int
individual lastW : Int

-- Defaults of a value function outside its domain relation or sequence length.
immutable individual dIx : Int
immutable individual dVal : value
-- `NIL.f`, one fixed but unspecified value for each field: NIL.id,
-- NIL.writerEpoch, NIL.replayAfterWalId; NIL.manifestId, NIL.version.
immutable individual nlId : Int
immutable individual nlEpoch : Int
immutable individual nlReplay : Int
immutable individual nbMid : Int
immutable individual nbVer : Int

-- For an unrepresented NIL shape, these EXCEPT readings have fixed
-- results. NIL is a single theory value, so only the replacements vary.
immutable function nilAfterClaim : Int → Int → ManifestReading
immutable function nilAfterCommit : Int → Int → ManifestReading
immutable function nilAfterBoundaryId : Int → BoundaryReading
immutable function nilAfterBoundaryVersion : Int → BoundaryFields

-- All choices with an empty candidate predicate share the same Int result.
immutable individual noIntChoice : Int
immutable function greatestManifest : manifestMap → Int
immutable function precedingManifest : manifestMap → Int → Int
immutable function greatestWal : walMap → Int
immutable function manifestOutsideNil : manifestMap → Int → Bool
immutable function manifestOutsideId : manifestMap → Int → Int
immutable function manifestOutsideEpoch : manifestMap → Int → Int
immutable function manifestOutsideReplay : manifestMap → Int → Int
immutable function snapshotOutside : snapshotMap → Int → valueSeq
immutable function walOutsideKind : walMap → Int → slabel
immutable function walOutsideValue : walMap → Int → value

-- The configured map domains may use a finite integer range. The flag
-- is independent of state and leaves all symbolic map carriers available.
immutable individual useKeyBounds : Bool
immutable function manifestKeyLo : manifestMap → Int
immutable function manifestKeyHi : manifestMap → Int
immutable function walKeyLo : walMap → Int
immutable function walKeyHi : walMap → Int
immutable function snapshotKeyLo : snapshotMap → Int
immutable function snapshotKeyHi : snapshotMap → Int
immutable relation hasWalEntries : walMap → Bool
immutable relation hasEarlierManifest : manifestMap → Int → Bool
immutable relation manifestKeysTyped : manifestMap → Bool
immutable relation walKeysTyped : walMap → Bool
immutable relation snapshotKeysTyped : snapshotMap → Bool
immutable relation committedLogOK : snapshotMap → walMap → historySeq → Int → Bool

immutable individual walEmpty : walMap
immutable relation walHas : walMap → Int → Bool
immutable function walEntryKind : walMap → Int → slabel
immutable function walEntryEpoch : walMap → Int → Int
immutable function walEntryValue : walMap → Int → value
immutable function walPut : walMap → Int → slabel → Int → value → walMap
immutable function walErase : walMap → Int → walMap

#gen_state

-- Extensional sequence identity includes length and its in-domain entries.
-- The signed length carrier retains the existing typed CASE havoc.
assumption [seq_ext] ∀ s t : valueSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_empty] TSeq.len (TSeq.empty : valueSeq) = 0
assumption [seq_append_len] ∀ (s : valueSeq) (x : value), TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_old] ∀ (s : valueSeq) (x : value) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_new] ∀ (s : valueSeq) (x : value),
  0 ≤ TSeq.len s → TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

assumption [history_ext] ∀ s t : historySeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [history_empty] TSeq.len (TSeq.empty : historySeq) = 0
assumption [history_append_len] ∀ (s : historySeq) (x : Int × value), TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [history_append_old] ∀ (s : historySeq) (x : Int × value) (i : Int),
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [history_append_new] ∀ (s : historySeq) (x : Int × value),
  0 ≤ TSeq.len s → TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

assumption [manifest_ext] ∀ m n : manifestMap,
  (∀ j : Int, FinMap.has j m ↔ FinMap.has j n) →
  (∀ j : Int, FinMap.has j m →
    (FinMap.lookup m j).id = (FinMap.lookup n j).id ∧
    (FinMap.lookup m j).epoch = (FinMap.lookup n j).epoch ∧
    (FinMap.lookup m j).replay = (FinMap.lookup n j).replay) → m = n
assumption [manifest_empty] ∀ i : Int, ¬ FinMap.has i (FinMap.empty : manifestMap)
assumption [manifest_put_domain] ∀ (m : manifestMap) (i j : Int) (id : Int) (e : Int) (r : Int),
  FinMap.has j (FinMap.put m i (ManifestReading.mk id e r)) ↔ i = j ∨ FinMap.has j m
assumption [manifest_put_here] ∀ (m : manifestMap) (i : Int) (id : Int) (e : Int) (r : Int),
  (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) i).id = id ∧
  (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) i).epoch = e ∧
  (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) i).replay = r
assumption [manifest_put_other] ∀ (m : manifestMap) (i j : Int) (id : Int) (e : Int) (r : Int),
  j ≠ i → FinMap.has j m →
    (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) j).id = (FinMap.lookup m j).id ∧
    (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) j).epoch = (FinMap.lookup m j).epoch ∧
    (FinMap.lookup (FinMap.put m i (ManifestReading.mk id e r)) j).replay = (FinMap.lookup m j).replay
assumption [manifest_erase_domain] ∀ (m : manifestMap) (i j : Int),
  FinMap.has j (FinMap.erase m i) ↔ j ≠ i ∧ FinMap.has j m
assumption [manifest_erase_other] ∀ (m : manifestMap) (i j : Int),
  j ≠ i → FinMap.has j m →
    (FinMap.lookup (FinMap.erase m i) j).id = (FinMap.lookup m j).id ∧
    (FinMap.lookup (FinMap.erase m i) j).epoch = (FinMap.lookup m j).epoch ∧
    (FinMap.lookup (FinMap.erase m i) j).replay = (FinMap.lookup m j).replay

assumption [wal_ext] ∀ m n : walMap,
  (∀ j : Int, walHas m j ↔ walHas n j) →
  (∀ j : Int, walHas m j →
    walEntryKind m j = walEntryKind n j ∧
    walEntryEpoch m j = walEntryEpoch n j ∧
    (walEntryKind n j ≠ LFence → walEntryValue m j = walEntryValue n j)) → m = n
assumption [wal_empty] ∀ i : Int, ¬ walHas walEmpty i
assumption [wal_put_domain] ∀ (m : walMap) (i j : Int) (k : slabel) (e : Int) (x : value),
  walHas (walPut m i k e x) j ↔ i = j ∨ walHas m j
assumption [wal_put_here] ∀ (m : walMap) (i : Int) (k : slabel) (e : Int) (x : value),
  walEntryKind (walPut m i k e x) i = k ∧
  walEntryEpoch (walPut m i k e x) i = e ∧
  (k ≠ LFence → walEntryValue (walPut m i k e x) i = x)
assumption [wal_put_other] ∀ (m : walMap) (i j : Int) (k : slabel) (e : Int) (x : value),
  j ≠ i → walHas m j →
    walEntryKind (walPut m i k e x) j = walEntryKind m j ∧
    walEntryEpoch (walPut m i k e x) j = walEntryEpoch m j ∧
    (walEntryKind m j ≠ LFence → walEntryValue (walPut m i k e x) j = walEntryValue m j)
assumption [wal_erase_domain] ∀ (m : walMap) (i j : Int),
  walHas (walErase m i) j ↔ j ≠ i ∧ walHas m j
assumption [wal_erase_other] ∀ (m : walMap) (i j : Int),
  j ≠ i → walHas m j →
    walEntryKind (walErase m i) j = walEntryKind m j ∧
    walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧
    (walEntryKind m j ≠ LFence → walEntryValue (walErase m i) j = walEntryValue m j)

assumption [snapshot_ext] ∀ m n : snapshotMap,
  (∀ j : Int, FinMap.has j m ↔ FinMap.has j n) →
  (∀ j : Int, FinMap.has j m →
    FinMap.lookup m j = FinMap.lookup n j) → m = n
assumption [snapshot_empty] ∀ i : Int, ¬ FinMap.has i (FinMap.empty : snapshotMap)
assumption [snapshot_put_domain] ∀ (m : snapshotMap) (i j : Int) (s : valueSeq),
  FinMap.has j (FinMap.put m i s) ↔ i = j ∨ FinMap.has j m
assumption [snapshot_put_here] ∀ (m : snapshotMap) (i : Int) (s : valueSeq),
  FinMap.lookup (FinMap.put m i s) i = s
assumption [snapshot_put_other] ∀ (m : snapshotMap) (i j : Int) (s : valueSeq),
  j ≠ i → FinMap.has j m →
    FinMap.lookup (FinMap.put m i s) j = FinMap.lookup m j
assumption [snapshot_erase_domain] ∀ (m : snapshotMap) (i j : Int),
  FinMap.has j (FinMap.erase m i) ↔ j ≠ i ∧ FinMap.has j m
assumption [snapshot_erase_other] ∀ (m : snapshotMap) (i j : Int),
  j ≠ i → FinMap.has j m →
    FinMap.lookup (FinMap.erase m i) j = FinMap.lookup m j

theory ghost relation IsGreatestManifest (m : manifestMap) (i : Int) :=
  FinMap.has i m ∧ ∀ j : Int, FinMap.has j m → j ≤ i
theory ghost relation IsPrecedingManifest (m : manifestMap) (bound i : Int) :=
  FinMap.has i m ∧ i < bound ∧ ¬ ∃ j : Int, FinMap.has j m ∧ j < bound ∧ j > i
theory ghost relation IsGreatestWal (m : walMap) (i : Int) :=
  walHas m i ∧ ∀ j : Int, walHas m j → j ≤ i

assumption [greatest_manifest] ∀ m : manifestMap,
  IsGreatestManifest m (greatestManifest m) ∨
    ((¬ ∃ i : Int, IsGreatestManifest m i) ∧ greatestManifest m = noIntChoice)
assumption [preceding_manifest] ∀ (m : manifestMap) (bound : Int),
  IsPrecedingManifest m bound (precedingManifest m bound) ∨
    ((¬ ∃ i : Int, IsPrecedingManifest m bound i) ∧ precedingManifest m bound = noIntChoice)
assumption [greatest_wal] ∀ m : walMap,
  IsGreatestWal m (greatestWal m) ∨
    ((¬ ∃ i : Int, IsGreatestWal m i) ∧ greatestWal m = noIntChoice)

assumption [manifest_key_bounds] ∀ (m : manifestMap) (i : Int),
  useKeyBounds → FinMap.has i m → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m
assumption [wal_key_bounds] ∀ (m : walMap) (i : Int),
  useKeyBounds → walHas m i → walKeyLo m ≤ i ∧ i ≤ walKeyHi m
assumption [snapshot_key_bounds] ∀ (m : snapshotMap) (i : Int),
  useKeyBounds → FinMap.has i m → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m
assumption [manifest_has_earlier] ∀ (m : manifestMap) (bound : Int),
  hasEarlierManifest m bound ↔ ∃ i, FinMap.has i m ∧ i < bound
assumption [wal_has_entries] ∀ m : walMap, hasWalEntries m ↔ ∃ i, walHas m i
assumption [manifest_keys_typed] ∀ m : manifestMap, manifestKeysTyped m ↔
  ∀ i, FinMap.has i m → i ≥ 0 ∧ (FinMap.lookup m i).id ≥ 0 ∧
    (FinMap.lookup m i).epoch ≥ 0 ∧ (FinMap.lookup m i).replay ≥ 0
assumption [wal_keys_typed] ∀ m : walMap, walKeysTyped m ↔
  ∀ i, walHas m i → i ≥ 0 ∧
    ((walEntryKind m i = LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i)) ∨
      (walEntryKind m i = LFence ∧ walEntryEpoch m i ≥ 0))
assumption [snapshot_keys_typed] ∀ m : snapshotMap, snapshotKeysTyped m ↔
  ∀ i, FinMap.has i m → i ≥ 0 ∧ TSeq.len (FinMap.lookup m i) ≥ 0 ∧
    ∀ k, 1 ≤ k → k ≤ TSeq.len (FinMap.lookup m i) → inValue (TSeq.nth (FinMap.lookup m i) k)

-- Prefix checks and WAL reads use the same fixed out-of-domain functions
-- as the source translation. This equivalence holds for every store.
assumption [committed_log_encoding] ∀ (snapshots : snapshotMap) (wal : walMap)
    (hist : historySeq) (replay : Int), committedLogOK snapshots wal hist replay ↔
  let sid := replay - 1
  let snap := if sid = 0 then (TSeq.empty : valueSeq) else
    if FinMap.has sid snapshots then FinMap.lookup snapshots sid else snapshotOutside snapshots sid
  let n := TSeq.len snap
  let hlen := TSeq.len hist
  (n ≤ hlen ∧
    ∀ i, 1 ≤ i → i ≤ n → TSeq.nth snap i = (TSeq.nth hist i).2) ∧
  (∀ i, 1 ≤ i → i ≤ hlen →
    let entry := TSeq.nth hist i
    let k := entry.1
    let kind := if walHas wal k then walEntryKind wal k else walOutsideKind wal k
    let value := if walHas wal k then walEntryValue wal k else walOutsideValue wal k
    (k < replay ∧ TSeq.nth snap i = entry.2) ∨
    (k ≥ replay ∧ kind = LData ∧ value = entry.2))

-- `ASSUME FiniteDomains`
assumption [writers_finite_range] ∀ w : writer, (0 ≤ writerIdx w ∧ writerIdx w < numWriters)
assumption [writers_finite_injective] ∀ w1 w2 : writer, writerIdx w1 = writerIdx w2 → w1 = w2
assumption [gcols_finite_range] ∀ g : gcol, inGC g → (0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
assumption [gcols_finite_injective] ∀ g1 g2 : gcol, inGC g1 → inGC g2 → gcolIdx g1 = gcolIdx g2 → g1 = g2
assumption [values_finite_range] ∀ v : value, inValue v → (0 ≤ valueIdx v ∧ valueIdx v < numValues)
assumption [values_finite_injective] ∀ v1 v2 : value, inValue v1 → inValue v2 → valueIdx v1 = valueIdx v2 → v1 = v2
assumption [writers_nonempty] ∃ w : writer, w = w

-- `ASSUME SentinelDomain == NIL \notin (WALObjectType \cup ManifestType \cup
-- BoundaryType \cup Seq(Values))`, with `NIL` a single value: a record-shaped
-- `NIL` has a field outside source `Nat` (or, as a WAL object, a kind other than
-- `DATA`/`FENCE`), it has at most one shape and one field assignment (a FENCE
-- object has no value field), and it is then not one of the 25 labels.
assumption [nil_man_outside] ∀ i e rp : Int, nilMan i e rp → (i < 0 ∨ e < 0 ∨ rp < 0)
assumption [nil_man_unique] ∀ i e rp i' e' rp' : Int,
  nilMan i e rp → nilMan i' e' rp' → i = i' ∧ e = e' ∧ rp = rp'
assumption [nil_bnd_outside] ∀ m v : Int, nilBnd m v → (m < 0 ∨ v < 0)
assumption [nil_bnd_unique] ∀ m v m' v' : Int, nilBnd m v → nilBnd m' v' → m = m' ∧ v = v'
assumption [nil_wal_outside] ∀ (k : slabel) (e : Int) (x : value),
  nilWal k e x → ¬ ((k = LData ∧ inValue x ∨ k = LFence) ∧ e ≥ 0)
assumption [nil_wal_unique] ∀ (k k' : slabel) (e e' : Int) (x x' : value),
  nilWal k e x → nilWal k' e' x' → k = k' ∧ e = e' ∧ (x = x' ∨ k = LFence)
assumption [nil_wal_fence] ∀ (e : Int) (x x' : value), nilWal LFence e x → nilWal LFence e x'
assumption [nil_one_shape]
  (∀ i e rp m v, nilMan i e rp → ¬ nilBnd m v) ∧
  (∀ i e rp k e' x, nilMan i e rp → ¬ nilWal k e' x) ∧
  (∀ m v k e x, nilBnd m v → ¬ nilWal k e x)
assumption [nil_record_not_label]
  ((∃ i e rp, nilMan i e rp) ∨ (∃ m v, nilBnd m v) ∨ (∃ k e x, nilWal k e x)) →
    nilL = LNotALabel

-- If `NIL` is a record, its fields are the record's.
assumption [nil_man_fields] ∀ i e rp : Int, nilMan i e rp → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp
assumption [nil_bnd_fields] ∀ m v : Int, nilBnd m v → nbMid = m ∧ nbVer = v

ghost function histLen : Int := TSeq.len history
ghost function histWal (i : Int) : Int :=
  if 1 ≤ i ∧ i ≤ histLen then (TSeq.nth history i).1 else dIx
ghost function histVal (i : Int) : value :=
  if 1 ≤ i ∧ i ≤ histLen then (TSeq.nth history i).2 else dVal

ghost function lastManifestId : Int := greatestManifest manifests
ghost function lastWalId : Int :=
  if hasWalEntries wal then greatestWal wal else (0 : Int)

ghost function readLastManifestNil : Bool :=
  if FinMap.has lastManifestId manifests then false else
    manifestOutsideNil manifests lastManifestId
ghost function readLastManifestId : Int :=
  if FinMap.has lastManifestId manifests then (FinMap.lookup manifests lastManifestId).id else
    if readLastManifestNil then nlId else
      manifestOutsideId manifests lastManifestId
ghost function readLastManifestEpoch : Int :=
  if FinMap.has lastManifestId manifests then (FinMap.lookup manifests lastManifestId).epoch else
    if readLastManifestNil then nlEpoch else
      manifestOutsideEpoch manifests lastManifestId
ghost function readLastManifestReplay : Int :=
  if FinMap.has lastManifestId manifests then (FinMap.lookup manifests lastManifestId).replay else
    if readLastManifestNil then nlReplay else
      manifestOutsideReplay manifests lastManifestId

ghost relation readLastManifestIs (i e rp : Int) :=
  i = readLastManifestId ∧ e = readLastManifestEpoch ∧ rp = readLastManifestReplay

-- `NeedsManifestLoad(w)` given `ReadLastManifest`, which is `NIL` if `n` and
-- `[i, e, rp]` otherwise. `wManifest[w] /= ReadLastManifest`: two `NIL`s are
-- equal, `NIL` equals a record exactly when `nilMan` says so, and two records
-- are equal field by field.
ghost relation needsLoad (w : writer) (n : Bool) (i e rp : Int) :=
  ¬ wmlLoaded w ∧
  ¬ ((wmNil w ∧ n = true) ∨
     (wmNil w ∧ n = false ∧ nilMan i e rp) ∨
     (¬ wmNil w ∧ n = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨
     (¬ wmNil w ∧ n = false ∧ wmId w = i ∧ wmEpoch w = e ∧ wmReplay w = rp))

ghost function readSnapshot (i : Int) : valueSeq :=
  if FinMap.has i snapshots then FinMap.lookup snapshots i else snapshotOutside snapshots i

attribute [local smtSimp] id_eq instIsSubReaderOfRefl.readFrom_id
attribute [local nextSimp, local smtSimp]
  lastManifestId lastWalId readLastManifestNil readLastManifestId readLastManifestEpoch
  readLastManifestReplay readSnapshot histLen histWal histVal

after_init {
  manifests := FinMap.put (FinMap.empty : manifestMap) (0 : Int) (ManifestReading.mk 1 0 1)
  bMid := (0 : Int)
  bVer := (0 : Int)
  wal := walEmpty
  snapshots := (FinMap.empty : snapshotMap)
  wState WR := LIdle
  wEpoch WR := (0 : Int)
  wmNil WR := true
  wmId WR := nlId
  wmEpoch WR := nlEpoch
  wmReplay WR := nlReplay
  wmlLoaded WR := false
  wmlChecked WR := false
  wmlValid WR := false
  wNext WR := (1 : Int)
  machineData WR := (TSeq.empty : valueSeq)
  wReplay WR := (0 : Int)
  gcType G := nilL
  gcState G := LIdle
  gcLastWal G := (0 : Int)
  gcbNil G := true
  gcbMid G := nbMid
  gcbVer G := nbVer
  gcmNil G := true
  gcmId G := nlId
  gcmEpoch G := nlEpoch
  gcmReplay G := nlReplay
  used V := false
  history := (TSeq.empty : historySeq)
  lastM := (0 : Int)
  lastW := (0 : Int)
}

action StartWriter (w : writer) {
  require wState w = LIdle
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  if needsLoad w lN lI lE lR ∨ ¬ wmlChecked w then
    -- RefreshManifest(w)
    if needsLoad w lN lI lE lR then
      wmNil w := lN
      wmId w := if lN then nlId else lI
      wmEpoch w := if lN then nlEpoch else lE
      wmReplay w := if lN then nlReplay else lR
      wmlLoaded w := true
      wmlChecked w := false
      wmlValid w := false
    else
      wmlLoaded w := true
      wmlChecked w := true
      wmlValid w := (wmId w) > bMid
  else
    if ¬ wmlValid w then
      wState w := LIdle
    else
      wState w := LFindNextWalId
    -- ManifestRefreshed(w)
    wmlLoaded w := false
    wmlChecked w := false
    wmlValid w := false
}

action FindNextWalId (w : writer) {
  require wState w = LFindNextWalId
  let lw := lastWalId
  wState w := LClaimEpoch
  wNext w := ((lw + 1) : Int)
}

action ClaimEpoch (w : writer) {
  require wState w = LClaimEpoch
  let oldId := if wmNil w then nlId else wmId w
  let oldEpoch := if wmNil w then nlEpoch else wmEpoch w
  let nid : Int := oldId + 1
  let patch : Int := oldEpoch + 1
  -- A record-shaped NIL supports the ordinary field update.
  let missingShape := wmNil w ∧ ¬ nilMan nlId nlEpoch nlReplay
  let fallback := nilAfterClaim nid patch
  let nI : Int := if missingShape then fallback.id else nid
  let nE : Int := if missingShape then fallback.epoch else patch
  let nR : Int := if missingShape then fallback.replay else if wmNil w then nlReplay else wmReplay w
  if FinMap.has nid manifests then
    wState w := LIdle
  else
    -- manifest @@ (newManifestId :> newManifest)
    manifests := FinMap.put manifests nid (ManifestReading.mk nI nE nR)
    lastM := if nid > lastM then nid else lastM
    wmNil w := false
    wmId w := nI
    wmEpoch w := nE
    wmReplay w := nR
    wState w := LCheckBoundary
}

action CheckBoundary (w : writer) {
  require wState w = LCheckBoundary
  if (wmId w) ≤ bMid then
    wState w := LIdle
  else
    wEpoch w := wmEpoch w
    wState w := LWriteFence
}

action WriteFenceWalEntry (w : writer) {
  require wState w = LWriteFence
  if walHas wal (wNext w) then
    wState w := LValidateBeforeRetry
  else
    wal := walPut wal (wNext w) LFence (wEpoch w) dVal
    lastW := if wNext w > lastW then wNext w else lastW
    wState w := LValidateBeforeReplay
}

action ValidateEpochBeforeWalFenceRetry (w : writer) {
  require wState w = LValidateBeforeRetry
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  if needsLoad w lN lI lE lR ∨ ¬ wmlChecked w then
    -- RefreshManifest(w)
    if needsLoad w lN lI lE lR then
      wmNil w := lN
      wmId w := if lN then nlId else lI
      wmEpoch w := if lN then nlEpoch else lE
      wmReplay w := if lN then nlReplay else lR
      wmlLoaded w := true
      wmlChecked w := false
      wmlValid w := false
    else
      wmlLoaded w := true
      wmlChecked w := true
      wmlValid w := (wmId w) > bMid
  else
    if ¬ wmlValid w ∨ (wEpoch w) < (wmEpoch w) then
      wState w := LFenced
    else
      if (wEpoch w) > (wmEpoch w) then
        wState w := LIllegalState
      else
        wNext w := (((wNext w) + 1) : Int)
        wState w := LWriteFence
    -- ManifestRefreshed(w)
    wmlLoaded w := false
    wmlChecked w := false
    wmlValid w := false
}

action ValidateEpochBeforeReplay (w : writer) {
  require wState w = LValidateBeforeReplay
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  if needsLoad w lN lI lE lR ∨ ¬ wmlChecked w then
    -- RefreshManifest(w)
    if needsLoad w lN lI lE lR then
      wmNil w := lN
      wmId w := if lN then nlId else lI
      wmEpoch w := if lN then nlEpoch else lE
      wmReplay w := if lN then nlReplay else lR
      wmlLoaded w := true
      wmlChecked w := false
      wmlValid w := false
    else
      wmlLoaded w := true
      wmlChecked w := true
      wmlValid w := (wmId w) > bMid
  else
    if ¬ wmlValid w ∨ (wEpoch w) < (wmEpoch w) then
      wState w := LFenced
    else
      if (wEpoch w) > (wmEpoch w) then
        wState w := LIllegalState
      else
        wNext w := (((wNext w) + 1) : Int)
        wReplay w := wmReplay w
        wState w := LLoadSnapshot
    -- ManifestRefreshed(w)
    wmlLoaded w := false
    wmlChecked w := false
    wmlValid w := false
}

action LoadSnapshot (w : writer) {
  require wState w = LLoadSnapshot
  let sidI : Int := (wmReplay w) - 1
  let sid := sidI
  -- Source TypeOK puts snapshot IDs in Nat; negative IDs are outside that
  -- source domain. The following test uses actual snapshot membership.
  if sidI ≠ 0 ∧ ¬ (FinMap.has sid snapshots) then
    -- readSnapshot = NIL
    wState w := LFenced
  else
    machineData w := if sidI = 0 then (TSeq.empty : valueSeq) else FinMap.lookup snapshots sid
    wReplay w := wmReplay w
    wState w := LReplayWal
}

action ReplayWAL (w : writer) {
  require wState w = LReplayWal
  let i := wReplay w
  -- `read == ReadWalEntry(id)` is `NIL` when `id \notin DOMAIN wal`, or when
  -- the stored object is `NIL` itself (`nilWal`).
  if i = wNext w then
    wState w := LValidateAfterReplay
    wReplay w := (0 : Int)
  else
    if ¬ walHas wal i ∨ nilWal (walEntryKind wal i) (walEntryEpoch wal i) (walEntryValue wal i) then
      wState w := LValidateBeforeNotFound
    else
      if walEntryKind wal i = LData then
        machineData w := TSeq.append (machineData w) (walEntryValue wal i)
        wReplay w := ((i + 1) : Int)
      else
        if walEntryKind wal i = LFence then
          wReplay w := ((i + 1) : Int)
        else
          -- No arm applies and there is no `OTHER`: the `CASE` is unspecified,
          -- so the variables outside `ReplayWAL`'s `UNCHANGED` (`wState`,
          -- `wReplayId`, `wMachineData`) are arbitrary if the fixed CASE value holds.
          require caseNoArm
          let nextState : writer → slabel :| caseNoArm
          let nextReplay : writer → Int :| caseNoArm
          let nextData : writer → valueSeq :| caseNoArm
          wState WR := nextState WR
          wReplay WR := nextReplay WR
          machineData WR := nextData WR
}

action ValidateEpochAfterReplay (w : writer) {
  require wState w = LValidateAfterReplay
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  if needsLoad w lN lI lE lR ∨ ¬ wmlChecked w then
    -- RefreshManifest(w)
    if needsLoad w lN lI lE lR then
      wmNil w := lN
      wmId w := if lN then nlId else lI
      wmEpoch w := if lN then nlEpoch else lE
      wmReplay w := if lN then nlReplay else lR
      wmlLoaded w := true
      wmlChecked w := false
      wmlValid w := false
    else
      wmlLoaded w := true
      wmlChecked w := true
      wmlValid w := (wmId w) > bMid
  else
    if ¬ wmlValid w ∨ (wEpoch w) < (wmEpoch w) then
      wState w := LFenced
    else
      if (wEpoch w) > (wmEpoch w) then
        wState w := LIllegalState
      else
        wState w := LReady
    -- ManifestRefreshed(w)
    wmlLoaded w := false
    wmlChecked w := false
    wmlValid w := false
}

action ValidateBeforeNotFound (w : writer) {
  require wState w = LValidateBeforeNotFound
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  if needsLoad w lN lI lE lR ∨ ¬ wmlChecked w then
    -- RefreshManifest(w)
    if needsLoad w lN lI lE lR then
      wmNil w := lN
      wmId w := if lN then nlId else lI
      wmEpoch w := if lN then nlEpoch else lE
      wmReplay w := if lN then nlReplay else lR
      wmlLoaded w := true
      wmlChecked w := false
      wmlValid w := false
    else
      wmlLoaded w := true
      wmlChecked w := true
      wmlValid w := (wmId w) > bMid
  else
    if ¬ wmlValid w ∨ (wEpoch w) < (wmEpoch w) then
      wState w := LFenced
    else
      if (wEpoch w) > (wmEpoch w) then
        wState w := LIllegalState
      else
        wState w := LNotFound
    -- ManifestRefreshed(w)
    wmlLoaded w := false
    wmlChecked w := false
    wmlValid w := false
}

action AppendEntryToWAL (w : writer) (v : value) {
  require inValue v
  require wState w = LReady
  require ¬ used v
  if walHas wal (wNext w) then
    wState w := LFenced
  else
    let n := wNext w
    wal := walPut wal n LData (wEpoch w) v
    lastW := if n > lastW then n else lastW
    wNext w := ((n + 1) : Int)
    machineData w := TSeq.append (machineData w) v
    used v := true
    history := TSeq.append history (n, v)
}

action WriteSnapshot (w : writer) {
  require wState w = LReady
  require (TSeq.len (machineData w)) ≠ 0
  let lastSid : Int := (wmReplay w) - 1
  let nextSidI : Int := (wNext w) - 1
  require nextSidI ≥ lastSid
  let nextSid := nextSidI
  require ¬ FinMap.has nextSid snapshots
  snapshots := FinMap.put snapshots nextSid (machineData w)
  wState w := LCommitSnapshot
}

action CommitSnapshot (w : writer) {
  require wState w = LCommitSnapshot
  let oldId := if wmNil w then nlId else wmId w
  let oldEpoch := if wmNil w then nlEpoch else wmEpoch w
  let nid : Int := oldId + 1
  let patch : Int := ((wNext w) - 1) + 1
  -- A record-shaped NIL supports the ordinary field update.
  let missingShape := wmNil w ∧ ¬ nilMan nlId nlEpoch nlReplay
  let fallback := nilAfterCommit nid patch
  let nI : Int := if missingShape then fallback.id else nid
  let nE : Int := if missingShape then fallback.epoch else oldEpoch
  let nR : Int := if missingShape then fallback.replay else patch
  if FinMap.has nid manifests then
    wState w := LFenced
  else
    manifests := FinMap.put manifests nid (ManifestReading.mk nI nE nR)
    lastM := if nid > lastM then nid else lastM
    wmNil w := false
    wmId w := nI
    wmEpoch w := nE
    wmReplay w := nR
    wState w := LReady
}

action StartGC (g : gcol) {
  require inGC g
  require gcState g = LIdle
  let t :| t = LManifestGc ∨ t = LWalGc
  -- One fixed CHOOSE and missing-read interpretation for the source map.
  let lN : Bool := readLastManifestNil
  let lI : Int := readLastManifestId
  let lE : Int := readLastManifestEpoch
  let lR : Int := readLastManifestReplay
  gcType g := t
  gcmNil g := lN
  gcmId g := if lN then nlId else lI
  gcmEpoch g := if lN then nlEpoch else lE
  gcmReplay g := if lN then nlReplay else lR
  gcState g := LLoadBoundary
}

action LoadGcBoundary (g : gcol) {
  require inGC g
  require gcState g = LLoadBoundary
  if (gcmId g) ≤ bMid then
    gcState g := LIdle
  else
    gcbNil g := nilBnd bMid bVer
    gcbMid g := bMid
    gcbVer g := bVer
    gcState g := if gcType g = LManifestGc then LComputeBoundary else LFindLastWalId
}

action ComputeMaxManifestId (g : gcol) {
  require inGC g
  require gcState g = LComputeBoundary
  -- Preserve the source's complete CHOOSE predicate.
  let mm := if ¬ hasEarlierManifest manifests (gcmId g) then (0 : Int)
    else precedingManifest manifests (gcmId g)
  if gcbNil g ∧ ¬ nilBnd nbMid nbVer then
    let result := nilAfterBoundaryId mm
    gcbNil g := result.isNil
    gcbMid g := (if result.isNil then nbMid else result.mid : Int)
    gcbVer g := (if result.isNil then nbVer else result.ver : Int)
  else
    gcbNil g := (if nilBnd mm (gcbVer g) then true else false)
    gcbMid g := mm
  gcState g := LAdvanceBoundary
}

action AdvanceGcBoundary (g : gcol) {
  require inGC g
  require gcState g = LAdvanceBoundary
  let missingShape := gcbNil g ∧ ¬ nilBnd nbMid nbVer
  let result := nilAfterBoundaryVersion (nbVer + 1)
  -- The shared boundary has the port's record carrier. The collector
  -- receives the same record and recognizes a record-shaped NIL by equality.
  let nM : Int := if missingShape then result.mid else gcbMid g
  let nV : Int := if missingShape then result.ver else gcbVer g + 1
  if (gcbVer g) < bVer then
    gcState g := LIdle
  else
    if (gcbVer g) > bVer then
      gcState g := LIllegalState
    else
      if (gcbMid g) > bMid then
        bMid := nM
        bVer := nV
        gcbNil g := nilBnd nM nV
        gcbMid g := nM
        gcbVer g := nV
        gcState g := LDelete
      else
        gcState g := LDone
}

action DeleteManifest (g : gcol) {
  require inGC g
  require gcType g = LManifestGc
  require gcState g = LDelete
  let i :| (¬ useKeyBounds ∨ (manifestKeyLo manifests ≤ i ∧ i ≤ manifestKeyHi manifests)) ∧
    (FinMap.has i manifests ∧ i ≤ (gcbMid g))
  manifests := FinMap.erase manifests i
}

action FindLastWalId (g : gcol) {
  require inGC g
  require gcState g = LFindLastWalId
  let lw := lastWalId
  gcLastWal g := lw
  gcState g := LDelete
}

action DeleteWalEntry (g : gcol) {
  require inGC g
  require gcType g = LWalGc
  require gcState g = LDelete
  let i :| (¬ useKeyBounds ∨ (walKeyLo wal ≤ i ∧ i ≤ walKeyHi wal)) ∧
    (walHas wal i ∧ i < (gcmReplay g) ∧ i < (gcLastWal g) ∧ walEntryKind wal i = LData)
  wal := walErase wal i
}

action DeleteSnapshot (g : gcol) {
  require inGC g
  require gcType g = LWalGc
  require gcState g = LDelete
  let i :| (¬ useKeyBounds ∨ (snapshotKeyLo snapshots ≤ i ∧ i ≤ snapshotKeyHi snapshots)) ∧
    (FinMap.has i snapshots ∧ i < (gcmReplay g) - 1)
  snapshots := FinMap.erase snapshots i
}

safety [TypeOK]
  manifestKeysTyped manifests ∧ walKeysTyped wal ∧ snapshotKeysTyped snapshots ∧
  (bMid ≥ 0 ∧ bVer ≥ 0) ∧
  (∀ w, wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch ∨
        wState w = LCheckBoundary ∨ wState w = LWriteFence ∨
        wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
        wState w = LValidateBeforeNotFound ∨ wState w = LLoadSnapshot ∨
        wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot ∨
        wState w = LFenced ∨ wState w = LNotFound) ∧
  (∀ w, (wEpoch w) ≥ 0) ∧
  (∀ w, wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w) ∨
        ((wmId w) ≥ 0 ∧ (wmEpoch w) ≥ 0 ∧ (wmReplay w) ≥ 0)) ∧
  (∀ w, (wNext w) ≥ 0) ∧
  (∀ w, (TSeq.len (machineData w)) ≥ 0 ∧
    ∀ k, 1 ≤ k → k ≤ TSeq.len (machineData w) → inValue (TSeq.nth (machineData w) k)) ∧
  (∀ w, (wReplay w) ≥ 0) ∧
  (∀ g, inGC g → gcType g = LManifestGc ∨ gcType g = LWalGc ∨ gcType g = nilL) ∧
  (∀ g, inGC g → gcState g = LIdle ∨ gcState g = LLoadBoundary ∨ gcState g = LComputeBoundary ∨
        gcState g = LAdvanceBoundary ∨ gcState g = LFindLastWalId ∨
        gcState g = LDelete ∨ gcState g = LDone) ∧
  (∀ g, inGC g → (gcLastWal g) ≥ 0) ∧
  (∀ g, inGC g → gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g) ∨ ((gcbMid g) ≥ 0 ∧ (gcbVer g) ≥ 0)) ∧
  (∀ g, inGC g → gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g) ∨
        ((gcmId g) ≥ 0 ∧ (gcmEpoch g) ≥ 0 ∧ (gcmReplay g) ≥ 0)) ∧
  (∀ v, used v → inValue v) ∧
  (histLen ≥ 0 ∧ ∀ k, 1 ≤ k → k ≤ histLen → (histWal k) ≥ 0 ∧ inValue (histVal k))

safety [ValidWriters]
  (∀ w, wState w ≠ LNotFound ∧ wState w ≠ LIllegalState) ∧
  (∃ w, wState w ≠ LFenced)

safety [ConsistentMachineData]
  ∀ w, (wState w = LReady ∨ wState w = LCommitSnapshot) →
    -- PrefixOf(wMachineData[w], auxWrittenEntries)
    ((TSeq.len (machineData w)) ≤ histLen ∧ ∀ k, 1 ≤ k → k ≤ (TSeq.len (machineData w)) → TSeq.nth (machineData w) k = histVal k) ∧
    -- NIL.id has the same fixed projection wmId as other manifests; NIL
    -- alone does not make the source equality with LastManifestId true.
    ((wmId w = lastManifestId) →
       TSeq.len (machineData w) = histLen)

-- Source snapshot[snapshotId], snap[i], and wal[histEntry.walId] are
-- total expressions even outside their domains, with fixed unspecified reads.
safety [ManifestRepresentsCommittedLog]
  committedLogOK snapshots wal history readLastManifestReplay

-- Coupling of the ghost fields lastM / lastW with the choice functions (set LastCoupling).
invariant [cpl_lastM] lastM = greatestManifest manifests
invariant [cpl_m_has] FinMap.has lastM manifests
invariant [cpl_m_max] ∀ k : Int, FinMap.has k manifests → k ≤ lastM
invariant [cpl_m_keys] ∀ k : Int, FinMap.has k manifests →
  0 ≤ k ∧ 1 ≤ (FinMap.lookup manifests k).id ∧
  ((FinMap.lookup manifests k).id ≤ k ∨ (FinMap.lookup manifests k).id ≤ 1) ∧
  0 ≤ (FinMap.lookup manifests k).epoch ∧ 0 ≤ (FinMap.lookup manifests k).replay
invariant [cpl_nil_idle] ∀ w : writer, wmNil w → wState w = LIdle ∧ ¬ wmlLoaded w
invariant [cpl_wm_typed] ∀ w : writer, ¬ wmNil w → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w
invariant [cpl_wnext_pos] ∀ w : writer, 1 ≤ wNext w
invariant [cpl_bnd_nonneg] 0 ≤ bMid ∧ 0 ≤ bVer
invariant [cpl_gc_mnil] ∀ g : gcol, inGC g → gcmNil g → gcState g = LIdle
invariant [cpl_gc_mid] ∀ g : gcol, inGC g → ¬ gcmNil g → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨ gcmId g ≤ 1)
invariant [cpl_gc_type] ∀ g : gcol, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) → gcType g = LManifestGc
invariant [cpl_gc_bnil] ∀ g : gcol, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) → ¬ gcbNil g ∧ 0 ≤ gcbVer g
invariant [cpl_gc_adv] ∀ g : gcol, inGC g → gcState g = LAdvanceBoundary → gcbMid g < gcmId g
invariant [cpl_gc_del] ∀ g : gcol, inGC g → gcState g = LDelete → gcType g = LManifestGc → gcbMid g < lastM
invariant [cpl_preceding] ∀ b : Int, hasEarlierManifest manifests b →
  FinMap.has (precedingManifest manifests b) manifests ∧ precedingManifest manifests b < b
invariant [cpl_lastW] lastW = lastWalId
invariant [cpl_w_has] hasWalEntries wal → walHas wal lastW
invariant [cpl_w_max] ∀ k : Int, walHas wal k → k ≤ lastW
invariant [cpl_w_nonneg] 0 ≤ lastW
invariant [cpl_gc_lastwal] ∀ g : gcol, inGC g → gcLastWal g ≤ lastW
invariant [cpl_gc_flw] ∀ g : gcol, inGC g → gcState g = LFindLastWalId → gcType g ≠ LManifestGc
invariant [cpl_wal_kinds] ∀ k : Int, walHas wal k → walEntryKind wal k = LData ∨ walEntryKind wal k = LFence

#gen_spec

#register_module

end SlateDBWAL_v2
