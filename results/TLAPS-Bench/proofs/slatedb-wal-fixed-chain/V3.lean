import VeilChain
import VeilRefinement
import ShrinkVCPremises
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Original

/-! ## 5. Read the tracked values and prove the invariant for v3 -/

veil module SlateDBWAL_v3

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

ghost function lastManifestId : Int := lastM
ghost function lastWalId : Int := lastW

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

-- lemma module IntGreatest
section
theorem int_greatest_below_aux (P : ℤ → Prop) (b : ℤ) :
    ∀ (n : ℕ) (i : ℤ), P i → i < b → b - i ≤ (n : ℤ) →
      ∃ m, P m ∧ m < b ∧ ∀ j, P j → j < b → j ≤ m := by
  intro n
  induction n with
  | zero => intro i _ hlt hb; omega
  | succ n ih =>
    intro i hi hlt hb
    by_cases h : ∃ j, P j ∧ j < b ∧ i < j
    · obtain ⟨j, hj1, hj2, hj3⟩ := h
      exact ih j hj1 hj2 (by omega)
    · refine ⟨i, hi, hlt, fun j hj hjb => ?_⟩
      by_contra hc
      exact h ⟨j, hj, hjb, by omega⟩

/-- A nonempty set of integers below `b` has a greatest element. -/
theorem int_greatest_below (P : ℤ → Prop) (b i : ℤ) (hi : P i) (hlt : i < b) :
    ∃ m, P m ∧ m < b ∧ ∀ j, P j → j < b → j ≤ m :=
  int_greatest_below_aux P b (b - i).toNat i hi hlt (by omega)
end
-- components of TypeOK: typeok
-- components of ValidWriters: lv
-- components of ConsistentMachineData: hist
-- components of ManifestRepresentsCommittedLog: snap

-- Notation in comments: L = lastManifestId, E_L / R_L = epoch / replay of manifest L,
-- AN = active writer (past CheckBoundary, not terminal), PF = post-fence states,
-- RC = Ready/CommitSnapshot, leader = AN writer with wEpoch = E_L.

-- ===== Manifest structure =====
-- components: manifest
invariant [man_latest_has] FinMap.has lastManifestId manifests
-- components: manifest
invariant [man_latest_max] ∀ k : Int, FinMap.has k manifests → k ≤ lastManifestId
-- components: manifest
invariant [man_key_range] ∀ k : Int, FinMap.has k manifests → k = 0 ∨ (2 : Int) ≤ k
-- components: manifest
invariant [man_key_id] ∀ k : Int, FinMap.has k manifests → (2 : Int) ≤ k → (FinMap.lookup manifests k).id = k
-- components: manifest
invariant [man_zero] FinMap.has (0 : Int) manifests →
  (FinMap.lookup manifests (0 : Int)).id = 1 ∧ (FinMap.lookup manifests (0 : Int)).epoch = 0 ∧
  (FinMap.lookup manifests (0 : Int)).replay = 1
-- components: manifest
invariant [bnd_below_latest] bMid < lastManifestId ∨ (bMid = 0 ∧ lastManifestId = 0)
-- components: manifest
invariant [man_above_bnd_present] ∀ k : Int, bMid < k → k ≤ lastManifestId → (2 : Int) ≤ k → FinMap.has k manifests
-- components: manifest
invariant [man_epoch_le_latest] ∀ k : Int, FinMap.has k manifests → bMid < k →
  (FinMap.lookup manifests k).epoch ≤ (FinMap.lookup manifests lastManifestId).epoch
-- components: manifest
invariant [man_latest_replay_pos] (1 : Int) ≤ (FinMap.lookup manifests lastManifestId).replay

-- ===== Writer cached manifest and refresh flags =====
-- components: cache
invariant [cache_nil_idle] ∀ w : writer, wmNil w → wState w = LIdle ∧ ¬ wmlLoaded w
-- components: cache, manifest
invariant [cache_matches] ∀ w : writer, ¬ wmNil w → bMid < wmId w → (2 : Int) ≤ wmId w →
  FinMap.has (wmId w) manifests ∧ (FinMap.lookup manifests (wmId w)).epoch = wmEpoch w ∧
  (FinMap.lookup manifests (wmId w)).replay = wmReplay w
-- components: cache
invariant [cache_initial] ∀ w : writer, ¬ wmNil w → wmId w ≤ 1 → wmId w = 1 ∧ wmEpoch w = 0 ∧ wmReplay w = 1
-- components: cache, wal
invariant [cache_replay_frontier] ∀ w : writer, ¬ wmNil w → wmReplay w ≤ lastWalId + 1
-- components: cache
invariant [flag_checked_loaded] ∀ w : writer, wmlChecked w → wmlLoaded w
-- components: cache
invariant [flag_valid_checked] ∀ w : writer, wmlValid w → wmlChecked w
-- components: cache
invariant [flag_loaded_states] ∀ w : writer, wmlLoaded w →
  (wState w = LIdle ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound)
-- Cached manifest fields come from real manifests (or their own updates): nonnegative.
-- components: cache
invariant [cache_typed] ∀ w : writer, ¬ wmNil w → (0 : Int) ≤ wmId w ∧ (0 : Int) ≤ wmEpoch w ∧ (0 : Int) ≤ wmReplay w
-- A CheckBoundary writer just created manifest nid = cached id + 1 ≥ 2.
-- components: cache
invariant [cb_wmid_ge2] ∀ w : writer, wState w = LCheckBoundary → (2 : Int) ≤ wmId w
-- components: cache
invariant [ce_replay_le_next] ∀ w : writer, (wState w = LClaimEpoch ∨ wState w = LCheckBoundary) → wmReplay w ≤ wNext w

-- ===== WAL structure =====
-- components: wal
invariant [wal_last_has] (1 : Int) ≤ lastWalId → walHas wal lastWalId
-- components: wal
invariant [wal_last_nonneg] (0 : Int) ≤ lastWalId
-- components: wal
invariant [wal_last_max] ∀ k : Int, walHas wal k → k ≤ lastWalId
-- components: wal
invariant [wal_pos] ∀ k : Int, walHas wal k → (1 : Int) ≤ k
-- components: wal
invariant [wnext_pos] ∀ w : writer, (1 : Int) ≤ wNext w
-- components: wal
invariant [wnext_frontier] ∀ w : writer, wNext w ≤ lastWalId + 1
-- components: wal
invariant [wnext_retry_occupied] ∀ w : writer, wState w = LValidateBeforeRetry → wNext w ≤ lastWalId
-- components: wal, manifest
invariant [wal_present_above_replay] ∀ k : Int, (FinMap.lookup manifests lastManifestId).replay ≤ k → k ≤ lastWalId → walHas wal k
-- components: wal, manifest
invariant [replay_le_frontier] (FinMap.lookup manifests lastManifestId).replay ≤ lastWalId + 1
-- components: wal, manifest
invariant [wal_epoch_le_latest] ∀ k : Int, walHas wal k → walEntryEpoch wal k ≤ (FinMap.lookup manifests lastManifestId).epoch

-- ===== Active writers and epochs =====
-- components: epoch, manifest
invariant [act_latest_ge2] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  (2 : Int) ≤ lastManifestId
-- components: epoch, manifest
invariant [act_epoch_le_latest] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w ≤ (FinMap.lookup manifests lastManifestId).epoch
-- components: epoch, cache
invariant [act_cache_epoch] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  ¬ wmlLoaded w → wmEpoch w = wEpoch w
-- components: epoch, cache
invariant [act_cache_epoch_ge] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w ≤ wmEpoch w
-- components: epoch
invariant [act_epoch_unique] ∀ w1 w2 : writer,
  (wState w1 = LWriteFence ∨ wState w1 = LValidateBeforeRetry ∨ wState w1 = LValidateBeforeReplay ∨
   wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨ wState w1 = LValidateAfterReplay ∨
   wState w1 = LValidateBeforeNotFound ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) →
  (wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨ wState w2 = LValidateBeforeReplay ∨
   wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨ wState w2 = LValidateAfterReplay ∨
   wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) →
  wEpoch w1 = wEpoch w2 → w1 = w2
-- components: epoch
invariant [cb_epoch_fresh] ∀ w1 w2 : writer, wState w1 = LCheckBoundary → bMid < wmId w1 →
  (wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨ wState w2 = LValidateBeforeReplay ∨
   wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨ wState w2 = LValidateAfterReplay ∨
   wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) →
  wEpoch w2 ≠ wmEpoch w1
-- components: epoch
invariant [cb_epoch_unique] ∀ w1 w2 : writer, wState w1 = LCheckBoundary → wState w2 = LCheckBoundary →
  bMid < wmId w1 → bMid < wmId w2 → wmEpoch w1 = wmEpoch w2 → w1 = w2
-- components: epoch, manifest
invariant [cb_latest] ∀ w : writer, wState w = LCheckBoundary → bMid < wmId w →
  wmEpoch w = (FinMap.lookup manifests lastManifestId).epoch → wmId w = lastManifestId
-- components: epoch
invariant [nf_not_leader] ∀ w : writer, wState w = LValidateBeforeNotFound →
  wEpoch w < (FinMap.lookup manifests lastManifestId).epoch
-- components: epoch
invariant [nf_loaded_fenced] ∀ w : writer, wState w = LValidateBeforeNotFound → wmlLoaded w → wEpoch w < wmEpoch w

-- ===== Leader facts =====
-- components: leader
invariant [ldr_latest] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch → wmId w = lastManifestId
-- components: leader
invariant [ldr_valid] ∀ w : writer,
  (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound) →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch → wmlChecked w → wmlValid w
-- components: leader
invariant [ldr_replay_le_next] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  (FinMap.lookup manifests lastManifestId).replay ≤ wNext w
-- components: leader, snap
invariant [ldr_snapshot] (FinMap.lookup manifests lastManifestId).replay - 1 = 0 ∨
  FinMap.has ((FinMap.lookup manifests lastManifestId).replay - 1) snapshots
-- components: leader, snap
invariant [ldr_commit_snap] ∀ w : writer, wState w = LCommitSnapshot →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  FinMap.has (wNext w - 1) snapshots ∧ FinMap.lookup snapshots (wNext w - 1) = machineData w
-- components: leader
invariant [ldr_replay_range] ∀ w : writer, wState w = LReplayWal →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  (FinMap.lookup manifests lastManifestId).replay ≤ wReplay w ∧ wReplay w ≤ wNext w
-- components: leader, hist
invariant [ldr_replay_md_prefix] ∀ w : writer, wState w = LReplayWal →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) i = histVal i
-- components: leader, hist
invariant [ldr_replay_md_below] ∀ w : writer, wState w = LReplayWal →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → histWal i < wReplay w
-- components: leader, hist
invariant [ldr_replay_md_above] ∀ w : writer, wState w = LReplayWal →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  ∀ i : Int, TSeq.len (machineData w) < i → i ≤ histLen → wReplay w ≤ histWal i
-- components: leader, hist
invariant [ldr_va_md] ∀ w : writer, wState w = LValidateAfterReplay →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch →
  TSeq.len (machineData w) = histLen
-- components: hist
invariant [va_md_prefix] ∀ w : writer, wState w = LValidateAfterReplay →
  (wEpoch w = (FinMap.lookup manifests lastManifestId).epoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) i = histVal i
-- components: hist, frontier
invariant [va_frontier_full] ∀ w : writer, wState w = LValidateAfterReplay →
  (wEpoch w = (FinMap.lookup manifests lastManifestId).epoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  wNext w = lastWalId + 1 → TSeq.len (machineData w) = histLen
-- components: hist, frontier
invariant [rc_frontier_full] ∀ w : writer, (wState w = LReady ∨ wState w = LCommitSnapshot) →
  wNext w = lastWalId + 1 → TSeq.len (machineData w) = histLen
-- components: cache
invariant [an_replay_le_next] ∀ w : writer,
  (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
   wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wmEpoch w = wEpoch w → wmReplay w ≤ wNext w
-- components: wal
invariant [pf_wnext_ge2] ∀ w : writer,
  (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  (2 : Int) ≤ wNext w
-- components: hist
invariant [rc_md_prefix] ∀ w : writer, (wState w = LReady ∨ wState w = LCommitSnapshot) →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) i = histVal i
-- components: hist
invariant [rc_latest_full] ∀ w : writer, (wState w = LReady ∨ wState w = LCommitSnapshot) →
  wmId w = lastManifestId → TSeq.len (machineData w) = histLen

-- ===== Frontier (who may write at lastWalId + 1) =====
-- components: frontier
invariant [vr_own_fence] ∀ w : writer, wState w = LValidateBeforeReplay →
  walHas wal (wNext w) ∧ walEntryKind wal (wNext w) = LFence ∧ walEntryEpoch wal (wNext w) = wEpoch w
-- components: frontier
invariant [vr_next_fence] ∀ w : writer, wState w = LValidateBeforeReplay →
  (wEpoch w = (FinMap.lookup manifests lastManifestId).epoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  wNext w = lastWalId ∨ (walHas wal (wNext w + 1) ∧ walEntryKind wal (wNext w + 1) = LFence)
-- components: frontier
invariant [pf_blocked_or_frontier] ∀ w : writer,
  (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wNext w = lastWalId + 1 ∨ (walHas wal (wNext w) ∧ walEntryKind wal (wNext w) = LFence)
-- components: frontier
invariant [pf_frontier_epoch] ∀ w : writer,
  (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wNext w = lastWalId + 1 → walHas wal lastWalId ∧ walEntryEpoch wal lastWalId = wEpoch w
-- components: frontier
invariant [wf_frontier_epoch] ∀ w : writer, wState w = LWriteFence → wNext w = lastWalId + 1 →
  (1 : Int) ≤ lastWalId → walEntryEpoch wal lastWalId ≤ wEpoch w
-- components: frontier
invariant [cb_frontier_epoch] ∀ w : writer, wState w = LCheckBoundary → bMid < wmId w →
  wNext w = lastWalId + 1 → (1 : Int) ≤ lastWalId → walEntryEpoch wal lastWalId ≤ wmEpoch w
-- components: frontier
invariant [retry_wp_epoch] ∀ w : writer, wState w = LValidateBeforeRetry →
  (wEpoch w = (FinMap.lookup manifests lastManifestId).epoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  wNext w = lastWalId → walEntryEpoch wal lastWalId ≤ wEpoch w
-- components: frontier, leader
invariant [ldr_vr_frontier] ∀ w : writer, wState w = LValidateBeforeReplay →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch → wNext w = lastWalId
-- components: frontier, leader
invariant [ldr_pf_frontier] ∀ w : writer,
  (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
   wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w = (FinMap.lookup manifests lastManifestId).epoch → wNext w = lastWalId + 1

-- ===== History, WAL data and the latest snapshot =====
-- components: hist
invariant [hist_wal_pos] ∀ i : Int, 1 ≤ i → i ≤ histLen → (1 : Int) ≤ histWal i
-- components: hist, wal
invariant [hist_wal_le] ∀ i : Int, 1 ≤ i → i ≤ histLen → histWal i ≤ lastWalId
-- components: hist
invariant [hist_wal_incr] ∀ i j : Int, 1 ≤ i → i < j → j ≤ histLen → histWal i < histWal j
-- components: hist, wal
invariant [hist_data_present] ∀ i : Int, 1 ≤ i → i ≤ histLen →
  (FinMap.lookup manifests lastManifestId).replay ≤ histWal i →
  walHas wal (histWal i) ∧ walEntryKind wal (histWal i) = LData ∧ walEntryValue wal (histWal i) = histVal i
-- components: hist, wal
invariant [wal_data_hist] ∀ k : Int, (FinMap.lookup manifests lastManifestId).replay ≤ k → walHas wal k →
  walEntryKind wal k = LData → ∃ i : Int, 1 ≤ i ∧ i ≤ histLen ∧ histWal i = k
-- components: hist, snap
invariant [snap_hist_len] (FinMap.lookup manifests lastManifestId).replay - 1 ≠ 0 →
  TSeq.len (FinMap.lookup snapshots ((FinMap.lookup manifests lastManifestId).replay - 1)) ≤ histLen
-- components: hist, snap
invariant [snap_hist_vals] (FinMap.lookup manifests lastManifestId).replay - 1 ≠ 0 →
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (FinMap.lookup snapshots ((FinMap.lookup manifests lastManifestId).replay - 1)) →
  TSeq.nth (FinMap.lookup snapshots ((FinMap.lookup manifests lastManifestId).replay - 1)) i = histVal i
-- components: hist, snap
invariant [snap_split_below] ∀ i : Int, 1 ≤ i → i ≤ histLen →
  histWal i < (FinMap.lookup manifests lastManifestId).replay →
  (FinMap.lookup manifests lastManifestId).replay - 1 ≠ 0 ∧
  i ≤ TSeq.len (FinMap.lookup snapshots ((FinMap.lookup manifests lastManifestId).replay - 1))
-- components: hist, snap
invariant [snap_split_above] (FinMap.lookup manifests lastManifestId).replay - 1 ≠ 0 →
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (FinMap.lookup snapshots ((FinMap.lookup manifests lastManifestId).replay - 1)) →
  histWal i < (FinMap.lookup manifests lastManifestId).replay

-- ===== Garbage collectors =====
-- components: gc
invariant [gc_mnil_idle] ∀ g : gcol, inGC g → gcmNil g → gcState g = LIdle
-- components: gc, manifest
invariant [gc_mid_range] ∀ g : gcol, inGC g → ¬ gcmNil g → gcmId g = 1 ∨ ((2 : Int) ≤ gcmId g ∧ gcmId g ≤ lastManifestId)
-- components: gc, manifest
invariant [gc_replay_le] ∀ g : gcol, inGC g → ¬ gcmNil g → gcmReplay g ≤ (FinMap.lookup manifests lastManifestId).replay
-- components: gc, wal
invariant [gc_lastwal_le] ∀ g : gcol, inGC g → gcLastWal g ≤ lastWalId
-- components: gc
invariant [gc_bnil_states] ∀ g : gcol, inGC g →
  (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary ∨ gcState g = LDelete ∨
   gcState g = LFindLastWalId ∨ gcState g = LDone) → ¬ gcbNil g
-- components: gc
invariant [gc_flw_type] ∀ g : gcol, inGC g → gcState g = LFindLastWalId → gcType g ≠ LManifestGc
-- components: gc
invariant [gc_bver_nonneg] ∀ g : gcol, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) → (0 : Int) ≤ gcbVer g
-- components: gc
invariant [gc_bver_le] ∀ g : gcol, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) → gcbVer g ≤ bVer
-- components: gc
invariant [gc_type_active] ∀ g : gcol, inGC g → gcState g ≠ LIdle → (gcType g = LManifestGc ∨ gcType g = LWalGc)
-- components: gc
invariant [gc_comp_type] ∀ g : gcol, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) → gcType g = LManifestGc
-- components: gc
invariant [gc_adv_mid] ∀ g : gcol, inGC g → gcState g = LAdvanceBoundary → 0 ≤ gcbMid g ∧ gcbMid g < gcmId g
-- components: gc, manifest
invariant [gc_del_mid] ∀ g : gcol, inGC g → gcState g = LDelete → gcType g = LManifestGc →
  gcbMid g ≤ bMid ∧ bMid < lastManifestId
-- components: gc, manifest
invariant [preceding_ok] ∀ b : Int, hasEarlierManifest manifests b →
  FinMap.has (precedingManifest manifests b) manifests ∧ precedingManifest manifests b < b

-- ===== Witness for ValidWriters =====
-- components: lv
invariant [l0_preactive] ∀ w : writer, lastManifestId = 0 →
  (wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch)
-- components: lv
invariant [lv_witness] ∃ w : writer,
  (lastManifestId = 0 ∧ (wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch)) ∨
  (wState w = LCheckBoundary ∧ ¬ wmNil w ∧ wmId w = lastManifestId ∧
    wmEpoch w = (FinMap.lookup manifests lastManifestId).epoch) ∨
  ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
    wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨
    wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧
   wEpoch w = (FinMap.lookup manifests lastManifestId).epoch)
-- components: lv
invariant [no_notfound] ∀ w : writer, wState w ≠ LNotFound

-- ===== TypeOK, split into its conjuncts (TypeOK is derived from them) =====
-- components: typeok
invariant [ty_man] manifestKeysTyped manifests
-- components: typeok
invariant [ty_wal] walKeysTyped wal
-- components: typeok
invariant [ty_snap] snapshotKeysTyped snapshots
-- components: typeok
invariant [ty_bnd] (bMid ≥ 0 ∧ bVer ≥ 0)
-- components: typeok
invariant [ty_wstate] (∀ w, wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch ∨
        wState w = LCheckBoundary ∨ wState w = LWriteFence ∨
        wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
        wState w = LValidateBeforeNotFound ∨ wState w = LLoadSnapshot ∨
        wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot ∨
        wState w = LFenced ∨ wState w = LNotFound)
-- components: typeok
invariant [ty_wepoch] (∀ w, (wEpoch w) ≥ 0)
-- components: typeok
invariant [ty_wm] (∀ w, wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w) ∨
        ((wmId w) ≥ 0 ∧ (wmEpoch w) ≥ 0 ∧ (wmReplay w) ≥ 0))
-- components: typeok
invariant [ty_wnext] (∀ w, (wNext w) ≥ 0)
-- components: typeok
invariant [ty_md] (∀ w, (TSeq.len (machineData w)) ≥ 0 ∧
    ∀ k, 1 ≤ k → k ≤ TSeq.len (machineData w) → inValue (TSeq.nth (machineData w) k))
-- components: typeok
invariant [ty_wreplay] (∀ w, (wReplay w) ≥ 0)
-- components: typeok
invariant [ty_gctype] (∀ g, inGC g → gcType g = LManifestGc ∨ gcType g = LWalGc ∨ gcType g = nilL)
-- components: typeok
invariant [ty_gcstate] (∀ g, inGC g → gcState g = LIdle ∨ gcState g = LLoadBoundary ∨ gcState g = LComputeBoundary ∨
        gcState g = LAdvanceBoundary ∨ gcState g = LFindLastWalId ∨
        gcState g = LDelete ∨ gcState g = LDone)
-- components: typeok
invariant [ty_gclastwal] (∀ g, inGC g → (gcLastWal g) ≥ 0)
-- components: typeok
invariant [ty_gcb] (∀ g, inGC g → gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g) ∨ ((gcbMid g) ≥ 0 ∧ (gcbVer g) ≥ 0))
-- components: typeok
invariant [ty_gcm] (∀ g, inGC g → gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g) ∨
        ((gcmId g) ≥ 0 ∧ (gcmEpoch g) ≥ 0 ∧ (gcmReplay g) ≥ 0))
-- components: typeok
invariant [ty_used] (∀ v, used v → inValue v)
-- components: typeok
invariant [ty_hist] (histLen ≥ 0 ∧ ∀ k, 1 ≤ k → k ≤ histLen → (histWal k) ≥ 0 ∧ inValue (histVal k))

-- ===== Derivations =====
derive [preceding_ok] from []
derive [ConsistentMachineData] from [rc_md_prefix, rc_latest_full]
derive [TypeOK] from [ty_man, ty_wal, ty_snap, ty_bnd, ty_wstate, ty_wepoch, ty_wm, ty_wnext, ty_md, ty_wreplay, ty_gctype, ty_gcstate, ty_gclastwal, ty_gcb, ty_gcm, ty_used, ty_hist]
derive [ValidWriters] from [ty_wstate, no_notfound, lv_witness]
derive [ManifestRepresentsCommittedLog] from [man_latest_has, ldr_snapshot, snap_hist_len, snap_hist_vals, snap_split_below, hist_data_present, ty_hist]

set_option synthInstance.maxHeartbeats 0
#gen_spec
set_option synthInstance.maxHeartbeats 200000

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem preceding_ok_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (gcol : Type) [gcol_dec_eq : DecidableEq.{1} gcol]
    [gcol_inhabited : Inhabited.{1} gcol] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (manifestMap : Type) [manifestMap_dec_eq : DecidableEq.{1} manifestMap]
    [manifestMap_inhabited : Inhabited.{1} manifestMap] (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap]
    [walMap_inhabited : Inhabited.{1} walMap] (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] (valueSeq : Type) [valueSeq_dec_eq : DecidableEq.{1} valueSeq]
    [valueSeq_inhabited : Inhabited.{1} valueSeq] (historySeq : Type) [historySeq_dec_eq : DecidableEq.{1} historySeq]
    [historySeq_inhabited : Inhabited.{1} historySeq] [historyOps : TLA.TSeq (Int × value) historySeq]
    [values : TLA.TSeq value valueSeq] [snapshotMaps : TLA.FinMap Int valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap Int ManifestReading manifestMap] (slabel : Type) [slabel_dec_eq : DecidableEq.{1} slabel]
    [slabel_inhabited : Inhabited.{1} slabel] [slabel_Enum : @slabel_EnumClass slabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel __veil_f)
          (State.Label.toCodomain writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel __veil_f)
          (State.Label.toCodomain writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub th) →
        (@preceding_ok ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named []
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hpm,-,-,-,-,hle,-⟩ := has
  have ex : ∀ (M : manifestMap) (b : ℤ) (n : ℕ) (i : ℤ), TLA.FinMap.has i M = true → i < b → b - i ≤ (n:ℤ) → ∃ m, TLA.FinMap.has m M = true ∧ m < b ∧ ∀ j, TLA.FinMap.has j M = true → j < b → j ≤ m := by
    intro M b n
    induction n with
    | zero => intro i _ hlt hb; omega
    | succ n ih =>
      intro i hi hlt hb
      by_cases h : ∃ j, TLA.FinMap.has j M = true ∧ j < b ∧ i < j
      · obtain ⟨j, hj1, hj2, hj3⟩ := h
        exact ih j hj1 hj2 (by omega)
      · refine ⟨i, hi, hlt, fun j hj hjb => ?_⟩
        by_contra hc
        exact h ⟨j, hj, hjb, by omega⟩
  intro hb
  rcases hpm _ b with ⟨h1, h2, _⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2⟩
  · exfalso
    obtain ⟨i, hi, hlt⟩ := (hle _ b).1 hb
    obtain ⟨m, hm1, hm2, hm3⟩ := ex _ b (b - i).toNat i hi hlt (by omega)
    obtain ⟨y, hy1, hy2, hy3⟩ := h1 m hm1 hm2
    have := hm3 y hy1 hy2
    omega
end InVeilProofs

-- Select premises for the solver before checking the invariant.
#shrink_vc_premises "results/TLAPS-Bench/proofs/slatedb-wal-fixed-chain/Premises.json"

-- Generate a Lean theorem for each VC with a proof term. Register VCs discharged
-- by trusted lean-smt answers as axioms. Assemble HeadCorrect to prove
-- that every reachable state of this model satisfies the full invariant.
#inveil_gen_theorems (certificate := HeadCorrect)

end SlateDBWAL_v3
