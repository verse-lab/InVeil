import VeilRefinement.Frontend
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.Sequences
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

/-! Translation of SlateDBWAL.tla with post-replay epoch validation. Integer positions, lengths, versions and arithmetic
are unbounded Int; finite-function domains remain explicit predicates. Source
nonnegativity conditions stay in TypeOK. No checker execution cap is assumed.
Fixed theory functions retain same-input correlation for missing reads and CHOOSE. -/
veil module SlateDBWAL

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

@[veil_decl]
structure ManifestReading where
  id : Int
  epoch : Int
  replay : Int
  deriving Inhabited

instantiate manifestMaps : TLA.FinMap Int ManifestReading manifestMap

@[veil_decl]
structure BoundaryFields where
  mid : Int
  ver : Int
  deriving Inhabited

@[veil_decl]
structure BoundaryReading where
  isNil : Bool
  mid : Int
  ver : Int
  deriving Inhabited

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

-- lemma module rw_data_step
section
theorem rw_data_step (f : Int → Int) (L n r j : Int) (hn : 0 ≤ n)
    (sorted : ∀ i j : Int, 1 ≤ i → i < j → j ≤ L → f i < f j)
    (split : ∀ i : Int, 1 ≤ i → i ≤ L → (i ≤ n ↔ f i < r))
    (hj1 : 1 ≤ j) (hj2 : j ≤ L) (hjr : f j = r) :
    j = n + 1 ∧ (∀ i : Int, 1 ≤ i → i ≤ L → (i ≤ n + 1 ↔ f i < r + 1)) := by
  have hjn : n < j := by
    by_contra h
    have := (split j hj1 hj2).1 (by omega)
    omega
  have hj : j = n + 1 := by
    by_contra h
    have h1 := sorted (n+1) j (by omega) (by omega) hj2
    have h2 := split (n+1) (by omega) (by omega)
    have : ¬ (n + 1 ≤ n) := by omega
    have h3 : ¬ f (n+1) < r := fun hh => this (h2.2 hh)
    omega
  refine ⟨hj, ?_⟩
  intro i hi1 hiL
  have hs := split i hi1 hiL
  constructor
  · intro h
    by_cases hin : i ≤ n
    · have := hs.1 hin; omega
    · have : i = n + 1 := by omega
      subst this
      rw [← hj] at *
      omega
  · intro h
    by_cases hin : i ≤ n
    · omega
    · by_contra h'
      have hlt : j < i := by omega
      have := sorted j i hj1 hlt hiL
      omega
end

-- lemma module wal_put_lemmas
section
theorem wal_put_last {walMap : Type} (hasE : walMap → Bool) (gw : walMap → Int)
    (has : walMap → Int → Bool) (wal wal' : walMap) (n c : Int)
    [Decidable (hasE wal = true)] [Decidable (hasE wal' = true)]
    (hHasE : ∀ m, hasE m = true ↔ ∃ i, has m i = true)
    (hGW : ∀ m : walMap, (has m (gw m) = true ∧ ∀ j, has m j = true → j ≤ gw m) ∨
      ((∀ x, has m x = true → ∃ y, has m y = true ∧ x < y) ∧ gw m = c))
    (hwg : hasE wal = true → has wal (gw wal) = true ∧ ∀ j, has wal j = true → j ≤ gw wal)
    (hdom : ∀ j, has wal' j = true ↔ n = j ∨ has wal j = true)
    (hn : (if hasE wal = true then gw wal else 0) < n) :
    hasE wal' = true ∧ gw wal' = n := by
  have h1 : hasE wal' = true := (hHasE wal').2 ⟨n, (hdom n).2 (Or.inl rfl)⟩
  have hold : ∀ j, has wal j = true → j < n := by
    intro j hj
    by_cases hh : hasE wal = true
    · rw [if_pos hh] at hn
      have := (hwg hh).2 j hj
      omega
    · rw [if_neg hh] at hn
      exact absurd ((hHasE wal).2 ⟨j, hj⟩) hh
  rcases hGW wal' with ⟨hg1, hg2⟩ | ⟨hno, _⟩
  · refine ⟨h1, ?_⟩
    have hn' := hg2 n ((hdom n).2 (Or.inl rfl))
    rcases (hdom _).1 hg1 with h | h
    · exact h.symm
    · have := hold _ h
      omega
  · exfalso
    obtain ⟨y, hy, hlt⟩ := hno n ((hdom n).2 (Or.inl rfl))
    rcases (hdom y).1 hy with h | h
    · omega
    · have := hold y h
      omega

theorem wal_put_old_le {walMap : Type} (hasE : walMap → Bool) (gw : walMap → Int)
    (has : walMap → Int → Bool) (wal : walMap)
    [Decidable (hasE wal = true)]
    (hHasE : ∀ m, hasE m = true ↔ ∃ i, has m i = true)
    (hwg : hasE wal = true → has wal (gw wal) = true ∧ ∀ j, has wal j = true → j ≤ gw wal) :
    ∀ j, has wal j = true → j ≤ (if hasE wal = true then gw wal else 0) := by
  intro j hj
  by_cases hh : hasE wal = true
  · rw [if_pos hh]
    exact (hwg hh).2 j hj
  · exact absurd ((hHasE wal).2 ⟨j, hj⟩) hh
end

-- lemma module wal_greatest_lemmas
section
theorem lastwal_put_facts {walMap value slabel : Type}
    (hasWalEntries : walMap → Bool) (greatestWal : walMap → Int) (walHas : walMap → Int → Bool)
    (walPut : walMap → Int → slabel → Int → value → walMap) (noIntChoice : Int)
    (m : walMap) (p : Int) (k : slabel) (e : Int) (x : value) (hp : 0 ≤ p)
    (h_dom : ∀ (m : walMap) (i j : Int) (k : slabel) (e : Int) (x : value),
      walHas (walPut m i k e x) j = true ↔ i = j ∨ walHas m j = true)
    (h_he : ∀ m : walMap, hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (h_gw : ∀ m : walMap,
      (walHas m (greatestWal m) = true ∧ ∀ j : Int, walHas m j = true → j ≤ greatestWal m) ∨
      ((∀ x : Int, walHas m x = true → ∃ y : Int, walHas m y = true ∧ x < y) ∧ greatestWal m = noIntChoice))
    (h_gr : hasWalEntries m = true →
      walHas m (greatestWal m) = true ∧ ∀ j : Int, walHas m j = true → j ≤ greatestWal m) :
    (if hasWalEntries m = true then greatestWal m else 0) ≤
        (if hasWalEntries (walPut m p k e x) = true then greatestWal (walPut m p k e x) else 0) ∧
    p ≤ (if hasWalEntries (walPut m p k e x) = true then greatestWal (walPut m p k e x) else 0) ∧
    (p ≤ (if hasWalEntries m = true then greatestWal m else 0) →
      (if hasWalEntries (walPut m p k e x) = true then greatestWal (walPut m p k e x) else 0) =
        (if hasWalEntries m = true then greatestWal m else 0)) ∧
    ((if hasWalEntries m = true then greatestWal m else 0) ≤ p →
      (if hasWalEntries (walPut m p k e x) = true then greatestWal (walPut m p k e x) else 0) = p) := by
  have hpd : walHas (walPut m p k e x) p = true := (h_dom m p p k e x).2 (Or.inl rfl)
  have hputhas : hasWalEntries (walPut m p k e x) = true := (h_he _).2 ⟨p, hpd⟩
  have key : ∃ i, walHas (walPut m p k e x) i = true ∧
      ∀ j : Int, walHas (walPut m p k e x) j = true → j ≤ i := by
    by_cases hm : hasWalEntries m = true
    · obtain ⟨hg1, hg2⟩ := h_gr hm
      by_cases hpg : p ≤ greatestWal m
      · refine ⟨greatestWal m, (h_dom m p _ k e x).2 (Or.inr hg1), fun j hj => ?_⟩
        rcases (h_dom m p j k e x).1 hj with h | h
        · omega
        · exact hg2 j h
      · refine ⟨p, hpd, fun j hj => ?_⟩
        rcases (h_dom m p j k e x).1 hj with h | h
        · omega
        · have := hg2 j h
          omega
    · refine ⟨p, hpd, fun j hj => ?_⟩
      rcases (h_dom m p j k e x).1 hj with h | h
      · omega
      · exact absurd ((h_he m).2 ⟨j, h⟩) hm
  have hG : walHas (walPut m p k e x) (greatestWal (walPut m p k e x)) = true ∧
      ∀ j : Int, walHas (walPut m p k e x) j = true → j ≤ greatestWal (walPut m p k e x) := by
    rcases h_gw (walPut m p k e x) with h | h
    · exact h
    · obtain ⟨i, hi, hmax⟩ := key
      obtain ⟨y, hy, hlt⟩ := h.1 i hi
      have := hmax y hy
      omega
  rw [if_pos hputhas]
  obtain ⟨hG1, hG2⟩ := hG
  have hpG := hG2 p hpd
  have h1 : (if hasWalEntries m = true then greatestWal m else 0) ≤ greatestWal (walPut m p k e x) := by
    by_cases hm : hasWalEntries m = true
    · rw [if_pos hm]
      exact hG2 _ ((h_dom m p _ k e x).2 (Or.inr (h_gr hm).1))
    · rw [if_neg hm]
      omega
  refine ⟨h1, hpG, ?_, ?_⟩
  · intro hle
    rcases (h_dom m p _ k e x).1 hG1 with h | h
    · by_cases hm : hasWalEntries m = true
      · rw [if_pos hm] at hle h1 ⊢
        omega
      · rw [if_neg hm] at hle h1 ⊢
        omega
    · have hm : hasWalEntries m = true := (h_he m).2 ⟨_, h⟩
      rw [if_pos hm] at h1 ⊢
      have := (h_gr hm).2 _ h
      omega
  · intro hle
    rcases (h_dom m p _ k e x).1 hG1 with h | h
    · omega
    · have hm : hasWalEntries m = true := (h_he m).2 ⟨_, h⟩
      rw [if_pos hm] at hle
      have := (h_gr hm).2 _ h
      omega
end

-- lemma module slabel_ne_probe
section
theorem lfenced_ne_replay {slabel : Type} [E : slabel_EnumClass slabel] : (LFenced : slabel) ≠ LReplayWal := by
  have h := E.distinct
  simp [distinctN, distinctPairs, andN] at h
  grind

theorem lfenced_ne_ready {slabel : Type} [E : slabel_EnumClass slabel] : (LFenced : slabel) ≠ LReady := by
  have h := E.distinct
  simp [distinctN, distinctPairs, andN] at h
  grind

theorem lfenced_ne_commit {slabel : Type} [E : slabel_EnumClass slabel] : (LFenced : slabel) ≠ LCommitSnapshot := by
  have h := E.distinct
  simp [distinctN, distinctPairs, andN] at h
  grind

theorem lready_ne_replay {slabel : Type} [E : slabel_EnumClass slabel] : (LReady : slabel) ≠ LReplayWal := by
  have h := E.distinct
  simp [distinctN, distinctPairs, andN] at h
  grind
end

-- lemma module slabel_ne
section
theorem slabel_ne_aux {slabel : Type} [slabel_EnumClass slabel] (i j : Nat) (hi : i < 27) (hj : j < 27) (hij : i ≠ j) :
    ([LIdle, LFindNextWalId, LClaimEpoch, LCheckBoundary, LWriteFence, LValidateBeforeRetry, LValidateBeforeReplay, LValidateAfterReplay, LValidateBeforeNotFound, LLoadSnapshot, LReplayWal, LReady, LCommitSnapshot, LFenced, LNotFound, LManifestGc, LWalGc, LLoadBoundary, LComputeBoundary, LAdvanceBoundary, LFindLastWalId, LDelete, LDone, LData, LFence, LIllegalState, LNotALabel] : List slabel)[i]'(by simpa using hi) ≠
    ([LIdle, LFindNextWalId, LClaimEpoch, LCheckBoundary, LWriteFence, LValidateBeforeRetry, LValidateBeforeReplay, LValidateAfterReplay, LValidateBeforeNotFound, LLoadSnapshot, LReplayWal, LReady, LCommitSnapshot, LFenced, LNotFound, LManifestGc, LWalGc, LLoadBoundary, LComputeBoundary, LAdvanceBoundary, LFindLastWalId, LDelete, LDone, LData, LFence, LIllegalState, LNotALabel] : List slabel)[j]'(by simpa using hj) :=
  distinctN_getElem_ne (slabel_EnumClass.distinct (slabel := slabel)) _ _ hij

theorem ne_vaftrep_rep {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LReplayWal :=
  slabel_ne_aux 7 10 (by decide) (by decide) (by decide)

theorem ne_vbnf_rep {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeNotFound : slabel) ≠ LReplayWal :=
  slabel_ne_aux 8 10 (by decide) (by decide) (by decide)

theorem ne_rep_ready {slabel : Type} [slabel_EnumClass slabel] : (LReplayWal : slabel) ≠ LReady :=
  slabel_ne_aux 10 11 (by decide) (by decide) (by decide)

theorem ne_rep_commit {slabel : Type} [slabel_EnumClass slabel] : (LReplayWal : slabel) ≠ LCommitSnapshot :=
  slabel_ne_aux 10 12 (by decide) (by decide) (by decide)

theorem ne_vaftrep_ready {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LReady :=
  slabel_ne_aux 7 11 (by decide) (by decide) (by decide)

theorem ne_vaftrep_commit {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LCommitSnapshot :=
  slabel_ne_aux 7 12 (by decide) (by decide) (by decide)

theorem ne_vbnf_ready {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeNotFound : slabel) ≠ LReady :=
  slabel_ne_aux 8 11 (by decide) (by decide) (by decide)

theorem ne_vbnf_commit {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeNotFound : slabel) ≠ LCommitSnapshot :=
  slabel_ne_aux 8 12 (by decide) (by decide) (by decide)

theorem ne_vaftrep_vbnf {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LValidateBeforeNotFound :=
  slabel_ne_aux 7 8 (by decide) (by decide) (by decide)
end

-- lemma module manifest_put_lemmas
section
theorem manifest_put_greatest_le {mm : Type} (has : Int → mm → Bool) (gm : mm → Int)
    (m m' : mm) (nid G c : Int)
    (hGM : ∀ x : mm, (has (gm x) x = true ∧ ∀ j, has j x = true → j ≤ gm x) ∨
      ((∀ i, has i x = true → ∃ y, has y x = true ∧ i < y) ∧ gm x = c))
    (hdom : ∀ j, has j m' = true ↔ nid = j ∨ has j m = true)
    (hG : has G m = true) (hGmax : ∀ j, has j m = true → j ≤ G)
    (hle : nid ≤ G) : gm m' = G := by
  have hGin : has G m' = true := (hdom G).2 (Or.inr hG)
  have hmax : ∀ j, has j m' = true → j ≤ G := by
    intro j hj
    rcases (hdom j).1 hj with h | h
    · omega
    · exact hGmax j h
  rcases hGM m' with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have := h2 G hGin
    have := hmax _ h1
    omega
  · obtain ⟨y, hy, hlt⟩ := h1 G hGin
    have := hmax y hy
    omega

theorem manifest_put_greatest_gt {mm : Type} (has : Int → mm → Bool) (gm : mm → Int)
    (m m' : mm) (nid G c : Int)
    (hGM : ∀ x : mm, (has (gm x) x = true ∧ ∀ j, has j x = true → j ≤ gm x) ∨
      ((∀ i, has i x = true → ∃ y, has y x = true ∧ i < y) ∧ gm x = c))
    (hdom : ∀ j, has j m' = true ↔ nid = j ∨ has j m = true)
    (hGmax : ∀ j, has j m = true → j ≤ G)
    (hlt : G < nid) : gm m' = nid := by
  have hnin : has nid m' = true := (hdom nid).2 (Or.inl rfl)
  have hmax : ∀ j, has j m' = true → j ≤ nid := by
    intro j hj
    rcases (hdom j).1 hj with h | h
    · omega
    · have := hGmax j h
      omega
  rcases hGM m' with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have := h2 nid hnin
    have := hmax _ h1
    omega
  · obtain ⟨y, hy, hlt'⟩ := h1 nid hnin
    have := hmax y hy
    omega
end

-- lemma module slabel_ne2
section
theorem ne_delete_idle {slabel : Type} [slabel_EnumClass slabel] : (LDelete : slabel) ≠ LIdle :=
  slabel_ne_aux 21 0 (by decide) (by decide) (by decide)

theorem ne_data_fence {slabel : Type} [slabel_EnumClass slabel] : (LData : slabel) ≠ LFence :=
  slabel_ne_aux 23 24 (by decide) (by decide) (by decide)

theorem ne_vaftrep_fenced {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LFenced :=
  slabel_ne_aux 7 13 (by decide) (by decide) (by decide)

theorem ne_vaftrep_illegal {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LIllegalState :=
  slabel_ne_aux 7 25 (by decide) (by decide) (by decide)

theorem ne_ready_fenced {slabel : Type} [slabel_EnumClass slabel] : (LReady : slabel) ≠ LFenced :=
  slabel_ne_aux 11 13 (by decide) (by decide) (by decide)

theorem ne_ready_illegal {slabel : Type} [slabel_EnumClass slabel] : (LReady : slabel) ≠ LIllegalState :=
  slabel_ne_aux 11 25 (by decide) (by decide) (by decide)

theorem ne_commit_fenced {slabel : Type} [slabel_EnumClass slabel] : (LCommitSnapshot : slabel) ≠ LFenced :=
  slabel_ne_aux 12 13 (by decide) (by decide) (by decide)

theorem ne_commit_illegal {slabel : Type} [slabel_EnumClass slabel] : (LCommitSnapshot : slabel) ≠ LIllegalState :=
  slabel_ne_aux 12 25 (by decide) (by decide) (by decide)

theorem ne_vaftrep_replay_ready_commit {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LReady ∧ (LValidateAfterReplay : slabel) ≠ LCommitSnapshot ∧ (LValidateAfterReplay : slabel) ≠ LReplayWal :=
  ⟨slabel_ne_aux 7 11 (by decide) (by decide) (by decide), slabel_ne_aux 7 12 (by decide) (by decide) (by decide), slabel_ne_aux 7 10 (by decide) (by decide) (by decide)⟩
end

-- lemma module manifest_preceding_lemmas
section
theorem prec_of_greatest {M : Type} (hasM : Int → M → Bool) (prec : M → Int → Int) (noInt : Int)
    (law : ∀ (m : M) (b : Int),
      (hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ x : Int, hasM x m = true → x < b → x ≤ prec m b) ∨
      ((∀ x : Int, hasM x m = true → x < b → ∃ y : Int, hasM y m = true ∧ y < b ∧ x < y) ∧ prec m b = noInt))
    (m : M) (b g : Int) (hg : hasM g m = true) (hlt : g < b)
    (hmax : ∀ x : Int, hasM x m = true → x < b → x ≤ g) :
    hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ x : Int, hasM x m = true → x < b → x ≤ prec m b := by
  rcases law m b with h | ⟨h1, _⟩
  · exact h
  · obtain ⟨y, hy, hyb, hgy⟩ := h1 g hg hlt
    have := hmax y hy hyb
    omega

theorem prec_inv_put {M : Type} (hasM : Int → M → Bool) (prec : M → Int → Int) (noInt : Int)
    (hasE : M → Int → Bool)
    (hE : ∀ (m : M) (b : Int), hasE m b = true ↔ ∃ i : Int, hasM i m = true ∧ i < b)
    (law : ∀ (m : M) (b : Int),
      (hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ x : Int, hasM x m = true → x < b → x ≤ prec m b) ∨
      ((∀ x : Int, hasM x m = true → x < b → ∃ y : Int, hasM y m = true ∧ y < b ∧ x < y) ∧ prec m b = noInt))
    (m m' : M) (nid : Int)
    (hdom : ∀ j : Int, hasM j m' = true ↔ nid = j ∨ hasM j m = true)
    (hinv : ∀ b : Int, hasE m b = true →
      hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ j : Int, hasM j m = true → j < b → j ≤ prec m b) :
    ∀ b : Int, hasE m' b = true →
      hasM (prec m' b) m' = true ∧ prec m' b < b ∧ ∀ j : Int, hasM j m' = true → j < b → j ≤ prec m' b := by
  intro b hb
  obtain ⟨x0, hx0, hx0b⟩ := (hE m' b).1 hb
  by_cases hmE : hasE m b = true
  · obtain ⟨hp1, hp2, hp3⟩ := hinv b hmE
    by_cases hc : nid ≤ prec m b ∨ b ≤ nid
    · refine prec_of_greatest hasM prec noInt law m' b (prec m b) ((hdom _).2 (Or.inr hp1)) hp2 ?_
      intro x hx hxb
      rcases (hdom x).1 hx with h | h
      · omega
      · exact hp3 x h hxb
    · refine prec_of_greatest hasM prec noInt law m' b nid ((hdom _).2 (Or.inl rfl)) (by omega) ?_
      intro x hx hxb
      rcases (hdom x).1 hx with h | h
      · omega
      · have := hp3 x h hxb
        omega
  · have hnb : nid < b := by
      rcases (hdom x0).1 hx0 with h | h
      · omega
      · exact absurd ((hE m b).2 ⟨x0, h, hx0b⟩) hmE
    refine prec_of_greatest hasM prec noInt law m' b nid ((hdom _).2 (Or.inl rfl)) hnb ?_
    intro x hx hxb
    rcases (hdom x).1 hx with h | h
    · omega
    · exact absurd ((hE m b).2 ⟨x, h, hxb⟩) hmE

theorem prec_inv_erase {M : Type} (hasM : Int → M → Bool) (prec : M → Int → Int) (noInt : Int)
    (hasE : M → Int → Bool)
    (hE : ∀ (m : M) (b : Int), hasE m b = true ↔ ∃ i : Int, hasM i m = true ∧ i < b)
    (law : ∀ (m : M) (b : Int),
      (hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ x : Int, hasM x m = true → x < b → x ≤ prec m b) ∨
      ((∀ x : Int, hasM x m = true → x < b → ∃ y : Int, hasM y m = true ∧ y < b ∧ x < y) ∧ prec m b = noInt))
    (m m' : M) (i : Int)
    (hdom : ∀ j : Int, hasM j m' = true ↔ j ≠ i ∧ hasM j m = true)
    (hinv : ∀ b : Int, hasE m b = true →
      hasM (prec m b) m = true ∧ prec m b < b ∧ ∀ j : Int, hasM j m = true → j < b → j ≤ prec m b) :
    ∀ b : Int, hasE m' b = true →
      hasM (prec m' b) m' = true ∧ prec m' b < b ∧ ∀ j : Int, hasM j m' = true → j < b → j ≤ prec m' b := by
  intro b hb
  obtain ⟨x0, hx0, hx0b⟩ := (hE m' b).1 hb
  obtain ⟨hx0i, hx0m⟩ := (hdom x0).1 hx0
  have hmE : hasE m b = true := (hE m b).2 ⟨x0, hx0m, hx0b⟩
  obtain ⟨hp1, hp2, hp3⟩ := hinv b hmE
  by_cases hpi : prec m b = i
  · have hxi : x0 < i := by
      have := hp3 x0 hx0m hx0b
      omega
    have hmEi : hasE m i = true := (hE m i).2 ⟨x0, hx0m, hxi⟩
    obtain ⟨hq1, hq2, hq3⟩ := hinv i hmEi
    refine prec_of_greatest hasM prec noInt law m' b (prec m i) ((hdom _).2 ⟨by omega, hq1⟩) (by omega) ?_
    intro x hx hxb
    obtain ⟨hxi', hxm⟩ := (hdom x).1 hx
    have := hp3 x hxm hxb
    exact hq3 x hxm (by omega)
  · exact prec_of_greatest hasM prec noInt law m' b (prec m b) ((hdom _).2 ⟨hpi, hp1⟩) hp2
      (fun x hx hxb => hp3 x ((hdom x).1 hx).2 hxb)
end

-- lemma module manifest_replay_lemmas
section
theorem manifest_put_replay {mm : Type} (has : Int → mm → Bool) (gm : mm → Int)
    (outNil : mm → Int → Bool) (outRep : mm → Int → Int) (nlR : Int) (repl : mm → Int → Int)
    (m m' : mm) (nid r c : Int)
    (hGM : ∀ x : mm, (has (gm x) x = true ∧ ∀ j, has j x = true → j ≤ gm x) ∨
      ((∀ i, has i x = true → ∃ y, has y x = true ∧ i < y) ∧ gm x = c))
    (hdom : ∀ j, has j m' = true ↔ nid = j ∨ has j m = true)
    (hG : has (gm m) m = true) (hGmax : ∀ j, has j m = true → j ≤ gm m)
    (hnew : has nid m = false)
    (hother : ∀ j, j ≠ nid → has j m = true → repl m' j = repl m j)
    (hhere : repl m' nid = r) :
    (nid ≤ gm m →
      @ite Int (has (gm m') m' = true) (Classical.propDecidable _) (repl m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlR (outRep m' (gm m'))) =
      @ite Int (has (gm m) m = true) (Classical.propDecidable _) (repl m (gm m))
        (@ite Int (has (gm m) m = false ∧ outNil m (gm m) = true) (Classical.propDecidable _) nlR (outRep m (gm m)))) ∧
    (gm m < nid →
      @ite Int (has (gm m') m' = true) (Classical.propDecidable _) (repl m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlR (outRep m' (gm m'))) = r) := by
  constructor
  · intro hle
    have hgm' : gm m' = gm m :=
      manifest_put_greatest_le has gm m m' nid (gm m) c hGM hdom hG hGmax hle
    have hne : gm m ≠ nid := by
      intro h
      rw [h] at hG
      rw [hnew] at hG
      cases hG
    have hin : has (gm m) m' = true := (hdom _).2 (Or.inr hG)
    rw [hgm', if_pos hin, if_pos hG]
    exact hother _ hne hG
  · intro hlt
    have hgm' : gm m' = nid := manifest_put_greatest_gt has gm m m' nid (gm m) c hGM hdom hGmax hlt
    have hin : has nid m' = true := (hdom _).2 (Or.inl rfl)
    rw [hgm', if_pos hin]
    exact hhere
end

-- lemma module claim_ne
section
theorem ne_claim_idle {slabel : Type} [slabel_EnumClass slabel] : (LClaimEpoch : slabel) ≠ LIdle :=
  slabel_ne_aux 2 0 (by decide) (by decide) (by decide)
end

-- lemma module manifest_commit_lemmas
section
theorem bmid_put_lt {mm : Type} (has : Int → mm → Bool) (gm : mm → Int)
    (m m' : mm) (nid c b : Int)
    (hGM : ∀ x : mm, (has (gm x) x = true ∧ ∀ j, has j x = true → j ≤ gm x) ∨
      ((∀ i, has i x = true → ∃ y, has y x = true ∧ i < y) ∧ gm x = c))
    (hdom : ∀ j, has j m' = true ↔ nid = j ∨ has j m = true)
    (hG : has (gm m) m = true) (hGmax : ∀ j, has j m = true → j ≤ gm m)
    (hb : b < gm m ∨ b = 0) : b < gm m' ∨ b = 0 := by
  by_cases hle : nid ≤ gm m
  · rw [manifest_put_greatest_le has gm m m' nid (gm m) c hGM hdom hG hGmax hle]
    exact hb
  · have := manifest_put_greatest_gt has gm m m' nid (gm m) c hGM hdom hGmax (by omega)
    rw [this]
    omega
end

-- lemma module slabel_ne3
section
theorem ne_vaftrep_idle {slabel : Type} [slabel_EnumClass slabel] : (LValidateAfterReplay : slabel) ≠ LIdle :=
  slabel_ne_aux 7 0 (by decide) (by decide) (by decide)
end

-- lemma module commit_ne
section
theorem cne_ready_cb {slabel : Type} [slabel_EnumClass slabel] : (LReady : slabel) ≠ LCheckBoundary :=
  slabel_ne_aux 11 3 (by decide) (by decide) (by decide)

theorem cne_fenced_cb {slabel : Type} [slabel_EnumClass slabel] : (LFenced : slabel) ≠ LCheckBoundary :=
  slabel_ne_aux 13 3 (by decide) (by decide) (by decide)

theorem cne_ready_claim {slabel : Type} [slabel_EnumClass slabel] : (LReady : slabel) ≠ LClaimEpoch :=
  slabel_ne_aux 11 2 (by decide) (by decide) (by decide)

theorem cne_fenced_claim {slabel : Type} [slabel_EnumClass slabel] : (LFenced : slabel) ≠ LClaimEpoch :=
  slabel_ne_aux 13 2 (by decide) (by decide) (by decide)

theorem cne_cb_idle {slabel : Type} [slabel_EnumClass slabel] : (LCheckBoundary : slabel) ≠ LIdle :=
  slabel_ne_aux 3 0 (by decide) (by decide) (by decide)

theorem cne_commit_idle {slabel : Type} [slabel_EnumClass slabel] : (LCommitSnapshot : slabel) ≠ LIdle :=
  slabel_ne_aux 12 0 (by decide) (by decide) (by decide)

theorem cne_ready_idle {slabel : Type} [slabel_EnumClass slabel] : (LReady : slabel) ≠ LIdle :=
  slabel_ne_aux 11 0 (by decide) (by decide) (by decide)

theorem cne_claim_cb {slabel : Type} [slabel_EnumClass slabel] : (LClaimEpoch : slabel) ≠ LCheckBoundary :=
  slabel_ne_aux 2 3 (by decide) (by decide) (by decide)
end

-- lemma module commit_read_lemmas
section
theorem commit_put_read {mm : Type} (has : Int → mm → Bool) (gm : mm → Int)
    (outNil : mm → Int → Bool)
    (idf epf rpf : mm → Int → Int) (outId outEp outRp : mm → Int → Int) (nlId nlEp nlRp : Int)
    (m m' : mm) (nid idv epv rpv c : Int)
    (hGM : ∀ x : mm, (has (gm x) x = true ∧ ∀ j, has j x = true → j ≤ gm x) ∨
      ((∀ i, has i x = true → ∃ y, has y x = true ∧ i < y) ∧ gm x = c))
    (hdom : ∀ j, has j m' = true ↔ nid = j ∨ has j m = true)
    (hG : has (gm m) m = true) (hGmax : ∀ j, has j m = true → j ≤ gm m)
    (hnew : has nid m = false)
    (hoi : ∀ j, j ≠ nid → has j m = true → idf m' j = idf m j)
    (hoe : ∀ j, j ≠ nid → has j m = true → epf m' j = epf m j)
    (hor : ∀ j, j ≠ nid → has j m = true → rpf m' j = rpf m j)
    (hhi : idf m' nid = idv) (hhe : epf m' nid = epv) (hhr : rpf m' nid = rpv) :
    (nid ≤ gm m → gm m' = gm m) ∧ (gm m < nid → gm m' = nid) ∧
    (nid ≤ gm m →
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (idf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlId (outId m' (gm m'))) =
      @ite Int (has (gm m) m = true) (Classical.propDecidable _) (idf m (gm m))
        (@ite Int (has (gm m) m = false ∧ outNil m (gm m) = true) (Classical.propDecidable _) nlId (outId m (gm m)))) ∧
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (epf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlEp (outEp m' (gm m'))) =
      @ite Int (has (gm m) m = true) (Classical.propDecidable _) (epf m (gm m))
        (@ite Int (has (gm m) m = false ∧ outNil m (gm m) = true) (Classical.propDecidable _) nlEp (outEp m (gm m)))) ∧
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (rpf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlRp (outRp m' (gm m'))) =
      @ite Int (has (gm m) m = true) (Classical.propDecidable _) (rpf m (gm m))
        (@ite Int (has (gm m) m = false ∧ outNil m (gm m) = true) (Classical.propDecidable _) nlRp (outRp m (gm m))))) ∧
    (gm m < nid →
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (idf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlId (outId m' (gm m'))) = idv) ∧
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (epf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlEp (outEp m' (gm m'))) = epv) ∧
      (@ite Int (has (gm m') m' = true) (Classical.propDecidable _) (rpf m' (gm m'))
        (@ite Int (has (gm m') m' = false ∧ outNil m' (gm m') = true) (Classical.propDecidable _) nlRp (outRp m' (gm m'))) = rpv)) := by
  have a := manifest_put_replay has gm outNil outId nlId idf m m' nid idv c hGM hdom hG hGmax hnew hoi hhi
  have b := manifest_put_replay has gm outNil outEp nlEp epf m m' nid epv c hGM hdom hG hGmax hnew hoe hhe
  have d := manifest_put_replay has gm outNil outRp nlRp rpf m m' nid rpv c hGM hdom hG hGmax hnew hor hhr
  refine ⟨fun h => manifest_put_greatest_le has gm m m' nid (gm m) c hGM hdom hG hGmax h,
    fun h => manifest_put_greatest_gt has gm m m' nid (gm m) c hGM hdom hGmax h,
    fun h => ⟨a.1 h, b.1 h, d.1 h⟩, fun h => ⟨a.2 h, b.2 h, d.2 h⟩⟩
end

-- lemma module owner_ne
section
theorem post_ne_fenced {slabel : Type} [slabel_EnumClass slabel] (x : slabel)
    (h : x = LWriteFence ∨ x = LValidateBeforeRetry ∨ x = LValidateBeforeReplay ∨ x = LLoadSnapshot ∨
      x = LReplayWal ∨ x = LValidateAfterReplay ∨ x = LValidateBeforeNotFound ∨ x = LReady ∨
      x = LCommitSnapshot) : x ≠ LFenced := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slabel_ne_aux 4 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 5 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 6 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 9 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 10 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 7 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 8 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 11 13 (by decide) (by decide) (by decide)
  · exact slabel_ne_aux 12 13 (by decide) (by decide) (by decide)
end

-- lemma module wal_erase_lemmas
section
theorem lastwal_erase_same {walMap : Type}
    (hasWalEntries : walMap → Bool) (greatestWal : walMap → Int) (walHas : walMap → Int → Bool)
    (noIntChoice : Int) (m m' : walMap) (i : Int)
    (h_he : ∀ m : walMap, hasWalEntries m = true ↔ ∃ j, walHas m j = true)
    (h_gw : ∀ m : walMap,
      (walHas m (greatestWal m) = true ∧ ∀ j : Int, walHas m j = true → j ≤ greatestWal m) ∨
      ((∀ x : Int, walHas m x = true → ∃ y : Int, walHas m y = true ∧ x < y) ∧ greatestWal m = noIntChoice))
    (h_gr : hasWalEntries m = true →
      walHas m (greatestWal m) = true ∧ ∀ j : Int, walHas m j = true → j ≤ greatestWal m)
    (hdom : ∀ j : Int, walHas m' j = true ↔ j ≠ i ∧ walHas m j = true)
    (hi : walHas m i = true)
    (hlt : i < (if hasWalEntries m = true then greatestWal m else 0)) :
    (if hasWalEntries m' = true then greatestWal m' else 0) =
      (if hasWalEntries m = true then greatestWal m else 0) := by
  have hm : hasWalEntries m = true := (h_he m).2 ⟨i, hi⟩
  rw [if_pos hm] at hlt ⊢
  obtain ⟨hg1, hg2⟩ := h_gr hm
  have hGin : walHas m' (greatestWal m) = true := (hdom _).2 ⟨by omega, hg1⟩
  have hm' : hasWalEntries m' = true := (h_he m').2 ⟨_, hGin⟩
  rw [if_pos hm']
  rcases h_gw m' with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have := h2 _ hGin
    have := hg2 _ ((hdom _).1 h1).2
    omega
  · obtain ⟨y, hy, hlt'⟩ := h1 _ hGin
    have := hg2 _ ((hdom _).1 hy).2
    omega
end

-- lemma module wf_ne
section
theorem wne_vbrp_rep {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeReplay : slabel) ≠ LReplayWal :=
  slabel_ne_aux 6 10 (by decide) (by decide) (by decide)

theorem wne_vbr_rep {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeRetry : slabel) ≠ LReplayWal :=
  slabel_ne_aux 5 10 (by decide) (by decide) (by decide)

theorem wne_vbrp_ls {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeReplay : slabel) ≠ LLoadSnapshot :=
  slabel_ne_aux 6 9 (by decide) (by decide) (by decide)

theorem wne_vbr_ls {slabel : Type} [slabel_EnumClass slabel] : (LValidateBeforeRetry : slabel) ≠ LLoadSnapshot :=
  slabel_ne_aux 5 9 (by decide) (by decide) (by decide)
end

-- lemma module cb_ne
section
theorem idle_not_pfv {slabel : Type} [slabel_EnumClass slabel] :
    ¬ ((LIdle : slabel) = LLoadSnapshot ∨ (LIdle : slabel) = LReplayWal ∨ (LIdle : slabel) = LValidateAfterReplay ∨
        (LIdle : slabel) = LReady ∨ (LIdle : slabel) = LCommitSnapshot) ∧ (LIdle : slabel) ≠ LValidateBeforeReplay := by
  refine ⟨?_, slabel_ne_aux 0 6 (by decide) (by decide) (by decide)⟩
  rintro (h | h | h | h | h)
  · exact slabel_ne_aux 0 9 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 0 10 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 0 7 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 0 11 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 0 12 (by decide) (by decide) (by decide) h

theorem cb_not_pfv {slabel : Type} [slabel_EnumClass slabel] :
    ¬ ((LCheckBoundary : slabel) = LLoadSnapshot ∨ (LCheckBoundary : slabel) = LReplayWal ∨
        (LCheckBoundary : slabel) = LValidateAfterReplay ∨
        (LCheckBoundary : slabel) = LReady ∨ (LCheckBoundary : slabel) = LCommitSnapshot) ∧
      (LCheckBoundary : slabel) ≠ LValidateBeforeReplay := by
  refine ⟨?_, slabel_ne_aux 3 6 (by decide) (by decide) (by decide)⟩
  rintro (h | h | h | h | h)
  · exact slabel_ne_aux 3 9 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 3 10 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 3 7 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 3 11 (by decide) (by decide) (by decide) h
  · exact slabel_ne_aux 3 12 (by decide) (by decide) (by decide) h

theorem idle_ne_cb {slabel : Type} [slabel_EnumClass slabel] : (LIdle : slabel) ≠ LCheckBoundary :=
  slabel_ne_aux 0 3 (by decide) (by decide) (by decide)
end

-- lemma module cb_arith
section
theorem cb_key1 (a b c : Int) (h1 : a ≤ c) (h2 : b = c) (h3 : b + 1 < a) : False := by omega

theorem cb_key2 (a b c : Int) (h1 : a ≤ c) (h2 : b = c) (h3 : a = b + 1) : False := by omega

theorem cb_ne_one (a : Int) (h : 1 ≤ a) : a + 1 ≠ 1 := by omega
end

-- lemma module cb_arith2
section
theorem cb_id (a i G e r : Int) (h1 : a ≤ i) (h2 : 1 ≤ a) (hlt : G < a + 1)
    (h3 : (G = 0 ∧ i = 1 ∧ e = 0 ∧ r = 1) ∨ (2 ≤ G ∧ i = G)) : a = i := by omega
end

-- Baseline candidate clauses for SlateDBWAL (direct inference).
--
-- Notation used in comments:
--   G  = lastManifestId (greatest manifest key), IG/E/RG = its id/epoch/replay
--        (readLastManifestId/Epoch/Replay), LW = lastWalId.
--   owner = writer past CheckBoundary whose wEpoch = E.
--   PF = post-fence states LoadSnapshot, ReplayWal, ValidateAfterReplay, Ready,
--        CommitSnapshot; VP = ValidateBeforeReplay writer that is the owner or
--        holds a passing load; "frontier" = PF writer whose wNext is free.
--   en(w) = wNext w + 1 in ValidateBeforeReplay (its fence is at wNext), else wNext w.

-- ===================== representation (basic) =====================
-- wNext starts at 1 and is only set to lastWalId+1 or incremented.
invariant [wnext_pos] ∀ w, (1 : Int) ≤ wNext w
-- A NIL cached manifest only exists before the first load (idle writer).
invariant [wm_nil_idle] ∀ w, wmNil w → wState w = LIdle ∧ ¬ wmlLoaded w ∧ ¬ wmlChecked w
invariant [wm_fields_pos] ∀ w, ¬ wmNil w → (1 : Int) ≤ wmId w ∧ (0 : Int) ≤ wmEpoch w ∧ (1 : Int) ≤ wmReplay w
invariant [checked_loaded] ∀ w, wmlChecked w → wmlLoaded w
-- Refresh flags are reset by every decide step and untouched elsewhere.
invariant [flags_clear] ∀ w, (wState w = LFindNextWalId ∨ wState w = LClaimEpoch ∨ wState w = LCheckBoundary ∨
    wState w = LWriteFence ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LReady ∨
    wState w = LCommitSnapshot) → ¬ wmlLoaded w ∧ ¬ wmlChecked w
-- Manifest keys: key 0 is the initial [1,0,1]; every other key k >= 2 has id k.
invariant [mf_shape] ∀ k : Int, FinMap.has k manifests →
  (0 : Int) ≤ (FinMap.lookup manifests k).epoch ∧ (1 : Int) ≤ (FinMap.lookup manifests k).replay ∧
  ((k = 0 ∧ (FinMap.lookup manifests k).id = 1 ∧ (FinMap.lookup manifests k).epoch = 0 ∧
      (FinMap.lookup manifests k).replay = 1) ∨
   ((2 : Int) ≤ k ∧ (FinMap.lookup manifests k).id = k))
-- The greatest manifest exists (the map is never empty and its max is never deleted).
invariant [mf_greatest] FinMap.has lastManifestId manifests ∧
  ∀ j : Int, FinMap.has j manifests → j ≤ lastManifestId

-- ===================== manifest chain =====================
-- components: mfst
invariant [mf_preceding] ∀ b : Int, hasEarlierManifest manifests b →
  FinMap.has (precedingManifest manifests b) manifests ∧ precedingManifest manifests b < b ∧
  ∀ j : Int, FinMap.has j manifests → j < b → j ≤ precedingManifest manifests b
-- components: mfst
invariant [bmid_lt_greatest] bMid < lastManifestId ∨ bMid = 0
-- Live keys (above the boundary) are contiguous (key 1 is never created).
-- components: mfst
invariant [mf_live_contig] ∀ k : Int, bMid < k → k ≤ lastManifestId → k ≠ 1 → FinMap.has k manifests
-- components: mfst
invariant [mf_live_epoch] ∀ k : Int, FinMap.has k manifests → bMid < k →
  (FinMap.lookup manifests k).epoch ≤ readLastManifestEpoch

-- ===================== cached manifests and epochs =====================
-- components: wm
invariant [wm_le_last] ∀ w, ¬ wmNil w → wmId w ≤ readLastManifestId
-- components: wm
invariant [wm_eq_last] ∀ w, ¬ wmNil w → wmId w = readLastManifestId →
  wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay
-- A writer at CheckBoundary above the boundary claimed a live key.
-- components: wm
invariant [cb_claimed] ∀ w, wState w = LCheckBoundary → bMid < wmId w →
  FinMap.has (wmId w) manifests ∧ (FinMap.lookup manifests (wmId w)).epoch = wmEpoch w
-- Every live key created after a pending claim has a larger epoch.
-- components: wm
invariant [cb_after] ∀ (w : writer) (k : Int), wState w = LCheckBoundary → bMid < wmId w →
  FinMap.has k manifests → wmId w < k → wmEpoch w < (FinMap.lookup manifests k).epoch
-- components: epoch
invariant [post_epoch_le] ∀ w, (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨
    wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨
    wState w = LCommitSnapshot) → wEpoch w ≤ readLastManifestEpoch
-- components: epoch
invariant [cb_pair] ∀ w1 w2, wState w1 = LCheckBoundary → wState w2 = LCheckBoundary →
  bMid < wmId w1 → bMid < wmId w2 → wmEpoch w1 = wmEpoch w2 → w1 = w2
-- components: epoch
invariant [cb_fresh] ∀ w1 w2, wState w1 = LCheckBoundary → bMid < wmId w1 →
  (wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨
    wState w2 = LValidateBeforeReplay ∨ wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨
    wState w2 = LValidateAfterReplay ∨ wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨
    wState w2 = LCommitSnapshot) → wEpoch w2 ≠ wmEpoch w1
-- components: epoch
invariant [epoch_unique] ∀ w1 w2,
  (wState w1 = LWriteFence ∨ wState w1 = LValidateBeforeRetry ∨
    wState w1 = LValidateBeforeReplay ∨ wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LValidateBeforeNotFound ∨ wState w1 = LReady ∨
    wState w1 = LCommitSnapshot) →
  (wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨
    wState w2 = LValidateBeforeReplay ∨ wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨
    wState w2 = LValidateAfterReplay ∨ wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨
    wState w2 = LCommitSnapshot) → wEpoch w1 = wEpoch w2 → w1 = w2
-- The owner's cached manifest is the greatest one.
-- components: wm
invariant [owner_wm] ∀ w, (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨
    wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨
    wState w = LCommitSnapshot) → wEpoch w = readLastManifestEpoch →
  ¬ wmNil w ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch
-- components: wm
invariant [ready_wm] ∀ w, (wState w = LReady ∨ wState w = LCommitSnapshot) → ¬ wmNil w ∧ wmEpoch w = wEpoch w
-- A loaded manifest is at least as new as the writer's epoch (no IllegalState).
-- components: wm
invariant [val_loaded_epoch] ∀ w, (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
    wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound) → wmlLoaded w → wEpoch w ≤ wmEpoch w
-- Only superseded writers reach ValidateBeforeNotFound, and they load a newer epoch.
-- components: wm
invariant [vbnf_stale] ∀ w, wState w = LValidateBeforeNotFound →
  wEpoch w < readLastManifestEpoch ∧ (wmlLoaded w → wEpoch w < wmEpoch w)
-- components: wm
invariant [owner_valid] ∀ w, (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
    wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound) →
  wEpoch w = readLastManifestEpoch → wmlChecked w → wmlValid w

-- ===================== garbage collectors =====================
-- components: gc
invariant [gc_active] ∀ g, inGC g → gcState g ≠ LIdle →
  (gcType g = LManifestGc ∨ gcType g = LWalGc) ∧ ¬ gcmNil g ∧ (1 : Int) ≤ gcmId g ∧
  gcmId g ≤ readLastManifestId ∧ gcmReplay g ≤ readLastManifestReplay
-- components: gc
invariant [gc_mtype] ∀ g, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary ∨
    gcState g = LDone) → gcType g = LManifestGc
-- components: gc
invariant [gc_wtype] ∀ g, inGC g → gcState g = LFindLastWalId → gcType g = LWalGc
-- components: gc
invariant [gc_bnd_loaded] ∀ g, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary ∨
    gcState g = LFindLastWalId ∨ gcState g = LDelete ∨ gcState g = LDone) →
  ¬ gcbNil g ∧ (0 : Int) ≤ gcbMid g ∧ (0 : Int) ≤ gcbVer g
-- components: gc
invariant [gc_ver_le] ∀ g, inGC g → (gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary) →
  gcbVer g ≤ bVer
-- components: gc
invariant [gc_adv_mid] ∀ g, inGC g → gcState g = LAdvanceBoundary → gcbMid g < gcmId g
-- components: gc
invariant [gc_mdel] ∀ g, inGC g → gcState g = LDelete → gcType g = LManifestGc →
  (1 : Int) ≤ gcbMid g ∧ gcbMid g ≤ bMid
-- components: gc
invariant [gc_wdel] ∀ g, inGC g → gcState g = LDelete → gcType g = LWalGc → gcLastWal g ≤ lastWalId

-- ===================== WAL layout =====================
-- components: wal
invariant [wal_greatest] hasWalEntries wal →
  walHas wal (greatestWal wal) ∧ ∀ j : Int, walHas wal j → j ≤ greatestWal wal
-- components: wal
invariant [wal_keys_pos] ∀ p : Int, walHas wal p → (1 : Int) ≤ p
-- Positions from the committed replay point to the last WAL id are all present.
-- components: wal
invariant [wal_live_filled] ∀ p : Int, readLastManifestReplay ≤ p → p ≤ lastWalId → walHas wal p
-- components: wal
invariant [replay_le_frontier] readLastManifestReplay ≤ lastWalId + 1
-- components: wal
invariant [wnext_le_frontier] ∀ w, wNext w ≤ lastWalId + 1

-- ===================== history, snapshot and committed log =====================
-- components: hist
invariant [hist_pos] ∀ i : Int, (1 : Int) ≤ i → i ≤ histLen → (1 : Int) ≤ histWal i ∧ histWal i ≤ lastWalId
-- components: hist
invariant [hist_sorted] ∀ i j : Int, (1 : Int) ≤ i → i < j → j ≤ histLen → histWal i < histWal j
-- Every live DATA entry was appended together with a history entry.
-- components: hist
invariant [hist_data_cover] ∀ p : Int, walHas wal p → walEntryKind wal p = LData →
  readLastManifestReplay ≤ p → ∃ i : Int, (1 : Int) ≤ i ∧ i ≤ histLen ∧ histWal i = p
-- components: hist
invariant [snap_exists] readLastManifestReplay = 1 ∨ FinMap.has (readLastManifestReplay - 1) snapshots
-- components: hist
invariant [snap_len] readLastManifestReplay ≠ 1 →
  TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) ≤ histLen
-- components: hist
invariant [snap_prefix] readLastManifestReplay ≠ 1 → ∀ i : Int, (1 : Int) ≤ i →
  i ≤ TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) →
  TSeq.nth (FinMap.lookup snapshots (readLastManifestReplay - 1)) i = histVal i
-- The committed snapshot holds exactly the history entries below the replay point.
-- components: hist
invariant [snap_cover] readLastManifestReplay ≠ 1 → ∀ i : Int, (1 : Int) ≤ i → i ≤ histLen →
  (i ≤ TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) ↔ histWal i < readLastManifestReplay)
-- History entries at or after the replay point are live DATA entries with their value.
-- components: hist
invariant [hist_live_data] ∀ i : Int, (1 : Int) ≤ i → i ≤ histLen → readLastManifestReplay ≤ histWal i →
  walHas wal (histWal i) ∧ walEntryKind wal (histWal i) = LData ∧ walEntryValue wal (histWal i) = histVal i

-- ===================== WAL positions of post-fence writers =====================
-- components: order
invariant [pf_free_frontier] ∀ w, (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  ¬ walHas wal (wNext w) → wNext w = lastWalId + 1
-- components: order
invariant [pf_blocked_fence] ∀ w, (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  walHas wal (wNext w) → walEntryKind wal (wNext w) = LFence
-- components: order
invariant [vbrp_fence] ∀ w, wState w = LValidateBeforeReplay →
  walHas wal (wNext w) ∧ walEntryKind wal (wNext w) = LFence
-- components: order
invariant [vp_next_fence] ∀ w, wState w = LValidateBeforeReplay →
  (wEpoch w = readLastManifestEpoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  walHas wal (wNext w + 1) → walEntryKind wal (wNext w + 1) = LFence
-- components: order
invariant [vp_next_free] ∀ w, wState w = LValidateBeforeReplay →
  (wEpoch w = readLastManifestEpoch ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  ¬ walHas wal (wNext w + 1) → wNext w = lastWalId ∧ wmReplay w = readLastManifestReplay
-- At most one post-fence writer is at the frontier.
-- components: order
invariant [frontier_unique] ∀ w1 w2,
  (wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) →
  (wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨
    wState w2 = LValidateAfterReplay ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) →
  ¬ walHas wal (wNext w1) → ¬ walHas wal (wNext w2) → w1 = w2
-- Post-fence writers are ordered by epoch along the WAL.
-- components: order
invariant [g_order] ∀ w1 w2,
  ((wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∨
   (wState w1 = LValidateBeforeReplay ∧
    (wEpoch w1 = readLastManifestEpoch ∨ (wmlLoaded w1 ∧ wmEpoch w1 = wEpoch w1)))) →
  ((wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨
    wState w2 = LValidateAfterReplay ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) ∨
   (wState w2 = LValidateBeforeReplay ∧
    (wEpoch w2 = readLastManifestEpoch ∨ (wmlLoaded w2 ∧ wmEpoch w2 = wEpoch w2)))) →
  wEpoch w1 < wEpoch w2 →
  (if wState w1 = LValidateBeforeReplay then wNext w1 + 1 else wNext w1) <
    (if wState w2 = LValidateBeforeReplay then wNext w2 + 1 else wNext w2)
-- An older writer still placing its fence is behind every newer post-fence writer.
-- components: order
invariant [wf_order] ∀ w1 w2, wState w2 = LWriteFence →
  ((wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∨
   (wState w1 = LValidateBeforeReplay ∧
    (wEpoch w1 = readLastManifestEpoch ∨ (wmlLoaded w1 ∧ wmEpoch w1 = wEpoch w1)))) →
  wEpoch w2 < wEpoch w1 →
  wNext w2 < (if wState w1 = LValidateBeforeReplay then wNext w1 + 1 else wNext w1)
-- A retrying writer holding a stale passing load is two behind newer post-fence writers.
-- components: order
invariant [vbr_order] ∀ w1 w2, wState w2 = LValidateBeforeRetry → wmlLoaded w2 → wmEpoch w2 = wEpoch w2 →
  ((wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∨
   (wState w1 = LValidateBeforeReplay ∧
    (wEpoch w1 = readLastManifestEpoch ∨ (wmlLoaded w1 ∧ wmEpoch w1 = wEpoch w1)))) →
  wEpoch w2 < wEpoch w1 →
  wNext w2 + 1 < (if wState w1 = LValidateBeforeReplay then wNext w1 + 1 else wNext w1)
-- components: order
invariant [cb_order] ∀ w1 w2, wState w2 = LCheckBoundary → bMid < wmId w2 →
  ((wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨
    wState w1 = LValidateAfterReplay ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∨
   (wState w1 = LValidateBeforeReplay ∧
    (wEpoch w1 = readLastManifestEpoch ∨ (wmlLoaded w1 ∧ wmEpoch w1 = wEpoch w1)))) →
  wmEpoch w2 < wEpoch w1 →
  wNext w2 < (if wState w1 = LValidateBeforeReplay then wNext w1 + 1 else wNext w1)
-- components: order
invariant [vbr_filled] ∀ w, wState w = LValidateBeforeRetry →
  walHas wal (wNext w) ∨ wNext w < readLastManifestReplay

-- ===================== the owner and the frontier writer =====================
-- components: front
invariant [owner_pf_free] ∀ w, (wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot) →
  wEpoch w = readLastManifestEpoch → ¬ walHas wal (wNext w)
-- components: front
invariant [owner_vbrp_free] ∀ w, wState w = LValidateBeforeReplay → wEpoch w = readLastManifestEpoch →
  ¬ walHas wal (wNext w + 1)
-- components: front
invariant [claim_next_ge] ∀ w, wState w = LClaimEpoch → wmId w = readLastManifestId →
  readLastManifestReplay ≤ wNext w
-- components: front
invariant [cb_next_ge] ∀ w, wState w = LCheckBoundary → wmId w = readLastManifestId →
  readLastManifestReplay ≤ wNext w
-- components: front
invariant [owner_wf_next_ge] ∀ w, (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry) →
  wEpoch w = readLastManifestEpoch → readLastManifestReplay ≤ wNext w
-- components: front
invariant [ls_front_replay] ∀ w, wState w = LLoadSnapshot → ¬ walHas wal (wNext w) →
  wmReplay w = readLastManifestReplay
-- components: front
invariant [rw_front_bounds] ∀ w, wState w = LReplayWal → ¬ walHas wal (wNext w) →
  readLastManifestReplay ≤ wReplay w ∧ wReplay w ≤ wNext w
-- components: front
invariant [rw_front_prefix] ∀ w, wState w = LReplayWal → ¬ walHas wal (wNext w) →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ k : Int, (1 : Int) ≤ k → k ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) k = histVal k
-- The replayed data are exactly the history entries below wReplay.
-- components: front
invariant [rw_front_split] ∀ (w : writer) (i : Int), wState w = LReplayWal → ¬ walHas wal (wNext w) →
  (1 : Int) ≤ i → i ≤ histLen → (i ≤ TSeq.len (machineData w) ↔ histWal i < wReplay w)
-- components: front
invariant [var_prefix] ∀ w, wState w = LValidateAfterReplay →
  (¬ walHas wal (wNext w) ∨ (wmlLoaded w ∧ wmEpoch w = wEpoch w)) →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ k : Int, (1 : Int) ≤ k → k ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) k = histVal k
-- components: front
invariant [var_front_full] ∀ w, wState w = LValidateAfterReplay → ¬ walHas wal (wNext w) →
  TSeq.len (machineData w) = histLen
-- components: front
invariant [ready_front_full] ∀ w, (wState w = LReady ∨ wState w = LCommitSnapshot) → ¬ walHas wal (wNext w) →
  TSeq.len (machineData w) = histLen
-- components: front
invariant [commit_front_snap] ∀ w, wState w = LCommitSnapshot → ¬ walHas wal (wNext w) →
  FinMap.has (wNext w - 1) snapshots ∧ FinMap.lookup snapshots (wNext w - 1) = machineData w
-- components: front
invariant [ready_prefix] ∀ w, (wState w = LReady ∨ wState w = LCommitSnapshot) →
  TSeq.len (machineData w) ≤ histLen ∧
  ∀ k : Int, (1 : Int) ≤ k → k ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) k = histVal k
-- components: front
invariant [ready_last_full] ∀ w, (wState w = LReady ∨ wState w = LCommitSnapshot) →
  wmId w = lastManifestId → TSeq.len (machineData w) = histLen

-- ===================== a live writer always exists =====================
-- components: witness
invariant [no_claim_preclaim] lastManifestId = 0 →
  ∀ w, wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch
-- components: witness
invariant [owner_exists] lastManifestId ≠ 0 → ∃ w,
  (wState w = LCheckBoundary ∧ wmId w = readLastManifestId) ∨
  ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨
    wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨
    wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨
    wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)
-- components: witness
invariant [vw_states] ∀ w, wState w ≠ LNotFound ∧ wState w ≠ LIllegalState

-- ===================== TypeOK, one conjunct per clause =====================
-- components: mfst
invariant [t_mkeys] manifestKeysTyped manifests
-- components: wal
invariant [t_wkeys] walKeysTyped wal
-- components: hist
invariant [t_skeys] snapshotKeysTyped snapshots
-- components: gc
invariant [t_bnd] bMid ≥ 0 ∧ bVer ≥ 0
-- components: type
invariant [t_wstate] ∀ w, wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch ∨
  wState w = LCheckBoundary ∨ wState w = LWriteFence ∨
  wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨
  wState w = LValidateBeforeNotFound ∨ wState w = LLoadSnapshot ∨
  wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot ∨
  wState w = LFenced ∨ wState w = LNotFound
-- components: type
invariant [t_wepoch] ∀ w, (wEpoch w) ≥ 0
-- components: type
invariant [t_wm] ∀ w, wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w) ∨
  ((wmId w) ≥ 0 ∧ (wmEpoch w) ≥ 0 ∧ (wmReplay w) ≥ 0)
-- components: type
invariant [t_wnext] ∀ w, (wNext w) ≥ 0
-- components: type
invariant [t_md] ∀ w, (TSeq.len (machineData w)) ≥ 0 ∧
  ∀ k, 1 ≤ k → k ≤ TSeq.len (machineData w) → inValue (TSeq.nth (machineData w) k)
-- components: type
invariant [t_wreplay] ∀ w, (wReplay w) ≥ 0
-- components: gc
invariant [t_gctype] ∀ g, inGC g → gcType g = LManifestGc ∨ gcType g = LWalGc ∨ gcType g = nilL
-- components: gc
invariant [t_gcstate] ∀ g, inGC g → gcState g = LIdle ∨ gcState g = LLoadBoundary ∨ gcState g = LComputeBoundary ∨
  gcState g = LAdvanceBoundary ∨ gcState g = LFindLastWalId ∨
  gcState g = LDelete ∨ gcState g = LDone
-- components: gc
invariant [t_gclast] ∀ g, inGC g → (gcLastWal g) ≥ 0
-- components: gc
invariant [t_gcb] ∀ g, inGC g → gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g) ∨ ((gcbMid g) ≥ 0 ∧ (gcbVer g) ≥ 0)
-- components: gc
invariant [t_gcm] ∀ g, inGC g → gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g) ∨
  ((gcmId g) ≥ 0 ∧ (gcmEpoch g) ≥ 0 ∧ (gcmReplay g) ≥ 0)
-- components: type
invariant [t_used] ∀ v, used v → inValue v
-- components: hist
invariant [t_hist] histLen ≥ 0 ∧ ∀ k, 1 ≤ k → k ≤ histLen → (histWal k) ≥ 0 ∧ inValue (histVal k)

-- ===================== derived safety properties =====================
derive [TypeOK] from [t_mkeys, t_wkeys, t_skeys, t_bnd, t_wstate, t_wepoch, t_wm, t_wnext, t_md, t_wreplay,
  t_gctype, t_gcstate, t_gclast, t_gcb, t_gcm, t_used, t_hist]
derive [ValidWriters] from [vw_states, no_claim_preclaim, owner_exists]
derive [ready_last_full] from [mf_shape, mf_greatest, wm_fields_pos, wm_eq_last, ready_wm, owner_pf_free,
  ready_front_full]
derive [ConsistentMachineData] from [ready_prefix, ready_last_full]
derive [ManifestRepresentsCommittedLog] from [mf_greatest, snap_exists, snap_len, snap_prefix, snap_cover,
  hist_live_data, hist_pos, t_hist]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem ComputeMaxManifestId_gc_adv_mid (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ComputeMaxManifestId.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@gc_adv_mid ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [gc_active, mf_preceding, gc_bnd_loaded, gc_adv_mid] (assumptions := [manifest_has_earlier])
  intro hg hs
  have hb := (h_gc_bnd_loaded g hg (Or.inl hs)).1
  have hne : ¬ st.gcState g = LIdle := by
    have hd := slabel_Enum.distinct
    simp [distinctN, andN, distinctPairs] at hd
    rw [hs]
    grind
  have ha := h_gc_active g hg hne
  have h1 := ha.2.2.1
  have hm : (if th.hasEarlierManifest st.manifests (st.gcmId g) = false then 0
      else th.precedingManifest st.manifests (st.gcmId g)) < st.gcmId g := by
    split
    · omega
    · rename_i h
      exact (h_mf_preceding _ (by simpa using h)).2.1
  rw [if_neg (by simp [hb])]
  intro g1 hg1 hneq
  by_cases e : g = g1
  · subst e
    simpa using hm
  · rw [if_neg e]
    exact h_gc_adv_mid g1 hg1 (hneq e)

@[veil]
theorem DeleteSnapshot_snap_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snap_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_prefix, snap_exists, gc_active] (assumptions := [snapshot_erase_domain, snapshot_erase_other])
  intro hg ht hs i hk hhas hlt hne
  have hdel : ¬ st.gcState g = LIdle := by
    have hd := slabel_Enum.distinct
    simp [distinctN, andN, distinctPairs] at hd
    rw [hs]
    grind
  have ha := h_gc_active g hg hdel
  have hle := ha.2.2.2.2
  have hex := h_snap_exists.resolve_left hne
  rw [h_snapshot_erase_other st.snapshots i _ (by omega) hex]
  exact h_snap_prefix hne

@[veil]
theorem DeleteSnapshot_snap_cover (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snap_cover ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_cover, snap_exists, gc_active] (assumptions := [snapshot_erase_domain, snapshot_erase_other])
  intro hg ht hs i hk hhas hlt hne
  have hdel : ¬ st.gcState g = LIdle := by
    have hd := slabel_Enum.distinct
    simp [distinctN, andN, distinctPairs] at hd
    rw [hs]
    grind
  have ha := h_gc_active g hg hdel
  have hle := ha.2.2.2.2
  have hex := h_snap_exists.resolve_left hne
  rw [h_snapshot_erase_other st.snapshots i _ (by omega) hex]
  exact h_snap_cover hne

@[veil]
theorem WriteFenceWalEntry_gc_wdel (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@gc_wdel ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [gc_wdel, wal_greatest, wnext_pos] (assumptions := [wal_put_domain, greatest_wal, wal_has_entries])
  intro hws
  split
  · exact h_gc_wdel
  · have hp := h_wnext_pos w
    have L := lastwal_put_facts th.hasWalEntries th.greatestWal th.walHas th.walPut th.noIntChoice st.wal
      (st.wNext w) LFence (st.wEpoch w) th.dVal (by omega) h_wal_put_domain h_wal_has_entries
      h_greatest_wal h_wal_greatest
    intro g hg hs ht
    have := h_gc_wdel g hg hs ht
    have := L.1
    omega

@[veil]
theorem WriteFenceWalEntry_wnext_le_frontier (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@wnext_le_frontier ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wnext_le_frontier, wal_greatest, wnext_pos] (assumptions := [wal_put_domain, greatest_wal, wal_has_entries])
  intro hws
  split
  · exact h_wnext_le_frontier
  · have hp := h_wnext_pos w
    have L := lastwal_put_facts th.hasWalEntries th.greatestWal th.walHas th.walPut th.noIntChoice st.wal
      (st.wNext w) LFence (st.wEpoch w) th.dVal (by omega) h_wal_put_domain h_wal_has_entries
      h_greatest_wal h_wal_greatest
    intro w'
    have := L.1
    have := h_wnext_le_frontier w'
    omega

@[veil]
theorem WriteFenceWalEntry_replay_le_frontier (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@replay_le_frontier ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [replay_le_frontier, wal_greatest, wnext_pos] (assumptions := [wal_put_domain, greatest_wal, wal_has_entries])
  intro hws
  split
  · exact h_replay_le_frontier
  · have hp := h_wnext_pos w
    have L := lastwal_put_facts th.hasWalEntries th.greatestWal th.walHas th.walPut th.noIntChoice st.wal
      (st.wNext w) LFence (st.wEpoch w) th.dVal (by omega) h_wal_put_domain h_wal_has_entries
      h_greatest_wal h_wal_greatest
    have := L.1
    have := h_replay_le_frontier
    omega

@[veil]
theorem ReplayWAL_rw_front_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_prefix, rw_front_split, rw_front_bounds, pf_free_frontier, wal_live_filled, hist_data_cover, hist_sorted, hist_live_data, t_wkeys, t_md] (assumptions := [wal_keys_typed, seq_append_len, seq_append_old, seq_append_new])
  intro hst
  by_cases h1 : st.wReplay w = st.wNext w
  · rw [if_pos h1]
    intro w1 hs hf
    by_cases hw : w = w1
    · subst hw
      rw [if_pos rfl] at hs
      exact absurd hs ne_vaftrep_rep
    · rw [if_neg hw] at hs
      exact h_rw_front_prefix w1 hs hf
  · rw [if_neg h1]
    by_cases hnf : th.walHas st.wal (st.wReplay w) = false ∨
        th.nilWal (th.walEntryKind st.wal (st.wReplay w)) (th.walEntryEpoch st.wal (st.wReplay w))
          (th.walEntryValue st.wal (st.wReplay w)) = true
    · rw [if_pos hnf]
      intro w1 hs hf
      by_cases hw : w = w1
      · subst hw
        rw [if_pos rfl] at hs
        exact absurd hs ne_vbnf_rep
      · rw [if_neg hw] at hs
        exact h_rw_front_prefix w1 hs hf
    · rw [if_neg hnf]
      have hwal : th.walHas st.wal (st.wReplay w) = true := by
        simp only [not_or] at hnf
        simpa using hnf.1
      by_cases hd : th.walEntryKind st.wal (st.wReplay w) = LData
      · rw [if_pos hd]
        intro w1 hs hf
        by_cases hw : w = w1
        · subst hw
          rw [if_pos rfl]
          have hb := h_rw_front_bounds w hst hf
          obtain ⟨j, hj1, hj2, hjr⟩ := h_hist_data_cover _ hwal hd hb.1
          have hn := (h_t_md w).1
          have hstep := rw_data_step _ _ _ (st.wReplay w) j hn h_hist_sorted
            (fun i a b => h_rw_front_split w i hst hf a b) hj1 hj2 hjr
          have hlive := h_hist_live_data j hj1 hj2 (by rw [hjr]; exact hb.1)
          rw [hjr] at hlive
          have hpre := h_rw_front_prefix w hst hf
          refine ⟨?_, ?_⟩
          · rw [h_seq_append_len]; omega
          · intro k hk1 hk2
            rw [h_seq_append_len] at hk2
            by_cases hk : k ≤ TSeq.len (st.machineData w)
            · rw [h_seq_append_old _ _ _ hk1 hk]
              exact hpre.2 k hk1 hk
            · have : k = TSeq.len (st.machineData w) + 1 := by omega
              subst this
              rw [h_seq_append_new _ _ hn, hlive.2.2, hstep.1]
        · rw [if_neg hw]
          exact h_rw_front_prefix w1 hs hf
      · rw [if_neg hd]
        by_cases hfe : th.walEntryKind st.wal (st.wReplay w) = LFence
        · rw [if_pos hfe]
          exact h_rw_front_prefix
        · rw [if_neg hfe]
          intro _
          exfalso
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys) _ hwal
          rcases this.2 with h | h
          · exact hd h.1
          · exact hfe h.1

prove_veil_invariant_goals AppendEntryToWAL [hist_pos, hist_sorted, hist_data_cover, snap_cover, rw_front_split, ready_prefix, t_hist] using wp by
  unveil_named [wnext_pos, t_hist, wal_greatest, pf_free_frontier, ready_front_full, hist_pos, hist_sorted, hist_data_cover, snap_len, snap_cover, replay_le_frontier, frontier_unique, rw_front_split, ready_prefix] (assumptions := [wal_has_entries, greatest_wal, wal_put_domain, wal_put_other, history_append_len, history_append_old, history_append_new, seq_append_len, seq_append_old, seq_append_new])
  all_goals __veil_neutralize_decidable_inst at *
  case hist_pos =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]; exact h_hist_pos
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      have hfr := h_pf_free_frontier w (Or.inr (Or.inr (Or.inr (Or.inl hw)))) hc'
      have hl := @wal_put_last _ th.hasWalEntries th.greatestWal th.walHas st.wal (th.walPut st.wal (st.wNext w) LData (st.wEpoch w) v) (st.wNext w) th.noIntChoice (Classical.propDecidable _) (Classical.propDecidable _) h_wal_has_entries h_greatest_wal h_wal_greatest (fun j => h_wal_put_domain _ _ _ _ _ _) (by omega)
      rw [if_pos hl.1, hl.2]
      intro i hi1 hi2
      rw [h_history_append_len] at hi2
      have hp : @LE.le ℤ _ 1 (st.wNext w) := h_wnext_pos w
      have ht := h_t_hist.1
      rw [if_pos ⟨hi1, by rw [h_history_append_len]; exact hi2⟩]
      by_cases hi : i ≤ TSeq.len st.history
      · rw [h_history_append_old _ _ _ _ hi1 hi]
        have := h_hist_pos i hi1 hi
        rw [if_pos ⟨hi1, hi⟩] at this
        omega
      · have : i = TSeq.len st.history + 1 := by omega
        subst this
        rw [h_history_append_new _ _ _ ht]
        simp
        omega
  case hist_sorted =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]; exact fun _ => h_hist_sorted
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      have hfr := h_pf_free_frontier w (Or.inr (Or.inr (Or.inr (Or.inl hw)))) hc'
      have hp : @LE.le ℤ _ 1 (st.wNext w) := h_wnext_pos w
      have ht := h_t_hist.1
      intro _ i j hi hij hj
      rw [h_history_append_len] at hj ⊢
      rw [if_pos (show 1 ≤ i ∧ i ≤ TSeq.len st.history + 1 from ⟨hi, by omega⟩), if_pos (show 1 ≤ j ∧ j ≤ TSeq.len st.history + 1 from ⟨by omega, hj⟩)]
      by_cases hj' : j ≤ TSeq.len st.history
      · rw [h_history_append_old _ _ _ _ (by omega) (by omega), h_history_append_old _ _ _ _ (by omega) hj']
        have := h_hist_sorted i j hi hij hj'
        rw [if_pos ⟨hi, by omega⟩, if_pos ⟨by omega, hj'⟩] at this
        exact this
      · have : j = TSeq.len st.history + 1 := by omega
        subst this
        rw [h_history_append_old _ _ _ _ hi (by omega), h_history_append_new _ _ _ ht]
        have := h_hist_pos i hi (by omega)
        rw [if_pos ⟨hi, by omega⟩] at this
        dsimp only
        omega
  case hist_data_cover =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]; exact fun _ _ => h_hist_data_cover
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      have ht := h_t_hist.1
      intro _ _ p hp hk hR
      rw [h_history_append_len]
      rw [h_wal_put_domain] at hp
      rcases hp with hp | hp
      · subst hp
        refine ⟨TSeq.len st.history + 1, by omega, le_refl _, ?_⟩
        rw [if_pos ⟨by omega, le_refl _⟩, h_history_append_new _ _ _ ht]
      · have hne : p ≠ st.wNext w := by
          intro h; subst h; rw [hc'] at hp; cases hp
        rw [(h_wal_put_other _ _ _ _ _ _ hne hp).1] at hk
        obtain ⟨i, hi1, hi2, hi3⟩ := h_hist_data_cover p hp hk hR
        refine ⟨i, hi1, by omega, ?_⟩
        rw [if_pos ⟨hi1, by omega⟩, h_history_append_old _ _ _ _ hi1 hi2]
        rw [if_pos ⟨hi1, hi2⟩] at hi3
        exact hi3
  case snap_cover =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]; exact fun _ _ _ => h_snap_cover
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      have hfr := h_pf_free_frontier w (Or.inr (Or.inr (Or.inr (Or.inl hw)))) hc'
      have ht := h_t_hist.1
      intro _ _ _ hR i hi1 hi2
      rw [h_history_append_len] at hi2 ⊢
      rw [if_pos (show 1 ≤ i ∧ i ≤ TSeq.len st.history + 1 from ⟨hi1, hi2⟩)]
      by_cases hi : i ≤ TSeq.len st.history
      · rw [h_history_append_old _ _ _ _ hi1 hi]
        have := h_snap_cover hR i hi1 hi
        rw [if_pos (show 1 ≤ i ∧ i ≤ TSeq.len st.history from ⟨hi1, hi⟩)] at this
        exact this
      · have : i = TSeq.len st.history + 1 := by omega
        subst this
        rw [h_history_append_new _ _ _ ht]
        have h1 := h_snap_len hR
        have h2 := h_replay_le_frontier
        dsimp only
        constructor
        · intro h; omega
        · intro h; omega
  case rw_front_split =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]
      intro _ _ _ _ w1 i hs hh hi1 hi2
      by_cases hww : w = w1
      · rw [if_pos hww] at hs
        exact absurd hs lfenced_ne_replay
      · rw [if_neg hww] at hs
        exact h_rw_front_split w1 i hs hh hi1 hi2
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      intro _ _ _ _ w1 i hs hh hi1 hi2
      have hww : w ≠ w1 := by
        intro h; subst h; rw [hw] at hs; exact absurd hs lready_ne_replay
      rw [if_neg hww] at hh
      have hh' : th.walHas st.wal (st.wNext w1) = false := by
        by_contra hne
        have h' : th.walHas st.wal (st.wNext w1) = true := by simpa using hne
        have h2 := (h_wal_put_domain st.wal (st.wNext w) (st.wNext w1) LData (st.wEpoch w) v).2 (Or.inr h')
        rw [hh] at h2
        cases h2
      have hu := h_frontier_unique w1 w (Or.inr (Or.inl hs)) (Or.inr (Or.inr (Or.inr (Or.inl hw)))) hh' hc'
      exact absurd hu.symm hww
  case ready_prefix =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]
      intro _ _ _ _ _ w1 hs
      by_cases hww : w = w1
      · rw [if_pos hww] at hs
        rcases hs with hs | hs
        · exact absurd hs lfenced_ne_ready
        · exact absurd hs lfenced_ne_commit
      · rw [if_neg hww] at hs
        exact h_ready_prefix w1 hs
    · rw [if_neg hc]
      have hc' : th.walHas st.wal (st.wNext w) = false := by simpa using hc
      have ht := h_t_hist.1
      intro _ _ _ _ _ w1 hs
      by_cases hww : w = w1
      · subst hww
        rw [if_pos rfl]
        have hlen := h_ready_front_full w (Or.inl hw) hc'
        have hold := (h_ready_prefix w (Or.inl hw)).2
        rw [h_seq_append_len, h_history_append_len]
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        rw [if_pos (show 1 ≤ k ∧ k ≤ TSeq.len st.history + 1 from ⟨hk1, by omega⟩)]
        by_cases hk : k ≤ TSeq.len (st.machineData w)
        · rw [h_seq_append_old _ _ _ hk1 hk, h_history_append_old _ _ _ _ hk1 (by omega)]
          have := hold k hk1 hk
          rw [if_pos (show 1 ≤ k ∧ k ≤ TSeq.len st.history from ⟨hk1, by omega⟩)] at this
          exact this
        · have hk' : k = TSeq.len (st.machineData w) + 1 := by omega
          subst hk'
          rw [h_seq_append_new _ _ (by omega), hlen, h_history_append_new _ _ _ ht]
      · rw [if_neg hww]
        have old := h_ready_prefix w1 hs
        rw [h_history_append_len]
        refine ⟨by omega, fun k hk1 hk2 => ?_⟩
        rw [if_pos (show 1 ≤ k ∧ k ≤ TSeq.len st.history + 1 from ⟨hk1, by omega⟩), h_history_append_old _ _ _ _ hk1 (by omega)]
        have := old.2 k hk1 hk2
        rw [if_pos (show 1 ≤ k ∧ k ≤ TSeq.len st.history from ⟨hk1, by omega⟩)] at this
        exact this
  case t_hist =>
    intro hv hw hu
    by_cases hc : th.walHas st.wal (st.wNext w) = true
    · rw [if_pos hc]; exact fun _ _ _ _ _ _ => h_t_hist
    · rw [if_neg hc]
      have ht := h_t_hist.1
      have hp : @LE.le ℤ _ 1 (st.wNext w) := h_wnext_pos w
      intro _ _ _ _ _ _
      rw [h_history_append_len]
      refine ⟨by omega, fun k hk1 hk2 => ?_⟩
      have hcond : 1 ≤ k ∧ k ≤ TSeq.len st.history + 1 := ⟨hk1, hk2⟩
      simp only [if_pos hcond]
      by_cases hk : k ≤ TSeq.len st.history
      · rw [h_history_append_old _ _ _ _ hk1 hk]
        have := h_t_hist.2 k hk1 hk
        simp only [if_pos (show 1 ≤ k ∧ k ≤ TSeq.len st.history from ⟨hk1, hk⟩)] at this
        exact this
      · have hk' : k = TSeq.len st.history + 1 := by omega
        subst hk'
        rw [h_history_append_new _ _ _ ht]
        exact ⟨by dsimp only; omega, hv⟩

@[veil]
theorem ReplayWAL_rw_front_split (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_split ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_prefix, rw_front_split, rw_front_bounds, pf_free_frontier, wal_live_filled, hist_data_cover, hist_sorted, hist_live_data, t_wkeys, t_md] (assumptions := [wal_keys_typed, seq_append_len, seq_append_old, seq_append_new])
  intro hst
  by_cases h1 : st.wReplay w = st.wNext w
  · rw [if_pos h1]
    intro w1 i hs hf hi1 hi2
    by_cases hw : w = w1
    · subst hw
      rw [if_pos rfl] at hs
      exact absurd hs ne_vaftrep_rep
    · rw [if_neg hw] at hs
      simp only [if_neg hw]
      exact h_rw_front_split w1 i hs hf hi1 hi2
  · rw [if_neg h1]
    by_cases hnf : th.walHas st.wal (st.wReplay w) = false ∨
        th.nilWal (th.walEntryKind st.wal (st.wReplay w)) (th.walEntryEpoch st.wal (st.wReplay w))
          (th.walEntryValue st.wal (st.wReplay w)) = true
    · rw [if_pos hnf]
      intro w1 i hs hf hi1 hi2
      by_cases hw : w = w1
      · subst hw
        rw [if_pos rfl] at hs
        exact absurd hs ne_vbnf_rep
      · rw [if_neg hw] at hs
        exact h_rw_front_split w1 i hs hf hi1 hi2
    · rw [if_neg hnf]
      have hwal : th.walHas st.wal (st.wReplay w) = true := by
        simp only [not_or] at hnf
        simpa using hnf.1
      by_cases hd : th.walEntryKind st.wal (st.wReplay w) = LData
      · rw [if_pos hd]
        intro w1 i hs hf hi1 hi2
        by_cases hw : w = w1
        · subst hw
          simp only [if_pos rfl, if_true]
          have hb := h_rw_front_bounds w hst hf
          obtain ⟨j, hj1, hj2, hjr⟩ := h_hist_data_cover _ hwal hd hb.1
          have hn := (h_t_md w).1
          have hstep := rw_data_step _ _ _ (st.wReplay w) j hn h_hist_sorted
            (fun i a b => h_rw_front_split w i hst hf a b) hj1 hj2 hjr
          rw [h_seq_append_len]
          exact hstep.2 i hi1 hi2
        · simp only [if_neg hw]
          exact h_rw_front_split w1 i hs hf hi1 hi2
      · rw [if_neg hd]
        by_cases hfe : th.walEntryKind st.wal (st.wReplay w) = LFence
        · rw [if_pos hfe]
          intro w1 i hs hf hi1 hi2
          by_cases hw : w = w1
          · subst hw
            simp only [if_pos rfl, if_true]
            have hb := h_rw_front_bounds w hst hf
            have hsp := h_rw_front_split w i hst hf hi1 hi2
            have hne : (if 1 ≤ i ∧ i ≤ TSeq.len st.history then (TSeq.nth st.history i).1 else th.dIx) ≠ st.wReplay w := by
              intro heq
              have := h_hist_live_data i hi1 hi2 (by rw [heq]; exact hb.1)
              rw [heq] at this
              exact hd this.2.1
            rw [hsp]
            omega
          · simp only [if_neg hw]
            exact h_rw_front_split w1 i hs hf hi1 hi2
        · rw [if_neg hfe]
          intro _
          exfalso
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys) _ hwal
          rcases this.2 with h | h
          · exact hd h.1
          · exact hfe h.1

@[veil]
theorem ReplayWAL_var_front_full (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@var_front_full ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [var_front_full, rw_front_prefix, rw_front_split, rw_front_bounds, pf_free_frontier, hist_pos, t_wkeys, t_md] (assumptions := [wal_keys_typed])
  intro hst
  have hne : ∀ w1, st.wState w1 = LValidateAfterReplay → w ≠ w1 := by
    intro w1 hs hw
    subst hw
    rw [hst] at hs
    exact ne_vaftrep_rep hs.symm
  by_cases h1 : st.wReplay w = st.wNext w
  · rw [if_pos h1]
    intro w1 hs hf
    by_cases hw : w = w1
    · subst hw
      have hfr := h_pf_free_frontier w (Or.inr (Or.inl hst)) hf
      have hp := h_rw_front_prefix w hst hf
      have hn := (h_t_md w).1
      by_contra hneq
      have hlt : TSeq.len (st.machineData w) + 1 ≤ TSeq.len st.history := by omega
      have hsp := h_rw_front_split w (TSeq.len (st.machineData w) + 1) hst hf (by omega) hlt
      have hpos := h_hist_pos (TSeq.len (st.machineData w) + 1) (by omega) hlt
      have key : (if 1 ≤ TSeq.len (st.machineData w) + 1 ∧ TSeq.len (st.machineData w) + 1 ≤ TSeq.len st.history then (TSeq.nth st.history (TSeq.len (st.machineData w) + 1)).1 else th.dIx) < st.wReplay w := by
        rw [h1, hfr]
        exact Int.lt_add_one_iff.mpr hpos.2
      have h3 := hsp.2 key
      omega
    · exact h_var_front_full w1 (hs hw) hf
  · rw [if_neg h1]
    by_cases hnf : th.walHas st.wal (st.wReplay w) = false ∨
        th.nilWal (th.walEntryKind st.wal (st.wReplay w)) (th.walEntryEpoch st.wal (st.wReplay w))
          (th.walEntryValue st.wal (st.wReplay w)) = true
    · rw [if_pos hnf]
      intro w1 hs hf
      by_cases hw : w = w1
      · subst hw
        exfalso
        first | exact absurd hs.symm ne_vaftrep_vbnf | (rw [if_pos rfl] at hs; exact absurd hs.symm ne_vaftrep_vbnf) | exact absurd (hs rfl) ne_vbnf_rep
      · first | exact h_var_front_full w1 (hs hw) hf | (rw [if_neg hw] at hs; exact h_var_front_full w1 hs hf)
    · rw [if_neg hnf]
      have hwal : th.walHas st.wal (st.wReplay w) = true := by
        simp only [not_or] at hnf
        simpa using hnf.1
      by_cases hd : th.walEntryKind st.wal (st.wReplay w) = LData
      · rw [if_pos hd]
        intro w1 hs hf
        rw [if_neg (hne w1 hs)]
        exact h_var_front_full w1 hs hf
      · rw [if_neg hd]
        by_cases hfe : th.walEntryKind st.wal (st.wReplay w) = LFence
        · rw [if_pos hfe]
          exact h_var_front_full
        · rw [if_neg hfe]
          intro _
          exfalso
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys) _ hwal
          rcases this.2 with h | h
          · exact hd h.1
          · exact hfe h.1

@[veil]
theorem ReplayWAL_ready_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ready_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ready_prefix, t_wkeys] (assumptions := [wal_keys_typed])
  intro hst
  have hne : ∀ w1, (st.wState w1 = LReady ∨ st.wState w1 = LCommitSnapshot) → w ≠ w1 := by
    intro w1 hs hw
    subst hw
    rw [hst] at hs
    rcases hs with h | h
    · exact ne_rep_ready h
    · exact ne_rep_commit h
  by_cases h1 : st.wReplay w = st.wNext w
  · rw [if_pos h1]
    intro w1 hs
    by_cases hw : w = w1
    · subst hw
      exfalso
      rw [if_pos rfl] at hs
      rcases hs with h | h
      · exact ne_vaftrep_ready h
      · exact ne_vaftrep_commit h
    · rw [if_neg hw] at hs
      exact h_ready_prefix w1 hs
  · rw [if_neg h1]
    by_cases hnf : th.walHas st.wal (st.wReplay w) = false ∨
        th.nilWal (th.walEntryKind st.wal (st.wReplay w)) (th.walEntryEpoch st.wal (st.wReplay w))
          (th.walEntryValue st.wal (st.wReplay w)) = true
    · rw [if_pos hnf]
      intro w1 hs
      by_cases hw : w = w1
      · subst hw
        exfalso
        rw [if_pos rfl] at hs
        rcases hs with h | h
        · exact ne_vbnf_ready h
        · exact ne_vbnf_commit h
      · rw [if_neg hw] at hs
        exact h_ready_prefix w1 hs
    · rw [if_neg hnf]
      have hwal : th.walHas st.wal (st.wReplay w) = true := by
        simp only [not_or] at hnf
        simpa using hnf.1
      by_cases hd : th.walEntryKind st.wal (st.wReplay w) = LData
      · rw [if_pos hd]
        intro w1 hs
        rw [if_neg (hne w1 hs)]
        exact h_ready_prefix w1 hs
      · rw [if_neg hd]
        by_cases hfe : th.walEntryKind st.wal (st.wReplay w) = LFence
        · rw [if_pos hfe]
          exact h_ready_prefix
        · rw [if_neg hfe]
          intro _
          exfalso
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys) _ hwal
          rcases this.2 with h | h
          · exact hd h.1
          · exact hfe h.1

@[veil]
theorem WriteFenceWalEntry_vp_next_free (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@vp_next_free ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [vp_next_free, wal_greatest, wnext_pos, wnext_le_frontier, flags_clear, owner_wf_next_ge, wal_live_filled, owner_wm, wm_eq_last] (assumptions := [wal_put_domain, greatest_wal, wal_has_entries])
  intro hws
  split
  · intro w' hst
    have hst' : st.wState w' = LValidateBeforeReplay := by
      by_cases e : w = w'
      · rw [if_pos e] at hst
        exfalso
        have hd := slabel_Enum.distinct
        simp [distinctN, andN, distinctPairs] at hd
        grind
      · rwa [if_neg e] at hst
    exact h_vp_next_free w' hst'
  · have hp := h_wnext_pos w
    have L := lastwal_put_facts th.hasWalEntries th.greatestWal th.walHas th.walPut th.noIntChoice st.wal
      (st.wNext w) LFence (st.wEpoch w) th.dVal (by omega) h_wal_put_domain h_wal_has_entries
      h_greatest_wal h_wal_greatest
    intro w' hst hvp hfree
    have hdom := fun j => h_wal_put_domain st.wal (st.wNext w) j LFence (st.wEpoch w) th.dVal
    have hnot : ∀ j : ℤ, th.walHas (th.walPut st.wal (st.wNext w) LFence (st.wEpoch w) th.dVal) j = false →
        @Ne ℤ (st.wNext w) j ∧ th.walHas st.wal j = false := by
      intro j hj
      refine ⟨fun h => ?_, ?_⟩
      · have := (hdom j).2 (Or.inl h)
        rw [hj] at this
        exact absurd this (by simp)
      · cases hh : th.walHas st.wal j
        · rfl
        · have := (hdom j).2 (Or.inr hh)
          rw [hj] at this
          exact absurd this (by simp)
    by_cases e : w = w'
    · subst e
      have hfl := h_flags_clear w (Or.inr (Or.inr (Or.inr (Or.inl hws))))
      have hE : st.wEpoch w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then
            (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).epoch
          else
            if
                FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧
                  th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then
              th.nlEpoch
            else th.manifestOutsideEpoch st.manifests (th.greatestManifest st.manifests)) := by
        rcases hvp with h | h
        · exact h
        · have h1 := h.1
          rw [hfl.1] at h1
          exact absurd h1 (by simp)
      obtain ⟨hn1, hn2⟩ := hnot _ hfree
      have hge := h_owner_wf_next_ge w (Or.inl hws) hE
      have hom := h_owner_wm w (Or.inl hws) hE
      have hme := h_wm_eq_last w hom.1 hom.2.1
      have hlw : @LE.le ℤ _ (if th.hasWalEntries st.wal = true then th.greatestWal st.wal else 0) (st.wNext w) := by
        by_contra hlt
        have hfill := h_wal_live_filled (st.wNext w + 1) (by omega) (by omega)
        rw [hn2] at hfill
        exact absurd hfill (by simp)
      exact ⟨(L.2.2.2 hlw).symm, hme.2⟩
    · have hs' := hst e
      obtain ⟨hn1, hn2⟩ := hnot _ hfree
      obtain ⟨hv1, hv2⟩ := h_vp_next_free w' hs' hvp hn2
      have hle := h_wnext_le_frontier w
      have hp' : @LE.le ℤ _ (st.wNext w) (if th.hasWalEntries st.wal = true then th.greatestWal st.wal else 0) := by
        clear L hnot hdom hfree hvp hst hs' hn2 hv2
        generalize (if th.hasWalEntries st.wal = true then th.greatestWal st.wal else 0) = lm at hv1 hle ⊢
        omega
      have hl := L.2.2.1 hp'
      refine ⟨?_, hv2⟩
      rw [hl]
      exact hv1

@[veil]
theorem DeleteWalEntry_hist_live_data (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@hist_live_data ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [hist_live_data, gc_active] (assumptions := [wal_erase_domain, wal_erase_other])
  intro hg _ hs i _ hh hlt _ hk j hj1 hj2 hge
  have hgc := h_gc_active g hg (fun h => ne_delete_idle (hs.symm.trans h))
  have hne : (if 1 ≤ j ∧ j ≤ TSeq.len st.history then (TSeq.nth st.history j).1 else th.dIx) ≠ i := by
    intro heq
    have := hgc.2.2.2.2
    omega
  obtain ⟨a, b, c⟩ := h_hist_live_data j hj1 hj2 hge
  have ho := h_wal_erase_other st.wal i _ hne a
  refine ⟨(h_wal_erase_domain _ _ _).2 ⟨hne, a⟩, ?_, ?_⟩
  · rw [ho.1]; exact b
  · rw [ho.2.2 (by rw [b]; exact ne_data_fence)]; exact c

@[veil]
theorem DeleteWalEntry_rw_front_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_prefix, pf_blocked_fence] (assumptions := [wal_erase_domain])
  intro hg _ hs i _ hh hlt _ hk w hw hf
  apply h_rw_front_prefix w hw
  cases hb : th.walHas st.wal (st.wNext w)
  · rfl
  · exfalso
    by_cases hi : st.wNext w = i
    · have := h_pf_blocked_fence w (Or.inr (Or.inl hw)) hb
      rw [hi] at this
      exact ne_data_fence (hk.symm.trans this)
    · have := (h_wal_erase_domain st.wal i (st.wNext w)).2 ⟨hi, hb⟩
      rw [this] at hf
      exact absurd hf (by simp)

@[veil]
theorem DeleteWalEntry_rw_front_split (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_split ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_split, pf_blocked_fence] (assumptions := [wal_erase_domain])
  intro hg _ hs i _ hh hlt _ hk w j hw hf hj1 hj2
  apply h_rw_front_split w j hw _ hj1 hj2
  cases hb : th.walHas st.wal (st.wNext w)
  · rfl
  · exfalso
    by_cases hi : st.wNext w = i
    · have := h_pf_blocked_fence w (Or.inr (Or.inl hw)) hb
      rw [hi] at this
      exact ne_data_fence (hk.symm.trans this)
    · have := (h_wal_erase_domain st.wal i (st.wNext w)).2 ⟨hi, hb⟩
      rw [this] at hf
      exact absurd hf (by simp)

@[veil]
theorem DeleteWalEntry_var_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@var_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [var_prefix, pf_blocked_fence] (assumptions := [wal_erase_domain])
  intro hg _ hs i _ hh hlt _ hk w hw hd
  apply h_var_prefix w hw
  rcases hd with hf | hl
  · left
    cases hb : th.walHas st.wal (st.wNext w)
    · rfl
    · exfalso
      by_cases hi : st.wNext w = i
      · have := h_pf_blocked_fence w (Or.inr (Or.inr (Or.inl hw))) hb
        rw [hi] at this
        exact ne_data_fence (hk.symm.trans this)
      · have := (h_wal_erase_domain st.wal i (st.wNext w)).2 ⟨hi, hb⟩
        rw [this] at hf
        exact absurd hf (by simp)
  · right; exact hl

@[veil]
theorem DeleteManifest_mf_preceding (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteManifest.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mf_preceding ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mf_preceding] (assumptions := [manifest_erase_domain, preceding_manifest, manifest_has_earlier])
  intro hg ht hs i hk hhas hle
  exact prec_inv_erase (fun j m => FinMap.has j m) th.precedingManifest th.noIntChoice th.hasEarlierManifest h_manifest_has_earlier h_preceding_manifest st.manifests _ i (fun j => h_manifest_erase_domain st.manifests i j) h_mf_preceding

@[veil]
theorem ClaimEpoch_mf_preceding (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimEpoch.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mf_preceding ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mf_preceding] (assumptions := [manifest_put_domain, preceding_manifest, manifest_has_earlier])
  intro hws
  split_ifs <;> first | exact h_mf_preceding | (exact prec_inv_put (fun j m => FinMap.has j m) th.precedingManifest th.noIntChoice th.hasEarlierManifest h_manifest_has_earlier h_preceding_manifest st.manifests _ _ (fun j => h_manifest_put_domain _ _ j _ _ _) h_mf_preceding)

@[veil]
theorem CommitSnapshot_bmid_lt_greatest (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@bmid_lt_greatest ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [bmid_lt_greatest, mf_greatest] (assumptions := [manifest_put_domain, greatest_manifest])
  intro hws
  split_ifs <;> first | exact h_bmid_lt_greatest | (exact bmid_put_lt (fun j m => FinMap.has j m) th.greatestManifest st.manifests _ _ th.noIntChoice st.bMid h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) h_mf_greatest.1 h_mf_greatest.2 h_bmid_lt_greatest)

@[veil]
theorem ValidateEpochAfterReplay_var_prefix (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ValidateEpochAfterReplay.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@var_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [var_prefix, owner_pf_free, mf_greatest, wm_nil_idle, checked_loaded] (assumptions := [])
  intro hst
  have hhas := h_mf_greatest.1
  have hfree := h_owner_pf_free w (Or.inr (Or.inr (Or.inl hst)))
  simp only [hhas, Bool.true_eq_false, false_and, ite_false, ite_true, if_true, if_false, ↓reduceIte] at hfree
  simp only [hhas, Bool.true_eq_false, false_and, ite_false, ite_true, if_true, if_false, ↓reduceIte]
  split
  · rename_i hc1
    split
    · rename_i hc2
      intro w1 hs hd
      by_cases hw : w = w1
      · subst hw
        rcases hd with hf | ⟨_, he⟩
        · exact h_var_prefix w hst (Or.inl hf)
        · rw [if_pos rfl] at he
          exact h_var_prefix w hst (Or.inl (hfree he.symm))
      · rcases hd with hf | ⟨hl, he⟩
        · exact h_var_prefix w1 hs (Or.inl hf)
        · rw [if_neg hw] at he
          exact h_var_prefix w1 hs (Or.inr ⟨hl hw, he⟩)
    · rename_i hc2
      intro w1 hs hd
      by_cases hw : w = w1
      · subst hw
        rcases hd with hf | ⟨_, he⟩
        · exact h_var_prefix w hst (Or.inl hf)
        · by_cases hl : st.wmlLoaded w = true
          · exact h_var_prefix w hst (Or.inr ⟨hl, he⟩)
          · have hl' : st.wmlLoaded w = false := by simpa using hl
            by_cases hnil : st.wmNil w = true
            · exact absurd (h_wm_nil_idle w hnil).1 (fun h => ne_vaftrep_idle (hst.symm.trans h))
            · have hnil' : st.wmNil w = false := by simpa using hnil
              apply h_var_prefix w hst
              left
              apply hfree
              by_contra hne'
              apply hc2
              refine ⟨hl', ?_, ?_, ?_, ?_⟩
              · intro h; exact absurd h hnil
              · intro h; exact absurd h hnil
              · intro _ h; exact h.elim
              · intro _ _ hid hep
                exact absurd (he.symm.trans hep) hne'
      · rcases hd with hf | ⟨hl, he⟩
        · exact h_var_prefix w1 hs (Or.inl hf)
        · exact h_var_prefix w1 hs (Or.inr ⟨hl hw, he⟩)
  · rename_i hc1
    split
    · intro w1 hs hd
      by_cases hw : w = w1
      · subst hw
        rw [if_pos rfl] at hs
        exact absurd hs.symm ne_vaftrep_fenced
      · rw [if_neg hw] at hs
        rcases hd with hf | ⟨hl, he⟩
        · exact h_var_prefix w1 hs (Or.inl hf)
        · exact h_var_prefix w1 hs (Or.inr ⟨hl.2, he⟩)
    · split
      · intro w1 hs hd
        by_cases hw : w = w1
        · subst hw
          rw [if_pos rfl] at hs
          exact absurd hs.symm ne_vaftrep_illegal
        · rw [if_neg hw] at hs
          rcases hd with hf | ⟨hl, he⟩
          · exact h_var_prefix w1 hs (Or.inl hf)
          · exact h_var_prefix w1 hs (Or.inr ⟨hl.2, he⟩)
      · intro w1 hs hd
        by_cases hw : w = w1
        · subst hw
          rw [if_pos rfl] at hs
          exact absurd hs.symm (ne_vaftrep_replay_ready_commit.1)
        · rw [if_neg hw] at hs
          rcases hd with hf | ⟨hl, he⟩
          · exact h_var_prefix w1 hs (Or.inl hf)
          · exact h_var_prefix w1 hs (Or.inr ⟨hl.2, he⟩)

@[veil]
theorem ValidateEpochAfterReplay_ready_prefix (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ValidateEpochAfterReplay.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ready_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ready_prefix, var_prefix, mf_greatest, checked_loaded] (assumptions := [])
  intro hst
  have hhas := h_mf_greatest.1
  simp only [hhas, Bool.true_eq_false, false_and, ite_false, ite_true, if_true, if_false, ↓reduceIte]
  split
  · rename_i hc1
    exact h_ready_prefix
  · rename_i hc1
    have hck : st.wmlChecked w = true := by
      by_contra h
      exact hc1 (Or.inr (by simpa using h))
    have hld := h_checked_loaded w hck
    split
    · intro w1 hs
      by_cases hw : w = w1
      · subst hw
        rw [if_pos rfl] at hs
        rcases hs with h | h
        · exact absurd h ne_ready_fenced.symm
        · exact absurd h ne_commit_fenced.symm
      · rw [if_neg hw] at hs
        exact h_ready_prefix w1 hs
    · rename_i hc2
      split
      · intro w1 hs
        by_cases hw : w = w1
        · subst hw
          rw [if_pos rfl] at hs
          rcases hs with h | h
          · exact absurd h ne_ready_illegal.symm
          · exact absurd h ne_commit_illegal.symm
        · rw [if_neg hw] at hs
          exact h_ready_prefix w1 hs
      · rename_i hc3
        intro w1 hs
        by_cases hw : w = w1
        · subst hw
          have h4 : ¬ st.wEpoch w < st.wmEpoch w := fun h => hc2 (Or.inr h)
          have heq : st.wmEpoch w = st.wEpoch w := (le_antisymm (not_lt.mp hc3) (not_lt.mp h4)).symm
          exact h_var_prefix w hst (Or.inr ⟨hld, heq⟩)
        · rcases hs with h | h
          · exact h_ready_prefix w1 (Or.inl (h hw))
          · rw [if_neg hw] at h
            exact h_ready_prefix w1 (Or.inr h)

@[veil]
theorem CommitSnapshot_cb_next_ge (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@cb_next_ge ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cb_next_ge, ready_wm, mf_shape, mf_greatest, wm_le_last, wm_nil_idle, wm_fields_pos] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    intro w1 hst hid
    by_cases e : w = w1
    · rw [if_pos e] at hst
      exact absurd hst cne_fenced_cb
    · rw [if_neg e] at hst
      exact h_cb_next_ge w1 hst hid
  · simp only [hnid, ↓reduceIte]
    intro w1 hst hid
    by_cases e : w = w1
    · rw [if_pos e] at hst
      exact absurd hst cne_ready_cb
    · rw [if_neg e] at hst hid
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
      have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
        (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
        (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
        th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
        (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
        (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
        h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
        (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
      __veil_neutralize_decidable_inst at *
      by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
      · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
        rw [hI] at hid
        rw [hR]
        exact h_cb_next_ge w1 hst hid
      · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
        obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
        rw [hI] at hid
        have hnn1 : st.wmNil w1 = false := by
          cases h : st.wmNil w1
          · rfl
          · exact absurd (hst.symm.trans (h_wm_nil_idle w1 h).1) cne_cb_idle
        have hle1 := h_wm_le_last w1 hnn1
        simp only [hG, ↓reduceIte] at hle1
        have hsh := h_mf_shape _ hG
        have hpos := (h_wm_fields_pos w (by rw [hnn])).1
        exfalso
        omega

prove_veil_invariant_goals ClaimEpoch [hist_data_cover, hist_live_data, snap_cover, snap_prefix] using wp by
  unveil_named [mf_greatest, wm_nil_idle, wm_fields_pos, wm_le_last, wm_eq_last, mf_shape, hist_data_cover, hist_live_data, snap_cover, snap_prefix] (assumptions := [greatest_manifest, manifest_put_domain, manifest_put_here, manifest_put_other])
  all_goals __veil_neutralize_decidable_inst at *
  case hist_data_cover =>
    intro hs
    have hwn : st.wmNil w = false := by
      by_contra hne
      have h := (h_wm_nil_idle w (by simpa using hne)).1
      rw [hs] at h
      exact ne_claim_idle h
    simp only [hwn, Bool.false_eq_true, if_false, false_and, ite_false]
    __veil_neutralize_decidable_inst at *
    by_cases hc : FinMap.has (st.wmId w + 1) st.manifests = true
    · rw [if_pos hc]; exact h_hist_data_cover
    · rw [if_neg hc]
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hc
      generalize hM : FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w + 1) (st.wmReplay w)) = M
      have hdom : ∀ j, FinMap.has j M = true ↔ (st.wmId w + 1) = j ∨ FinMap.has j st.manifests = true := by
        intro j; rw [← hM]; exact h_manifest_put_domain _ _ _ _ _ _
      have hhere : (FinMap.lookup M (st.wmId w + 1)).replay = st.wmReplay w := by
        rw [← hM]; exact (h_manifest_put_here _ _ _ _ _).2.2
      have hother : ∀ j, j ≠ st.wmId w + 1 → FinMap.has j st.manifests = true →
          (FinMap.lookup M j).replay = (FinMap.lookup st.manifests j).replay := by
        intro j hj hh; rw [← hM]; exact (h_manifest_put_other _ _ _ _ _ _ hj hh).2.2
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hrep := manifest_put_replay (fun i m => FinMap.has i m) th.greatestManifest th.manifestOutsideNil th.manifestOutsideReplay th.nlReplay (fun m j => (FinMap.lookup m j).replay) st.manifests M (st.wmId w + 1) (st.wmReplay w) th.noIntChoice (fun m => h_greatest_manifest m) hdom hG hGmax hnew hother hhere
      beta_reduce at hrep
      rcases le_or_gt (st.wmId w + 1) (th.greatestManifest st.manifests) with hle | hlt
      · rw [hrep.1 hle]; exact h_hist_data_cover
      · rw [hrep.2 hlt]
        have hid : st.wmId w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).id else (if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧ th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then th.nlId else th.manifestOutsideId st.manifests (th.greatestManifest st.manifests))) := by
          have h1 := h_wm_le_last w hwn
          have h2 := h_wm_fields_pos w hwn
          have h3 := h_mf_shape (th.greatestManifest st.manifests) hG
          rw [if_pos hG] at h1 ⊢
          omega
        __veil_neutralize_decidable_inst at hid
        obtain ⟨_, hwr⟩ := h_wm_eq_last w hwn hid
        rw [hwr]; exact h_hist_data_cover
  case hist_live_data =>
    intro hs
    have hwn : st.wmNil w = false := by
      by_contra hne
      have h := (h_wm_nil_idle w (by simpa using hne)).1
      rw [hs] at h
      exact ne_claim_idle h
    simp only [hwn, Bool.false_eq_true, if_false, false_and, ite_false]
    __veil_neutralize_decidable_inst at *
    by_cases hc : FinMap.has (st.wmId w + 1) st.manifests = true
    · rw [if_pos hc]; exact fun _ => h_hist_live_data
    · rw [if_neg hc]
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hc
      generalize hM : FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w + 1) (st.wmReplay w)) = M
      have hdom : ∀ j, FinMap.has j M = true ↔ (st.wmId w + 1) = j ∨ FinMap.has j st.manifests = true := by
        intro j; rw [← hM]; exact h_manifest_put_domain _ _ _ _ _ _
      have hhere : (FinMap.lookup M (st.wmId w + 1)).replay = st.wmReplay w := by
        rw [← hM]; exact (h_manifest_put_here _ _ _ _ _).2.2
      have hother : ∀ j, j ≠ st.wmId w + 1 → FinMap.has j st.manifests = true →
          (FinMap.lookup M j).replay = (FinMap.lookup st.manifests j).replay := by
        intro j hj hh; rw [← hM]; exact (h_manifest_put_other _ _ _ _ _ _ hj hh).2.2
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hrep := manifest_put_replay (fun i m => FinMap.has i m) th.greatestManifest th.manifestOutsideNil th.manifestOutsideReplay th.nlReplay (fun m j => (FinMap.lookup m j).replay) st.manifests M (st.wmId w + 1) (st.wmReplay w) th.noIntChoice (fun m => h_greatest_manifest m) hdom hG hGmax hnew hother hhere
      beta_reduce at hrep
      rcases le_or_gt (st.wmId w + 1) (th.greatestManifest st.manifests) with hle | hlt
      · rw [hrep.1 hle]; exact fun _ => h_hist_live_data
      · rw [hrep.2 hlt]
        have hid : st.wmId w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).id else (if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧ th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then th.nlId else th.manifestOutsideId st.manifests (th.greatestManifest st.manifests))) := by
          have h1 := h_wm_le_last w hwn
          have h2 := h_wm_fields_pos w hwn
          have h3 := h_mf_shape (th.greatestManifest st.manifests) hG
          rw [if_pos hG] at h1 ⊢
          omega
        __veil_neutralize_decidable_inst at hid
        obtain ⟨_, hwr⟩ := h_wm_eq_last w hwn hid
        rw [hwr]; exact fun _ => h_hist_live_data
  case snap_cover =>
    intro hs
    have hwn : st.wmNil w = false := by
      by_contra hne
      have h := (h_wm_nil_idle w (by simpa using hne)).1
      rw [hs] at h
      exact ne_claim_idle h
    simp only [hwn, Bool.false_eq_true, if_false, false_and, ite_false]
    __veil_neutralize_decidable_inst at *
    by_cases hc : FinMap.has (st.wmId w + 1) st.manifests = true
    · rw [if_pos hc]; exact fun _ _ => h_snap_cover
    · rw [if_neg hc]
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hc
      generalize hM : FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w + 1) (st.wmReplay w)) = M
      have hdom : ∀ j, FinMap.has j M = true ↔ (st.wmId w + 1) = j ∨ FinMap.has j st.manifests = true := by
        intro j; rw [← hM]; exact h_manifest_put_domain _ _ _ _ _ _
      have hhere : (FinMap.lookup M (st.wmId w + 1)).replay = st.wmReplay w := by
        rw [← hM]; exact (h_manifest_put_here _ _ _ _ _).2.2
      have hother : ∀ j, j ≠ st.wmId w + 1 → FinMap.has j st.manifests = true →
          (FinMap.lookup M j).replay = (FinMap.lookup st.manifests j).replay := by
        intro j hj hh; rw [← hM]; exact (h_manifest_put_other _ _ _ _ _ _ hj hh).2.2
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hrep := manifest_put_replay (fun i m => FinMap.has i m) th.greatestManifest th.manifestOutsideNil th.manifestOutsideReplay th.nlReplay (fun m j => (FinMap.lookup m j).replay) st.manifests M (st.wmId w + 1) (st.wmReplay w) th.noIntChoice (fun m => h_greatest_manifest m) hdom hG hGmax hnew hother hhere
      beta_reduce at hrep
      rcases le_or_gt (st.wmId w + 1) (th.greatestManifest st.manifests) with hle | hlt
      · rw [hrep.1 hle]; exact fun _ _ => h_snap_cover
      · rw [hrep.2 hlt]
        have hid : st.wmId w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).id else (if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧ th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then th.nlId else th.manifestOutsideId st.manifests (th.greatestManifest st.manifests))) := by
          have h1 := h_wm_le_last w hwn
          have h2 := h_wm_fields_pos w hwn
          have h3 := h_mf_shape (th.greatestManifest st.manifests) hG
          rw [if_pos hG] at h1 ⊢
          omega
        __veil_neutralize_decidable_inst at hid
        obtain ⟨_, hwr⟩ := h_wm_eq_last w hwn hid
        rw [hwr]; exact fun _ _ => h_snap_cover
  case snap_prefix =>
    intro hs
    have hwn : st.wmNil w = false := by
      by_contra hne
      have h := (h_wm_nil_idle w (by simpa using hne)).1
      rw [hs] at h
      exact ne_claim_idle h
    simp only [hwn, Bool.false_eq_true, if_false, false_and, ite_false]
    __veil_neutralize_decidable_inst at *
    by_cases hc : FinMap.has (st.wmId w + 1) st.manifests = true
    · rw [if_pos hc]; exact fun _ _ _ => h_snap_prefix
    · rw [if_neg hc]
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hc
      generalize hM : FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w + 1) (st.wmReplay w)) = M
      have hdom : ∀ j, FinMap.has j M = true ↔ (st.wmId w + 1) = j ∨ FinMap.has j st.manifests = true := by
        intro j; rw [← hM]; exact h_manifest_put_domain _ _ _ _ _ _
      have hhere : (FinMap.lookup M (st.wmId w + 1)).replay = st.wmReplay w := by
        rw [← hM]; exact (h_manifest_put_here _ _ _ _ _).2.2
      have hother : ∀ j, j ≠ st.wmId w + 1 → FinMap.has j st.manifests = true →
          (FinMap.lookup M j).replay = (FinMap.lookup st.manifests j).replay := by
        intro j hj hh; rw [← hM]; exact (h_manifest_put_other _ _ _ _ _ _ hj hh).2.2
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hrep := manifest_put_replay (fun i m => FinMap.has i m) th.greatestManifest th.manifestOutsideNil th.manifestOutsideReplay th.nlReplay (fun m j => (FinMap.lookup m j).replay) st.manifests M (st.wmId w + 1) (st.wmReplay w) th.noIntChoice (fun m => h_greatest_manifest m) hdom hG hGmax hnew hother hhere
      beta_reduce at hrep
      rcases le_or_gt (st.wmId w + 1) (th.greatestManifest st.manifests) with hle | hlt
      · rw [hrep.1 hle]; exact fun _ _ _ => h_snap_prefix
      · rw [hrep.2 hlt]
        have hid : st.wmId w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).id else (if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧ th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then th.nlId else th.manifestOutsideId st.manifests (th.greatestManifest st.manifests))) := by
          have h1 := h_wm_le_last w hwn
          have h2 := h_wm_fields_pos w hwn
          have h3 := h_mf_shape (th.greatestManifest st.manifests) hG
          rw [if_pos hG] at h1 ⊢
          omega
        __veil_neutralize_decidable_inst at hid
        obtain ⟨_, hwr⟩ := h_wm_eq_last w hwn hid
        rw [hwr]; exact fun _ _ _ => h_snap_prefix

@[veil]
theorem CommitSnapshot_claim_next_ge (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@claim_next_ge ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [claim_next_ge, ready_wm, mf_shape, mf_greatest, wm_le_last, wm_nil_idle, wm_fields_pos] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    intro w1 hst hid
    by_cases e : w = w1
    · rw [if_pos e] at hst
      exact absurd hst cne_fenced_claim
    · rw [if_neg e] at hst
      exact h_claim_next_ge w1 hst hid
  · simp only [hnid, ↓reduceIte]
    intro w1 hst hid
    by_cases e : w = w1
    · rw [if_pos e] at hst
      exact absurd hst cne_ready_claim
    · rw [if_neg e] at hst hid
      have hG := h_mf_greatest.1
      have hGmax := h_mf_greatest.2
      have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
      have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
        (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
        (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
        th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
        (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
        (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
        h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
        (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
        (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
      __veil_neutralize_decidable_inst at *
      by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
      · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
        rw [hI] at hid
        rw [hR]
        exact h_claim_next_ge w1 hst hid
      · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
        obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
        rw [hI] at hid
        have hnn1 : st.wmNil w1 = false := by
          cases h : st.wmNil w1
          · rfl
          · exact absurd (hst.symm.trans (h_wm_nil_idle w1 h).1) ne_claim_idle
        have hle1 := h_wm_le_last w1 hnn1
        simp only [hG, ↓reduceIte] at hle1
        have hsh := h_mf_shape _ hG
        have hpos := (h_wm_fields_pos w (by rw [hnn])).1
        exfalso
        omega

@[veil]
theorem CommitSnapshot_snap_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snap_prefix ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_prefix, ready_wm, mf_shape, mf_greatest, wm_le_last, wm_fields_pos, wm_eq_last, owner_pf_free, commit_front_snap, ready_front_full, ready_prefix] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    exact h_snap_prefix
  · simp only [hnid, ↓reduceIte, Bool.false_eq_true, if_false, ite_false]
    have hG := h_mf_greatest.1
    have hGmax := h_mf_greatest.2
    have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
    have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
      (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
      (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
      th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
      (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
      (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
      h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
      (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
    __veil_neutralize_decidable_inst at *
    by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
    · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
      rw [hR]
      exact h_snap_prefix
    · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
      obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
      rw [hR]
      have hle1 := h_wm_le_last w hnn
      simp only [hG, ↓reduceIte] at hle1
      have hsh := h_mf_shape _ hG
      have hpos := (h_wm_fields_pos w (by rw [hnn])).1
      obtain ⟨hEe, -⟩ := h_wm_eq_last w hnn (by simp only [hG, ↓reduceIte]; omega)
      have hrw := h_ready_wm w (Or.inr hws)
      have hfree := h_owner_pf_free w (Or.inr (Or.inr (Or.inr (Or.inr hws)))) (by rw [← hrw.2]; exact hEe)
      have hcs := h_commit_front_snap w hws hfree
      have hpre := (h_ready_prefix w (Or.inr hws)).2
      intro hne i hi1 hi2
      rw [hcs.2] at hi2 ⊢
      exact hpre i hi1 hi2

@[veil]
theorem CommitSnapshot_snap_cover (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snap_cover ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_cover, ready_wm, mf_shape, mf_greatest, wm_le_last, wm_fields_pos, wm_eq_last, owner_pf_free, pf_free_frontier, commit_front_snap, ready_front_full, hist_pos] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    exact h_snap_cover
  · simp only [hnid, ↓reduceIte, Bool.false_eq_true, if_false, ite_false]
    have hG := h_mf_greatest.1
    have hGmax := h_mf_greatest.2
    have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
    have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
      (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
      (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
      th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
      (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
      (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
      h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
      (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
    __veil_neutralize_decidable_inst at *
    by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
    · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
      rw [hR]
      exact h_snap_cover
    · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
      obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
      rw [hR]
      have hle1 := h_wm_le_last w hnn
      simp only [hG, ↓reduceIte] at hle1
      have hsh := h_mf_shape _ hG
      have hpos := (h_wm_fields_pos w (by rw [hnn])).1
      obtain ⟨hEe, -⟩ := h_wm_eq_last w hnn (by simp only [hG, ↓reduceIte]; omega)
      have hrw := h_ready_wm w (Or.inr hws)
      have hfree := h_owner_pf_free w (Or.inr (Or.inr (Or.inr (Or.inr hws)))) (by rw [← hrw.2]; exact hEe)
      have hcs := h_commit_front_snap w hws hfree
      have hfull := h_ready_front_full w (Or.inr hws) hfree
      have hfr := h_pf_free_frontier w (Or.inr (Or.inr (Or.inr (Or.inr hws)))) hfree
      intro hne i hi1 hi2
      have hp := h_hist_pos i hi1 hi2
      rw [hcs.2, hfull]
      constructor
      · intro _
        omega
      · intro _
        omega

@[veil]
theorem CommitSnapshot_hist_live_data (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@hist_live_data ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [hist_live_data, ready_wm, mf_shape, mf_greatest, wm_le_last, wm_fields_pos, wm_eq_last, owner_pf_free, pf_free_frontier, hist_pos] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    exact h_hist_live_data
  · simp only [hnid, ↓reduceIte, Bool.false_eq_true, if_false, ite_false]
    have hG := h_mf_greatest.1
    have hGmax := h_mf_greatest.2
    have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
    have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
      (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
      (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
      th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
      (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
      (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
      h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
      (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
    __veil_neutralize_decidable_inst at *
    by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
    · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
      rw [hR]
      exact h_hist_live_data
    · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
      obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
      rw [hR]
      have hle1 := h_wm_le_last w hnn
      simp only [hG, ↓reduceIte] at hle1
      have hsh := h_mf_shape _ hG
      have hpos := (h_wm_fields_pos w (by rw [hnn])).1
      obtain ⟨hEe, -⟩ := h_wm_eq_last w hnn (by simp only [hG, ↓reduceIte]; omega)
      have hrw := h_ready_wm w (Or.inr hws)
      have hfree := h_owner_pf_free w (Or.inr (Or.inr (Or.inr (Or.inr hws)))) (by rw [← hrw.2]; exact hEe)
      have hfr := h_pf_free_frontier w (Or.inr (Or.inr (Or.inr (Or.inr hws)))) hfree
      intro i hi1 hi2 hge
      have hp := h_hist_pos i hi1 hi2
      exfalso
      omega

@[veil]
theorem CommitSnapshot_owner_wm (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@owner_wm ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [owner_wm, ready_wm, mf_shape, mf_greatest, epoch_unique] (assumptions := [manifest_put_domain, manifest_put_here, manifest_put_other, greatest_manifest])
  intro hws
  have hnn : st.wmNil w = false := (h_ready_wm w (Or.inr hws)).1
  have hwe : st.wmEpoch w = st.wEpoch w := (h_ready_wm w (Or.inr hws)).2
  simp only [hnn, Bool.false_eq_true, false_and, if_false]
  by_cases hnid : FinMap.has (st.wmId w + 1) st.manifests = true
  · simp only [hnid, ↓reduceIte]
    intro w1 hst he
    by_cases e : w = w1
    · rw [if_pos e] at hst
      exact absurd rfl (post_ne_fenced _ hst)
    · simp only [if_neg e] at hst ⊢
      exact h_owner_wm w1 hst he
  · simp only [hnid, Bool.false_eq_true, ↓reduceIte]
    have hG := h_mf_greatest.1
    have hGmax := h_mf_greatest.2
    have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hnid
    have R := commit_put_read (fun j m => FinMap.has j m) th.greatestManifest th.manifestOutsideNil
      (fun m j => (FinMap.lookup m j).id) (fun m j => (FinMap.lookup m j).epoch)
      (fun m j => (FinMap.lookup m j).replay) th.manifestOutsideId th.manifestOutsideEpoch
      th.manifestOutsideReplay th.nlId th.nlEpoch th.nlReplay st.manifests
      (FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w) (st.wNext w)))
      (st.wmId w + 1) (st.wmId w + 1) (st.wmEpoch w) (st.wNext w) th.noIntChoice
      h_greatest_manifest (fun j => h_manifest_put_domain _ _ j _ _ _) hG hGmax hnew
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.1)
      (fun j hj hh => (h_manifest_put_other st.manifests _ j _ _ _ hj hh).2.2)
      (h_manifest_put_here _ _ _ _ _).1 (h_manifest_put_here _ _ _ _ _).2.1 (h_manifest_put_here _ _ _ _ _).2.2
    __veil_neutralize_decidable_inst at *
    intro w1 hst he
    by_cases hle : @LE.le ℤ _ (st.wmId w + 1) (th.greatestManifest st.manifests)
    · obtain ⟨hI, hE, hR⟩ := R.2.2.1 hle
      rw [hE] at he
      rw [hI, hE]
      by_cases e : w = w1
      · subst e
        exfalso
        have hw := h_owner_wm w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hws)))))))) he
        have hsh := h_mf_shape _ hG
        have h1 := hw.2.1
        simp only [hG, ↓reduceIte] at h1
        omega
      · simp only [if_neg e, e, not_false_eq_true, forall_true_left] at hst ⊢
        exact h_owner_wm w1 hst he
    · have hlt : @LT.lt ℤ _ (th.greatestManifest st.manifests) (st.wmId w + 1) := by omega
      obtain ⟨hI, hE, hR⟩ := R.2.2.2 hlt
      rw [hE] at he
      rw [hI, hE]
      by_cases e : w = w1
      · subst e
        refine ⟨fun h => absurd rfl h, ?_, ?_⟩
        · rw [if_pos rfl]
        · rw [if_pos rfl]
      · exfalso
        simp only [if_neg e, e, not_false_eq_true, forall_true_left] at hst
        have := h_epoch_unique w1 w hst (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hws)))))))) (by rw [he, hwe])
        exact e this.symm

@[veil]
theorem DeleteWalEntry_replay_le_frontier (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (g : gcol),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub g)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@replay_le_frontier ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [replay_le_frontier, gc_wdel, wal_greatest] (assumptions := [wal_erase_domain, greatest_wal, wal_has_entries])
  intro hg ht hs i hk hhas hi1 hi2 hkind
  have h1 := h_gc_wdel g hg hs ht
  have h2 := lastwal_erase_same th.hasWalEntries th.greatestWal th.walHas th.noIntChoice st.wal
    (th.walErase st.wal i) i h_wal_has_entries h_greatest_wal h_wal_greatest
    (fun j => h_wal_erase_domain st.wal i j) hhas (by omega)
  rw [h2]
  exact h_replay_le_frontier

@[veil]
theorem LoadSnapshot_rw_front_split (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@LoadSnapshot.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_split ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_split, ls_front_replay, snap_exists, snap_cover, hist_pos] (assumptions := [seq_empty])
  intro hst
  split
  · intro w1 i hs hf hi1 hi2
    by_cases e : w = w1
    · rw [if_pos e] at hs
      exact absurd hs (slabel_ne_aux 13 10 (by decide) (by decide) (by decide))
    · rw [if_neg e] at hs
      exact h_rw_front_split w1 i hs hf hi1 hi2
  · intro w1 i hs hf hi1 hi2
    by_cases e : w = w1
    · subst e
      rw [if_pos rfl, if_pos rfl]
      have hl := h_ls_front_replay w hst hf
      have hp := h_hist_pos i hi1 hi2
      by_cases h1 : st.wmReplay w - 1 = 0
      · rw [if_pos h1, h_seq_empty]
        have h1' : st.wmReplay w = 1 := Int.sub_eq_zero.mp h1
        constructor
        · intro h; omega
        · intro h
          rw [h1'] at h
          omega
      · rw [if_neg h1]
        have hne : ¬ (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then
          (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).replay
        else
          if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧
              th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then
            th.nlReplay
          else th.manifestOutsideReplay st.manifests (th.greatestManifest st.manifests)) = 1 := by
          rw [← hl]
          intro h
          exact h1 (Int.sub_eq_zero.mpr h)
        have hc := h_snap_cover hne i hi1 hi2
        rw [hl]
        exact hc
    · rw [if_neg e, if_neg e]
      exact h_rw_front_split w1 i (hs e) hf hi1 hi2

@[veil]
theorem WriteFenceWalEntry_rw_front_bounds (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_front_bounds ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_front_bounds] (assumptions := [wal_put_domain])
  intro hws
  split
  · intro w1 hst hfree
    have hst' : st.wState w1 = LReplayWal := by
      by_cases e : w = w1
      · rw [if_pos e] at hst
        exact absurd hst wne_vbr_rep
      · rwa [if_neg e] at hst
    exact h_rw_front_bounds w1 hst' hfree
  · intro w1 hst hfree
    have hst' : st.wState w1 = LReplayWal := by
      by_cases e : w = w1
      · rw [if_pos e] at hst
        exact absurd hst wne_vbrp_rep
      · rwa [if_neg e] at hst
    have hfree' : th.walHas st.wal (st.wNext w1) = false := by
      cases hh : th.walHas st.wal (st.wNext w1)
      · rfl
      · have := (h_wal_put_domain st.wal (st.wNext w) (st.wNext w1) LFence (st.wEpoch w) th.dVal).2 (Or.inr hh)
        rw [hfree] at this
        exact absurd this (by simp)
    exact h_rw_front_bounds w1 hst' hfree'

@[veil]
theorem WriteFenceWalEntry_ls_front_replay (ρ : Type) (σ : Type) (writer : Type)
    [writer_dec_eq : DecidableEq.{1} writer] [writer_inhabited : Inhabited.{1} writer] (gcol : Type)
    [gcol_dec_eq : DecidableEq.{1} gcol] [gcol_inhabited : Inhabited.{1} gcol] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (manifestMap : Type)
    [manifestMap_dec_eq : DecidableEq.{1} manifestMap] [manifestMap_inhabited : Inhabited.{1} manifestMap]
    (walMap : Type) [walMap_dec_eq : DecidableEq.{1} walMap] [walMap_inhabited : Inhabited.{1} walMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteFenceWalEntry.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value
          value_dec_eq value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq
          walMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq
          valueSeq_inhabited historySeq historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps
          manifestMaps slabel slabel_dec_eq slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ls_front_replay ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ls_front_replay] (assumptions := [wal_put_domain])
  intro hws
  split
  · intro w1 hst hfree
    have hst' : st.wState w1 = LLoadSnapshot := by
      by_cases e : w = w1
      · rw [if_pos e] at hst
        exact absurd hst wne_vbr_ls
      · rwa [if_neg e] at hst
    exact h_ls_front_replay w1 hst' hfree
  · intro w1 hst hfree
    have hst' : st.wState w1 = LLoadSnapshot := by
      by_cases e : w = w1
      · rw [if_pos e] at hst
        exact absurd hst wne_vbrp_ls
      · rwa [if_neg e] at hst
    have hfree' : th.walHas st.wal (st.wNext w1) = false := by
      cases hh : th.walHas st.wal (st.wNext w1)
      · rfl
      · have := (h_wal_put_domain st.wal (st.wNext w) (st.wNext w1) LFence (st.wEpoch w) th.dVal).2 (Or.inr hh)
        rw [hfree] at this
        exact absurd this (by simp)
    exact h_ls_front_replay w1 hst' hfree'

prove_veil_invariant_goals ComputeMaxManifestId [gc_bnd_loaded, t_gcb] using wp by
  unveil_named [gc_active, mf_preceding, gc_bnd_loaded, gc_mtype, t_gcb, t_mkeys] (assumptions := [manifest_has_earlier, manifest_keys_typed, nil_bnd_outside])
  all_goals __veil_neutralize_decidable_inst at *
  case gc_bnd_loaded =>
    intro hg hs
    have hb := (h_gc_bnd_loaded _ hg (Or.inl hs)).1
    have hv := (h_gc_bnd_loaded _ hg (Or.inl hs)).2.2
    have hmm : @LE.le ℤ _ 0 (if th.hasEarlierManifest st.manifests (st.gcmId g) = false then 0
        else th.precedingManifest st.manifests (st.gcmId g)) := by
      split
      · omega
      · rename_i h
        have hp := (h_mf_preceding _ (by simpa using h)).1
        exact ((h_manifest_keys_typed _).1 h_t_mkeys _ hp).1
    __veil_neutralize_decidable_inst at hmm
    rw [if_neg (by simp [hb])]
    intro g1 hg1 hcond
    by_cases e : g = g1
    · subst e
      simp only [if_pos rfl]
      refine ⟨?_, hmm, hv⟩
      by_contra hne
      have := h_nil_bnd_outside _ _ (by simpa using hne)
      omega
    · simp only [if_neg e] at hcond ⊢
      apply h_gc_bnd_loaded g1 hg1
      rcases hcond with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h e))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  case t_gcb =>
    intro hg hs
    have hb := (h_gc_bnd_loaded _ hg (Or.inl hs)).1
    have hv := (h_gc_bnd_loaded _ hg (Or.inl hs)).2.2
    have hmm : @LE.le ℤ _ 0 (if th.hasEarlierManifest st.manifests (st.gcmId g) = false then 0
        else th.precedingManifest st.manifests (st.gcmId g)) := by
      split
      · omega
      · rename_i h
        have hp := (h_mf_preceding _ (by simpa using h)).1
        exact ((h_manifest_keys_typed _).1 h_t_mkeys _ hp).1
    __veil_neutralize_decidable_inst at hmm
    rw [if_neg (by simp [hb])]
    intro _ g1 hg1
    by_cases e : g = g1
    · subst e
      simp only [if_pos rfl]
      exact Or.inr (Or.inr ⟨hmm, hv⟩)
    · simp only [if_neg e]
      exact h_t_gcb g1 hg1

@[veil]
theorem ReplayWAL_owner_wm (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@owner_wm ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [owner_wm, t_wkeys] (assumptions := [wal_keys_typed])
  intro hws
  generalize ‹writer› = w0 at *
  by_cases hc1 : st.wReplay w0 = st.wNext w0
  · simp only [hc1, ↓reduceIte]
    intro w hlist hE
    apply h_owner_wm w _ hE
    by_cases e : w0 = w
    · subst e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hws))))
    · simpa [e] using hlist
  · simp only [hc1, ↓reduceIte]
    by_cases hc2 : (th.walHas st.wal (st.wReplay w0) = false ∨
          th.nilWal (th.walEntryKind st.wal (st.wReplay w0)) (th.walEntryEpoch st.wal (st.wReplay w0))
              (th.walEntryValue st.wal (st.wReplay w0)) = true)
    · simp only [hc2, ↓reduceIte]
      intro w hlist hE
      apply h_owner_wm w _ hE
      by_cases e : w0 = w
      · subst e
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hws))))
      · simpa [e] using hlist
    · simp only [hc2, ↓reduceIte]
      by_cases hc3 : th.walEntryKind st.wal (st.wReplay w0) = LData
      · simp only [hc3, ↓reduceIte]
        exact h_owner_wm
      · simp only [hc3, ↓reduceIte]
        by_cases hc4 : th.walEntryKind st.wal (st.wReplay w0) = LFence
        · simp only [hc4, ↓reduceIte]
          exact h_owner_wm
        · exfalso
          have hhas : th.walHas st.wal (st.wReplay w0) = true := by
            by_contra hn
            exact hc2 (Or.inl (by simpa using hn))
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys _ hhas).2
          rcases this with h | h
          · exact hc3 h.1
          · exact hc4 h.1

@[veil]
theorem ReplayWAL_owner_valid (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@owner_valid ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [owner_valid, flags_clear, t_wkeys] (assumptions := [wal_keys_typed])
  intro hws
  generalize ‹writer› = w0 at *
  have hfl := h_flags_clear w0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hws))))))
  by_cases hc1 : st.wReplay w0 = st.wNext w0
  · simp only [hc1, ↓reduceIte]
    intro w hlist hE hc
    by_cases e : w0 = w
    · subst e
      have h1 := hfl.2
      rw [h1] at hc
      exact absurd hc (by simp)
    · exact h_owner_valid w (by simpa [e] using hlist) hE hc
  · simp only [hc1, ↓reduceIte]
    by_cases hc2 : (th.walHas st.wal (st.wReplay w0) = false ∨
          th.nilWal (th.walEntryKind st.wal (st.wReplay w0)) (th.walEntryEpoch st.wal (st.wReplay w0))
              (th.walEntryValue st.wal (st.wReplay w0)) = true)
    · simp only [hc2, ↓reduceIte]
      intro w hlist hE hc
      by_cases e : w0 = w
      · subst e
        have h1 := hfl.2
        rw [h1] at hc
        exact absurd hc (by simp)
      · exact h_owner_valid w (by simpa [e] using hlist) hE hc
    · simp only [hc2, ↓reduceIte]
      by_cases hc3 : th.walEntryKind st.wal (st.wReplay w0) = LData
      · simp only [hc3, ↓reduceIte]
        exact h_owner_valid
      · simp only [hc3, ↓reduceIte]
        by_cases hc4 : th.walEntryKind st.wal (st.wReplay w0) = LFence
        · simp only [hc4, ↓reduceIte]
          exact h_owner_valid
        · exfalso
          have hhas : th.walHas st.wal (st.wReplay w0) = true := by
            by_contra hn
            exact hc2 (Or.inl (by simpa using hn))
          have := ((h_wal_keys_typed st.wal).1 h_t_wkeys _ hhas).2
          rcases this with h | h
          · exact hc3 h.1
          · exact hc4 h.1

@[veil]
theorem ClaimEpoch_cb_order (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimEpoch.ext ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@cb_order ρ σ writer writer_dec_eq writer_inhabited gcol gcol_dec_eq gcol_inhabited value value_dec_eq
          value_inhabited manifestMap manifestMap_dec_eq manifestMap_inhabited walMap walMap_dec_eq walMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited valueSeq valueSeq_dec_eq valueSeq_inhabited historySeq
          historySeq_dec_eq historySeq_inhabited historyOps values snapshotMaps manifestMaps slabel slabel_dec_eq
          slabel_inhabited slabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cb_order, post_epoch_le, mf_greatest, mf_shape, wm_le_last, wm_fields_pos, wm_eq_last, wm_nil_idle, mf_live_contig] (assumptions := [greatest_manifest, manifest_put_domain, manifest_put_here, manifest_put_other])
  all_goals __veil_neutralize_decidable_inst at *
  intro hs
  have hwn : st.wmNil w = false := by
    by_contra hne
    have h := (h_wm_nil_idle w (by simpa using hne)).1
    rw [hs] at h
    exact ne_claim_idle h
  simp only [hwn, Bool.false_eq_true, if_false, false_and, ite_false]
  __veil_neutralize_decidable_inst at *
  by_cases hc : FinMap.has (st.wmId w + 1) st.manifests = true
  · rw [if_pos hc]
    intro w1 w2 h2 hb h1 hep
    by_cases e2 : w = w2
    · subst e2
      simp only [if_pos rfl] at h2
      exact absurd h2 idle_ne_cb
    · simp only [if_neg e2] at h2
      by_cases e1 : w = w1
      · subst e1
        simp only [if_pos rfl] at h1
        rcases h1 with h | h
        · exact absurd h idle_not_pfv.1
        · exact absurd h.1 idle_not_pfv.2
      · simp only [if_neg e1] at h1 ⊢
        __veil_neutralize_decidable_inst at *
        exact h_cb_order w1 w2 h2 hb h1 hep
  · rw [if_neg hc]
    have hnew : FinMap.has (st.wmId w + 1) st.manifests = false := by simpa using hc
    generalize hM : FinMap.put st.manifests (st.wmId w + 1) (ManifestReading.mk (st.wmId w + 1) (st.wmEpoch w + 1) (st.wmReplay w)) = M
    have hdom : ∀ j, FinMap.has j M = true ↔ (st.wmId w + 1) = j ∨ FinMap.has j st.manifests = true := by
      intro j; rw [← hM]; exact h_manifest_put_domain _ _ _ _ _ _
    have hhere : (FinMap.lookup M (st.wmId w + 1)).epoch = st.wmEpoch w + 1 := by
      rw [← hM]; exact (h_manifest_put_here _ _ _ _ _).2.1
    have hother : ∀ j, j ≠ st.wmId w + 1 → FinMap.has j st.manifests = true →
        (FinMap.lookup M j).epoch = (FinMap.lookup st.manifests j).epoch := by
      intro j hj hh; rw [← hM]; exact (h_manifest_put_other _ _ _ _ _ _ hj hh).2.1
    have hG := h_mf_greatest.1
    have hGmax := h_mf_greatest.2
    have hrep := manifest_put_replay (fun i m => FinMap.has i m) th.greatestManifest th.manifestOutsideNil th.manifestOutsideEpoch th.nlEpoch (fun m j => (FinMap.lookup m j).epoch) st.manifests M (st.wmId w + 1) (st.wmEpoch w + 1) th.noIntChoice (fun m => h_greatest_manifest m) hdom hG hGmax hnew hother hhere
    beta_reduce at hrep
    have hst := fun (w1 : writer) (X : Prop) (h : (st.wState w1 = LLoadSnapshot ∨ st.wState w1 = LReplayWal ∨ st.wState w1 = LValidateAfterReplay ∨ st.wState w1 = LReady ∨ st.wState w1 = LCommitSnapshot) ∨ (st.wState w1 = LValidateBeforeReplay ∧ X)) => h_post_epoch_le w1 (by
      rcases h with (h | h | h | h | h) | ⟨h, _⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      · exact Or.inr (Or.inr (Or.inl h)))
    rcases le_or_gt (st.wmId w + 1) (th.greatestManifest st.manifests) with hle | hlt
    · rw [hrep.1 hle]
      intro w1 w2 h2 hb h1 hep
      by_cases e2 : w = w2
      · subst e2
        simp only [if_pos rfl] at hb
        have hne := cb_ne_one _ (h_wm_fields_pos w hwn).1
        have := h_mf_live_contig (st.wmId w + 1) hb hle hne
        rw [hnew] at this
        cases this
      · simp only [if_neg e2] at hb hep
        have h2' := h2 e2
        by_cases e1 : w = w1
        · subst e1
          simp only [if_pos rfl] at h1
          rcases h1 with h | h
          · exact absurd h cb_not_pfv.1
          · exact absurd h.1 cb_not_pfv.2
        · simp only [if_neg e1] at h1 ⊢
          __veil_neutralize_decidable_inst at *
          exact h_cb_order w1 w2 h2' hb h1 hep
    · have hid : st.wmId w = (if FinMap.has (th.greatestManifest st.manifests) st.manifests = true then (FinMap.lookup st.manifests (th.greatestManifest st.manifests)).id else (if FinMap.has (th.greatestManifest st.manifests) st.manifests = false ∧ th.manifestOutsideNil st.manifests (th.greatestManifest st.manifests) = true then th.nlId else th.manifestOutsideId st.manifests (th.greatestManifest st.manifests))) := by
        have h1 := h_wm_le_last w hwn
        have h2 := h_wm_fields_pos w hwn
        have h3 := h_mf_shape (th.greatestManifest st.manifests) hG
        rw [if_pos hG] at h1 ⊢
        exact cb_id _ _ _ _ _ h1 h2.1 hlt h3.2.2
      __veil_neutralize_decidable_inst at hid
      obtain ⟨hE, _⟩ := h_wm_eq_last w hwn hid
      rw [hrep.2 hlt]
      intro w1 w2 h2 hb h1 hep
      by_cases e2 : w = w2
      · subst e2
        have hep' : st.wmEpoch w + 1 < st.wEpoch w1 := by simpa using hep
        by_cases e1 : w = w1
        · subst e1
          simp only [if_pos rfl] at h1
          rcases h1 with h | h
          · exact absurd h cb_not_pfv.1
          · exact absurd h.1 cb_not_pfv.2
        · simp only [if_neg e1] at h1
          refine (cb_key1 _ _ _ ?_ hE hep').elim
          rcases h1 with h | ⟨h, _⟩
          · exact hst w1 True (Or.inl h)
          · exact hst w1 True (Or.inr ⟨h, trivial⟩)
      · simp only [if_neg e2] at hb hep
        have h2' := h2 e2
        by_cases e1 : w = w1
        · subst e1
          simp only [if_pos rfl] at h1
          rcases h1 with h | h
          · exact absurd h cb_not_pfv.1
          · exact absurd h.1 cb_not_pfv.2
        · simp only [if_neg e1] at h1 ⊢
          __veil_neutralize_decidable_inst at *
          refine h_cb_order w1 w2 h2' hb ?_ hep
          rcases h1 with h | ⟨hv, h | h⟩
          · exact Or.inl h
          · exact (cb_key2 _ _ _ (hst w1 True (Or.inr ⟨hv, trivial⟩)) hE h).elim
          · exact Or.inr ⟨hv, Or.inr h⟩
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/slatedb-wal-fixed-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end SlateDBWAL
