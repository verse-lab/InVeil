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
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinsetV1.FinSet
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.Sequences
import VeilChain
import ShrinkVCPremises

/-! Revised symbolic port of Walgit. The upstream source and pinned revision are
recorded in inference.json. Numeric state, map keys and sequence indices use
unbounded Int. Finite-function domains remain explicit predicates. Source
nonnegativity conditions stay in TypeOK. No checker execution cap is assumed.
Read and choice interpretations are described alongside the declarations. -/
namespace WalgitData

@[veil_decl] structure SegmentRef where
  sid : Int
  firstSeq : Int
  lastSeq : Int
  deriving Inhabited

def inRange (lo hi k : Int) : Bool := (if lo ≤ k ∧ k ≤ hi then true else false)

end WalgitData

veil module Walgit

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option harness.handSmgmtSeconds 15

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 200000

open WalgitData

type replica
-- TLA+ values that a `Values`-typed slot can hold; `isValue` is `Values`.
type value
type burnedSeq
type segmentSet
instantiate segments : TLA.FinSet SegmentRef segmentSet
open TLA

type entryMap
instantiate entries : TLA.FinMap Int value entryMap
type checkpointMap
type valueSet
instantiate values : TLA.FinSet value valueSet

type pendingSeq
instantiate pending : TLA.TSeq value pendingSeq
type manifestReading
immutable relation isValue : value → Bool

enum rlabel = {LIdle, LGetManifest, LReplayWal, LClaimSlot, LCasManifest,
              LCheckSlot, LDeleteOwnSegment, LDeleteBurnedSegments, LReady,
              LCommitCheckpoint, LIllegalState, LReplicate, LWrite, LCheckpoint}

-- logSegments : id ⇀ [entries : seq ⇀ Values, attemptKey : Int]
relation segDef : Int → Bool
function segmentEntries : Int → entryMap
function segAk : Int → Int
-- checkpoints : [seq, attemptKey] ⇀ [seq : Int, entries : seq ⇀ Values]
individual checkpoints : checkpointMap
-- manifest : [headSeq, logSegments, checkpoint (ref or None), version]
individual mHead : Int
individual mSegmentRefs : segmentSet
individual mCpNone : Bool
individual mCpIdSeq : Int
individual mCpIdAk : Int
individual mCpSeq : Int
individual mVersion : Int

-- replicaVars
function rState : replica → rlabel
function rOperation : replica → rlabel
-- rManifest : Replicas -> ManifestType \cup {None}
relation rmNone : replica → Bool
function rmHead : replica → Int
function replicaSegmentRefs : replica → segmentSet
relation rmCpNone : replica → Bool
function rmCpIdSeq : replica → Int
function rmCpIdAk : replica → Int
function rmCpSeq : replica → Int
function rmVersion : replica → Int
-- rMachineData
function machineEntries : replica → entryMap
-- rAppliedSeq
function applied : replica → Int
-- rPendingValue : Seq(Values) \cup {None}
relation pvNone : replica → Bool
function pendingValues : replica → pendingSeq
-- rPendingSegment : [ref, segment] \cup {None}
relation psNone : replica → Bool
function psId : replica → Int
function psFirst : replica → Int
function psLast : replica → Int
function pendingEntries : replica → entryMap
function psAk : replica → Int
-- rPendingCp : CheckpointRefType \cup {None}
relation pcpNone : replica → Bool
function pcpIdSeq : replica → Int
function pcpIdAk : replica → Int
function pcpSeq : replica → Int
-- rCandidateSeq
function cand : replica → Int
-- rBurned : Seq([id, attemptKey])
function burned : replica → burnedSeq

-- auxVars
relation used : value → Bool
individual attemptKey : Int
individual committedEntries : entryMap

-- Witnesses of `IsFiniteSet(Replicas)` and `IsFiniteSet(Values)`.
immutable individual numReplicas : Int
immutable function replicaIdx : replica → Int
immutable individual numValues : Int
immutable function valueIdx : value → Int
-- `CHOOSE v : FALSE`, the value of a `CASE` none of whose arms holds (the
-- `CASE` of `CheckSlot` has no `OTHER`). As an action conjunct it is one
-- fixed but unspecified value; `caseNoArm` says whether it holds.
immutable individual caseNoArm : Bool

-- Defaults of a value function outside its domain relation or sequence length.
immutable individual dIx : Int
immutable individual dVal : value
-- Sequence reads are total, with independent unspecified projections outside 1..Len.
immutable individual burnedEmpty : burnedSeq
immutable function burnedLen : burnedSeq → Int
immutable function burnedId : burnedSeq → Int → Int
immutable function burnedKey : burnedSeq → Int → Int
immutable function burnedAppend : burnedSeq → Int → Int → burnedSeq
immutable function burnedTail : burnedSeq → burnedSeq
-- `None.f`, one fixed but unspecified value for each field path.
-- A `None` manifest: None.headSeq, None.logSegments, None.checkpoint (and
-- whether it is None, its .id.seq, .id.attemptKey, .seq), None.version.
immutable individual nmHead : Int
immutable individual noneSegmentRefs : segmentSet
immutable individual nmCpNone : Bool
immutable individual nmCpIdSeq : Int
immutable individual nmCpIdAk : Int
immutable individual nmCpSeq : Int
immutable individual nmVersion : Int
-- Each undefined EXCEPT is applied to the same fixed None. Its typed
-- record result depends on the complete replacement fields.
immutable function noneAfterPublish : Int → segmentSet → Int → manifestReading
immutable function noneAfterCheckpoint : segmentSet → Bool → Int → Int → Int → Int → manifestReading
immutable function manifestHead : manifestReading → Int
immutable function manifestRefs : manifestReading → segmentSet
immutable relation manifestCheckpointNone : manifestReading → Bool
immutable function manifestCheckpointId : manifestReading → Int
immutable function manifestCheckpointKey : manifestReading → Int
immutable function manifestCheckpointSeq : manifestReading → Int
immutable function manifestVersion : manifestReading → Int
-- A `None` checkpoint reference: None.id.seq, None.id.attemptKey, None.seq.
immutable individual ncIdSeq : Int
immutable individual ncIdAk : Int
immutable individual ncSeq : Int
-- A `None` pending value has its own fixed index reads, even when its
-- length matches the length of an actual sequence.
immutable individual nonePending : pendingSeq
immutable function nonePendingAt : Int → value
-- The same None.entries is read by missing checkpoints and log segments.
immutable individual noneEntries : entryMap
-- Min/Max with no satisfying element are the same CHOOSE x : FALSE.
immutable individual emptyChooseInt : Int
-- CHOOSE is keyed by the complete set of candidates, including ties.
immutable function refsAfter : segmentSet → Int → segmentSet
immutable function earliestRefs : segmentSet → Int → segmentSet
immutable function segmentChoice : segmentSet → SegmentRef
immutable individual emptySegmentRef : SegmentRef
-- Missing direct checkpoint application uses the complete map and key.
immutable individual checkpointsEmpty : checkpointMap
immutable relation checkpointHas : checkpointMap → Int → Int → Bool
immutable function checkpointSeq : checkpointMap → Int → Int → Int
immutable function checkpointAt : checkpointMap → Int → Int → entryMap
immutable function checkpointPut : checkpointMap → Int → Int → Int → entryMap → checkpointMap
immutable function checkpointOutside : checkpointMap → Int → Int → entryMap
-- A `None` pending segment: None.ref.id, .ref.firstSeq, .ref.lastSeq,
-- None.segment.entries, None.segment.attemptKey.
immutable individual npsId : Int
immutable individual npsFirst : Int
immutable individual npsLast : Int
immutable individual nonePendingEntries : entryMap
immutable individual npsAk : Int
-- Extensional value sets and sequences are the operands of SetToSeq and reads.
immutable function setSeq : valueSet → pendingSeq

immutable function entriesTake : entryMap → Int → entryMap
immutable function entriesConcat : entryMap → entryMap → entryMap
immutable function entriesFromSeq : pendingSeq → Int → Int → entryMap
immutable function entriesFromNone : Int → Int → entryMap

#gen_state
prove_on_instantiation { segmentSet := Finset SegmentRef, valueSet := Finset value }

-- `ASSUME FiniteDomains == IsFiniteSet(Replicas) /\ IsFiniteSet(Values) /\
-- Replicas # {}`. Each `IsFiniteSet` is an injection into `0 .. n-1`: a set
-- is finite iff one exists, and the witnesses are theory constants, so these
-- are the `IsFiniteSet`s with their existentials Skolemized.
assumption [replicas_finite_range] ∀ r : replica, (0 ≤ replicaIdx r ∧ replicaIdx r < numReplicas)
assumption [replicas_finite_injective]
  ∀ r1 r2 : replica, replicaIdx r1 = replicaIdx r2 → r1 = r2
assumption [values_finite_range] ∀ v : value, isValue v → (0 ≤ valueIdx v ∧ valueIdx v < numValues)
assumption [values_finite_injective]
  ∀ v1 v2 : value, isValue v1 → isValue v2 → valueIdx v1 = valueIdx v2 → v1 = v2
assumption [replicas_nonempty] ∃ r : replica, r = r

assumption [values_ext] ∀ s t : valueSet, (∀ v : value, FinSet.mem v s ↔ FinSet.mem v t) → s = t
assumption [values_empty] ∀ v : value, ¬ FinSet.mem v (FinSet.empty : valueSet)
assumption [values_insert] ∀ (s : valueSet) (v w : value),
  FinSet.mem w (FinSet.insert v s) ↔ FinSet.mem w s ∨ v = w

assumption [pending_ext] ∀ s t : pendingSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, inRange 1 (TSeq.len s) i → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [pending_empty] TSeq.len (TSeq.empty : pendingSeq) = 0
assumption [pending_append_len] ∀ (s : pendingSeq) (x : value),
  TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [pending_append_old] ∀ (s : pendingSeq) (x : value) (i : Int),
  inRange 1 (TSeq.len s) i → TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [pending_append_new] ∀ (s : pendingSeq) (x : value), 0 ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
-- A duplicate-free enumeration of the chosen set, fixed for equal sets.
assumption [set_to_seq] ∀ vs : valueSet, (∀ v : value, FinSet.mem v vs → isValue v) →
  let s := setSeq vs
  let n := TSeq.len s
  0 ≤ n ∧
    (∀ i j : Int, inRange 1 n i → inRange 1 n j → TSeq.nth s i = TSeq.nth s j → i = j) ∧
    (∀ i : Int, inRange 1 n i → FinSet.mem (TSeq.nth s i) vs) ∧
    (∀ v : value, FinSet.mem v vs → ∃ i : Int, inRange 1 n i ∧ TSeq.nth s i = v)

assumption [entries_ext] ∀ m n : entryMap,
  (∀ i : Int, FinMap.has i m ↔ FinMap.has i n) →
  (∀ i : Int, FinMap.has i m → FinMap.lookup m i = FinMap.lookup n i) → m = n
assumption [entries_empty] ∀ i : Int, ¬ FinMap.has i (FinMap.empty : entryMap)
assumption [entries_take_domain] ∀ (m : entryMap) (bound i : Int),
  FinMap.has i (entriesTake m bound) ↔ FinMap.has i m ∧ i ≤ bound
assumption [entries_take_data] ∀ (m : entryMap) (bound i : Int),
  FinMap.has i m → i ≤ bound → FinMap.lookup (entriesTake m bound) i = FinMap.lookup m i
-- ConcatEntries returns the empty function when the two domains overlap.
assumption [entries_concat_overlap] ∀ m n : entryMap,
  (∃ i : Int, FinMap.has i m ∧ FinMap.has i n) → entriesConcat m n = (FinMap.empty : entryMap)
assumption [entries_concat_domain] ∀ (m n : entryMap) (i : Int),
  (¬ ∃ j : Int, FinMap.has j m ∧ FinMap.has j n) →
  (FinMap.has i (entriesConcat m n) ↔ FinMap.has i m ∨ FinMap.has i n)
assumption [entries_concat_left] ∀ (m n : entryMap) (i : Int),
  (¬ ∃ j : Int, FinMap.has j m ∧ FinMap.has j n) → FinMap.has i m →
  FinMap.lookup (entriesConcat m n) i = FinMap.lookup m i
assumption [entries_concat_right] ∀ (m n : entryMap) (i : Int),
  (¬ ∃ j : Int, FinMap.has j m ∧ FinMap.has j n) → FinMap.has i n →
  FinMap.lookup (entriesConcat m n) i = FinMap.lookup n i
assumption [entries_from_seq_domain] ∀ (s : pendingSeq) (lo hi i : Int),
  FinMap.has i (entriesFromSeq s lo hi) ↔ inRange lo hi i
assumption [entries_from_seq_data] ∀ (s : pendingSeq) (lo hi i : Int), inRange lo hi i →
  FinMap.lookup (entriesFromSeq s lo hi) i = TSeq.nth s (i - (lo - 1))
assumption [entries_from_none_domain] ∀ lo hi i : Int,
  FinMap.has i (entriesFromNone lo hi) ↔ inRange lo hi i
assumption [entries_from_none_data] ∀ lo hi i : Int, inRange lo hi i →
  FinMap.lookup (entriesFromNone lo hi) i = nonePendingAt (i - (lo - 1))

assumption [checkpoint_ext] ∀ m n : checkpointMap,
  (∀ s a : Int, checkpointHas m s a ↔ checkpointHas n s a) →
  (∀ s a : Int, checkpointHas m s a →
    checkpointSeq m s a = checkpointSeq n s a ∧ checkpointAt m s a = checkpointAt n s a) → m = n
assumption [checkpoint_empty] ∀ s a : Int, ¬ checkpointHas checkpointsEmpty s a
assumption [checkpoint_put_domain] ∀ (m : checkpointMap) (s a seq t b : Int) (e : entryMap),
  checkpointHas (checkpointPut m s a seq e) t b ↔ (s = t ∧ a = b) ∨ checkpointHas m t b
assumption [checkpoint_put_here] ∀ (m : checkpointMap) (s a seq : Int) (e : entryMap),
  checkpointSeq (checkpointPut m s a seq e) s a = seq ∧ checkpointAt (checkpointPut m s a seq e) s a = e
assumption [checkpoint_put_other] ∀ (m : checkpointMap) (s a seq t b : Int) (e : entryMap),
  (s ≠ t ∨ a ≠ b) → checkpointHas m t b →
    checkpointSeq (checkpointPut m s a seq e) t b = checkpointSeq m t b ∧
    checkpointAt (checkpointPut m s a seq e) t b = checkpointAt m t b

-- If `None.checkpoint` is `None`, its fields are those of `None`.
assumption [none_checkpoint]
  nmCpNone → nmCpIdSeq = ncIdSeq ∧ nmCpIdAk = ncIdAk ∧ nmCpSeq = ncSeq

assumption [burned_ext] ∀ s t : burnedSeq, burnedLen s = burnedLen t →
  (∀ k : Int, 1 ≤ k → k ≤ burnedLen s →
    burnedId s k = burnedId t k ∧ burnedKey s k = burnedKey t k) → s = t
assumption [burned_empty] burnedLen burnedEmpty = 0
assumption [burned_append_len] ∀ (s : burnedSeq) (i a : Int),
  burnedLen (burnedAppend s i a) = burnedLen s + 1
assumption [burned_append_old] ∀ (s : burnedSeq) (i a k : Int),
  1 ≤ k → k ≤ burnedLen s →
  burnedId (burnedAppend s i a) k = burnedId s k ∧
  burnedKey (burnedAppend s i a) k = burnedKey s k
assumption [burned_append_new] ∀ (s : burnedSeq) (i a : Int), 0 ≤ burnedLen s →
  burnedId (burnedAppend s i a) (burnedLen s + 1) = i ∧
  burnedKey (burnedAppend s i a) (burnedLen s + 1) = a
-- Tail is a fixed interpretation even for an empty sequence.
assumption [burned_tail_len] ∀ s : burnedSeq, 0 < burnedLen s →
  burnedLen (burnedTail s) = burnedLen s - 1
assumption [burned_tail_entry] ∀ (s : burnedSeq) (k : Int), 1 ≤ k → k < burnedLen s →
  burnedId (burnedTail s) k = burnedId s (k + 1) ∧
  burnedKey (burnedTail s) k = burnedKey s (k + 1)

assumption [ref_ext] ∀ s t : segmentSet,
  (∀ i f l : Int, TLA.FinSet.mem (SegmentRef.mk i f l) s ↔ TLA.FinSet.mem (SegmentRef.mk i f l) t) → s = t
assumption [ref_empty] ∀ i f l : Int, ¬ TLA.FinSet.mem (SegmentRef.mk i f l) (TLA.FinSet.empty : segmentSet)
assumption [ref_add] ∀ (s : segmentSet) (i f l j g m : Int),
  TLA.FinSet.mem (SegmentRef.mk j g m) (TLA.FinSet.insert (SegmentRef.mk i f l) s) ↔ TLA.FinSet.mem (SegmentRef.mk j g m) s ∨ (i = j ∧ f = g ∧ l = m)
assumption [ref_after] ∀ (s : segmentSet) (bound i f l : Int),
  TLA.FinSet.mem (SegmentRef.mk i f l) (refsAfter s bound) ↔ TLA.FinSet.mem (SegmentRef.mk i f l) s ∧ f > bound
assumption [ref_earliest] ∀ (s : segmentSet) (bound i f l : Int),
  TLA.FinSet.mem (SegmentRef.mk i f l) (earliestRefs s bound) ↔
    TLA.FinSet.mem (SegmentRef.mk i f l) s ∧ l > bound ∧ ¬ ∃ j g m : Int, TLA.FinSet.mem (SegmentRef.mk j g m) s ∧ m > bound ∧ m < l
assumption [segment_choose] ∀ s : segmentSet, (∃ i f l : Int, TLA.FinSet.mem (SegmentRef.mk i f l) s) →
  TLA.FinSet.mem (SegmentRef.mk (segmentChoice s).sid (segmentChoice s).firstSeq (segmentChoice s).lastSeq) s
assumption [segment_choose_empty] ∀ s : segmentSet, (¬ ∃ i f l : Int, TLA.FinSet.mem (SegmentRef.mk i f l) s) →
  segmentChoice s = emptySegmentRef

ghost relation mSegs (i f l : Int) := TLA.FinSet.mem (SegmentRef.mk i f l) mSegmentRefs
ghost relation rmSegs (r : replica) (i f l : Int) := TLA.FinSet.mem (SegmentRef.mk i f l) (replicaSegmentRefs r)

-- Source arithmetic helpers retain the original operands and parentheses.
theory ghost function nextCandidateFor (head : Int) : Int :=
  head + 1
theory ghost function lastSeqFor (candidate pendingLength : Int) : Int :=
  candidate + pendingLength - 1

ghost function readSegment (i : Int) : entryMap :=
  if segDef i then segmentEntries i else noneEntries
ghost function readSegmentDef (i k : Int) : Bool := FinMap.has k (readSegment i)
ghost function readSegmentVal (i k : Int) : value := FinMap.lookup (readSegment i) k

ghost function directCheckpoint (s a : Int) : entryMap :=
  if checkpointHas checkpoints s a then checkpointAt checkpoints s a else checkpointOutside checkpoints s a
ghost function directCheckpointDef (s a k : Int) : Bool := FinMap.has k (directCheckpoint s a)
ghost function directCheckpointVal (s a k : Int) : value := FinMap.lookup (directCheckpoint s a) k

ghost relation comDef (i : Int) := FinMap.has i committedEntries
ghost function comVal (i : Int) : value := FinMap.lookup committedEntries i
ghost relation mdDef (r : replica) (i : Int) := FinMap.has i (machineEntries r)
ghost function mdVal (r : replica) (i : Int) : value := FinMap.lookup (machineEntries r) i

attribute [local smtSimp] id_eq instIsSubReaderOfRefl.readFrom_id
attribute [local nextSimp, local smtSimp] nextCandidateFor lastSeqFor
  readSegment readSegmentDef readSegmentVal directCheckpoint directCheckpointDef directCheckpointVal
  comDef comVal mdDef mdVal mSegs rmSegs

after_init {
  segDef I := false
  segmentEntries I := (FinMap.empty : entryMap)
  segAk I := dIx
  checkpoints := checkpointsEmpty
  mHead := (0 : Int)
  mSegmentRefs := TLA.FinSet.empty
  mCpNone := true
  mCpIdSeq := ncIdSeq
  mCpIdAk := ncIdAk
  mCpSeq := ncSeq
  mVersion := (1 : Int)
  rOperation R := LIdle
  rState R := LIdle
  rmNone R := true
  rmHead R := nmHead
  replicaSegmentRefs R := noneSegmentRefs
  rmCpNone R := nmCpNone
  rmCpIdSeq R := nmCpIdSeq
  rmCpIdAk R := nmCpIdAk
  rmCpSeq R := nmCpSeq
  rmVersion R := nmVersion
  machineEntries R := (FinMap.empty : entryMap)
  applied R := (0 : Int)
  pvNone R := true
  pendingValues R := nonePending
  psNone R := true
  psId R := npsId
  psFirst R := npsFirst
  psLast R := npsLast
  pendingEntries R := nonePendingEntries
  psAk R := npsAk
  pcpNone R := true
  pcpIdSeq R := ncIdSeq
  pcpIdAk R := ncIdAk
  pcpSeq R := ncSeq
  cand R := (0 : Int)
  burned R := burnedEmpty
  used V := false
  attemptKey := (1 : Int)
  committedEntries := (FinMap.empty : entryMap)
}

action StartReplica (r : replica) {
  require rState r = LIdle
  -- RefreshManifest(r)
  rmNone r := false
  rmHead r := mHead
  replicaSegmentRefs r := mSegmentRefs
  rmCpNone r := mCpNone
  rmCpIdSeq r := mCpIdSeq
  rmCpIdAk r := mCpIdAk
  rmCpSeq r := mCpSeq
  rmVersion r := mVersion
  if applied r = mHead then
    rState r := LReady
    rOperation r := LReady
  else
    rState r := LReplayWal
    rOperation r := LReplicate
}

action ReplayWAL (r : replica) {
  require rState r = LReplayWal
  if applied r = rmHead r then
    -- CompleteReplay(r)
    let nextState :=
      if rOperation r = LWrite then LClaimSlot
      else if rOperation r = LReplicate then LReady
      else LIllegalState
    rState r := nextState
    rOperation r := if nextState = LReady then LReady else rOperation r
  else
    if ¬ rmCpNone r ∧ (applied r) < (rmCpSeq r) then
      -- LoadCheckpoint(r); cp == ReadCheckpoint(rManifest[r].checkpoint.id)
      if checkpointHas checkpoints (rmCpIdSeq r) (rmCpIdAk r) then
        machineEntries r := checkpointAt checkpoints (rmCpIdSeq r) (rmCpIdAk r)
        applied r := checkpointSeq checkpoints (rmCpIdSeq r) (rmCpIdAk r)
      else
        -- ReadCheckpoint returns the same fixed None for every missing key.
        machineEntries r := noneEntries
        applied r := ncSeq
    else
      if ∃ i f l, rmSegs r i f l ∧ l > applied r then
        -- Preserve the whole fixed CHOOSE record, including an arbitrary
        -- result when the complete candidate predicate has no witness.
        let selected := segmentChoice (earliestRefs (replicaSegmentRefs r) (applied r))
        let sl := selected.lastSeq
        let sid := selected.sid
        machineEntries r := entriesConcat (machineEntries r) (readSegment sid)
        applied r := sl
      else
        -- IllegalState(r)
        rState r := LIllegalState
}

action StartReplicate (r : replica) {
  require rState r = LReady
  require rmVersion r ≠ mVersion
  -- RefreshManifest(r)
  rmNone r := false
  rmHead r := mHead
  replicaSegmentRefs r := mSegmentRefs
  rmCpNone r := mCpNone
  rmCpIdSeq r := mCpIdSeq
  rmCpIdAk r := mCpIdAk
  rmCpSeq r := mCpSeq
  rmVersion r := mVersion
  if applied r ≠ mHead then
    rState r := LReplayWal
    rOperation r := LReplicate
}

-- `\E seq \in DOMAIN rMachineData[r] : ValidCheckpointSeq(r, seq) /\ ...`
action WriteCheckpoint (r : replica) {
  require rState r = LReady
  require rmVersion r = mVersion
  let sq :| mdDef r sq ∧ (∃ i f, rmSegs r i f sq) ∧
            ((rmCpNone r ∧ sq > 0) ∨ (¬ rmCpNone r ∧ sq > rmCpSeq r))
  let ak := attemptKey
  -- checkpoints @@ (cpId :> cp) keeps an existing entry for cpId
  if ¬ checkpointHas checkpoints sq ak then
    checkpoints := checkpointPut checkpoints sq ak sq (entriesTake (machineEntries r) sq)
  pcpNone r := false
  pcpIdSeq r := sq
  pcpIdAk r := ak
  pcpSeq r := sq
  rState r := LCommitCheckpoint
  rOperation r := LCheckpoint
  attemptKey := ((attemptKey + 1) : Int)
}

action CommitCheckpoint (r : replica) {
  require rState r = LCommitCheckpoint
  if rmVersion r = mVersion then
    if rmNone r then
      let patchSeq : Int := if pcpNone r then ncSeq else pcpSeq r
      let patchId : Int := if pcpNone r then ncIdSeq else pcpIdSeq r
      let patchKey : Int := if pcpNone r then ncIdAk else pcpIdAk r
      let segments := refsAfter noneSegmentRefs patchSeq
      let result := noneAfterCheckpoint segments (pcpNone r) patchId patchKey patchSeq (nmVersion + 1)
      mHead := manifestHead result
      mSegmentRefs := manifestRefs result
      mCpNone := manifestCheckpointNone result
      mCpIdSeq := (if mCpNone then ncIdSeq else manifestCheckpointId result : Int)
      mCpIdAk := (if mCpNone then ncIdAk else manifestCheckpointKey result : Int)
      mCpSeq := (if mCpNone then ncSeq else manifestCheckpointSeq result : Int)
      mVersion := manifestVersion result
      rmNone r := false
      rmHead r := mHead
      replicaSegmentRefs r := mSegmentRefs
      rmCpNone r := mCpNone
      rmCpIdSeq r := mCpIdSeq
      rmCpIdAk r := mCpIdAk
      rmCpSeq r := mCpSeq
      rmVersion r := mVersion
    else
      -- manifest' = successor
      mHead := rmHead r
      mSegmentRefs := refsAfter (replicaSegmentRefs r) (pcpSeq r)
      mCpNone := pcpNone r
      mCpIdSeq := pcpIdSeq r
      mCpIdAk := pcpIdAk r
      mCpSeq := pcpSeq r
      mVersion := (((rmVersion r) + 1) : Int)
      -- rManifest'[r] = successor
      rmNone r := false
      replicaSegmentRefs r := refsAfter (replicaSegmentRefs r) (pcpSeq r)
      rmCpNone r := pcpNone r
      rmCpIdSeq r := pcpIdSeq r
      rmCpIdAk r := pcpIdAk r
      rmCpSeq r := pcpSeq r
      rmVersion r := (((rmVersion r) + 1) : Int)
  rState r := LReady
  rOperation r := LReady
  pcpNone r := true
  pcpIdSeq r := ncIdSeq
  pcpIdAk r := ncIdAk
  pcpSeq r := ncSeq
}

-- `\E v \in SUBSET Values : StartPublish(r, v)` with
-- `rPendingValue' = SetToSeq(v)`: the sequence `setSeq vs`, the one the CHOOSE
-- picks for the set `vs` of unused values. `n` is `Cardinality(v)`, the only
-- length at which a duplicate-free enumeration of `vs` exists.
action StartPublish (r : replica) {
  require rState r = LReady
  require rmVersion r = mVersion
  require applied r = rmHead r
  let vs : valueSet :| ∀ v : value, FinSet.mem v vs → isValue v ∧ ¬ used v
  let s := setSeq vs
  require TSeq.len s ≥ 1
  pendingValues r := s
  pvNone r := false
  used V := used V || FinSet.mem V vs
  cand r := nextCandidateFor (rmHead r)
  rState r := LClaimSlot
  rOperation r := LWrite
}

action ClaimFreeLogSlot (r : replica) {
  require rState r = LClaimSlot
  let fs := cand r
  let lsI : Int := lastSeqFor (cand r) (TSeq.len (pendingValues r))
  if segDef fs then
    rState r := LCheckSlot
  else
    let ls := lsI
    let chunk := if pvNone r then entriesFromNone fs lsI else entriesFromSeq (pendingValues r) fs lsI
    -- logSegments @@ (firstSeq :> segment), Entries(r, firstSeq, lastSeq)
    segDef fs := true
    segmentEntries fs := chunk
    segAk fs := attemptKey
    psNone r := false
    psId r := fs
    psFirst r := fs
    psLast r := ls
    pendingEntries r := chunk
    psAk r := attemptKey
    attemptKey := ((attemptKey + 1) : Int)
    rState r := LCasManifest
}

action CheckSlot (r : replica) {
  require rState r = LCheckSlot
  -- The CASE has no OTHER arm. When no arm applies it is `CHOOSE v : FALSE`:
  -- the step is taken iff that value holds (`caseNoArm`).
  require (applied r) < mHead ∨ cand r > mHead ∨ caseNoArm
  -- RefreshManifest(r)
  rmNone r := false
  rmHead r := mHead
  replicaSegmentRefs r := mSegmentRefs
  rmCpNone r := mCpNone
  rmCpIdSeq r := mCpIdSeq
  rmCpIdAk r := mCpIdAk
  rmCpSeq r := mCpSeq
  rmVersion r := mVersion
  if (applied r) < mHead then
    rState r := LReplayWal
    burned r := burnedEmpty
    cand r := nextCandidateFor mHead
  else
    if cand r > mHead then
      if ¬ segDef (cand r) then
        rState r := LClaimSlot
      else
        burned r := burnedAppend (burned r) (cand r) (segAk (cand r))
        cand r := (((cand r) + 1) : Int)
        rState r := LClaimSlot
    else
      -- No arm applies and `caseNoArm` holds: the variables that only the
      -- arms constrain (`rState`, `rOperation`, `rPendingValue`,
      -- `rCandidateSeq`, `rBurned`) are unconstrained, as whole functions.
      rState R := *
      rOperation R := *
      pvNone R := *
      pendingValues R := *
      cand R := *
      burned R := *
}

-- CasManifest, first two disjuncts (`rManifest[r].version /= manifest.version`).
action CasManifestRefresh (r : replica) {
  require rState r = LCasManifest
  require rmVersion r ≠ mVersion
  require applied r ≤ mHead
  if applied r < mHead then
    rState r := LDeleteOwnSegment
  -- RefreshManifest(r)
  rmNone r := false
  rmHead r := mHead
  replicaSegmentRefs r := mSegmentRefs
  rmCpNone r := mCpNone
  rmCpIdSeq r := mCpIdSeq
  rmCpIdAk r := mCpIdAk
  rmCpSeq r := mCpSeq
  rmVersion r := mVersion
}

-- CasManifest, third disjunct, with `rManifest[r] /= None`.
action CasManifestCommit (r : replica) {
  require rState r = LCasManifest
  require ¬ rmNone r
  require rmVersion r = mVersion
  -- segRef == rPendingSegment[r].ref, committed == rPendingSegment[r].segment.entries
  let sl := psLast r
  -- manifest' = successor == [rManifest[r] EXCEPT !.headSeq = segRef.lastSeq,
  --   !.logSegments = @ \union {segRef}, !.version = @ + 1]
  mHead := sl
  mSegmentRefs := TLA.FinSet.insert (SegmentRef.mk (psId r) (psFirst r) sl) (replicaSegmentRefs r)
  mCpNone := rmCpNone r
  mCpIdSeq := rmCpIdSeq r
  mCpIdAk := rmCpIdAk r
  mCpSeq := rmCpSeq r
  mVersion := (((rmVersion r) + 1) : Int)
  -- rManifest'[r] = successor
  rmHead r := sl
  replicaSegmentRefs r := TLA.FinSet.insert (SegmentRef.mk (psId r) (psFirst r) sl) (replicaSegmentRefs r)
  rmVersion r := (((rmVersion r) + 1) : Int)
  -- rMachineData'[r] = ConcatEntries(@, committed)
  machineEntries r := entriesConcat (machineEntries r) (pendingEntries r)
  applied r := sl
  -- auxCommitted' = ConcatEntries(auxCommitted, committed)
  committedEntries := entriesConcat committedEntries (pendingEntries r)
  pvNone r := true
  pendingValues r := nonePending
  psNone r := true
  psId r := npsId
  psFirst r := npsFirst
  psLast r := npsLast
  pendingEntries r := nonePendingEntries
  psAk r := npsAk
  if burnedLen (burned r) = 0 then
    rState r := LReady
    rOperation r := LReady
  else
    rState r := LDeleteBurnedSegments
}

-- CasManifest, third disjunct, with `rManifest[r] = None`: the version test
-- reads the `None` payload, and `successor == [None EXCEPT …]` is
-- unspecified as a whole.
action CasManifestCommitNone (r : replica) {
  require rState r = LCasManifest
  require rmNone r
  require rmVersion r = mVersion
  let sl := psLast r
  let segments := TLA.FinSet.insert (SegmentRef.mk (psId r) (psFirst r) sl) noneSegmentRefs
  let result := noneAfterPublish sl segments (nmVersion + 1)
  mHead := manifestHead result
  mSegmentRefs := manifestRefs result
  mCpNone := manifestCheckpointNone result
  mCpIdSeq := (if mCpNone then ncIdSeq else manifestCheckpointId result : Int)
  mCpIdAk := (if mCpNone then ncIdAk else manifestCheckpointKey result : Int)
  mCpSeq := (if mCpNone then ncSeq else manifestCheckpointSeq result : Int)
  mVersion := manifestVersion result
  rmNone r := false
  rmHead r := mHead
  replicaSegmentRefs r := mSegmentRefs
  rmCpNone r := mCpNone
  rmCpIdSeq r := mCpIdSeq
  rmCpIdAk r := mCpIdAk
  rmCpSeq r := mCpSeq
  rmVersion r := mVersion
  -- rMachineData'[r] = ConcatEntries(@, committed)
  machineEntries r := entriesConcat (machineEntries r) (pendingEntries r)
  applied r := sl
  -- auxCommitted' = ConcatEntries(auxCommitted, committed)
  committedEntries := entriesConcat committedEntries (pendingEntries r)
  pvNone r := true
  pendingValues r := nonePending
  psNone r := true
  psId r := npsId
  psFirst r := npsFirst
  psLast r := npsLast
  pendingEntries r := nonePendingEntries
  psAk r := npsAk
  if burnedLen (burned r) = 0 then
    rState r := LReady
    rOperation r := LReady
  else
    rState r := LDeleteBurnedSegments
}

action DeleteOwnLogSegment (r : replica) {
  require rState r = LDeleteOwnSegment
  let sid := psId r
  if segDef sid ∧ segAk sid = psAk r then
    segDef sid := false
    segmentEntries sid := (FinMap.empty : entryMap)
    segAk sid := dIx
  psNone r := true
  psId r := npsId
  psFirst r := npsFirst
  psLast r := npsLast
  pendingEntries r := nonePendingEntries
  psAk r := npsAk
  cand r := nextCandidateFor (rmHead r)
  rState r := LReplayWal
  burned r := burnedEmpty
}

action DeleteOneBurnedLogSegment (r : replica) {
  require rState r = LDeleteBurnedSegments
  -- burned == Head(rBurned[r])
  let bid := burnedId (burned r) (1 : Int)
  let bak := burnedKey (burned r) (1 : Int)
  if segDef bid ∧ segAk bid = bak then
    segDef bid := false
    segmentEntries bid := (FinMap.empty : entryMap)
    segAk bid := dIx
  if burnedLen (burned r) = 1 then
    rState r := LReady
    rOperation r := LReady
  burned r := burnedTail (burned r)
}

safety [TypeOK]
  (∀ i, segDef i →
      i ≥ 0 ∧ (∀ k, FinMap.has k (segmentEntries i) → k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k)) ∧ (segAk i) ≥ 0) ∧
  (∀ s a, checkpointHas checkpoints s a →
      s ≥ 0 ∧ a ≥ 0 ∧ (checkpointSeq checkpoints s a) ≥ 0 ∧
      (∀ k, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0 ∧ isValue (FinMap.lookup (checkpointAt checkpoints s a) k))) ∧
  (mHead ≥ 0 ∧ (∀ i f l, mSegs i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
     (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)) ∧ mVersion ≥ 0) ∧
  (∀ r, rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
        rOperation r = LWrite ∨ rOperation r = LCheckpoint) ∧
  (∀ r, rState r = LIdle ∨ rState r = LGetManifest ∨ rState r = LReplayWal ∨
        rState r = LClaimSlot ∨ rState r = LCasManifest ∨ rState r = LCheckSlot ∨
        rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
        rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LIllegalState) ∧
  (∀ r, rmNone r ∨
        ((rmHead r) ≥ 0 ∧ (∀ i f l, rmSegs r i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
         (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
         (rmVersion r) ≥ 0)) ∧
  (∀ r k, mdDef r k → k ≥ 0 ∧ isValue (mdVal r k)) ∧
  (∀ r, (applied r) ≥ 0) ∧
  (∀ r, pvNone r ∨
        ((TSeq.len (pendingValues r)) ≥ 0 ∧ ∀ i, 1 ≤ i ∧ i ≤ (TSeq.len (pendingValues r)) → isValue (TSeq.nth (pendingValues r) i))) ∧
  (∀ r, psNone r ∨
        ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
         (∀ k, FinMap.has k (pendingEntries r) → k ≥ 0 ∧ isValue (FinMap.lookup (pendingEntries r) k)) ∧ (psAk r) ≥ 0)) ∧
  (∀ r, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)) ∧
  (∀ r, (cand r) ≥ 0) ∧
  (∀ r, (burnedLen (burned r)) ≥ 0 ∧
        (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0 ∧ (burnedKey (burned r) k) ≥ 0)) ∧
  (∀ v, used v → isValue v) ∧
  attemptKey ≥ 0 ∧
  (∀ k, comDef k → k ≥ 0 ∧ isValue (comVal k))

safety [ValidReplicas]
  ∀ r, rState r ≠ LIllegalState ∧ (rState r = LReady → rOperation r = LReady)

ghost relation CommittedMaximum (x : Int) :=
  comDef x ∧ ∀ y : Int, comDef y → y ≤ x
ghost relation SegmentMinimum (id x : Int) :=
  readSegmentDef id x ∧ ∀ y : Int, readSegmentDef id y → x ≤ y
ghost relation SegmentMaximum (id x : Int) :=
  readSegmentDef id x ∧ ∀ y : Int, readSegmentDef id y → y ≤ x
ghost relation CheckpointMaximum (s a x : Int) :=
  directCheckpointDef s a x ∧ ∀ y : Int, directCheckpointDef s a y → y ≤ x

safety [ValidManifest]
  (¬ ∃ i1 f1 l1 i2 f2 l2, mSegs i1 f1 l1 ∧ mSegs i2 f2 l2 ∧
        i1 ≠ i2 ∧ f1 < f2 ∧ l1 ≥ f2) ∧
  ((if mCpNone then (0 : Int) else mCpSeq) ≤ mHead ∧
   ((if mCpNone then (0 : Int) else mCpSeq) < mHead → ∃ i f, mSegs i f mHead)) ∧
  (¬ ∃ i f l, mSegs i f l ∧ f > mHead) ∧
  -- manifest.headSeq = MaxOrDef(DOMAIN auxCommitted, 0)
  ((∃ k, comDef k) →
    CommittedMaximum mHead ∨ ((¬ ∃ x, CommittedMaximum x) ∧ mHead = emptyChooseInt)) ∧
  ((¬ ∃ k, comDef k) → mHead = (0 : Int))

safety [ValidLogSegments]
  ∀ i f l, mSegs i f l →
    (SegmentMinimum i f ∨ ((¬ ∃ x, SegmentMinimum i x) ∧ f = emptyChooseInt)) ∧
    (SegmentMaximum i l ∨ ((¬ ∃ x, SegmentMaximum i x) ∧ l = emptyChooseInt))

safety [ReplicaStateIsCommittedPrefix]
  ∀ r,
    (∀ k, mdDef r k → comDef k) ∧
    (∀ k, mdDef r k → mdVal r k = comVal k) ∧
    (∀ k, comDef k →
       (k > applied r ∧ ¬ mdDef r k) ∨
       (k ≤ (applied r) ∧ mdDef r k ∧ mdVal r k = comVal k))

safety [ManifestRepresentsCommittedState]
  ∀ k, comDef k →
    (k ≤ (if mCpNone then (0 : Int) else mCpSeq) →
       directCheckpointDef mCpIdSeq mCpIdAk k ∧
       directCheckpointVal mCpIdSeq mCpIdAk k = comVal k ∧
       let sq := if mCpNone then (0 : Int) else mCpSeq
       (CheckpointMaximum mCpIdSeq mCpIdAk sq ∨
         ((¬ ∃ x, CheckpointMaximum mCpIdSeq mCpIdAk x) ∧ sq = emptyChooseInt))) ∧
    (k > (if mCpNone then (0 : Int) else mCpSeq) →
       ∃ i f l, mSegs i f l ∧ k ≥ f ∧ k ≤ l ∧
         readSegmentDef i k ∧ readSegmentVal i k = comVal k)

safety [ConsistentReads]
  ∀ r, applied r = mHead →
    ∀ k, (mdDef r k ↔ comDef k) ∧ (mdDef r k → mdVal r k = comVal k)

-- lemma module ReplayChoice
section
theorem segref_list_earliest (b : Int) (L : List WalgitData.SegmentRef) :
    ∀ c ∈ L, b < c.lastSeq → ∃ d ∈ L, b < d.lastSeq ∧ ∀ e ∈ L, b < e.lastSeq → d.lastSeq ≤ e.lastSeq := by
  induction L with
  | nil => intro c hc; simp at hc
  | cons a t ih =>
    intro c hc hb
    by_cases ht : ∃ c' ∈ t, b < c'.lastSeq
    · obtain ⟨c', hc', hb'⟩ := ht
      obtain ⟨d, hd, hbd, hmin⟩ := ih c' hc' hb'
      by_cases hab : b < a.lastSeq ∧ a.lastSeq < d.lastSeq
      · refine ⟨a, by simp, hab.1, ?_⟩
        intro e he hbe
        rcases List.mem_cons.mp he with h | h
        · subst h; exact Int.le_refl _
        · have := hmin e h hbe; omega
      · refine ⟨d, List.mem_cons_of_mem _ hd, hbd, ?_⟩
        intro e he hbe
        rcases List.mem_cons.mp he with h | h
        · subst h; omega
        · exact hmin e h hbe
    · have hca : c = a := by
        rcases List.mem_cons.mp hc with h | h
        · exact h
        · exact absurd ⟨c, h, hb⟩ ht
      subst hca
      refine ⟨c, by simp, hb, ?_⟩
      intro e he hbe
      rcases List.mem_cons.mp he with h | h
      · subst h; exact Int.le_refl _
      · exact absurd ⟨e, h, hbe⟩ ht

theorem segref_earliest_exists (s : Finset WalgitData.SegmentRef) (b x y z : Int)
    (hm : WalgitData.SegmentRef.mk x y z ∈ s) (hlt : b < z) :
    ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ s ∧ b < l ∧
      ∀ j g m, WalgitData.SegmentRef.mk j g m ∈ s → b < m → l ≤ m := by
  rcases s with ⟨⟨L⟩, hnd⟩
  have hm' : WalgitData.SegmentRef.mk x y z ∈ L := hm
  obtain ⟨⟨i, f, l⟩, hd, hbd, hmin⟩ := segref_list_earliest b L _ hm' hlt
  refine ⟨i, f, l, hd, hbd, ?_⟩
  intro j g m hj hbm
  exact hmin (WalgitData.SegmentRef.mk j g m) hj hbm

theorem segref_replay_choice
    (earliestRefs : Finset WalgitData.SegmentRef → Int → Finset WalgitData.SegmentRef)
    (segmentChoice : Finset WalgitData.SegmentRef → WalgitData.SegmentRef)
    (h_earliest : ∀ (s : Finset WalgitData.SegmentRef) (bound i f l : Int),
      WalgitData.SegmentRef.mk i f l ∈ earliestRefs s bound ↔
        WalgitData.SegmentRef.mk i f l ∈ s ∧ bound < l ∧
          ∀ (x y z : Int), WalgitData.SegmentRef.mk x y z ∈ s → bound < z → l ≤ z)
    (h_choose : ∀ (s : Finset WalgitData.SegmentRef) (x y z : Int), WalgitData.SegmentRef.mk x y z ∈ s →
      WalgitData.SegmentRef.mk (segmentChoice s).sid (segmentChoice s).firstSeq (segmentChoice s).lastSeq ∈ s)
    (s : Finset WalgitData.SegmentRef) (b : Int)
    (hex : ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ s ∧ b < l) :
    WalgitData.SegmentRef.mk (segmentChoice (earliestRefs s b)).sid (segmentChoice (earliestRefs s b)).firstSeq
        (segmentChoice (earliestRefs s b)).lastSeq ∈ s ∧
      b < (segmentChoice (earliestRefs s b)).lastSeq ∧
      ∀ j g m, WalgitData.SegmentRef.mk j g m ∈ s → b < m → (segmentChoice (earliestRefs s b)).lastSeq ≤ m := by
  obtain ⟨x, y, z, hm, hlt⟩ := hex
  obtain ⟨i, f, l, hi, hbl, hmin⟩ := segref_earliest_exists s b x y z hm hlt
  have hin : WalgitData.SegmentRef.mk i f l ∈ earliestRefs s b := (h_earliest s b i f l).mpr ⟨hi, hbl, hmin⟩
  have hc := h_choose _ i f l hin
  exact (h_earliest s b _ _ _).mp hc
end

-- The build's draft invariant
-- Draft invariant for Walgit (v0). Notation in comments:
--   cpSeqM = if mCpNone then 0 else mCpSeq          (manifest checkpoint seq)
--   cpSeqR r = if rmCpNone r then 0 else rmCpSeq r  (replica r's copy)
-- "copy" = replica r's manifest copy (rmHead r, replicaSegmentRefs r, rmCp* r, rmVersion r).

------------------------------------------------------------------------------
-- TypeOK, split into its conjuncts (TypeOK is derived from them below).
------------------------------------------------------------------------------
invariant [tp_seg] ∀ i, segDef i →
      i ≥ 0 ∧ (∀ k, FinMap.has k (segmentEntries i) → k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k)) ∧ (segAk i) ≥ 0
invariant [tp_cp] ∀ s a, checkpointHas checkpoints s a →
      s ≥ 0 ∧ a ≥ 0 ∧ (checkpointSeq checkpoints s a) ≥ 0 ∧
      (∀ k, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0 ∧ isValue (FinMap.lookup (checkpointAt checkpoints s a) k))
invariant [tp_m] (mHead ≥ 0 ∧ (∀ i f l, mSegs i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
     (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)) ∧ mVersion ≥ 0)
invariant [tp_op] ∀ r, rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
        rOperation r = LWrite ∨ rOperation r = LCheckpoint
invariant [tp_state] ∀ r, rState r = LIdle ∨ rState r = LGetManifest ∨ rState r = LReplayWal ∨
        rState r = LClaimSlot ∨ rState r = LCasManifest ∨ rState r = LCheckSlot ∨
        rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
        rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LIllegalState
invariant [tp_rm] ∀ r, rmNone r ∨
        ((rmHead r) ≥ 0 ∧ (∀ i f l, rmSegs r i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
         (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
         (rmVersion r) ≥ 0)
invariant [tp_md] ∀ r k, mdDef r k → k ≥ 0 ∧ isValue (mdVal r k)
invariant [tp_applied] ∀ r, (applied r) ≥ 0
invariant [tp_pv] ∀ r, pvNone r ∨
        ((TSeq.len (pendingValues r)) ≥ 0 ∧ ∀ i, 1 ≤ i ∧ i ≤ (TSeq.len (pendingValues r)) → isValue (TSeq.nth (pendingValues r) i))
invariant [tp_ps] ∀ r, psNone r ∨
        ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
         (∀ k, FinMap.has k (pendingEntries r) → k ≥ 0 ∧ isValue (FinMap.lookup (pendingEntries r) k)) ∧ (psAk r) ≥ 0)
invariant [tp_pcp] ∀ r, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)
invariant [tp_cand] ∀ r, (cand r) ≥ 0
invariant [tp_burned] ∀ r, (burnedLen (burned r)) ≥ 0 ∧
        (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0 ∧ (burnedKey (burned r) k) ≥ 0)
invariant [tp_used] ∀ v, used v → isValue v
invariant [tp_ak] attemptKey ≥ 0
invariant [tp_com] ∀ k, comDef k → k ≥ 0 ∧ isValue (comVal k)

------------------------------------------------------------------------------
-- Replica control state (representation).
------------------------------------------------------------------------------
-- rManifest is None exactly while idle (kills CasManifestCommitNone and the
-- None branch of CommitCheckpoint).
invariant [idle_iff_none] ∀ r, rmNone r ↔ rState r = LIdle
invariant [idle_op] ∀ r, rState r = LIdle → rOperation r = LIdle
invariant [ready_op] ∀ r, rState r = LReady → rOperation r = LReady
invariant [replay_op] ∀ r, rState r = LReplayWal → (rOperation r = LReplicate ∨ rOperation r = LWrite)
invariant [write_op] ∀ r, (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨
    rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments) → rOperation r = LWrite
invariant [cp_op] ∀ r, rState r = LCommitCheckpoint → rOperation r = LCheckpoint
invariant [state_legal] ∀ r, rState r ≠ LIllegalState ∧ rState r ≠ LGetManifest

------------------------------------------------------------------------------
-- Heads, applied sequence numbers and manifest versions (CAS coupling).
------------------------------------------------------------------------------
invariant [applied_le_head] ∀ r, applied r ≤ mHead
invariant [rhead_le_head] ∀ r, ¬ rmNone r → rmHead r ≤ mHead
invariant [rversion_le] ∀ r, ¬ rmNone r → rmVersion r ≤ mVersion
invariant [same_version_head] ∀ r, ¬ rmNone r → rmVersion r = mVersion → rmHead r = mHead
invariant [same_version_refs] ∀ r, ¬ rmNone r → rmVersion r = mVersion → replicaSegmentRefs r = mSegmentRefs
invariant [same_version_cp] ∀ r, ¬ rmNone r → rmVersion r = mVersion →
    (rmCpNone r = mCpNone ∧ rmCpIdSeq r = mCpIdSeq ∧ rmCpIdAk r = mCpIdAk ∧ rmCpSeq r = mCpSeq)
invariant [applied_eq_rhead] ∀ r, (rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LClaimSlot ∨
    rState r = LCheckSlot ∨ rState r = LCasManifest ∨ rState r = LDeleteBurnedSegments) → applied r = rmHead r
invariant [applied_le_rhead] ∀ r, (rState r = LReplayWal ∨ rState r = LDeleteOwnSegment) → applied r ≤ rmHead r

------------------------------------------------------------------------------
-- Committed entries.
------------------------------------------------------------------------------
invariant [com_range] ∀ k, comDef k → 1 ≤ k ∧ k ≤ mHead
invariant [head_com] mHead ≠ 0 → comDef mHead

------------------------------------------------------------------------------
-- The manifest's segment references.
------------------------------------------------------------------------------
invariant [mref_shape] ∀ i f l, mSegs i f l →
    i = f ∧ 1 ≤ f ∧ f ≤ l ∧ l ≤ mHead ∧ (if mCpNone then (0 : Int) else mCpSeq) < f
invariant [mref_alive] ∀ i f l, mSegs i f l → segDef i
invariant [mref_dom] ∀ i f l k, mSegs i f l → (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
invariant [mref_com] ∀ i f l k, mSegs i f l → f ≤ k → k ≤ l →
    comDef k ∧ FinMap.lookup (segmentEntries i) k = comVal k
invariant [mref_disjoint] ∀ i1 f1 l1 i2 f2 l2, mSegs i1 f1 l1 → mSegs i2 f2 l2 → f1 < f2 → l1 < f2
invariant [mref_unique] ∀ i f l l2, mSegs i f l → mSegs i f l2 → l = l2
invariant [mref_cover] ∀ k, comDef k → (if mCpNone then (0 : Int) else mCpSeq) < k →
    ∃ i f l, mSegs i f l ∧ f ≤ k ∧ k ≤ l
invariant [mcp_le_head] (if mCpNone then (0 : Int) else mCpSeq) ≤ mHead
invariant [mhead_ref] (if mCpNone then (0 : Int) else mCpSeq) < mHead → ∃ i f, mSegs i f mHead
-- No manifest reference straddles any replica's applied sequence number.
invariant [mref_no_straddle] ∀ r i f l, mSegs i f l → applied r < l → applied r < f

------------------------------------------------------------------------------
-- Each replica's (possibly stale) manifest copy.
------------------------------------------------------------------------------
invariant [rref_shape] ∀ r i f l, ¬ rmNone r → rmSegs r i f l →
    i = f ∧ 1 ≤ f ∧ f ≤ l ∧ l ≤ rmHead r ∧ (if rmCpNone r then (0 : Int) else rmCpSeq r) < f
invariant [rref_alive] ∀ r i f l, ¬ rmNone r → rmSegs r i f l → segDef i
invariant [rref_dom] ∀ r i f l k, ¬ rmNone r → rmSegs r i f l → (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
invariant [rref_com] ∀ r i f l k, ¬ rmNone r → rmSegs r i f l → f ≤ k → k ≤ l →
    comDef k ∧ FinMap.lookup (segmentEntries i) k = comVal k
invariant [rref_disjoint] ∀ r i1 f1 l1 i2 f2 l2, ¬ rmNone r → rmSegs r i1 f1 l1 → rmSegs r i2 f2 l2 → f1 < f2 → l1 < f2
invariant [rref_unique] ∀ r i f l l2, ¬ rmNone r → rmSegs r i f l → rmSegs r i f l2 → l = l2
invariant [rref_cover] ∀ r k, ¬ rmNone r → comDef k → (if rmCpNone r then (0 : Int) else rmCpSeq r) < k → k ≤ rmHead r →
    ∃ i f l, rmSegs r i f l ∧ f ≤ k ∧ k ≤ l
invariant [rcp_le_head] ∀ r, ¬ rmNone r → (if rmCpNone r then (0 : Int) else rmCpSeq r) ≤ rmHead r
invariant [rhead_ref] ∀ r, ¬ rmNone r → (if rmCpNone r then (0 : Int) else rmCpSeq r) < rmHead r →
    ∃ i f, rmSegs r i f (rmHead r)
-- Every current reference at or below a copy's head is in that copy.
invariant [mref_in_copy] ∀ r i f l, ¬ rmNone r → mSegs i f l → f ≤ rmHead r → rmSegs r i f l
invariant [rref_no_straddle] ∀ r i f l, ¬ rmNone r → rmSegs r i f l → applied r < l → applied r < f
-- ReplayWAL picks the earliest reference after `applied r`: it exists because the
-- copy is a finite set. Single-state, from the model alone (hand proof on Finset).
invariant [rref_earliest] ∀ r, (∃ i f l, rmSegs r i f l ∧ applied r < l) →
    ∃ i f l, rmSegs r i f l ∧ applied r < l ∧ ∀ j g m, rmSegs r j g m → applied r < m → l ≤ m

------------------------------------------------------------------------------
-- Checkpoints.
------------------------------------------------------------------------------
invariant [cp_seq] ∀ s a, checkpointHas checkpoints s a → checkpointSeq checkpoints s a = s
invariant [cp_bounds] ∀ s a, checkpointHas checkpoints s a → 1 ≤ s ∧ s ≤ mHead ∧ comDef s ∧ a < attemptKey
invariant [cp_dom] ∀ s a k, checkpointHas checkpoints s a →
    (FinMap.has k (checkpointAt checkpoints s a) ↔ (comDef k ∧ k ≤ s))
invariant [cp_val] ∀ s a k, checkpointHas checkpoints s a → FinMap.has k (checkpointAt checkpoints s a) →
    FinMap.lookup (checkpointAt checkpoints s a) k = comVal k
invariant [mcp_valid] ¬ mCpNone → checkpointHas checkpoints mCpIdSeq mCpIdAk ∧ mCpSeq = mCpIdSeq
invariant [rcp_valid] ∀ r, ¬ rmNone r → ¬ rmCpNone r →
    checkpointHas checkpoints (rmCpIdSeq r) (rmCpIdAk r) ∧ rmCpSeq r = rmCpIdSeq r
invariant [pcp_valid] ∀ r, rState r = LCommitCheckpoint →
    ¬ pcpNone r ∧ checkpointHas checkpoints (pcpIdSeq r) (pcpIdAk r) ∧ pcpSeq r = pcpIdSeq r ∧
    (if rmCpNone r then (0 : Int) else rmCpSeq r) < pcpSeq r ∧ pcpSeq r ≤ rmHead r
-- The pending checkpoint's sequence number is a reference boundary of the copy.
invariant [pcp_boundary] ∀ r i f l, rState r = LCommitCheckpoint → rmSegs r i f l → f ≤ pcpSeq r → l ≤ pcpSeq r

------------------------------------------------------------------------------
-- A writer's own pending segment.
------------------------------------------------------------------------------
invariant [ps_shape] ∀ r, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
    ¬ psNone r ∧ psId r = psFirst r ∧ 1 ≤ psFirst r ∧ psFirst r ≤ psLast r ∧ psAk r < attemptKey
invariant [ps_dom] ∀ r k, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
    (FinMap.has k (pendingEntries r) ↔ (psFirst r ≤ k ∧ k ≤ psLast r))
invariant [ps_cas] ∀ r, rState r = LCasManifest → psFirst r = cand r
-- While no other segment was committed, the writer's segment is still stored.
invariant [ps_alive] ∀ r, rState r = LCasManifest → applied r = mHead →
    segDef (psId r) ∧ segAk (psId r) = psAk r
invariant [ps_key_unique] ∀ r1 r2, (rState r1 = LCasManifest ∨ rState r1 = LDeleteOwnSegment) →
    (rState r2 = LCasManifest ∨ rState r2 = LDeleteOwnSegment) → psAk r1 = psAk r2 → r1 = r2
invariant [ps_data] ∀ r, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
    segDef (psId r) → segAk (psId r) = psAk r → segmentEntries (psId r) = pendingEntries r
-- A stored own segment is referenced by no manifest copy (so deleting it is safe).
invariant [ps_unref_m] ∀ r f l, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
    segDef (psId r) → segAk (psId r) = psAk r → ¬ mSegs (psId r) f l
invariant [ps_unref_r] ∀ r r2 f l, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
    segDef (psId r) → segAk (psId r) = psAk r → ¬ rmNone r2 → ¬ rmSegs r2 (psId r) f l

------------------------------------------------------------------------------
-- Candidate slots, pending values and burned segments.
------------------------------------------------------------------------------
invariant [cand_claim] ∀ r, (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) → applied r < cand r
invariant [cand_replay_write] ∀ r, rState r = LReplayWal → rOperation r = LWrite → cand r = rmHead r + 1
invariant [pv_write] ∀ r, rOperation r = LWrite →
    (rState r = LReplayWal ∨ rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨
     rState r = LDeleteOwnSegment) →
    ¬ pvNone r ∧ 1 ≤ TSeq.len (pendingValues r)
invariant [burned_empty_else] ∀ r, ¬ (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨
    rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments) → burnedLen (burned r) = 0
invariant [burned_window] ∀ r k, (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) →
    1 ≤ k → k ≤ burnedLen (burned r) → applied r < burnedId (burned r) k ∧ burnedId (burned r) k < cand r
-- After a successful commit, every burned segment is uncommitted garbage below the head.
invariant [burned_del] ∀ r k, rState r = LDeleteBurnedSegments → 1 ≤ k → k ≤ burnedLen (burned r) →
    burnedId (burned r) k < mHead ∧ ¬ comDef (burnedId (burned r) k)
invariant [burned_del_len] ∀ r, rState r = LDeleteBurnedSegments → 1 ≤ burnedLen (burned r)

------------------------------------------------------------------------------
-- Derivations: the safety properties from the clauses above.
------------------------------------------------------------------------------
derive [rref_earliest] from []
derive [TypeOK] from [tp_seg, tp_cp, tp_m, tp_op, tp_state, tp_rm, tp_md, tp_applied, tp_pv, tp_ps, tp_pcp,
  tp_cand, tp_burned, tp_used, tp_ak, tp_com]
derive [ValidReplicas] from [state_legal, ready_op]
derive [ValidManifest] from [mref_shape, mref_disjoint, mcp_le_head, mhead_ref, com_range, head_com]
derive [ValidLogSegments] from [mref_shape, mref_alive, mref_dom]
derive [ManifestRepresentsCommittedState] from [com_range, mref_cover, mref_alive, mref_dom, mref_com,
  mcp_valid, cp_bounds, cp_dom, cp_val]
derive [ConsistentReads] from [ReplicaStateIsCommittedPrefix, com_range]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem StartPublish_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  intro _ _ _ _ _
  exact h_mref_disjoint

@[veil]
theorem StartPublish_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  intro _ _ _ _ _
  exact h_mref_com

@[veil]
theorem StartPublish_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_com]
  intro _ _ _ _ _
  exact h_rref_com

@[veil]
theorem StartPublish_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom]
  intro _ _ _ _ _
  exact h_mref_dom

@[veil]
theorem StartPublish_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  intro _ _ _ _ _
  exact h_rref_disjoint

@[veil]
theorem StartReplica_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplica.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  first | (intro _; exact h_mref_disjoint) | exact h_mref_disjoint | (intro _; simpa using h_mref_disjoint)

@[veil]
theorem StartReplica_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplica.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  first | (intro _; exact h_mref_com) | exact h_mref_com | (intro _; simpa using h_mref_com)

@[veil]
theorem StartReplica_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplica.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom]
  first | (intro _; exact h_mref_dom) | exact h_mref_dom | (intro _; simpa using h_mref_dom)

@[veil]
theorem StartReplica_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplica.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint, rref_disjoint]
  intro _ r' i1 f1 l1 i2 f2 l2 hne h1 h2 hf
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1 h2
    exact h_mref_disjoint i1 f1 l1 i2 f2 l2 h1 h2 hf
  · rw [if_neg h] at h1 h2
    exact h_rref_disjoint r' i1 f1 l1 i2 f2 l2 (hne h) h1 h2 hf

@[veil]
theorem rref_earliest_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub th) →
        (@rref_earliest ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named []
  intro x y z hm hlt
  exact segref_earliest_exists _ _ x y z hm hlt

@[veil]
theorem StartReplicate_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplicate.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  first | (intro _ _; exact h_mref_com) | (intro _; exact h_mref_com) | exact h_mref_com

@[veil]
theorem StartReplicate_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplicate.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  first | (intro _ _; exact h_mref_disjoint) | (intro _; exact h_mref_disjoint) | exact h_mref_disjoint

@[veil]
theorem StartReplicate_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplicate.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, rref_com]
  intro _ _ r' i f l k hne h1 hfk hkl
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_com i f l k h1 hfk hkl
  · rw [if_neg h] at h1
    exact h_rref_com r' i f l k (hne h) h1 hfk hkl

@[veil]
theorem StartReplicate_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplicate.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint, rref_disjoint]
  intro _ _ r' i1 f1 l1 i2 f2 l2 hne h1 h2 hf
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1 h2
    exact h_mref_disjoint i1 f1 l1 i2 f2 l2 h1 h2 hf
  · rw [if_neg h] at h1 h2
    exact h_rref_disjoint r' i1 f1 l1 i2 f2 l2 (hne h) h1 h2 hf

@[veil]
theorem StartReplicate_rref_no_straddle (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartReplicate.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_no_straddle, rref_no_straddle]
  intro _ _ r' i f l hne h1 hal
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_no_straddle r i f l h1 hal
  · rw [if_neg h] at h1
    exact h_rref_no_straddle r' i f l (hne h) h1 hal

@[veil]
theorem ReplayWAL_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  inveil_smgmt

@[veil]
theorem ReplayWAL_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_com]
  inveil_smgmt

@[veil]
theorem ReplayWAL_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  inveil_smgmt

@[veil]
theorem StartPublish_tp_pv (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [StartPublish_dec_0 :
      veil_delta%
        @Walgit.StartPublish._veil_dec_type_0 replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap
          (Finset value) pendingSeq manifestReading rlabel χ (@_root_.Walgit.proof_inst.values value value_dec_eq)
          χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartPublish.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartPublish_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tp_pv ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tp_pv]
  intro _ _ _ hvs hlen r'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hst,_⟩ := has
  by_cases h : r' = r
  · subst h
    right
    simp only [if_true]
    have h3 := hst vs (fun v hv => (hvs v hv).1)
    refine ⟨h3.1, ?_⟩
    intro i h1 h2
    have h4 := h3.2.2.1 i (by unfold inRange; simp; omega)
    exact (hvs _ h4).1
  · have h' : ¬ r = r' := fun e => h e.symm
    simpa [h'] using h_tp_pv r'

@[veil]
theorem CheckSlot_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom]
  intro _ _
  exact h_mref_dom

@[veil]
theorem CheckSlot_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  intro _ _
  exact h_mref_com

@[veil]
theorem CheckSlot_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, rref_com]
  intro _ _ r' i f l k hne h1 hfk hkl
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_com i f l k h1 hfk hkl
  · rw [if_neg h] at h1
    exact h_rref_com r' i f l k (hne h) h1 hfk hkl

@[veil]
theorem CasManifestRefresh_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestRefresh.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  intro _ _ _
  exact h_mref_com

@[veil]
theorem CasManifestRefresh_mref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestRefresh.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  intro _ _ _
  exact h_mref_disjoint

@[veil]
theorem CheckSlot_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint, rref_disjoint]
  intro _ _ r' i1 f1 l1 i2 f2 l2 hne h1 h2 hf
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1 h2
    exact h_mref_disjoint i1 f1 l1 i2 f2 l2 h1 h2 hf
  · rw [if_neg h] at h1 h2
    exact h_rref_disjoint r' i1 f1 l1 i2 f2 l2 (hne h) h1 h2 hf

@[veil]
theorem CheckSlot_rref_no_straddle (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CheckSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_no_straddle, rref_no_straddle]
  intro _ _ r' i f l hne h1 hal
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_no_straddle r i f l h1 hal
  · rw [if_neg h] at h1
    exact h_rref_no_straddle r' i f l (hne h) h1 hal

@[veil]
theorem CasManifestRefresh_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestRefresh.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, rref_com]
  intro _ _ _ r' i f l k hne h1 hfk hkl
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_com i f l k h1 hfk hkl
  · rw [if_neg h] at h1
    exact h_rref_com r' i f l k (hne h) h1 hfk hkl

@[veil]
theorem CasManifestRefresh_rref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestRefresh.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint, rref_disjoint]
  intro _ _ _ r' i1 f1 l1 i2 f2 l2 hne h1 h2 hf
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1 h2
    exact h_mref_disjoint i1 f1 l1 i2 f2 l2 h1 h2 hf
  · rw [if_neg h] at h1 h2
    exact h_rref_disjoint r' i1 f1 l1 i2 f2 l2 (hne h) h1 h2 hf

@[veil]
theorem CasManifestRefresh_rref_no_straddle (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestRefresh.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_no_straddle, rref_no_straddle]
  intro _ _ _ r' i f l hne h1 hal
  by_cases h : r = r'
  · subst h
    simp only [if_true] at h1
    exact h_mref_no_straddle r i f l h1 hal
  · rw [if_neg h] at h1
    exact h_rref_no_straddle r' i f l (hne h) h1 hal

@[veil]
theorem WriteCheckpoint_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com]
  intros
  apply h_mref_com <;> assumption

@[veil]
theorem WriteCheckpoint_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  intros
  apply h_mref_disjoint <;> assumption

@[veil]
theorem WriteCheckpoint_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom]
  intros
  apply h_mref_dom <;> assumption

@[veil]
theorem WriteCheckpoint_mref_no_straddle (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_no_straddle]
  intros
  apply h_mref_no_straddle <;> assumption

@[veil]
theorem WriteCheckpoint_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  intros
  apply h_rref_disjoint <;> assumption

@[veil]
theorem ValidManifest_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub th) →
        (@mref_shape ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
            burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
            (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
            entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
            (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
            (@_root_.Walgit.proof_inst.valueSet_inhabited value)
            (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
            pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
            rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value)
              (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
              pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
              rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@mcp_le_head ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries
                checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@mhead_ref ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                  burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                  (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                  (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries
                  checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                  (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                  (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                  (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                  pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                  rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@com_range ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                    burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                    (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                    (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries
                    checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                    (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                    (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                    (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                    pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                    rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@head_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                      burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                      (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
                      (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments)
                      entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq
                      checkpointMap_inhabited (Finset value)
                      (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                      (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                      (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                      pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited
                      rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@ValidManifest ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                      burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                      (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
                      (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments)
                      entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq
                      checkpointMap_inhabited (Finset value)
                      (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                      (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                      (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                      pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited
                      rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [mref_shape, mref_disjoint, mcp_le_head, mhead_ref, com_range, head_com]
  refine ⟨?_, ⟨h_mcp_le_head, h_mhead_ref⟩, ?_, ?_, ?_⟩
  · intro i1 f1 l1 hm1 i2 f2 l2 hm2 _ h
    exact h_mref_disjoint _ _ _ _ _ _ hm1 hm2 h
  · intro i f l hm
    exact le_trans (h_mref_shape i f l hm).2.2.1 (h_mref_shape i f l hm).2.2.2.1
  · intro x hx
    left
    have hne : st.mHead ≠ 0 := by
      have := h_com_range x hx
      omega
    exact ⟨h_head_com hne, fun y hy => (h_com_range y hy).2⟩
  · intro hall
    by_contra hne
    have h1 := hall st.mHead
    rw [h_head_com hne] at h1
    simp at h1

@[veil]
theorem ValidLogSegments_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub th) →
        (@mref_shape ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
            burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
            (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
            entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
            (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
            (@_root_.Walgit.proof_inst.valueSet_inhabited value)
            (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
            pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
            rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@mref_alive ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value)
              (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
              pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
              rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries
                checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ValidLogSegments ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries
                checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [mref_shape, mref_alive, mref_dom]
  intro hm
  have hd := h_mref_alive i f l hm
  have hfl := (h_mref_shape i f l hm).2.2.1
  have dom := fun k => h_mref_dom i f l k hm
  rw [if_pos hd]
  exact ⟨Or.inl ⟨(dom f).2 ⟨le_refl _, hfl⟩, fun y hy => ((dom y).1 hy).1⟩, Or.inl ⟨(dom l).2 ⟨hfl, le_refl _⟩, fun y hy => ((dom y).1 hy).2⟩⟩

@[veil]
theorem DeleteOwnLogSegment_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOwnLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom, ps_unref_m]
  intro hs
  by_cases hc : st.segDef (st.psId r) = true ∧ st.segAk (st.psId r) = st.psAk r
  · rw [if_pos hc]
    intro i f l k hm
    have hne : st.psId r ≠ i := by
      intro h
      subst h
      exact h_ps_unref_m r f l (Or.inr hs) hc.1 hc.2 hm
    rw [if_neg hne]
    exact h_mref_dom i f l k hm
  · rw [if_neg hc]
    exact h_mref_dom

@[veil]
theorem DeleteOwnLogSegment_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOwnLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, ps_unref_m]
  intro hs
  by_cases hc : st.segDef (st.psId r) = true ∧ st.segAk (st.psId r) = st.psAk r
  · rw [if_pos hc]
    intro i f l k hm hfk hkl
    have hne : st.psId r ≠ i := by
      intro h
      subst h
      exact h_ps_unref_m r f l (Or.inr hs) hc.1 hc.2 hm
    rw [if_neg hne]
    exact h_mref_com i f l k hm hfk hkl
  · rw [if_neg hc]
    exact h_mref_com

@[veil]
theorem DeleteOwnLogSegment_rref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOwnLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  intro _
  exact h_rref_disjoint

@[veil]
theorem DeleteOwnLogSegment_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOwnLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_com, ps_unref_r]
  intro hs
  by_cases hc : st.segDef (st.psId r) = true ∧ st.segAk (st.psId r) = st.psAk r
  · rw [if_pos hc]
    intro r' i f l k hrn hm hfk hkl
    have hne : st.psId r ≠ i := by
      intro h
      subst h
      exact h_ps_unref_r r r' f l (Or.inr hs) hc.1 hc.2 (by simp [hrn]) hm
    rw [if_neg hne]
    exact h_rref_com r' i f l k hrn hm hfk hkl
  · rw [if_neg hc]
    exact h_rref_com

@[veil]
theorem DeleteOneBurnedLogSegment_mref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint]
  intro _
  exact h_mref_disjoint

@[veil]
theorem DeleteOneBurnedLogSegment_rref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  intro _
  exact h_rref_disjoint

@[veil]
theorem DeleteOneBurnedLogSegment_mref_com (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, mref_shape, burned_del, burned_del_len]
  intro hs
  have hnc := (h_burned_del r 1 hs le_rfl (h_burned_del_len r hs)).2
  by_cases hc : st.segDef (th.burnedId (st.burned r) 1) = true ∧ st.segAk (th.burnedId (st.burned r) 1) = th.burnedKey (st.burned r) 1
  · rw [if_pos hc]
    intro i f l k hm hfk hkl
    have hne : th.burnedId (st.burned r) 1 ≠ i := by
      intro h
      subst h
      obtain ⟨h1, _, h3, _⟩ := h_mref_shape _ f l hm
      have h4 := (h_mref_com _ f l f hm le_rfl h3).1
      rw [h1] at hnc
      rw [hnc] at h4
      exact absurd h4 (by simp)
    rw [if_neg hne]
    exact h_mref_com i f l k hm hfk hkl
  · rw [if_neg hc]
    exact h_mref_com

@[veil]
theorem DeleteOneBurnedLogSegment_rref_alive (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_alive ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_alive, rref_shape, rref_com, burned_del, burned_del_len]
  intro hs
  have hnc := (h_burned_del r 1 hs le_rfl (h_burned_del_len r hs)).2
  by_cases hc : st.segDef (th.burnedId (st.burned r) 1) = true ∧ st.segAk (th.burnedId (st.burned r) 1) = th.burnedKey (st.burned r) 1
  · rw [if_pos hc]
    intro r' i f l hrn hm
    have hne : th.burnedId (st.burned r) 1 ≠ i := by
      intro h
      subst h
      obtain ⟨h1, _, h3, _⟩ := h_rref_shape r' _ f l hrn hm
      have h4 := (h_rref_com r' _ f l f hrn hm le_rfl h3).1
      rw [h1] at hnc
      rw [hnc] at h4
      exact absurd h4 (by simp)
    exact ⟨hne, h_rref_alive r' i f l hrn hm⟩
  · rw [if_neg hc]
    exact h_rref_alive

@[veil]
theorem DeleteOneBurnedLogSegment_rref_com (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_shape, rref_com, burned_del, burned_del_len]
  intro hs
  have hnc := (h_burned_del r 1 hs le_rfl (h_burned_del_len r hs)).2
  by_cases hc : st.segDef (th.burnedId (st.burned r) 1) = true ∧ st.segAk (th.burnedId (st.burned r) 1) = th.burnedKey (st.burned r) 1
  · rw [if_pos hc]
    intro r' i f l k hrn hm hfk hkl
    have hne : th.burnedId (st.burned r) 1 ≠ i := by
      intro h
      subst h
      obtain ⟨h1, _, h3, _⟩ := h_rref_shape r' _ f l hrn hm
      have h4 := (h_rref_com r' _ f l f hrn hm le_rfl h3).1
      rw [h1] at hnc
      rw [hnc] at h4
      exact absurd h4 (by simp)
    rw [if_neg hne]
    exact h_rref_com r' i f l k hrn hm hfk hkl
  · rw [if_neg hc]
    exact h_rref_com

@[veil]
theorem DeleteOneBurnedLogSegment_rref_dom (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@DeleteOneBurnedLogSegment.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_dom, rref_shape, rref_com, burned_del, burned_del_len]
  intro hs
  have hnc := (h_burned_del r 1 hs le_rfl (h_burned_del_len r hs)).2
  by_cases hc : st.segDef (th.burnedId (st.burned r) 1) = true ∧ st.segAk (th.burnedId (st.burned r) 1) = th.burnedKey (st.burned r) 1
  · rw [if_pos hc]
    intro r' i f l k hrn hm
    have hne : th.burnedId (st.burned r) 1 ≠ i := by
      intro h
      subst h
      obtain ⟨h1, _, h3, _⟩ := h_rref_shape r' _ f l hrn hm
      have h4 := (h_rref_com r' _ f l f hrn hm le_rfl h3).1
      rw [h1] at hnc
      rw [hnc] at h4
      exact absurd h4 (by simp)
    rw [if_neg hne]
    exact h_rref_dom r' i f l k hrn hm
  · rw [if_neg hc]
    exact h_rref_dom

@[veil]
theorem WriteCheckpoint_pcp_boundary (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [WriteCheckpoint_dec_0 :
      veil_delta%
        @Walgit.WriteCheckpoint._veil_dec_type_0 replica χ value entryMap entries burnedSeq (Finset SegmentRef)
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep
          (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pcp_boundary ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pcp_boundary, rref_disjoint, rref_shape, rref_unique, idle_iff_none]
  clear has
  have hne : (LReady : rlabel) ≠ LIdle := by
    have h := rlabel_Enum.distinct
    simp [distinctN, andN, distinctPairs] at h
    grind
  intro hs hv sq hmd i0 f0 hseg0 hcond
  intro r' i f l hst hmem hf
  by_cases h : r = r'
  · subst h
    simp only [if_true] at hf ⊢
    have hnone : st.rmNone r = false := by
      cases hh : st.rmNone r
      · rfl
      · have := (h_idle_iff_none r).1 hh
        rw [hs] at this
        exact absurd this hne
    obtain ⟨e0, h01, h02, h03, h04⟩ := h_rref_shape r i0 f0 sq hnone hseg0
    obtain ⟨e1, h11, h12, h13, h14⟩ := h_rref_shape r i f l hnone hmem
    rcases lt_trichotomy f f0 with hlt | heq | hgt
    · have := h_rref_disjoint r i f l i0 f0 sq hnone hmem hseg0 hlt
      omega
    · subst heq
      have hi : i = i0 := by omega
      subst hi
      have := h_rref_unique r i f l sq hnone hmem hseg0
      omega
    · have := h_rref_disjoint r i0 f0 sq i f l hnone hseg0 hmem hgt
      omega
  · simp only [if_neg h] at hf ⊢
    exact h_pcp_boundary r' i f l (hst h) hmem hf

@[veil]
theorem ClaimFreeLogSlot_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint]
  intros
  apply h_rref_disjoint <;> assumption

@[veil]
theorem ReplayWAL_pcp_boundary (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pcp_boundary ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pcp_boundary]
  clear has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  split_ifs <;> intro r1 i f l h hm hf <;> apply h_pcp_boundary r1 i f l _ hm hf <;> by_cases hr : r = r1 <;> simp_all

@[veil]
theorem ClaimFreeLogSlot_mref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_dom, mref_alive]
  clear has
  intro hs
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]; exact h_mref_dom
  · rw [if_neg hd]
    intro i f l k hm
    have hne : st.cand r ≠ i := by
      intro e; rw [e] at hd; exact hd (h_mref_alive i f l hm)
    rw [if_neg hne]
    exact h_mref_dom i f l k hm

@[veil]
theorem ClaimFreeLogSlot_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, mref_alive]
  clear has
  intro hs
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]; exact h_mref_com
  · rw [if_neg hd]
    intro i f l k hm h1 h2
    have hne : st.cand r ≠ i := by
      intro e; rw [e] at hd; exact hd (h_mref_alive i f l hm)
    rw [if_neg hne]
    exact h_mref_com i f l k hm h1 h2

@[veil]
theorem ClaimFreeLogSlot_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_com, rref_alive]
  clear has
  intro hs
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]; exact h_rref_com
  · rw [if_neg hd]
    intro r' i f l k hn hm h1 h2
    have hne : st.cand r ≠ i := by
      intro e; rw [e] at hd; exact hd (h_rref_alive r' i f l hn hm)
    rw [if_neg hne]
    exact h_rref_com r' i f l k hn hm h1 h2

@[veil]
theorem CommitCheckpoint_mref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_disjoint, rref_disjoint, idle_iff_none]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hra, _⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hrn : ¬ st.rmNone r = true := by
    intro h
    have h2 := (h_idle_iff_none r).1 h
    rw [hs] at h2
    first | exact absurd h2 (by simp [hd]) | exact absurd h2.symm (by simp [hd]) | (simp_all)
  have hrn' : st.rmNone r = false := by simpa using hrn
  by_cases hv : st.rmVersion r = st.mVersion
  · rw [if_pos hv, if_neg hrn]
    intro i1 f1 l1 i2 f2 l2 h1 h2 hf
    have a1 := (hra _ _ i1 f1 l1).1 h1
    have a2 := (hra _ _ i2 f2 l2).1 h2
    exact h_rref_disjoint r i1 f1 l1 i2 f2 l2 hrn' a1.1 a2.1 hf
  · rw [if_neg hv]
    exact h_mref_disjoint

@[veil]
theorem CommitCheckpoint_mref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_com, rref_com, idle_iff_none]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hra, _⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hrn : ¬ st.rmNone r = true := by
    intro h
    have h2 := (h_idle_iff_none r).1 h
    rw [hs] at h2
    first | exact absurd h2 (by simp [hd]) | exact absurd h2.symm (by simp [hd]) | (simp_all)
  have hrn' : st.rmNone r = false := by simpa using hrn
  by_cases hv : st.rmVersion r = st.mVersion
  · rw [if_pos hv, if_neg hrn]
    intro i f l k h1 hfk hkl
    exact h_rref_com r i f l k hrn' ((hra _ _ i f l).1 h1).1 hfk hkl
  · rw [if_neg hv]
    exact h_mref_com

@[veil]
theorem CommitCheckpoint_rref_disjoint (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint, idle_iff_none]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hra, _⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hrn : ¬ st.rmNone r = true := by
    intro h
    have h2 := (h_idle_iff_none r).1 h
    rw [hs] at h2
    first | exact absurd h2 (by simp [hd]) | exact absurd h2.symm (by simp [hd]) | (simp_all)
  have hrn' : st.rmNone r = false := by simpa using hrn
  by_cases hv : st.rmVersion r = st.mVersion
  · rw [if_pos hv, if_neg hrn]
    intro r' i1 f1 l1 i2 f2 l2 hne h1 h2 hf
    by_cases h : r = r'
    · rw [if_pos h] at h1 h2
      exact h_rref_disjoint r i1 f1 l1 i2 f2 l2 hrn' ((hra _ _ i1 f1 l1).1 h1).1 ((hra _ _ i2 f2 l2).1 h2).1 hf
    · rw [if_neg h] at h1 h2
      exact h_rref_disjoint r' i1 f1 l1 i2 f2 l2 (hne h) h1 h2 hf
  · rw [if_neg hv]
    exact h_rref_disjoint

@[veil]
theorem ClaimFreeLogSlot_ps_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ps_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ps_dom, write_op, pv_write]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hdom,hdata,_⟩ := has
  have hdist := rlabel_Enum.distinct
  simp [distinctN, andN, distinctPairs] at hdist
  have n1 : (LCheckSlot : rlabel) ≠ LCasManifest := by grind
  have n2 : (LCheckSlot : rlabel) ≠ LDeleteOwnSegment := by grind
  intro hs
  have hpv := h_pv_write r (h_write_op r (Or.inl hs)) (Or.inr (Or.inl hs))
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]
    intro r' k hh
    by_cases e : r = r'
    · subst e
      simp only [if_true] at hh
      rcases hh with h | h
      · exact absurd h n1
      · exact absurd h n2
    · simp only [if_neg e] at hh
      exact h_ps_dom r' k hh
  · rw [if_neg hd]
    intro r' k hh
    by_cases e : r = r'
    · subst e
      simp [hpv.1, hdom, inRange]
    · simp only [if_neg e] at hh ⊢
      refine h_ps_dom r' k ?_
      rcases hh with h | h
      · exact Or.inl (h e)
      · exact Or.inr h

@[veil]
theorem CommitCheckpoint_rref_cover (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CommitCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_cover ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_cover, idle_iff_none, pcp_valid, pcp_boundary]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hra, _⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hrn : ¬ st.rmNone r = true := by
    intro h
    have h2 := (h_idle_iff_none r).1 h
    rw [hs] at h2
    first | exact absurd h2 (by simp [hd]) | exact absurd h2.symm (by simp [hd]) | (simp_all)
  have hrn' : st.rmNone r = false := by simpa using hrn
  obtain ⟨hpn, _, _, hlow, hup⟩ := h_pcp_valid r hs
  have hpn' : ¬ st.pcpNone r = true := by simp [hpn]
  by_cases hv : st.rmVersion r = st.mVersion
  · rw [if_pos hv, if_neg hrn]
    intro r1 k hne hk hlt hkh
    by_cases h : r = r1
    · simp only [if_pos h] at hlt ⊢
      rw [if_neg hpn'] at hlt
      rw [← h] at hkh
      obtain ⟨i, f, l, hm, hfk, hkl⟩ := h_rref_cover r k hrn' hk (lt_trans hlow hlt) hkh
      by_cases hf : f ≤ st.pcpSeq r
      · have := h_pcp_boundary r i f l hs hm hf
        omega
      · refine ⟨i, f, l, ?_, hfk, hkl⟩
        exact (hra _ _ i f l).2 ⟨hm, by omega⟩
    · simp only [if_neg h] at hlt ⊢
      exact h_rref_cover r1 k (hne h) hk hlt hkh
  · rw [if_neg hv]
    exact h_rref_cover

@[veil]
theorem ReplayWAL_tp_applied (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tp_applied ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tp_applied, rref_shape, idle_iff_none, rcp_valid, tp_cp]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_earliest, h_choose, -⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hnone : st.rmNone r = false := by
    have h1 := h_idle_iff_none r
    rw [hs] at h1
    have : ¬ (LReplayWal = LIdle) := fun e => hd.2.1 e.symm
    simpa [this] using h1
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_tp_applied
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have h3 := (h_rcp_valid r hnone h2.1).1
    rw [if_pos h3]
    intro r1
    split_ifs with hr
    · exact (h_tp_cp _ _ h3).2.2.1
    · exact h_tp_applied r1
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    intro r1
    split_ifs with hr
    · obtain ⟨hc, -, -⟩ := segref_replay_choice _ _ h_earliest h_choose _ _ h4
      have := h_rref_shape r _ _ _ hnone hc
      omega
    · exact h_tp_applied r1
  · rw [if_neg h4]; exact h_tp_applied

@[veil]
theorem ClaimFreeLogSlot_tp_ps (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tp_ps ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tp_ps, tp_pv, tp_cand, tp_ak, write_op, pv_write]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hdom,hdata,_⟩ := has
  intro hs
  have hpv := h_pv_write r (h_write_op r (Or.inl hs)) (Or.inr (Or.inl hs))
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]
    exact h_tp_ps
  · rw [if_neg hd]
    intro r'
    by_cases e : r = r'
    · subst e
      right
      have hlen := hpv.2
      have hc := h_tp_cand r
      have hak := h_tp_ak
      simp only [if_true, hpv.1, Bool.false_eq_true, if_false]
      refine ⟨hc, hc, by omega, ?_, hak⟩
      intro k hk
      rw [hdom] at hk
      have hk' := hk
      simp [inRange] at hk'
      refine ⟨by omega, ?_⟩
      rw [hdata _ _ _ _ hk]
      rcases h_tp_pv r with h | ⟨_, hall⟩
      · rw [hpv.1] at h
        exact absurd h (by simp)
      · exact hall _ (by omega) (by omega)
    · simp only [if_neg e]
      rcases h_tp_ps r' with h | h
      · exact Or.inl ⟨e, h⟩
      · exact Or.inr h

@[veil]
theorem ReplayWAL_applied_le_rhead (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@applied_le_rhead ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [applied_le_rhead, rref_shape, idle_iff_none, rcp_valid, cp_seq, rcp_le_head]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_earliest, h_choose, -⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hnone : st.rmNone r = false := by
    have h1 := h_idle_iff_none r
    rw [hs] at h1
    have : ¬ (LReplayWal = LIdle) := fun e => hd.2.1 e.symm
    simpa [this] using h1
  clear h_idle_iff_none
  have hpre := h_applied_le_rhead r (Or.inl hs)
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; intro r1 hr1
    by_cases hr : r = r1
    · subst hr; exact hpre
    · simp only [hr, if_false] at hr1; exact h_applied_le_rhead r1 hr1
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have hv := h_rcp_valid r hnone h2.1
    rw [if_pos hv.1]
    intro r1 hr1
    split_ifs with hr
    · subst hr
      rw [h_cp_seq _ _ hv.1, ← hv.2]
      have := h_rcp_le_head r hnone
      simp [h2.1] at this
      exact this
    · exact h_applied_le_rhead r1 hr1
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    intro r1 hr1
    split_ifs with hr
    · subst hr
      obtain ⟨hc, -, -⟩ := segref_replay_choice _ _ h_earliest h_choose _ _ h4
      exact (h_rref_shape r _ _ _ hnone hc).2.2.2.1
    · exact h_applied_le_rhead r1 hr1
  · rw [if_neg h4]
    intro r1 hr1
    by_cases hr : r = r1
    · subst hr; exact hpre
    · simp only [hr, if_false] at hr1; exact h_applied_le_rhead r1 hr1

@[veil]
theorem ClaimFreeLogSlot_tp_seg (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@tp_seg ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [tp_seg, tp_pv, tp_cand, tp_ak, write_op, pv_write]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hdom,hdata,_⟩ := has
  intro hs
  have hpv := h_pv_write r (h_write_op r (Or.inl hs)) (Or.inr (Or.inl hs))
  by_cases hd : st.segDef (st.cand r) = true
  · rw [if_pos hd]
    exact h_tp_seg
  · rw [if_neg hd]
    intro i hi
    by_cases e : st.cand r = i
    · have hlen := hpv.2
      have hc := h_tp_cand r
      have hak := h_tp_ak
      simp only [if_pos e, hpv.1, Bool.false_eq_true, if_false]
      refine ⟨by rw [← e]; exact hc, ?_, hak⟩
      intro k hk
      rw [hdom] at hk
      have hk' := hk
      simp [inRange] at hk'
      refine ⟨by omega, ?_⟩
      rw [hdata _ _ _ _ hk]
      rcases h_tp_pv r with h | ⟨_, hall⟩
      · rw [hpv.1] at h
        exact absurd h (by simp)
      · exact hall _ (by omega) (by omega)
    · simp only [if_neg e]
      exact h_tp_seg i (hi e)

@[veil]
theorem ReplayWAL_rref_no_straddle (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_no_straddle, rref_shape, idle_iff_none, rcp_valid, cp_seq, rref_disjoint, rref_unique]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_earliest, h_choose, -⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hnone : st.rmNone r = false := by
    have h1 := h_idle_iff_none r
    rw [hs] at h1
    have : ¬ (LReplayWal = LIdle) := fun e => hd.2.1 e.symm
    simpa [this] using h1
  clear h_idle_iff_none
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_rref_no_straddle
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have hv := h_rcp_valid r hnone h2.1
    rw [if_pos hv.1]
    intro r1 i f l hn1 hm hl
    split_ifs at hl ⊢ with hr
    · subst hr
      rw [h_cp_seq _ _ hv.1, ← hv.2]
      have := (h_rref_shape r i f l hnone hm).2.2.2.2
      simp [h2.1] at this
      exact this
    · exact h_rref_no_straddle r1 i f l hn1 hm hl
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    intro r1 i f l hn1 hm hl
    split_ifs at hl ⊢ with hr
    · subst hr
      obtain ⟨hc, -, -⟩ := segref_replay_choice _ _ h_earliest h_choose _ _ h4
      have shc := h_rref_shape r _ _ _ hnone hc
      have shm := h_rref_shape r i f l hnone hm
      rcases lt_trichotomy f (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).firstSeq with hf | hf | hf
      · have := h_rref_disjoint r _ _ _ _ _ _ hnone hm hc hf
        omega
      · have hi : i = (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid := by omega
        rw [hi, hf] at hm
        have := h_rref_unique r _ _ _ _ hnone hc hm
        omega
      · exact h_rref_disjoint r _ _ _ _ _ _ hnone hc hm hf
    · exact h_rref_no_straddle r1 i f l hn1 hm hl
  · rw [if_neg h4]; exact h_rref_no_straddle

@[veil]
theorem ReplayWAL_mref_no_straddle (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_no_straddle ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_no_straddle, mref_in_copy, rref_shape, idle_iff_none, rcp_valid, cp_seq, rcp_le_head, rref_disjoint, rref_unique]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_earliest, h_choose, -⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hnone : st.rmNone r = false := by
    have h1 := h_idle_iff_none r
    rw [hs] at h1
    have : ¬ (LReplayWal = LIdle) := fun e => hd.2.1 e.symm
    simpa [this] using h1
  clear h_idle_iff_none
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_mref_no_straddle
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have hv := h_rcp_valid r hnone h2.1
    rw [if_pos hv.1]
    intro r1 i f l hm hl
    split_ifs at hl ⊢ with hr
    · subst hr
      rw [h_cp_seq _ _ hv.1, ← hv.2]
      have hle := h_rcp_le_head r hnone
      simp [h2.1] at hle
      by_cases hfh : f ≤ st.rmHead r
      · have hm' := h_mref_in_copy r i f l hnone hm hfh
        have := (h_rref_shape r i f l hnone hm').2.2.2.2
        simp [h2.1] at this
        exact this
      · omega
    · exact h_mref_no_straddle r1 i f l hm hl
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    intro r1 i f l hm0 hl
    split_ifs at hl ⊢ with hr
    · subst hr
      obtain ⟨hc, -, -⟩ := segref_replay_choice _ _ h_earliest h_choose _ _ h4
      have shc := h_rref_shape r _ _ _ hnone hc
      by_cases hfh : f ≤ st.rmHead r
      · have hm := h_mref_in_copy r i f l hnone hm0 hfh
        have shm := h_rref_shape r i f l hnone hm
        rcases lt_trichotomy f (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).firstSeq with hf | hf | hf
        · have := h_rref_disjoint r _ _ _ _ _ _ hnone hm hc hf
          omega
        · have hi : i = (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid := by omega
          rw [hi, hf] at hm
          have := h_rref_unique r _ _ _ _ hnone hc hm
          omega
        · exact h_rref_disjoint r _ _ _ _ _ _ hnone hc hm hf
      · omega
    · exact h_mref_no_straddle r1 i f l hm0 hl
  · rw [if_neg h4]; exact h_mref_no_straddle

@[veil]
theorem CasManifestCommit_mref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestCommit.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint, rref_shape, applied_eq_rhead, cand_claim, ps_cas]
  intro hs hrn hv i1 f1 l1 i2 f2 l2 h1 h2 hf
  have hae := h_applied_eq_rhead r (by simp [hs])
  have hcc := h_cand_claim r (by simp [hs])
  have hpc := h_ps_cas r hs
  have hfirst : st.rmHead r < st.psFirst r := by
    rw [hpc]
    exact lt_of_eq_of_lt hae.symm hcc
  have sh : ∀ i f l, ({ sid := i, firstSeq := f, lastSeq := l } : SegmentRef) ∈ st.replicaSegmentRefs r → f ≤ l ∧ l ≤ st.rmHead r := by
    intro i f l h
    obtain ⟨_, _, h3, h4, _⟩ := h_rref_shape r i f l hrn h
    exact ⟨h3, h4⟩
  clear hae hcc hpc
  rcases h1 with ⟨_, e1, e1'⟩ | h1 <;> rcases h2 with ⟨_, e2, e2'⟩ | h2
  · omega
  · have := sh i2 f2 l2 h2
    rw [e1] at hf
    exact absurd (lt_trans hfirst (lt_of_lt_of_le hf (le_trans this.1 this.2))) (lt_irrefl _)
  · have := sh i1 f1 l1 h1
    rw [e2]
    exact lt_of_le_of_lt this.2 hfirst
  · exact h_rref_disjoint r i1 f1 l1 i2 f2 l2 hrn h1 h2 hf

@[veil]
theorem CasManifestCommit_mref_in_copy (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestCommit.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@mref_in_copy ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [mref_in_copy, same_version_head, same_version_refs, rhead_le_head, applied_eq_rhead, cand_claim, ps_cas]
  intro hs hrn hv r1 i f l hrn1 hm hle
  have hae := h_applied_eq_rhead r (by simp [hs])
  have hcc := h_cand_claim r (by simp [hs])
  have hpc := h_ps_cas r hs
  have hfirst : st.rmHead r < st.psFirst r := by
    rw [hpc]
    exact lt_of_eq_of_lt hae.symm hcc
  clear hae hcc hpc
  by_cases h : r = r1
  · rw [if_pos h]
    simp only [Finset.mem_insert, SegmentRef.mk.injEq]
    exact hm
  · rw [if_neg h] at hle ⊢
    rcases hm with ⟨hi, hf', hl⟩ | hm
    · exfalso
      have h3 := h_rhead_le_head r1 hrn1
      have h4 := h_same_version_head r hrn hv
      rw [hf'] at hle
      exact absurd hfirst (not_lt.2 (le_trans hle (le_trans h3 h4.symm.le)))
    · rw [h_same_version_refs r hrn hv] at hm
      exact h_mref_in_copy r1 i f l hrn1 hm hle

@[veil]
theorem CasManifestCommit_rref_disjoint (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestCommit.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_disjoint, rref_shape, applied_eq_rhead, cand_claim, ps_cas]
  intro hs hrn hv r1 i1 f1 l1 i2 f2 l2 hrn1 h1 h2 hf
  have hae := h_applied_eq_rhead r (by simp [hs])
  have hcc := h_cand_claim r (by simp [hs])
  have hpc := h_ps_cas r hs
  have hfirst : st.rmHead r < st.psFirst r := by
    rw [hpc]
    exact lt_of_eq_of_lt hae.symm hcc
  have sh : ∀ i f l, ({ sid := i, firstSeq := f, lastSeq := l } : SegmentRef) ∈ st.replicaSegmentRefs r → f ≤ l ∧ l ≤ st.rmHead r := by
    intro i f l h
    obtain ⟨_, _, h3, h4, _⟩ := h_rref_shape r i f l hrn h
    exact ⟨h3, h4⟩
  clear hae hcc hpc
  by_cases h : r = r1
  · rw [if_pos h] at h1 h2
    simp only [Finset.mem_insert, SegmentRef.mk.injEq] at h1 h2
    rcases h1 with ⟨_, e1, e1'⟩ | h1 <;> rcases h2 with ⟨_, e2, e2'⟩ | h2
    · omega
    · have := sh i2 f2 l2 h2
      rw [e1] at hf
      exact absurd (lt_trans hfirst (lt_of_lt_of_le hf (le_trans this.1 this.2))) (lt_irrefl _)
    · have := sh i1 f1 l1 h1
      rw [e2]
      exact lt_of_le_of_lt this.2 hfirst
    · exact h_rref_disjoint r i1 f1 l1 i2 f2 l2 hrn h1 h2 hf
  · rw [if_neg h] at h1 h2
    exact h_rref_disjoint r1 i1 f1 l1 i2 f2 l2 hrn1 h1 h2 hf

@[veil]
theorem ReplayWAL_ReplicaStateIsCommittedPrefix (ρ : Type) (σ : Type) (replica : Type)
    [replica_dec_eq : DecidableEq.{1} replica] [replica_inhabited : Inhabited.{1} replica] (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (burnedSeq : Type)
    [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq] [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type)
    [entryMap_dec_eq : DecidableEq.{1} entryMap] [entryMap_inhabited : Inhabited.{1} entryMap]
    [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ]
    [ReplayWAL_dec_0 :
      veil_delta%
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments)
          value burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ReplicaStateIsCommittedPrefix ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ReplicaStateIsCommittedPrefix, idle_iff_none, rcp_valid, cp_seq, cp_dom, cp_val, rref_shape, rref_alive, rref_dom, rref_com, rref_disjoint, rref_cover, rref_no_straddle, tp_applied]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_cdom, h_cleft, h_cright, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_earliest, h_choose, -⟩ := has
  have hd := rlabel_EnumClass.distinct (self := rlabel_Enum)
  simp [distinctN, distinctPairs, andN] at hd
  intro hs
  have hnone : st.rmNone r = false := by
    have h1 := h_idle_iff_none r
    rw [hs] at h1
    have : ¬ (LReplayWal = LIdle) := fun e => hd.2.1 e.symm
    simpa [this] using h1
  clear h_idle_iff_none hd
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_ReplicaStateIsCommittedPrefix
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have hv := h_rcp_valid r hnone h2.1
    rw [if_pos hv.1]
    intro r1
    by_cases hr : r = r1
    swap
    · simp only [hr, if_false]; exact h_ReplicaStateIsCommittedPrefix r1
    subst hr
    simp only [eq_self_iff_true, if_true]
    rw [h_cp_seq _ _ hv.1]
    refine ⟨fun k hk => ((h_cp_dom _ _ k hv.1).mp hk).1, fun k hk => h_cp_val _ _ k hv.1 hk, fun k hk => ?_⟩
    by_cases hks : k ≤ st.rmCpIdSeq r
    · right
      have hh := (h_cp_dom _ _ k hv.1).mpr ⟨hk, hks⟩
      exact ⟨hks, hh, h_cp_val _ _ k hv.1 hh⟩
    · left
      refine ⟨by omega, ?_⟩
      rw [Bool.eq_false_iff]
      intro hh
      exact hks ((h_cp_dom _ _ k hv.1).mp hh).2
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    obtain ⟨hc, hlt, hmin⟩ := segref_replay_choice _ _ h_earliest h_choose _ _ h4
    generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = C at hc hlt hmin ⊢
    obtain ⟨ci, cf, cl⟩ := C
    dsimp only at hc hlt hmin ⊢
    rw [if_pos (h_rref_alive r _ _ _ hnone hc)]
    intro r1
    by_cases hr : r = r1
    swap
    · simp only [hr, if_false]; exact h_ReplicaStateIsCommittedPrefix r1
    subst hr
    simp only [eq_self_iff_true, if_true]
    obtain ⟨P1, P2, P3⟩ := h_ReplicaStateIsCommittedPrefix r
    obtain ⟨-, hc1, hc2, hc3, -⟩ := h_rref_shape r _ _ _ hnone hc
    have hfa := h_rref_no_straddle r _ _ _ hnone hc hlt
    have hE := fun k => h_rref_dom r _ _ _ k hnone hc
    have hMle : ∀ k, FinMap.has k (st.machineEntries r) = true → k ≤ st.applied r := by
      intro k hk
      rcases P3 k (P1 k hk) with ⟨_, h⟩ | ⟨h, _⟩
      · rw [hk] at h; exact absurd h (by decide)
      · exact h
    have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries ci) = false := by
      intro x hx
      rw [Bool.eq_false_iff]
      intro hx2
      have := (hE x).mp hx2
      have := hMle x hx
      omega
    have hdom := fun k => h_cdom _ _ k hdisj
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rcases (hdom k).mp hk with h | h
      · exact P1 k h
      · have := (hE k).mp h
        exact (h_rref_com r _ _ _ k hnone hc this.1 this.2).1
    · rcases (hdom k).mp hk with h | h
      · rw [h_cleft _ _ k hdisj h]; exact P2 k h
      · rw [h_cright _ _ k hdisj h]
        have := (hE k).mp h
        exact (h_rref_com r _ _ _ k hnone hc this.1 this.2).2
    · by_cases hka : k ≤ st.applied r
      · rcases P3 k hk with ⟨h, _⟩ | ⟨_, hm, hv⟩
        · omega
        · right
          refine ⟨by omega, (hdom k).mpr (Or.inl hm), ?_⟩
          rw [h_cleft _ _ k hdisj hm]; exact hv
      by_cases hkf : k < cf
      · exfalso
        have hcp : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          by_cases hcn : st.rmCpNone r = true
          · rw [if_pos hcn]; exact h_tp_applied r
          · rw [if_neg hcn]
            have hcn' : st.rmCpNone r = false := by simpa using hcn
            exact Int.not_lt.mp (fun hlt' => h2 ⟨hcn', hlt'⟩)
        have hka' : st.applied r < k := Int.not_le.mp hka
        obtain ⟨i', f', l', hm', hf', hl'⟩ := h_rref_cover r k hnone hk (Int.lt_of_le_of_lt hcp hka') (by omega)
        have h5 := hmin _ _ _ hm' (by omega)
        have h6 := h_rref_disjoint r _ _ _ _ _ _ hnone hm' hc (by omega)
        omega
      by_cases hkl : k ≤ cl
      · right
        have hkE : FinMap.has k (st.segmentEntries ci) = true := (hE k).mpr ⟨by omega, hkl⟩
        refine ⟨hkl, (hdom k).mpr (Or.inr hkE), ?_⟩
        rw [h_cright _ _ k hdisj hkE]
        exact (h_rref_com r _ _ _ k hnone hc (by omega) hkl).2
      · left
        refine ⟨by omega, ?_⟩
        rw [Bool.eq_false_iff]
        intro hh
        rcases (hdom k).mp hh with h | h
        · have := hMle k h; omega
        · have := (hE k).mp h; omega
  · rw [if_neg h4]; exact h_ReplicaStateIsCommittedPrefix

@[veil]
theorem CasManifestCommit_rref_dom (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestCommit.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_dom, same_version_head, applied_eq_rhead, ps_alive, ps_data, ps_dom]
  intro hs hrn hv r1 i f l k hrn1 hm
  have hae := h_applied_eq_rhead r (by simp [hs])
  have hsvh := h_same_version_head r hrn hv
  by_cases h : r = r1
  · rw [if_pos h] at hm
    simp only [Finset.mem_insert, SegmentRef.mk.injEq] at hm
    rcases hm with ⟨hi, hf', hl'⟩ | hm
    · obtain ⟨hd1, hd2⟩ := h_ps_alive r hs (hae.trans hsvh)
      have hdata := h_ps_data r (Or.inl hs) hd1 hd2
      rw [hi, hf', hl', hdata]
      exact h_ps_dom r k (Or.inl hs)
    · exact h_rref_dom r i f l k hrn hm
  · rw [if_neg h] at hm
    exact h_rref_dom r1 i f l k hrn1 hm

@[veil]
theorem CasManifestCommit_rref_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
    [replica_inhabited : Inhabited.{1} replica] (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (burnedSeq : Type) [burnedSeq_dec_eq : DecidableEq.{1} burnedSeq]
    [burnedSeq_inhabited : Inhabited.{1} burnedSeq] (entryMap : Type) [entryMap_dec_eq : DecidableEq.{1} entryMap]
    [entryMap_inhabited : Inhabited.{1} entryMap] [entries : TLA.FinMap Int value entryMap] (checkpointMap : Type)
    [checkpointMap_dec_eq : DecidableEq.{1} checkpointMap] [checkpointMap_inhabited : Inhabited.{1} checkpointMap]
    (pendingSeq : Type) [pendingSeq_dec_eq : DecidableEq.{1} pendingSeq]
    [pendingSeq_inhabited : Inhabited.{1} pendingSeq] [pending : TLA.TSeq value pendingSeq] (manifestReading : Type)
    [manifestReading_dec_eq : DecidableEq.{1} manifestReading]
    [manifestReading_inhabited : Inhabited.{1} manifestReading] (rlabel : Type) [rlabel_dec_eq : DecidableEq.{1} rlabel]
    [rlabel_inhabited : Inhabited.{1} rlabel] [rlabel_Enum : @rlabel_EnumClass rlabel] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (State.Label.toCodomain replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value)
            pendingSeq manifestReading rlabel __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory replica value burnedSeq (Finset SegmentRef) entryMap checkpointMap (Finset value) pendingSeq
          manifestReading rlabel)
        ρ] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CasManifestCommit.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
          burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
          (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
          (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
          checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rref_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rref_com, com_range, same_version_head, applied_eq_rhead, cand_claim, ps_cas, ps_alive, ps_data, ps_dom]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc18, hc19, hc20, _⟩ := has
  intro hs hrn hv r1 i f l k hrn1 hm hfk hkl
  have hae := h_applied_eq_rhead r (by simp [hs])
  have hcc := h_cand_claim r (by simp [hs])
  have hpc := h_ps_cas r hs
  have hsvh := h_same_version_head r hrn hv
  have hfirst : st.rmHead r < st.psFirst r := by
    rw [hpc]
    exact lt_of_eq_of_lt hae.symm hcc
  have hmh : st.mHead < st.psFirst r := by
    rw [← hsvh]
    exact hfirst
  have hdisj : ∀ x, FinMap.has x st.committedEntries = true → FinMap.has x (st.pendingEntries r) = false := by
    intro x hx
    have hxle := (h_com_range x hx).2
    by_contra hne
    have hp : FinMap.has x (st.pendingEntries r) = true := by simpa using hne
    have := (h_ps_dom r x (Or.inl hs)).1 hp
    exact absurd hmh (not_lt.2 (le_trans this.1 hxle))
  have old : ∀ r2 i f l k, st.rmNone r2 = false → ({ sid := i, firstSeq := f, lastSeq := l } : SegmentRef) ∈ st.replicaSegmentRefs r2 → f ≤ k → k ≤ l →
      FinMap.has k (th.entriesConcat st.committedEntries (st.pendingEntries r)) = true ∧
        FinMap.lookup (st.segmentEntries i) k = FinMap.lookup (th.entriesConcat st.committedEntries (st.pendingEntries r)) k := by
    intro r2 i f l k hr2 hm hfk hkl
    obtain ⟨hc, hl⟩ := h_rref_com r2 i f l k hr2 hm hfk hkl
    exact ⟨(hc18 _ _ k hdisj).2 (Or.inl hc), by rw [hl, hc19 _ _ k hdisj hc]⟩
  by_cases h : r = r1
  · rw [if_pos h] at hm
    simp only [Finset.mem_insert, SegmentRef.mk.injEq] at hm
    rcases hm with ⟨hi, hf', hl'⟩ | hm
    · obtain ⟨hd1, hd2⟩ := h_ps_alive r hs (hae.trans hsvh)
      have hdata := h_ps_data r (Or.inl hs) hd1 hd2
      have hdom := (h_ps_dom r k (Or.inl hs)).2 ⟨by rw [← hf']; exact hfk, by rw [← hl']; exact hkl⟩
      refine ⟨(hc18 _ _ k hdisj).2 (Or.inr hdom), ?_⟩
      rw [hi, hdata, hc20 _ _ k hdisj hdom]
    · exact old r i f l k hrn hm hfk hkl
  · rw [if_neg h] at hm
    exact old r1 i f l k hrn1 hm hfk hkl
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/walgit-wal-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Walgit
