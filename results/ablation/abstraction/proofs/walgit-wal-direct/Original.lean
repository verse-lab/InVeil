import VeilRefinement.Frontend
import VeilRefinement.TLA.FinsetV1.FinSet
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

-- Baseline invariant clauses for Walgit (direct inference).
-- Notation in comments: cpS = (if mCpNone then 0 else mCpSeq), cpS_r likewise for a
-- replica's manifest view (rm*). "Live" pending replica: LCasManifest with applied r = mHead.

-- ===================== replica local state machine (representation) =====================
-- A None manifest view only in LIdle: the None branches of CommitCheckpoint and
-- CasManifestCommitNone are unreachable.
-- components: local
invariant [none_idle] ∀ r : replica, rmNone r → rState r = LIdle
-- components: local
invariant [idle_applied] ∀ r : replica, rState r = LIdle → applied r = 0
-- CompleteReplay goes to IllegalState unless the operation is Write or Replicate.
-- components: local
invariant [replay_op] ∀ r : replica, rState r = LReplayWal → rOperation r = LWrite ∨ rOperation r = LReplicate
-- components: local
invariant [write_op] ∀ r : replica,
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) →
  rOperation r = LWrite
-- ClaimFreeLogSlot builds the segment from the pending value sequence.
-- components: local
invariant [write_pv] ∀ r : replica,
  ((rState r = LReplayWal ∧ rOperation r = LWrite) ∨ rState r = LClaimSlot ∨ rState r = LCheckSlot ∨
    rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) → ¬ pvNone r
-- components: local
invariant [write_pv_len] ∀ r : replica,
  ((rState r = LReplayWal ∧ rOperation r = LWrite) ∨ rState r = LClaimSlot ∨ rState r = LCheckSlot ∨
    rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) → (1 : Int) ≤ TSeq.len (pendingValues r)
-- components: local
invariant [ready_applied] ∀ r : replica,
  (rState r = LReady ∨ rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨
    rState r = LDeleteBurnedSegments ∨ rState r = LCommitCheckpoint) → applied r = rmHead r
-- CheckSlot's arm-less CASE (chaos) needs cand r > mHead when applied r = mHead.
-- components: local
invariant [cand_gt] ∀ r : replica,
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ (rState r = LReplayWal ∧ rOperation r = LWrite)) →
  rmHead r < cand r

-- ===================== heads and versions =====================
-- components: heads
invariant [applied_le_mHead] ∀ r : replica, applied r ≤ mHead
-- components: heads
invariant [applied_le_rmHead] ∀ r : replica, ¬ rmNone r → applied r ≤ rmHead r
-- components: heads
invariant [rmHead_le_mHead] ∀ r : replica, ¬ rmNone r → rmHead r ≤ mHead
-- components: heads
invariant [rmVersion_le] ∀ r : replica, ¬ rmNone r → rmVersion r ≤ mVersion
-- A version names one manifest: a view with the current version is the current manifest.
-- components: heads
invariant [cur_head] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion → rmHead r = mHead
-- components: heads
invariant [cur_refs] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion → replicaSegmentRefs r = mSegmentRefs
-- components: heads
invariant [cur_cpNone] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion → (rmCpNone r ↔ mCpNone)
-- components: heads
invariant [cur_cpSeq] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion → rmCpSeq r = mCpSeq

-- ===================== committed entries =====================
-- components: committed
invariant [com_pos] ∀ k : Int, comDef k → (0 : Int) < k
-- components: committed
invariant [com_le_head] ∀ k : Int, comDef k → k ≤ mHead
-- components: committed
invariant [com_head] (0 : Int) < mHead → comDef mHead

-- ===================== checkpoints =====================
-- Every stored checkpoint is the committed prefix up to its own sequence number.
-- components: checkpoint
invariant [cp_seq] ∀ s a : Int, checkpointHas checkpoints s a → checkpointSeq checkpoints s a = s
-- components: checkpoint
invariant [cp_dom] ∀ s a k : Int, checkpointHas checkpoints s a →
  (FinMap.has k (checkpointAt checkpoints s a) ↔ (comDef k ∧ k ≤ s))
-- components: checkpoint
invariant [cp_val] ∀ s a k : Int, checkpointHas checkpoints s a →
  FinMap.has k (checkpointAt checkpoints s a) → FinMap.lookup (checkpointAt checkpoints s a) k = comVal k
-- components: checkpoint
invariant [cp_com] ∀ s a : Int, checkpointHas checkpoints s a → comDef s
-- WriteCheckpoint's key is fresh, so the put always happens.
-- components: checkpoint
invariant [cp_ak] ∀ s a : Int, checkpointHas checkpoints s a → a < attemptKey
-- components: checkpoint
invariant [mcp_has] ¬ mCpNone → checkpointHas checkpoints mCpIdSeq mCpIdAk
-- components: checkpoint
invariant [mcp_idseq] ¬ mCpNone → mCpIdSeq = mCpSeq
-- components: checkpoint
invariant [rcp_has] ∀ r : replica, ¬ rmNone r → ¬ rmCpNone r → checkpointHas checkpoints (rmCpIdSeq r) (rmCpIdAk r)
-- components: checkpoint
invariant [rcp_idseq] ∀ r : replica, ¬ rmNone r → ¬ rmCpNone r → rmCpIdSeq r = rmCpSeq r
-- components: checkpoint
invariant [pcp_some] ∀ r : replica, rState r = LCommitCheckpoint → ¬ pcpNone r
-- components: checkpoint
invariant [pcp_has] ∀ r : replica, rState r = LCommitCheckpoint → checkpointHas checkpoints (pcpIdSeq r) (pcpIdAk r)
-- components: checkpoint
invariant [pcp_idseq] ∀ r : replica, rState r = LCommitCheckpoint → pcpIdSeq r = pcpSeq r
-- components: checkpoint
invariant [pcp_gt] ∀ r : replica, rState r = LCommitCheckpoint → ¬ rmCpNone r → rmCpSeq r < pcpSeq r
-- The pending checkpoint ends a segment of the view (WriteCheckpoint's guard).
-- components: checkpoint, view
invariant [pcp_seg] ∀ r : replica, rState r = LCommitCheckpoint → ∃ i f : Int, rmSegs r i f (pcpSeq r)
-- So no view segment straddles it: CommitCheckpoint's refsAfter keeps every segment above it
-- (CommitCheckpoint mcov/rcov/rhead_seg ran out of resources on the disjointness argument).
-- components: checkpoint, view
invariant [pcp_cut] ∀ (r : replica) (i f l : Int), rState r = LCommitCheckpoint → rmSegs r i f l →
  l ≤ pcpSeq r ∨ pcpSeq r < f

-- ===================== helper definitions =====================
-- `inRange` is opaque to the solver; its defining equation, true in every state (derived from no clause).
-- components: defs
invariant [inRange_def] ∀ lo hi k : Int, inRange lo hi k = true ↔ (lo ≤ k ∧ k ≤ hi)

-- ===================== manifest segments =====================
-- components: mseg
invariant [mseg_id] ∀ i f l : Int, mSegs i f l → i = f
-- components: mseg
invariant [mseg_le] ∀ i f l : Int, mSegs i f l → f ≤ l
-- components: mseg
invariant [mseg_head] ∀ i f l : Int, mSegs i f l → l ≤ mHead
-- components: mseg
invariant [mseg_pos] ∀ i f l : Int, mSegs i f l → (0 : Int) < f
-- components: mseg
invariant [mseg_cp] ∀ i f l : Int, ¬ mCpNone → mSegs i f l → mCpSeq < f
-- A manifest segment is stored, spans exactly f..l and holds committed entries.
-- components: mseg, storage
invariant [mseg_def] ∀ i f l : Int, mSegs i f l → segDef i
-- components: mseg, storage
invariant [mseg_dom] ∀ i f l k : Int, mSegs i f l → (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
-- components: mseg, storage
invariant [mseg_com] ∀ i f l k : Int, mSegs i f l → FinMap.has k (segmentEntries i) → comDef k
-- components: mseg, storage
invariant [mseg_val] ∀ i f l k : Int, mSegs i f l → FinMap.has k (segmentEntries i) →
  FinMap.lookup (segmentEntries i) k = comVal k
-- components: mseg
invariant [mseg_disjoint] ∀ i1 f1 l1 i2 f2 l2 : Int, mSegs i1 f1 l1 → mSegs i2 f2 l2 → i1 ≠ i2 → f1 < f2 → l1 < f2
-- components: mseg
invariant [mcp_le_head] ¬ mCpNone → mCpSeq ≤ mHead
-- components: mseg
invariant [mhead_seg] (if mCpNone then (0 : Int) else mCpSeq) < mHead → ∃ i f : Int, mSegs i f mHead
-- components: mseg
invariant [mcov] ∀ k : Int, comDef k → (if mCpNone then (0 : Int) else mCpSeq) < k →
  ∃ i f l : Int, mSegs i f l ∧ f ≤ k ∧ k ≤ l

-- ===================== a replica's manifest view (an earlier manifest) =====================
-- components: view
invariant [rseg_id] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → i = f
-- components: view
invariant [rseg_le] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → f ≤ l
-- components: view
invariant [rseg_head] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → l ≤ rmHead r
-- components: view
invariant [rseg_pos] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → (0 : Int) < f
-- components: view
invariant [rseg_cp] ∀ (r : replica) (i f l : Int), ¬ rmNone r → ¬ rmCpNone r → rmSegs r i f l → rmCpSeq r < f
-- Segments of any view were committed and are never deleted.
-- components: view, storage
invariant [rseg_def] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → segDef i
-- components: view, storage
invariant [rseg_dom] ∀ (r : replica) (i f l k : Int), ¬ rmNone r → rmSegs r i f l →
  (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
-- components: view, storage
invariant [rseg_com] ∀ (r : replica) (i f l k : Int), ¬ rmNone r → rmSegs r i f l →
  FinMap.has k (segmentEntries i) → comDef k
-- components: view, storage
invariant [rseg_val] ∀ (r : replica) (i f l k : Int), ¬ rmNone r → rmSegs r i f l →
  FinMap.has k (segmentEntries i) → FinMap.lookup (segmentEntries i) k = comVal k
-- components: view
invariant [rseg_disjoint] ∀ (r : replica) (i1 f1 l1 i2 f2 l2 : Int), ¬ rmNone r →
  rmSegs r i1 f1 l1 → rmSegs r i2 f2 l2 → i1 ≠ i2 → f1 < f2 → l1 < f2
-- components: view
invariant [rcp_le_head] ∀ r : replica, ¬ rmNone r → ¬ rmCpNone r → rmCpSeq r ≤ rmHead r
-- ReplayWAL's IllegalState arm: a segment ends at the view's head above its checkpoint.
-- components: view
invariant [rhead_seg] ∀ r : replica, ¬ rmNone r → (if rmCpNone r then (0 : Int) else rmCpSeq r) < rmHead r →
  ∃ i f : Int, rmSegs r i f (rmHead r)
-- components: view
invariant [rcov] ∀ (r : replica) (k : Int), ¬ rmNone r → comDef k →
  (if rmCpNone r then (0 : Int) else rmCpSeq r) < k → k ≤ rmHead r →
  ∃ i f l : Int, rmSegs r i f l ∧ f ≤ k ∧ k ≤ l
-- The applied position is a segment boundary of the view (ReplayWAL concatenates whole segments).
-- components: view
invariant [rseg_applied] ∀ (r : replica) (i f l : Int), ¬ rmNone r → rmSegs r i f l → l ≤ applied r ∨ applied r < f
-- Current manifest segments are in every view or newer than it.
-- components: view, mseg
invariant [mseg_in_view] ∀ (r : replica) (i f l : Int), ¬ rmNone r → mSegs i f l → rmSegs r i f l ∨ rmHead r < f
-- A finite view has an earliest segment past any position (Finset minimum); derived from no clause.
-- components: view
invariant [earliest] ∀ r : replica, (∃ i f l : Int, rmSegs r i f l ∧ applied r < l) →
  ∃ i f l : Int, rmSegs r i f l ∧ applied r < l ∧ ∀ j g m : Int, rmSegs r j g m → applied r < m → l ≤ m

-- ===================== pending segment of a writer =====================
-- components: pending
invariant [cas_ps_some] ∀ r : replica, rState r = LCasManifest → ¬ psNone r
-- components: pending
invariant [cas_psid] ∀ r : replica, rState r = LCasManifest → psId r = psFirst r
-- components: pending
invariant [cas_ps_le] ∀ r : replica, rState r = LCasManifest → psFirst r ≤ psLast r
-- components: pending
invariant [cas_ps_gt] ∀ r : replica, rState r = LCasManifest → rmHead r < psFirst r
-- components: pending
invariant [cas_ps_dom] ∀ (r : replica) (k : Int), rState r = LCasManifest →
  (FinMap.has k (pendingEntries r) ↔ (psFirst r ≤ k ∧ k ≤ psLast r))
-- A writer that can still commit finds its own segment intact.
-- components: pending, storage
invariant [cas_seg_def] ∀ r : replica, rState r = LCasManifest → applied r = mHead → segDef (psId r)
-- components: pending, storage
invariant [cas_seg_ak] ∀ r : replica, rState r = LCasManifest → applied r = mHead → segAk (psId r) = psAk r
-- components: pending, storage
invariant [cas_seg_entries] ∀ r : replica, rState r = LCasManifest → applied r = mHead →
  segmentEntries (psId r) = pendingEntries r
-- Attempt keys are fresh, so a writer's segment is identified by its key.
-- components: pending
invariant [psak_unique] ∀ r1 r2 : replica, r1 ≠ r2 →
  (rState r1 = LCasManifest ∨ rState r1 = LDeleteOwnSegment) →
  (rState r2 = LCasManifest ∨ rState r2 = LDeleteOwnSegment) → psAk r1 ≠ psAk r2
-- components: pending
invariant [psak_lt] ∀ r : replica, (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment) → psAk r < attemptKey
-- components: pending, storage
invariant [segak_lt] ∀ i : Int, segDef i → segAk i < attemptKey
-- DeleteOwnLogSegment never deletes a committed segment.
-- components: pending, storage, mseg
invariant [own_not_mseg] ∀ (b : replica) (f l : Int), (rState b = LCasManifest ∨ rState b = LDeleteOwnSegment) →
  segDef (psId b) → segAk (psId b) = psAk b → ¬ mSegs (psId b) f l
-- components: pending, storage, view
invariant [own_not_rseg] ∀ (b r : replica) (f l : Int), (rState b = LCasManifest ∨ rState b = LDeleteOwnSegment) →
  segDef (psId b) → segAk (psId b) = psAk b → ¬ rmNone r → ¬ rmSegs r (psId b) f l

-- ===================== burned segments =====================
-- components: burned
invariant [burned_none] ∀ r : replica,
  (rState r = LIdle ∨ rState r = LReady ∨ rState r = LReplayWal ∨ rState r = LCommitCheckpoint) →
  burnedLen (burned r) = 0
-- components: burned
invariant [delburned_len] ∀ r : replica, rState r = LDeleteBurnedSegments → (1 : Int) ≤ burnedLen (burned r)
-- Slots burned since the last refresh lie above the head while no commit happened.
-- components: burned
invariant [burned_gt_head] ∀ (r : replica) (k : Int),
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) → applied r = mHead →
  (1 : Int) ≤ k → k ≤ burnedLen (burned r) → mHead < burnedId (burned r) k
-- components: burned
invariant [burned_lt_cand] ∀ (r : replica) (k : Int), (rState r = LClaimSlot ∨ rState r = LCheckSlot) →
  (1 : Int) ≤ k → k ≤ burnedLen (burned r) → burnedId (burned r) k < cand r
-- components: burned
invariant [burned_lt_ps] ∀ (r : replica) (k : Int), rState r = LCasManifest →
  (1 : Int) ≤ k → k ≤ burnedLen (burned r) → burnedId (burned r) k < psFirst r
-- After its commit a writer's burned slots are uncommitted gaps below the head.
-- components: burned
invariant [delburned_le_head] ∀ (r : replica) (k : Int), rState r = LDeleteBurnedSegments →
  (1 : Int) ≤ k → k ≤ burnedLen (burned r) → burnedId (burned r) k ≤ mHead
-- components: burned
invariant [delburned_uncom] ∀ (r : replica) (k : Int), rState r = LDeleteBurnedSegments →
  (1 : Int) ≤ k → k ≤ burnedLen (burned r) → ¬ comDef (burnedId (burned r) k)

-- ===================== machine data (ReplicaStateIsCommittedPrefix split) =====================
-- components: machine
invariant [md_com] ∀ (r : replica) (k : Int), mdDef r k → comDef k
-- components: machine
invariant [md_val] ∀ (r : replica) (k : Int), mdDef r k → mdVal r k = comVal k
-- components: machine
invariant [md_le] ∀ (r : replica) (k : Int), mdDef r k → k ≤ applied r
-- components: machine
invariant [md_full] ∀ (r : replica) (k : Int), comDef k → k ≤ applied r → mdDef r k

-- ===================== TypeOK conjuncts =====================
-- components: types
invariant [ty_seg_id] ∀ i : Int, segDef i → i ≥ 0
-- components: types
invariant [ty_seg_entries] ∀ i k : Int, segDef i → FinMap.has k (segmentEntries i) →
  k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k)
-- components: types
invariant [ty_seg_ak] ∀ i : Int, segDef i → (segAk i) ≥ 0
-- components: types
invariant [ty_cp] ∀ s a : Int, checkpointHas checkpoints s a → s ≥ 0 ∧ a ≥ 0 ∧ (checkpointSeq checkpoints s a) ≥ 0
-- components: types
invariant [ty_cp_entries] ∀ s a k : Int, checkpointHas checkpoints s a → FinMap.has k (checkpointAt checkpoints s a) →
  k ≥ 0 ∧ isValue (FinMap.lookup (checkpointAt checkpoints s a) k)
-- components: types
invariant [ty_mHead] mHead ≥ 0
-- components: types
invariant [ty_mseg] ∀ i f l : Int, mSegs i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0
-- components: types
invariant [ty_mcp] mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)
-- components: types
invariant [ty_mVersion] mVersion ≥ 0
-- components: types
invariant [ty_op] ∀ r : replica, rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
  rOperation r = LWrite ∨ rOperation r = LCheckpoint
-- components: types
invariant [ty_state] ∀ r : replica, rState r = LIdle ∨ rState r = LGetManifest ∨ rState r = LReplayWal ∨
  rState r = LClaimSlot ∨ rState r = LCasManifest ∨ rState r = LCheckSlot ∨
  rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
  rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LIllegalState
-- components: types
invariant [ty_rm] ∀ r : replica, rmNone r ∨
  ((rmHead r) ≥ 0 ∧ (∀ i f l, rmSegs r i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
   (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
   (rmVersion r) ≥ 0)
-- components: types
invariant [ty_md] ∀ (r : replica) (k : Int), mdDef r k → k ≥ 0 ∧ isValue (mdVal r k)
-- components: types
invariant [ty_applied] ∀ r : replica, (applied r) ≥ 0
-- components: types
invariant [ty_pv] ∀ r : replica, pvNone r ∨
  ((TSeq.len (pendingValues r)) ≥ 0 ∧ ∀ i, 1 ≤ i ∧ i ≤ (TSeq.len (pendingValues r)) → isValue (TSeq.nth (pendingValues r) i))
-- components: types
invariant [ty_ps] ∀ r : replica, psNone r ∨
  ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
   (∀ k, FinMap.has k (pendingEntries r) → k ≥ 0 ∧ isValue (FinMap.lookup (pendingEntries r) k)) ∧ (psAk r) ≥ 0)
-- components: types
invariant [ty_pcp] ∀ r : replica, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)
-- components: types
invariant [ty_cand] ∀ r : replica, (cand r) ≥ 0
-- components: types
invariant [ty_burned] ∀ r : replica, (burnedLen (burned r)) ≥ 0 ∧
  (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0 ∧ (burnedKey (burned r) k) ≥ 0)
-- components: types
invariant [ty_used] ∀ v : value, used v → isValue v
-- components: types
invariant [ty_ak] attemptKey ≥ 0
-- components: types
invariant [ty_com] ∀ k : Int, comDef k → k ≥ 0 ∧ isValue (comVal k)

-- ===================== derivations =====================
derive [earliest] from []
derive [inRange_def] from []
derive [applied_le_mHead] from [applied_le_rmHead, rmHead_le_mHead, none_idle, idle_applied, ty_mHead]
derive [ty_md] from [md_com, md_val, com_pos, ty_com]
derive [ty_cp_entries] from [cp_dom, cp_val, com_pos, ty_com]
derive [ty_mseg] from [mseg_id, mseg_le, mseg_pos]
derive [TypeOK] from [ty_seg_id, ty_seg_entries, ty_seg_ak, ty_cp, ty_cp_entries, ty_mHead, ty_mseg, ty_mcp,
  ty_mVersion, ty_op, ty_state, ty_rm, ty_md, ty_applied, ty_pv, ty_ps, ty_pcp, ty_cand, ty_burned, ty_used,
  ty_ak, ty_com]
derive [ValidManifest] from [mseg_disjoint, mseg_le, mseg_head, mcp_le_head, mhead_seg, ty_mHead,
  com_pos, com_le_head, com_head]
derive [ValidLogSegments] from [mseg_def, mseg_dom, mseg_le]
derive [ReplicaStateIsCommittedPrefix] from [md_com, md_val, md_le, md_full]
derive [ManifestRepresentsCommittedState] from [mcov, mseg_def, mseg_dom, mseg_val, mcp_has, mcp_idseq,
  cp_dom, cp_val, cp_com, com_pos]
derive [ConsistentReads] from [md_com, md_val, md_full, com_le_head]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub th) →
        (@mseg_def ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
            burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
            (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
            entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
            (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
            (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
            pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
            manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
            th st) →
          (@mseg_dom ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
              pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
              manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@mseg_le ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
                burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
                (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
                entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
                (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
                pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
                rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ValidLogSegments ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
                checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
                pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
                rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [mseg_def, mseg_dom, mseg_le] (assumptions := [])
  intro hm
  have hd := h_mseg_def i f l hm
  have hk := h_mseg_dom i f l
  have hle := h_mseg_le i f l hm
  simp only [hd, if_true]
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
  · exact (hk f hm).2 ⟨le_refl _, hle⟩
  · intro y hy
    exact ((hk y hm).1 hy).1
  · exact (hk l hm).2 ⟨hle, le_refl _⟩
  · intro y hy
    exact ((hk y hm).1 hy).2

@[veil]
theorem earliest_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub th) →
        (@earliest ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          th st) := by
  unveil_named [] (assumptions := [])
  generalize st.replicaSegmentRefs r = S
  generalize st.applied r = a
  intro x1 x2 x3 hx ha
  have key : ∀ T : Finset SegmentRef, T.Nonempty → ∃ y ∈ T, ∀ z ∈ T, y.lastSeq ≤ z.lastSeq := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h (by simp)
    | insert w T hw ih =>
      intro _
      by_cases hT : T.Nonempty
      · obtain ⟨y, hy, hmin⟩ := ih hT
        by_cases hc : y.lastSeq ≤ w.lastSeq
        · refine ⟨y, Finset.mem_insert_of_mem hy, ?_⟩
          intro z hz
          rcases Finset.mem_insert.1 hz with h | h
          · subst h; exact hc
          · exact hmin z h
        · refine ⟨w, Finset.mem_insert_self _ _, ?_⟩
          intro z hz
          rcases Finset.mem_insert.1 hz with h | h
          · subst h; exact le_refl _
          · have := hmin z h; omega
      · have : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hT
        subst this
        refine ⟨w, Finset.mem_insert_self _ _, ?_⟩
        intro z hz
        have : z = w := by simpa using hz
        subst this; exact le_refl _
  have hne : (S.filter (fun y => a < y.lastSeq)).Nonempty :=
    ⟨⟨x1, x2, x3⟩, Finset.mem_filter.2 ⟨hx, ha⟩⟩
  obtain ⟨y, hy, hmin⟩ := key _ hne
  obtain ⟨hyS, hya⟩ := Finset.mem_filter.1 hy
  refine ⟨y.sid, y.firstSeq, y.lastSeq, ?_, hya, ?_⟩
  · cases y; exact hyS
  · intro j g m hj hm
    exact hmin ⟨j, g, m⟩ (Finset.mem_filter.2 ⟨hj, hm⟩)

@[veil]
theorem inRange_def_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub th) →
        (@inRange_def ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          th st) := by
  unveil_named
  unfold WalgitData.inRange
  split_ifs with h <;> simp [h]

@[veil]
theorem WriteCheckpoint_pcp_cut (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep (@_root_.Walgit.proof_inst.segments)] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WriteCheckpoint.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          WriteCheckpoint_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@pcp_cut ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [pcp_cut, rseg_id, rseg_dom, rseg_le, rseg_disjoint, none_idle]
  intro hR _ sq _ x x1 hx _ r1 i f l hne hm
  have hd := rlabel_Enum.distinct
  simp [distinctN, distinctPairs, andN] at hd
  have hRI : ¬ LReady = LIdle := fun h' => hd.2.2.2.2.2.2.2.1 h'.symm
  by_cases hrr : r = r1
  · subst hrr
    simp only [if_true]
    have hnn : st.rmNone r = false := by
      cases h : st.rmNone r
      · rfl
      · have := h_none_idle r h
        rw [hR] at this
        exact absurd this hRI
    by_contra hcon
    have hlt : sq < l := by omega
    have hfs : f ≤ sq := by omega
    have e1 := h_rseg_id r i f l hnn hm
    have e2 := h_rseg_id r x x1 sq hnn hx
    have l1 := h_rseg_le r x x1 sq hnn hx
    by_cases hix : i = x
    · subst hix
      have := (h_rseg_dom r i f l l hnn hm).2 ⟨by omega, le_refl _⟩
      have h2 := (h_rseg_dom r i x1 sq l hnn hx).1 this
      omega
    · rcases lt_trichotomy f x1 with h | h | h
      · have := h_rseg_disjoint r i f l x x1 sq hnn hm hx hix h
        omega
      · omega
      · have := h_rseg_disjoint r x x1 sq i f l hnn hx hm (fun h' => hix h'.symm) h
        omega
  · simp only [hrr, if_false]
    exact h_pcp_cut r1 i f l (hne hrr) hm

@[veil]
theorem ReplayWAL_md_le (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments) value
          burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@md_le ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [none_idle, rcp_has, cp_seq, cp_dom, md_le, rseg_applied, rseg_def, rseg_dom, earliest] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hnn : st.rmNone r = false := by
    cases h : st.rmNone r
    · rfl
    · have h2 := h_none_idle r h
      rw [hst] at h2
      have hd := rlabel_Enum.distinct
      simp [distinctN, distinctPairs, andN, h2] at hd
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_md_le
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have h3 := h_rcp_has r hnn h2.1
    rw [if_pos h3]
    intro r1 k hk
    by_cases hr : r = r1
    · subst hr
      rw [if_pos rfl] at hk ⊢
      rw [h_cp_seq _ _ h3]
      exact ((h_cp_dom _ _ _ h3).1 hk).2
    · rw [if_neg hr] at hk ⊢
      exact h_md_le r1 k hk
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    obtain ⟨i0, f0, l0, hm0, hl0⟩ := h4
    obtain ⟨i1, f1, l1, hm1, hl1, hmin⟩ := h_earliest r i0 f0 l0 hm0 hl0
    have hin1 := (h_ref_earliest (st.replicaSegmentRefs r) (st.applied r) i1 f1 l1).2 ⟨hm1, hl1, hmin⟩
    have hsel := h_segment_choose _ _ _ _ hin1
    obtain ⟨hsm, hsl, hsmin⟩ := (h_ref_earliest _ _ _ _ _).1 hsel
    have hdef := h_rseg_def r _ _ _ hnn hsm
    rw [if_pos hdef]
    have hdom := fun k => h_rseg_dom r _ _ _ k hnn hsm
    have hfa : @LT.lt ℤ _ (st.applied r) (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).firstSeq := by
      rcases h_rseg_applied r _ _ _ hnn hsm with h | h
      · omega
      · exact h
    have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid) = false := by
      intro x hx
      have hx1 := h_md_le r x hx
      cases hh : FinMap.has x (st.segmentEntries (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid)
      · rfl
      · have := (hdom x).1 hh
        omega
    intro r1 k hk
    by_cases hr : r = r1
    · subst hr
      rw [if_pos rfl] at hk ⊢
      rcases (h_entries_concat_domain _ _ k hdisj).1 hk with h | h
      · have := h_md_le r k h
        omega
      · exact ((hdom k).1 h).2
    · rw [if_neg hr] at hk ⊢
      exact h_md_le r1 k hk
  · rw [if_neg h4]
    exact h_md_le

@[veil]
theorem ReplayWAL_md_full (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        @Walgit.ReplayWAL._veil_dec_type_0 replica χ (Finset SegmentRef) (@_root_.Walgit.proof_inst.segments) value
          burnedSeq entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel χ_rep] :
    ∀ (r : replica),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ReplayWAL.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          ReplayWAL_dec_0 r)
        (@Assumptions ρ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum ρ_sub)
        (@Invariants ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@md_full ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [none_idle, rcp_has, cp_seq, cp_dom, md_le, md_full, rseg_applied, rseg_def, rseg_dom, rseg_id, rseg_le, rseg_head, rseg_disjoint, rcov, earliest, ty_applied] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hnn : st.rmNone r = false := by
    cases h : st.rmNone r
    · rfl
    · have h2 := h_none_idle r h
      rw [hst] at h2
      have hd := rlabel_Enum.distinct
      simp [distinctN, distinctPairs, andN, h2] at hd
  by_cases h1 : st.applied r = st.rmHead r
  · rw [if_pos h1]; exact h_md_full
  rw [if_neg h1]
  by_cases h2 : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
  · rw [if_pos h2]
    have h3 := h_rcp_has r hnn h2.1
    rw [if_pos h3]
    intro r1 k hc hk
    by_cases hr : r = r1
    · subst hr
      rw [if_pos rfl] at hk ⊢
      rw [h_cp_seq _ _ h3] at hk
      exact (h_cp_dom _ _ _ h3).2 ⟨hc, hk⟩
    · rw [if_neg hr] at hk ⊢
      exact h_md_full r1 k hc hk
  rw [if_neg h2]
  by_cases h4 : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
  · rw [if_pos h4]
    obtain ⟨i0, f0, l0, hm0, hl0⟩ := h4
    obtain ⟨i1, f1, l1, hm1, hl1, hmin⟩ := h_earliest r i0 f0 l0 hm0 hl0
    have hin1 := (h_ref_earliest (st.replicaSegmentRefs r) (st.applied r) i1 f1 l1).2 ⟨hm1, hl1, hmin⟩
    have hsel := h_segment_choose _ _ _ _ hin1
    obtain ⟨hsm, hsl, hsmin⟩ := (h_ref_earliest _ _ _ _ _).1 hsel
    have hdef := h_rseg_def r _ _ _ hnn hsm
    rw [if_pos hdef]
    have hdom := fun k => h_rseg_dom r _ _ _ k hnn hsm
    have hfa : @LT.lt ℤ _ (st.applied r) (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).firstSeq := by
      rcases h_rseg_applied r _ _ _ hnn hsm with h | h
      · omega
      · exact h
    have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid) = false := by
      intro x hx
      have hx1 := h_md_le r x hx
      cases hh : FinMap.has x (st.segmentEntries (th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r))).sid)
      · rfl
      · have := (hdom x).1 hh
        omega
    have hid := h_rseg_id r _ _ _ hnn hsm
    have hle := h_rseg_le r _ _ _ hnn hsm
    have hhd := h_rseg_head r _ _ _ hnn hsm
    intro r1 k hc hk
    by_cases hr : r = r1
    · subst hr
      rw [if_pos rfl] at hk ⊢
      rw [h_entries_concat_domain _ _ k hdisj]
      by_cases hka : k ≤ st.applied r
      · exact Or.inl (h_md_full r k hc hka)
      · right
        apply (hdom k).2
        refine ⟨?_, hk⟩
        by_contra hlt
        have hta := h_ty_applied r
        have hcp : (if st.rmCpNone r = true then (0:ℤ) else st.rmCpSeq r) < k := by
          cases hcn : st.rmCpNone r
          · have : ¬ @LT.lt ℤ _ (st.applied r) (st.rmCpSeq r) := fun h => h2 ⟨hcn, h⟩
            simp
            omega
          · simp
            omega
        obtain ⟨i', f', l', hm', hf', hl'⟩ := h_rcov r k hnn hc hcp (by omega)
        have hmin' := hsmin i' f' l' hm' (by omega)
        have hid' := h_rseg_id r _ _ _ hnn hm'
        have hdj := h_rseg_disjoint r i' f' l' _ _ _ hnn hm' hsm (by omega) (by omega)
        omega
    · rw [if_neg hr] at hk ⊢
      exact h_md_full r1 k hc hk
  · rw [if_neg h4]
    exact h_md_full
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/walgit-wal-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Walgit
