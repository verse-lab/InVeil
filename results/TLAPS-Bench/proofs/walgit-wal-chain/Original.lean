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
import VeilRefinement.TLA.FinSet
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

-- The build's draft invariant
-- ===================== replica control state =====================
-- components: control
invariant [st_range] ∀ r : replica,
  rState r = LIdle ∨ rState r = LReplayWal ∨ rState r = LClaimSlot ∨ rState r = LCasManifest ∨
  rState r = LCheckSlot ∨ rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
  rState r = LReady ∨ rState r = LCommitCheckpoint
-- components: control
invariant [op_range] ∀ r : replica,
  rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
  rOperation r = LWrite ∨ rOperation r = LCheckpoint
-- components: control
invariant [st_ready_op] ∀ r : replica, rState r = LReady → rOperation r = LReady
-- components: control
invariant [st_replay_op] ∀ r : replica, rState r = LReplayWal →
  (rOperation r = LWrite ∨ rOperation r = LReplicate)
-- components: control
invariant [st_write_op] ∀ r : replica,
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest ∨
   rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments) → rOperation r = LWrite
-- components: control
invariant [st_idle_rmnone] ∀ r : replica, rState r ≠ LIdle → ¬ rmNone r
-- components: control
invariant [idle_applied] ∀ r : replica, rState r = LIdle → applied r = 0
-- components: control, pending
invariant [ps_state] ∀ r : replica,
  (¬ psNone r) ↔ (rState r = LCasManifest ∨ rState r = LDeleteOwnSegment)
-- components: control, checkpoints
invariant [pcp_state] ∀ r : replica, (¬ pcpNone r) ↔ rState r = LCommitCheckpoint
-- components: control, pending
invariant [pv_write] ∀ r : replica, rOperation r = LWrite → rState r ≠ LDeleteBurnedSegments →
  ¬ pvNone r
-- components: pending
invariant [pv_len] ∀ r : replica, ¬ pvNone r → TSeq.len (pendingValues r) ≥ 1
-- components: pending
invariant [pv_vals] ∀ r : replica, ¬ pvNone r →
  ∀ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (pendingValues r) → isValue (TSeq.nth (pendingValues r) i)
-- components: control
invariant [used_val] ∀ v : value, used v → isValue v
-- components: control
invariant [ak_pos] attemptKey ≥ 1

-- ===================== applied / cand =====================
-- components: control, machine
invariant [applied_nonneg] ∀ r : replica, applied r ≥ 0
-- components: control, machine, manifest
invariant [applied_le_head] ∀ r : replica, applied r ≤ mHead
-- components: control, machine, snapshot
invariant [applied_eq_rmhead] ∀ r : replica,
  (rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LDeleteBurnedSegments ∨
   rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) → applied r = rmHead r
-- components: control, machine, snapshot
invariant [applied_le_rmhead] ∀ r : replica,
  (rState r = LReplayWal ∨ rState r = LDeleteOwnSegment) → applied r ≤ rmHead r
-- components: control
invariant [cand_nonneg] ∀ r : replica, cand r ≥ 0
-- components: control, snapshot
invariant [cand_rw] ∀ r : replica, rState r = LReplayWal → rOperation r = LWrite →
  cand r = rmHead r + 1
-- components: control
invariant [cand_pre] ∀ r : replica,
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) → cand r > applied r

-- ===================== burned =====================
-- components: burned
invariant [tok_burned] ∀ r : replica, burnedLen (burned r) ≥ 0 ∧
  (∀ k : Int, 1 ≤ k ∧ k ≤ burnedLen (burned r) → burnedId (burned r) k ≥ 0 ∧ burnedKey (burned r) k ≥ 0)
-- components: burned, control
invariant [burned_zero] ∀ r : replica,
  (rState r = LIdle ∨ rState r = LReady ∨ rState r = LReplayWal ∨ rState r = LCommitCheckpoint) →
  burnedLen (burned r) = 0
-- components: burned, control
invariant [burned_db_pos] ∀ r : replica, rState r = LDeleteBurnedSegments → burnedLen (burned r) ≥ 1
-- components: burned, control
invariant [burned_pre] ∀ r : replica,
  (rState r = LClaimSlot ∨ rState r = LCheckSlot ∨ rState r = LCasManifest) →
  ∀ k : Int, 1 ≤ k ∧ k ≤ burnedLen (burned r) →
    burnedId (burned r) k > applied r ∧ burnedId (burned r) k < cand r
-- components: burned, committed
invariant [burned_post] ∀ r : replica, rState r = LDeleteBurnedSegments →
  ∀ k : Int, 1 ≤ k ∧ k ≤ burnedLen (burned r) →
    burnedId (burned r) k ≤ mHead ∧ ¬ comDef (burnedId (burned r) k)

-- ===================== committed entries =====================
-- components: committed
invariant [com_pos] ∀ k : Int, comDef k → k ≥ 1
-- components: committed, manifest
invariant [com_le_head] ∀ k : Int, comDef k → k ≤ mHead
-- components: committed, manifest
invariant [com_head] mHead ≥ 1 → comDef mHead
-- components: committed
invariant [com_val] ∀ k : Int, comDef k → isValue (comVal k)

-- ===================== machine data =====================
-- components: machine, committed
invariant [md_com] ∀ r : replica, ∀ k : Int, mdDef r k →
  comDef k ∧ k ≤ applied r ∧ mdVal r k = comVal k
-- components: machine, committed
invariant [com_md] ∀ r : replica, ∀ k : Int, comDef k → k ≤ applied r → mdDef r k

-- ===================== log segments in storage =====================
-- components: segments
invariant [seg_shape] ∀ i : Int, segDef i → i ≥ 1 ∧ segAk i ≥ 0 ∧ segAk i < attemptKey
-- components: segments
invariant [seg_tok] ∀ i : Int, segDef i → ∀ k : Int, FinMap.has k (segmentEntries i) →
  k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k)

-- ===================== checkpoints =====================
-- components: checkpoints, committed
invariant [ck_shape] ∀ s a : Int, checkpointHas checkpoints s a →
  checkpointSeq checkpoints s a = s ∧ s ≥ 1 ∧ a ≥ 0 ∧ a < attemptKey ∧ s ≤ mHead ∧ comDef s
-- components: checkpoints, committed
invariant [ck_dom] ∀ s a : Int, checkpointHas checkpoints s a →
  ∀ k : Int, (FinMap.has k (checkpointAt checkpoints s a) ↔ (comDef k ∧ k ≤ s))
-- components: checkpoints, committed
invariant [ck_val] ∀ s a : Int, checkpointHas checkpoints s a →
  ∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) →
    FinMap.lookup (checkpointAt checkpoints s a) k = comVal k

-- ===================== current manifest =====================
-- components: manifest
invariant [m_head_nonneg] mHead ≥ 0
-- components: manifest
invariant [mversion_pos] mVersion ≥ 1
-- components: manifest
invariant [m_seg_shape] ∀ i f l : Int, mSegs i f l → i = f ∧ f ≤ l ∧ f ≥ 1 ∧ l ≤ mHead
-- components: manifest
invariant [m_seg_after_cp] ∀ i f l : Int, mSegs i f l → f > (if mCpNone then (0 : Int) else mCpSeq)
-- components: manifest, segments
invariant [m_seg_def] ∀ i f l : Int, mSegs i f l →
  segDef i ∧ ∀ k : Int, (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
-- components: manifest, segments, committed
invariant [m_seg_val] ∀ i f l : Int, mSegs i f l → ∀ k : Int, f ≤ k ∧ k ≤ l →
  comDef k ∧ FinMap.lookup (segmentEntries i) k = comVal k
-- components: manifest
invariant [m_seg_disjoint] ∀ i1 f1 l1 i2 f2 l2 : Int, mSegs i1 f1 l1 → mSegs i2 f2 l2 →
  i1 ≠ i2 → f1 < f2 → l1 < f2
-- components: manifest, committed
invariant [m_seg_cover] ∀ k : Int, comDef k → k > (if mCpNone then (0 : Int) else mCpSeq) →
  ∃ i f l, mSegs i f l ∧ f ≤ k ∧ k ≤ l
-- components: manifest
invariant [m_seg_head] (if mCpNone then (0 : Int) else mCpSeq) < mHead → ∃ i f, mSegs i f mHead
-- components: manifest
invariant [m_cp_le] (if mCpNone then (0 : Int) else mCpSeq) ≤ mHead
-- components: manifest, checkpoints
invariant [m_cp_valid] ¬ mCpNone →
  checkpointHas checkpoints mCpIdSeq mCpIdAk ∧ mCpIdSeq = mCpSeq ∧ mCpSeq ≥ 1 ∧ mCpIdAk ≥ 0
-- components: manifest, pending
invariant [m_seg_nodelete] ∀ i f l : Int, ∀ r : replica, mSegs i f l → ¬ psNone r → psId r = i →
  segAk i ≠ psAk r

-- ===================== replica manifest snapshots =====================
-- components: snapshot, manifest
invariant [rm_ver_le] ∀ r : replica, ¬ rmNone r → rmVersion r ≤ mVersion
-- components: snapshot
invariant [rm_ver_pos] ∀ r : replica, ¬ rmNone r → rmVersion r ≥ 1
-- components: snapshot, manifest
invariant [rm_head_le] ∀ r : replica, ¬ rmNone r → rmHead r ≤ mHead
-- components: snapshot
invariant [rm_head_nonneg] ∀ r : replica, ¬ rmNone r → rmHead r ≥ 0
-- components: snapshot, manifest
invariant [rm_cur_head] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion → rmHead r = mHead
-- components: snapshot, manifest
invariant [rm_cur_segs] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion →
  replicaSegmentRefs r = mSegmentRefs
-- components: snapshot, manifest
invariant [rm_cur_cp] ∀ r : replica, ¬ rmNone r → rmVersion r = mVersion →
  (rmCpNone r ↔ mCpNone) ∧ rmCpIdSeq r = mCpIdSeq ∧ rmCpIdAk r = mCpIdAk ∧ rmCpSeq r = mCpSeq
-- components: snapshot
invariant [rm_seg_shape] ∀ r : replica, ∀ i f l : Int, ¬ rmNone r → rmSegs r i f l →
  i = f ∧ f ≤ l ∧ f ≥ 1 ∧ l ≤ rmHead r
-- components: snapshot
invariant [rm_seg_after_cp] ∀ r : replica, ∀ i f l : Int, ¬ rmNone r → rmSegs r i f l →
  f > (if rmCpNone r then (0 : Int) else rmCpSeq r)
-- components: snapshot, segments
invariant [rm_seg_def] ∀ r : replica, ∀ i f l : Int, ¬ rmNone r → rmSegs r i f l →
  segDef i ∧ ∀ k : Int, (FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l))
-- components: snapshot, segments, committed
invariant [rm_seg_val] ∀ r : replica, ∀ i f l : Int, ¬ rmNone r → rmSegs r i f l →
  ∀ k : Int, f ≤ k ∧ k ≤ l → comDef k ∧ FinMap.lookup (segmentEntries i) k = comVal k
-- components: snapshot
invariant [rm_seg_disjoint] ∀ r : replica, ∀ i1 f1 l1 i2 f2 l2 : Int, ¬ rmNone r →
  rmSegs r i1 f1 l1 → rmSegs r i2 f2 l2 → i1 ≠ i2 → f1 < f2 → l1 < f2
-- components: snapshot, committed
invariant [rm_seg_cover] ∀ r : replica, ∀ k : Int, ¬ rmNone r → comDef k →
  k > (if rmCpNone r then (0 : Int) else rmCpSeq r) → k ≤ rmHead r →
  ∃ i f l, rmSegs r i f l ∧ f ≤ k ∧ k ≤ l
-- components: snapshot
invariant [rm_seg_head] ∀ r : replica, ¬ rmNone r →
  (if rmCpNone r then (0 : Int) else rmCpSeq r) < rmHead r → ∃ i f, rmSegs r i f (rmHead r)
-- components: snapshot
invariant [rm_cp_le] ∀ r : replica, ¬ rmNone r →
  (if rmCpNone r then (0 : Int) else rmCpSeq r) ≤ rmHead r
-- components: snapshot, checkpoints
invariant [rm_cp_valid] ∀ r : replica, ¬ rmNone r → ¬ rmCpNone r →
  checkpointHas checkpoints (rmCpIdSeq r) (rmCpIdAk r) ∧ rmCpIdSeq r = rmCpSeq r ∧
  rmCpSeq r ≥ 1 ∧ rmCpIdAk r ≥ 0
-- components: snapshot, pending
invariant [rm_seg_nodelete] ∀ r r2 : replica, ∀ i f l : Int, ¬ rmNone r → rmSegs r i f l →
  ¬ psNone r2 → psId r2 = i → segAk i ≠ psAk r2
-- components: snapshot, manifest
invariant [rm_segs_vs_m] ∀ r : replica, ∀ i f l : Int, ¬ rmNone r → mSegs i f l →
  l ≤ rmHead r ∨ f > rmHead r
-- components: snapshot, control
invariant [rm_replay_pos] ∀ r : replica, ∀ i f l : Int,
  (rState r = LReplayWal ∨ rState r = LDeleteOwnSegment) → rmSegs r i f l →
  l ≤ applied r ∨ f > applied r

-- ===================== pending segment =====================
-- components: pending
invariant [ps_shape] ∀ r : replica, ¬ psNone r →
  psId r = psFirst r ∧ psFirst r ≤ psLast r ∧ psFirst r ≥ 1 ∧ psAk r ≥ 0 ∧ psAk r < attemptKey
-- components: pending
invariant [ps_dom] ∀ r : replica, ¬ psNone r →
  ∀ k : Int, (FinMap.has k (pendingEntries r) ↔ (psFirst r ≤ k ∧ k ≤ psLast r))
-- components: pending
invariant [ps_vals] ∀ r : replica, ¬ psNone r →
  ∀ k : Int, FinMap.has k (pendingEntries r) → isValue (FinMap.lookup (pendingEntries r) k)
-- components: pending, segments
invariant [ps_seg] ∀ r : replica, ¬ psNone r → segDef (psId r) → segAk (psId r) = psAk r →
  segmentEntries (psId r) = pendingEntries r
-- components: pending
invariant [ps_ak_unique] ∀ r1 r2 : replica, ¬ psNone r1 → ¬ psNone r2 → psAk r1 = psAk r2 → r1 = r2
-- components: pending, control
invariant [ps_cm] ∀ r : replica, rState r = LCasManifest → psFirst r = cand r
-- components: pending, segments, control
invariant [ps_cm_intact] ∀ r : replica, rState r = LCasManifest → applied r = mHead →
  segDef (psId r) ∧ segAk (psId r) = psAk r

-- ===================== pending checkpoint =====================
-- components: checkpoints
invariant [pcp_valid] ∀ r : replica, ¬ pcpNone r →
  checkpointHas checkpoints (pcpIdSeq r) (pcpIdAk r) ∧ pcpIdSeq r = pcpSeq r ∧
  pcpSeq r ≥ 1 ∧ pcpIdAk r ≥ 0
-- components: checkpoints, snapshot, control
invariant [pcp_cc_shape] ∀ r : replica, rState r = LCommitCheckpoint →
  pcpSeq r ≤ rmHead r ∧ pcpSeq r > (if rmCpNone r then (0 : Int) else rmCpSeq r) ∧
  ∃ i f, rmSegs r i f (pcpSeq r)

-- ===================== a fact about the model's operators =====================
-- Every nonempty set of segment refs above a bound has an earliest-ending one
-- (integers bounded below are well ordered).
-- components: lemma
invariant [earliest_exists] ∀ s : segmentSet, ∀ b : Int,
  (∃ i f l, TLA.FinSet.mem (SegmentRef.mk i f l) s ∧ l > b) →
  ∃ i f l, TLA.FinSet.mem (SegmentRef.mk i f l) (earliestRefs s b)

derive [earliest_exists] from []

-- ===================== the target's checked clauses =====================
-- components of TypeOK: safety
-- components of ValidReplicas: safety
-- components of ValidManifest: safety
-- components of ValidLogSegments: safety
-- components of ReplicaStateIsCommittedPrefix: safety
-- components of ManifestRepresentsCommittedState: safety
-- components of ConsistentReads: safety

derive [ValidReplicas] from [st_range, st_ready_op]

derive [ReplicaStateIsCommittedPrefix] from [md_com, com_md]

derive [ConsistentReads] from [md_com, com_md, com_le_head]

derive [ValidLogSegments] from [m_seg_def, m_seg_shape]

derive [ValidManifest] from [m_seg_disjoint, m_cp_le, m_seg_head, m_seg_shape, com_le_head, com_head, com_pos, m_head_nonneg]

derive [ManifestRepresentsCommittedState] from [m_cp_valid, ck_shape, ck_dom, ck_val, m_seg_cover, m_seg_def, m_seg_val, com_pos]

derive [TypeOK] from [seg_shape, seg_tok, ck_shape, ck_dom, ck_val, com_pos, com_val, m_head_nonneg, m_seg_shape, m_cp_valid, mversion_pos, op_range, st_range, rm_head_nonneg, rm_seg_shape, rm_cp_valid, rm_ver_pos, md_com, applied_nonneg, pv_len, pv_vals, ps_shape, ps_dom, ps_vals, pcp_valid, cand_nonneg, tok_burned, used_val, ak_pos]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem earliest_exists_derived (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@earliest_exists ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro i f l hm hb
  classical
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := has
  obtain ⟨l', ⟨i', f', hm', hb'⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun z => ∃ i f, ({ sid := i, firstSeq := f, lastSeq := z } : SegmentRef) ∈ s ∧ b < z) ⟨b, fun z hz => by obtain ⟨_, _, _, hz⟩ := hz; omega⟩ ⟨l, i, f, hm, hb⟩
  exact ⟨i', f', l', (h s b i' f' l').2 ⟨hm', hb', fun x y z hx hz => hmin z ⟨x, y, hx, hz⟩⟩⟩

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
        (@m_seg_def ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
            burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
            (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
            entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
            (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
            (@_root_.Walgit.proof_inst.valueSet_inhabited value)
            (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
            pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
            rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@m_seg_shape ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value)
              (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
              pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
              rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ValidLogSegments ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value)
              (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
              pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
              rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro hm
  obtain ⟨hd, hk⟩ := h_m_seg_def i f l hm
  obtain ⟨-, hfl, -, -⟩ := h_m_seg_shape i f l hm
  rw [hd]
  simp only [if_true]
  refine ⟨Or.inl ⟨(hk f).2 ⟨le_refl _, hfl⟩, fun y hy => ((hk y).1 hy).1⟩, Or.inl ⟨(hk l).2 ⟨hfl, le_refl _⟩, fun y hy => ((hk y).1 hy).2⟩⟩

@[veil]
theorem StartPublish_pv_vals (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@pv_vals ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [pv_vals]
  intro _ _ _ hvs hlen r1 hr1 i hi1 hi2
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := has
  by_cases hr : r = r1
  · subst hr
    simp only [if_true] at hi2 ⊢
    have h3 := (h vs (fun v hv => (hvs v hv).1)).2.2.1 i (by simp [WalgitData.inRange]; omega)
    exact (hvs _ h3).1
  · simp only [hr, if_false] at hi2 ⊢
    exact h_pv_vals r1 (hr1 hr) i hi1 hi2

prove_veil_invariant_goals ClaimFreeLogSlot [ps_dom, ps_vals, seg_tok] using wp by
  unveil_named [st_write_op, pv_write, pv_len, pv_vals, ps_dom, ps_vals, seg_tok, cand_pre, applied_nonneg]
  case ps_dom =>
    intro hst
    have hd : ∀ (s : pendingSeq) (lo hi i : ℤ), FinMap.has i (th.entriesFromSeq s lo hi) = inRange lo hi i := by tauto
    split
    · exact h_ps_dom
    · intro r' hr' k
      by_cases hrr : r = r'
      · subst hrr
        have hw := h_st_write_op r (Or.inl hst)
        have hne : ¬ st.rState r = LDeleteBurnedSegments := by grind
        have hpv := h_pv_write r hw hne
        have hl := h_pv_len r hpv
        simp only [if_true, hpv, Bool.false_eq_true, if_false]
        rw [hd]
        simp [inRange]
      · simp only [hrr, if_false]
        exact h_ps_dom r' (hr' hrr) k
  case ps_vals =>
    intro hst
    have hd : ∀ (s : pendingSeq) (lo hi i : ℤ), FinMap.has i (th.entriesFromSeq s lo hi) = inRange lo hi i := by tauto
    have hdat : ∀ (s : pendingSeq) (lo hi i : ℤ), inRange lo hi i = true → FinMap.lookup (th.entriesFromSeq s lo hi) i = TSeq.nth s (i - (lo - 1)) := by tauto
    split
    · intro _; exact h_ps_vals
    · intro hdom r' hr' k
      by_cases hrr : r = r'
      · subst hrr
        have hw := h_st_write_op r (Or.inl hst)
        have hne : ¬ st.rState r = LDeleteBurnedSegments := by grind
        have hpv := h_pv_write r hw hne
        have hl := h_pv_len r hpv
        simp only [if_true, hpv, Bool.false_eq_true, if_false]
        rw [hd]
        intro hk
        rw [hdat _ _ _ _ hk]
        simp only [inRange] at hk
        split at hk
        · rename_i hh
          refine h_pv_vals r hpv _ ?_ ?_ <;> omega
        · cases hk
      · simp only [hrr, if_false]
        exact h_ps_vals r' (hr' hrr) k
  case seg_tok =>
    intro hst
    have hd : ∀ (s : pendingSeq) (lo hi i : ℤ), FinMap.has i (th.entriesFromSeq s lo hi) = inRange lo hi i := by tauto
    have hdat : ∀ (s : pendingSeq) (lo hi i : ℤ), inRange lo hi i = true → FinMap.lookup (th.entriesFromSeq s lo hi) i = TSeq.nth s (i - (lo - 1)) := by tauto
    split
    · intro _ _; exact h_seg_tok
    · intro _ _ i hi k
      by_cases hci : st.cand r = i
      · subst hci
        have hw := h_st_write_op r (Or.inl hst)
        have hne : ¬ st.rState r = LDeleteBurnedSegments := by grind
        have hpv := h_pv_write r hw hne
        have hl := h_pv_len r hpv
        have h1 := h_cand_pre r (Or.inl hst)
        have h2 := h_applied_nonneg r
        simp only [if_true, hpv, Bool.false_eq_true, if_false]
        rw [hd]
        intro hk
        rw [hdat _ _ _ _ hk]
        simp only [inRange] at hk
        split at hk
        · rename_i hh
          refine ⟨by omega, ?_⟩
          refine h_pv_vals r hpv _ ?_ ?_ <;> omega
        · cases hk
      · simp only [hci, if_false]
        exact h_seg_tok i (hi.resolve_left hci) k

@[veil]
theorem CommitCheckpoint_m_seg_head (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@m_seg_head ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [st_idle_rmnone, rm_cur_head, rm_cur_segs, rm_cur_cp, pcp_state, pcp_cc_shape, m_seg_head, m_seg_shape, m_seg_def, m_seg_disjoint] (assumptions := [ref_after])
  intro hcc
  have hne : ¬ st.rState r = LIdle := by
    rw [hcc]
    have hdist := @rlabel_EnumClass.distinct rlabel _
    simp [distinctN, andN, distinctPairs, List.flatten] at hdist
    grind
  have hrm : st.rmNone r = false := h_st_idle_rmnone r hne
  have hpcp : st.pcpNone r = false := (h_pcp_state r).2 hcc
  by_cases hv : st.rmVersion r = st.mVersion
  swap
  · rw [if_neg hv]
    exact h_m_seg_head
  · rw [if_pos hv, if_neg (by simp [hrm])]
    have hh := h_rm_cur_head r hrm hv
    have hs := h_rm_cur_segs r hrm hv
    have hc := h_rm_cur_cp r hrm hv
    obtain ⟨hp1, hp2, i0, f0, hseg0⟩ := h_pcp_cc_shape r hcc
    rw [hpcp]
    simp only [Bool.false_eq_true, if_false]
    intro hlt
    rw [hs] at hseg0 ⊢
    rw [hh] at hlt ⊢
    have hcp : (if st.mCpNone = true then (0:ℤ) else st.mCpSeq) < st.pcpSeq r := by
      obtain ⟨hc1, -, -, hc4⟩ := hc
      rw [hc1, hc4] at hp2
      exact hp2
    obtain ⟨i, f, hm⟩ := h_m_seg_head (by omega)
    refine ⟨i, f, (h_ref_after _ _ _ _ _).2 ⟨hm, ?_⟩⟩
    by_contra hcon
    have hfp : f ≤ st.pcpSeq r := by omega
    obtain ⟨hi1, hf1, hf2, hf3⟩ := h_m_seg_shape _ _ _ hm
    obtain ⟨hj1, hg1, hg2, hg3⟩ := h_m_seg_shape _ _ _ hseg0
    by_cases hii : i = i0
    · obtain ⟨-, hd1⟩ := h_m_seg_def _ _ _ hm
      obtain ⟨-, hd0⟩ := h_m_seg_def _ _ _ hseg0
      have e1 := (hd1 st.mHead).2 ⟨hf1, le_refl _⟩
      have e2 := (hd0 st.mHead).1 (by rw [← hii] at *; exact e1)
      omega
    · rcases lt_trichotomy f f0 with hlt2 | heq | hgt
      · have := h_m_seg_disjoint _ _ _ _ _ _ hm hseg0 hii hlt2
        omega
      · exfalso; apply hii; omega
      · have := h_m_seg_disjoint _ _ _ _ _ _ hseg0 hm (Ne.symm hii) hgt
        omega

@[veil]
theorem CasManifestCommit_rm_seg_disjoint (ρ : Type) (σ : Type) (replica : Type)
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
        (@rm_seg_disjoint ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
          entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
          (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value)
          (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
          pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited
          rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rm_cur_head, ps_cm, ps_state, cand_pre, applied_eq_rmhead, ps_shape, rm_seg_disjoint, rm_seg_shape]
  intro hcm hrm hv r1 i1 f1 l1 i2 f2 l2 hr1 h1 h2 hne hlt
  have hps := (h_ps_state r).2 (Or.inl hcm)
  obtain ⟨hs1, hs2, hs3, -⟩ := h_ps_shape r hps
  have hc := h_cand_pre r (Or.inr (Or.inr hcm))
  have hae := h_applied_eq_rmhead r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcm)))))
  have hpc := h_ps_cm r hcm
  have hh := h_rm_cur_head r hrm hv
  by_cases hr : r = r1
  · subst hr
    rw [if_pos rfl] at h1 h2
    simp only [Finset.mem_insert, SegmentRef.mk.injEq] at h1 h2
    rcases h1 with ⟨a1, a2, a3⟩ | h1 <;> rcases h2 with ⟨b1, b2, b3⟩ | h2
    · exact absurd (a1.trans b1.symm) hne
    · have := h_rm_seg_shape r _ _ _ hrm h2
      omega
    · have := h_rm_seg_shape r _ _ _ hrm h1
      omega
    · exact h_rm_seg_disjoint r _ _ _ _ _ _ hrm h1 h2 hne hlt
  · rw [if_neg hr] at h1 h2
    exact h_rm_seg_disjoint r1 _ _ _ _ _ _ hr1 h1 h2 hne hlt

prove_veil_invariant_goals ReplayWAL [st_range, applied_nonneg, applied_le_head, applied_le_rmhead, rm_replay_pos, md_com, com_md] using wp by
  unveil_named
  all_goals
    intro hst
    have hdist := @rlabel_EnumClass.distinct rlabel _
    simp [distinctN, andN, distinctPairs, List.flatten] at hdist
    have hnn : st.rmNone r = false := h_st_idle_rmnone r (fun h => hdist.2.1 (h.symm.trans hst))
    have hle := h_applied_le_rmhead r (Or.inl hst)
    have hnneg := h_applied_nonneg r
    have hop := h_st_replay_op r hst
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcd, hcl, hcr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hre, hsc, -⟩ := has
  case st_range =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro r1
      by_cases hr : r = r1
      · subst hr
        rcases hop with h | h <;> simp [h, hdist]
      · simp only [if_neg hr]
        exact h_st_range r1
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        exact h_st_range
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          exact h_st_range
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case applied_nonneg =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _
      exact h_applied_nonneg
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          intro _ r1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_nonneg r1
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          intro _ r1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_nonneg r1
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case applied_le_head =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _ _
      exact h_applied_le_head
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          intro _ _ r1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_le_head r1
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          obtain ⟨hsh1, hsh2, hsh3, hsh4⟩ := h_rm_seg_shape r sid f l hnn hSm
          have hhl := h_rm_head_le r hnn
          intro _ _ r1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_le_head r1
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case applied_le_rmhead =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _ _ _ r1 h1
      by_cases hr : r = r1
      · subst hr
        omega
      · simp only [if_neg hr] at h1
        exact h_applied_le_rmhead r1 h1
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          obtain ⟨hcv1, hcv2, hcv3, hcv4⟩ := hcv
          have hcl' := h_rm_cp_le r hnn
          simp [hP.1] at hcl'
          intro _ _ _ r1 h1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_le_rmhead r1 h1
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          obtain ⟨hsh1, hsh2, hsh3, hsh4⟩ := h_rm_seg_shape r sid f l hnn hSm
          intro _ _ _ r1 h1
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            omega
          · simp only [if_neg hr]
            exact h_applied_le_rmhead r1 h1
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case rm_replay_pos =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _ _ _ _ r1 i2 f2 l2 h1 hm
      by_cases hr : r = r1
      · subst hr
        left
        have := (h_rm_seg_shape r i2 f2 l2 hnn hm).2.2.2
        omega
      · simp only [if_neg hr] at h1
        exact h_rm_replay_pos r1 i2 f2 l2 h1 hm
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          obtain ⟨hcv1, hcv2, hcv3, hcv4⟩ := hcv
          intro _ _ _ _ r1 i2 f2 l2 h1 hm
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            right
            have := h_rm_seg_after_cp r i2 f2 l2 hnn hm
            simp [hP.1] at this
            omega
          · simp only [if_neg hr]
            exact h_rm_replay_pos r1 i2 f2 l2 h1 hm
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          obtain ⟨hsh1, hsh2, hsh3, hsh4⟩ := h_rm_seg_shape r sid f l hnn hSm
          have hdef := h_rm_seg_def r sid f l hnn hSm
          intro _ _ _ _ r1 i2 f2 l2 h1 hm
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte]
            obtain ⟨sh1, sh2, sh3, sh4⟩ := h_rm_seg_shape r i2 f2 l2 hnn hm
            have hd2 := h_rm_seg_def r i2 f2 l2 hnn hm
            by_cases hl2 : l2 ≤ l
            · exact Or.inl hl2
            · right
              by_cases hi : i2 = sid
              · rw [hi] at hd2
                have := (hdef.2 l2).1 ((hd2.2 l2).2 ⟨sh2, le_refl _⟩)
                omega
              · rcases lt_trichotomy f f2 with h | h | h
                · exact h_rm_seg_disjoint r sid f l i2 f2 l2 hnn hSm hm (Ne.symm hi) h
                · omega
                · have := h_rm_seg_disjoint r i2 f2 l2 sid f l hnn hm hSm hi h
                  omega
          · simp only [if_neg hr]
            exact h_rm_replay_pos r1 i2 f2 l2 h1 hm
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case md_com =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _ _ _ _ _
      exact h_md_com
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          intro _ _ _ _ _ r1 k hk
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte] at hk ⊢
            obtain ⟨h1, h2⟩ := (h_ck_dom _ _ hC k).1 hk
            exact ⟨h1, by omega, h_ck_val _ _ hC k hk⟩
          · simp only [if_neg hr] at hk ⊢
            exact h_md_com r1 k hk
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          obtain ⟨hsh1, hsh2, hsh3, hsh4⟩ := h_rm_seg_shape r sid f l hnn hSm
          have hdef := h_rm_seg_def r sid f l hnn hSm
          have hval := h_rm_seg_val r sid f l hnn hSm
          have hfp := h_rm_replay_pos r sid f l (Or.inl hst) hSm
          have hno : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries sid) = false := by
            intro x hx
            have := (h_md_com r x hx).2.1
            cases hh : FinMap.has x (st.segmentEntries sid)
            · rfl
            · have := ((hdef.2 x).1 hh).1
              omega
          intro _ _ _ _ _ r1 k hk
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, if_pos hdef.1, ↓reduceIte] at hk ⊢
            rw [hcd _ _ _ hno] at hk
            rcases hk with hk | hk
            · obtain ⟨h1, h2, h3⟩ := h_md_com r k hk
              exact ⟨h1, by omega, by rw [hcl _ _ _ hno hk]; exact h3⟩
            · obtain ⟨hk1, hk2⟩ := (hdef.2 k).1 hk
              obtain ⟨h1, h3⟩ := hval k hk1 hk2
              exact ⟨h1, hk2, by rw [hcr _ _ _ hno hk]; exact h3⟩
          · simp only [if_neg hr] at hk ⊢
            exact h_md_com r1 k hk
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
  case com_md =>
    by_cases hA : st.applied r = st.rmHead r
    · simp only [if_pos hA, ite_self]
      intro _ _ _ _ _ _
      exact h_com_md
    · simp only [if_neg hA]
      by_cases hP : st.rmCpNone r = false ∧ st.applied r < st.rmCpSeq r
      · simp only [if_pos hP, ite_self]
        have hcv := h_rm_cp_valid r hnn hP.1
        by_cases hC : th.checkpointHas st.checkpoints (st.rmCpIdSeq r) (st.rmCpIdAk r) = true
        · simp only [if_pos hC]
          have hck := h_ck_shape _ _ hC
          obtain ⟨hck1, hck2, hck3, hck4, hck5, hck6⟩ := hck
          intro _ _ _ _ _ _ r1 k hk hkl
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, ↓reduceIte] at hkl ⊢
            exact (h_ck_dom _ _ hC k).2 ⟨hk, by omega⟩
          · simp only [if_neg hr] at hkl ⊢
            exact h_com_md r1 k hk hkl
        · exact absurd hcv.1 hC
      · simp only [if_neg hP, ite_self]
        have hcp' : st.rmCpNone r = false → st.rmCpSeq r ≤ st.applied r := fun h' => not_lt.mp (fun h2 => hP ⟨h', h2⟩)
        by_cases hG : ∃ i f l, { sid := i, firstSeq := f, lastSeq := l } ∈ st.replicaSegmentRefs r ∧ st.applied r < l
        · simp only [if_pos hG]
          obtain ⟨i0, f0, l0, hm0, hl0⟩ := hG
          obtain ⟨a0, b0, c0, hE0⟩ := h_earliest_exists _ (st.applied r) i0 f0 l0 hm0 hl0
          have hS := hsc _ _ _ _ hE0
          generalize th.segmentChoice (th.earliestRefs (st.replicaSegmentRefs r) (st.applied r)) = S at hS ⊢
          obtain ⟨sid, f, l⟩ := S
          try dsimp only at hS ⊢
          obtain ⟨hSm, hSl, hSmin⟩ := (hre _ _ _ _ _).1 hS
          obtain ⟨hsh1, hsh2, hsh3, hsh4⟩ := h_rm_seg_shape r sid f l hnn hSm
          have hdef := h_rm_seg_def r sid f l hnn hSm
          have hfp := h_rm_replay_pos r sid f l (Or.inl hst) hSm
          have hno : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries sid) = false := by
            intro x hx
            have := (h_md_com r x hx).2.1
            cases hh : FinMap.has x (st.segmentEntries sid)
            · rfl
            · have := ((hdef.2 x).1 hh).1
              omega
          intro _ _ _ _ _ _ r1 k hk hkl
          by_cases hr : r = r1
          · subst hr
            simp only [if_pos rfl, if_pos hdef.1, ↓reduceIte] at hkl ⊢
            rw [hcd _ _ _ hno]
            by_cases hka : k ≤ st.applied r
            · exact Or.inl (h_com_md r k hk hka)
            · right
              apply (hdef.2 k).2
              refine ⟨?_, hkl⟩
              by_contra hfk
              obtain ⟨i2, f2, l2, hm2, hf2, hl2⟩ := h_rm_seg_cover r k hnn hk (by
                split
                · omega
                · rename_i h
                  have := hcp' (by simpa using h)
                  omega) (by omega)
              have hmin := hSmin i2 f2 l2 hm2 (by omega)
              obtain ⟨sh1, sh2, sh3, sh4⟩ := h_rm_seg_shape r i2 f2 l2 hnn hm2
              by_cases hi : i2 = sid
              · omega
              · have := h_rm_seg_disjoint r i2 f2 l2 sid f l hnn hm2 hSm hi (by omega)
                omega
          · simp only [if_neg hr] at hkl ⊢
            exact h_com_md r1 k hk hkl
        · simp only [if_neg hG]
          exfalso
          obtain ⟨i, f, hm⟩ := h_rm_seg_head r hnn (by
            split
            · omega
            · rename_i h
              have := hcp' (by simpa using h)
              omega)
          exact hG ⟨i, f, _, hm, lt_of_le_of_ne hle hA⟩
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/walgit-wal-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Walgit
