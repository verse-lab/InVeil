import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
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

-- lemma module SegMin
section
theorem seg_earliest_exists_aux (b : Int) (s : Finset WalgitData.SegmentRef) :
    (∃ x ∈ s, b < x.lastSeq) →
    ∃ x ∈ s, b < x.lastSeq ∧ ∀ y ∈ s, b < y.lastSeq → x.lastSeq ≤ y.lastSeq := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; obtain ⟨x, hx, _⟩ := h; simp at hx
  | insert a s ha ih =>
    intro h
    by_cases hs : ∃ x ∈ s, b < x.lastSeq
    · obtain ⟨m, hm, hbm, hmin⟩ := ih hs
      by_cases hab : b < a.lastSeq ∧ a.lastSeq < m.lastSeq
      · refine ⟨a, Finset.mem_insert_self a s, hab.1, ?_⟩
        intro y hy hby
        rcases Finset.mem_insert.mp hy with h1 | h1
        · subst h1; exact le_refl _
        · have := hmin y h1 hby; omega
      · refine ⟨m, Finset.mem_insert_of_mem hm, hbm, ?_⟩
        intro y hy hby
        rcases Finset.mem_insert.mp hy with h1 | h1
        · subst h1; omega
        · exact hmin y h1 hby
    · obtain ⟨x, hx, hbx⟩ := h
      rcases Finset.mem_insert.mp hx with h1 | h1
      · subst h1
        refine ⟨x, Finset.mem_insert_self x s, hbx, ?_⟩
        intro y hy hby
        rcases Finset.mem_insert.mp hy with h2 | h2
        · subst h2; exact le_refl _
        · exact absurd ⟨y, h2, hby⟩ hs
      · exact absurd ⟨x, h1, hbx⟩ hs

theorem seg_earliest_exists (s : Finset WalgitData.SegmentRef) (b : Int)
    (h : ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ s ∧ b < l) :
    ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ s ∧ b < l ∧
      ∀ (x x_1 x_2 : Int), WalgitData.SegmentRef.mk x x_1 x_2 ∈ s → b < x_2 → l ≤ x_2 := by
  obtain ⟨i, f, l, hm, hl⟩ := h
  obtain ⟨x, hx, hbx, hmin⟩ := seg_earliest_exists_aux b s ⟨_, hm, hl⟩
  refine ⟨x.sid, x.firstSeq, x.lastSeq, ?_, hbx, ?_⟩
  · cases x; exact hx
  · intro y1 y2 y3 hy hb
    exact hmin ⟨y1, y2, y3⟩ hy hb
end

-- lemma module ReplaySeg
section
theorem seg_choice_spec
    (earliestRefs : Finset WalgitData.SegmentRef → ℤ → Finset WalgitData.SegmentRef)
    (segmentChoice : Finset WalgitData.SegmentRef → WalgitData.SegmentRef)
    (h_ref_earliest : ∀ (s : Finset WalgitData.SegmentRef) (bound i f l : ℤ),
      WalgitData.SegmentRef.mk i f l ∈ earliestRefs s bound ↔
        WalgitData.SegmentRef.mk i f l ∈ s ∧ bound < l ∧
          ∀ (x x_1 x_2 : ℤ), WalgitData.SegmentRef.mk x x_1 x_2 ∈ s → bound < x_2 → l ≤ x_2)
    (h_segment_choose : ∀ (s : Finset WalgitData.SegmentRef) (x x_1 x_2 : ℤ),
      WalgitData.SegmentRef.mk x x_1 x_2 ∈ s →
        WalgitData.SegmentRef.mk (segmentChoice s).sid (segmentChoice s).firstSeq (segmentChoice s).lastSeq ∈ s)
    (S : Finset WalgitData.SegmentRef) (b : ℤ)
    (hex : ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ S ∧ b < l) :
    ∃ c : WalgitData.SegmentRef, segmentChoice (earliestRefs S b) = c ∧
      WalgitData.SegmentRef.mk c.sid c.firstSeq c.lastSeq ∈ S ∧ b < c.lastSeq ∧
      ∀ (x y z : ℤ), WalgitData.SegmentRef.mk x y z ∈ S → b < z → c.lastSeq ≤ z := by
  obtain ⟨i, f, l, hm, hl, hmin⟩ := seg_earliest_exists S b hex
  have hE := (h_ref_earliest S b i f l).2 ⟨hm, hl, hmin⟩
  have hC := h_segment_choose _ i f l hE
  obtain ⟨hCm, hCl, hCmin⟩ := (h_ref_earliest S b _ _ _).1 hC
  exact ⟨_, rfl, hCm, hCl, hCmin⟩

theorem replay_seg_facts (S : Finset WalgitData.SegmentRef) (a w H : ℤ) (com : ℤ → Prop)
    (c : WalgitData.SegmentRef)
    (hS4 : ∀ (i1 f1 l1 i2 f2 l2 : ℤ), WalgitData.SegmentRef.mk i1 f1 l1 ∈ S →
      WalgitData.SegmentRef.mk i2 f2 l2 ∈ S → (i1 = i2 → f1 = f2 → ¬l1 = l2) → f1 ≤ f2 → l1 < f2)
    (hord : ∀ (i f l : ℤ), WalgitData.SegmentRef.mk i f l ∈ S → f ≤ l)
    (hcp : ∀ (i f l : ℤ), WalgitData.SegmentRef.mk i f l ∈ S → w < f)
    (hhead : ∀ (i f l : ℤ), WalgitData.SegmentRef.mk i f l ∈ S → l ≤ H)
    (hSt4 : ∀ (j : ℤ), com j → w < j → j ≤ H →
      ∃ i f l, WalgitData.SegmentRef.mk i f l ∈ S ∧ f ≤ j ∧ j ≤ l)
    (hBnd : a ≤ w ∨ ∃ i f, WalgitData.SegmentRef.mk i f a ∈ S)
    (hwa : w ≤ a)
    (hc : WalgitData.SegmentRef.mk c.sid c.firstSeq c.lastSeq ∈ S)
    (hca : a < c.lastSeq)
    (hmin : ∀ (x y z : ℤ), WalgitData.SegmentRef.mk x y z ∈ S → a < z → c.lastSeq ≤ z) :
    a < c.firstSeq ∧ ∀ k, com k → a < k → k ≤ c.lastSeq → c.firstSeq ≤ k := by
  have hcord := hord _ _ _ hc
  have hcl := hhead _ _ _ hc
  constructor
  · rcases hBnd with h | ⟨i0, f0, h0⟩
    · have := hcp _ _ _ hc; omega
    · have hf0 := hord _ _ _ h0
      by_cases hle : f0 ≤ c.firstSeq
      · exact hS4 _ _ _ _ _ _ h0 hc (fun _ _ h => by omega) hle
      · exfalso
        have := hS4 _ _ _ _ _ _ hc h0 (fun _ _ h => by omega) (by omega)
        omega
  · intro k hk hak hkl
    obtain ⟨i2, f2, l2, h2, hf2, hl2⟩ := hSt4 k hk (by omega) (by omega)
    have hm := hmin _ _ _ h2 (by omega)
    by_contra hlt
    have := hS4 _ _ _ _ _ _ h2 hc (fun _ h _ => by omega) (by omega)
    omega
end

-- TypeOK_1, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_1_idx]
  ∀ i, segDef i → i ≥ 0

invariant [TypeOK_1_key]
  ∀ i, segDef i → (∀ k, FinMap.has k (segmentEntries i) → k ≥ 0)

invariant [TypeOK_1_val]
  ∀ i, segDef i → (∀ k, FinMap.has k (segmentEntries i) → isValue (FinMap.lookup (segmentEntries i) k))

invariant [TypeOK_1_ak]
  ∀ i, segDef i → (segAk i) ≥ 0

-- TypeOK_2, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_2_s]
  ∀ s a, checkpointHas checkpoints s a → s ≥ 0

invariant [TypeOK_2_a]
  ∀ s a, checkpointHas checkpoints s a → a ≥ 0

invariant [TypeOK_2_seq]
  ∀ s a, checkpointHas checkpoints s a → (checkpointSeq checkpoints s a) ≥ 0

invariant [TypeOK_2_key]
  ∀ s a, checkpointHas checkpoints s a → (∀ k, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0)

invariant [TypeOK_2_val]
  ∀ s a, checkpointHas checkpoints s a → (∀ k, FinMap.has k (checkpointAt checkpoints s a) → isValue (FinMap.lookup (checkpointAt checkpoints s a) k))

-- TypeOK_3, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_3_head]
  mHead ≥ 0

invariant [TypeOK_3_segs_i]
  (∀ i f l, mSegs i f l → i ≥ 0)

invariant [TypeOK_3_segs_f]
  (∀ i f l, mSegs i f l → f ≥ 0)

invariant [TypeOK_3_segs_l]
  (∀ i f l, mSegs i f l → l ≥ 0)

invariant [TypeOK_3_cp]
  (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0))

invariant [TypeOK_3_version]
  mVersion ≥ 0

invariant [TypeOK_4]
  ∀ r, rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
    rOperation r = LWrite ∨ rOperation r = LCheckpoint

invariant [TypeOK_5]
  ∀ r, rState r = LIdle ∨ rState r = LGetManifest ∨ rState r = LReplayWal ∨
    rState r = LClaimSlot ∨ rState r = LCasManifest ∨ rState r = LCheckSlot ∨
    rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
    rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LIllegalState

invariant [TypeOK_6]
  ∀ r, rmNone r ∨
    ((rmHead r) ≥ 0 ∧ (∀ i f l, rmSegs r i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
     (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
     (rmVersion r) ≥ 0)

-- TypeOK_7, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_7_key]
  ∀ r k, mdDef r k → k ≥ 0

invariant [TypeOK_7_val]
  ∀ r k, mdDef r k → isValue (mdVal r k)

invariant [TypeOK_8]
  ∀ r, (applied r) ≥ 0

invariant [TypeOK_9]
  ∀ r, pvNone r ∨
    ((TSeq.len (pendingValues r)) ≥ 0 ∧ ∀ i, 1 ≤ i ∧ i ≤ (TSeq.len (pendingValues r)) → isValue (TSeq.nth (pendingValues r) i))

invariant [TypeOK_10]
  ∀ r, psNone r ∨
    ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
     (∀ k, FinMap.has k (pendingEntries r) → k ≥ 0 ∧ isValue (FinMap.lookup (pendingEntries r) k)) ∧ (psAk r) ≥ 0)

invariant [TypeOK_11]
  ∀ r, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)

invariant [TypeOK_12]
  ∀ r, (cand r) ≥ 0

-- TypeOK_13, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_13_len]
  ∀ r, (burnedLen (burned r)) ≥ 0

invariant [TypeOK_13_id]
  ∀ r, (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0)

invariant [TypeOK_13_key]
  ∀ r, (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedKey (burned r) k) ≥ 0)

invariant [TypeOK_14]
  ∀ v, used v → isValue v

invariant [TypeOK_15]
  attemptKey ≥ 0

-- TypeOK_16, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_16_key]
  ∀ k, comDef k → k ≥ 0

invariant [TypeOK_16_val]
  ∀ k, comDef k → isValue (comVal k)

invariant [WGKeys]
  ∀ q1 q2 : replica, q1 ≠ q2 →
    (rState q1 = LCasManifest ∨ rState q1 = LDeleteOwnSegment) →
    (rState q2 = LCasManifest ∨ rState q2 = LDeleteOwnSegment) →
    psAk q1 ≠ psAk q2

-- WGLS, split: each clause below is one conjunct of the source clause.
invariant [WGLS_ak]
  ∀ i : Int, segDef i →
    segAk i ≥ 0

invariant [WGLS_ak_lt]
  ∀ i : Int, segDef i →
    segAk i < attemptKey

invariant [WGLS_key]
  ∀ i : Int, segDef i →
    (∀ k : Int, FinMap.has k (segmentEntries i) → k ≥ 0)

invariant [WGLS_val]
  ∀ i : Int, segDef i →
    (∀ k : Int, FinMap.has k (segmentEntries i) → isValue (FinMap.lookup (segmentEntries i) k))

-- WGCP, split: each clause below is one conjunct of the source clause.
invariant [WGCP_ak_lt]
  ∀ s a : Int, checkpointHas checkpoints s a →
    a < attemptKey

invariant [WGCP_seq]
  ∀ s a : Int, checkpointHas checkpoints s a →
    checkpointSeq checkpoints s a ≥ 0

invariant [WGCP_key]
  ∀ s a : Int, checkpointHas checkpoints s a →
    (∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0)

invariant [WGCP_val]
  ∀ s a : Int, checkpointHas checkpoints s a →
    (∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) →
      isValue (FinMap.lookup (checkpointAt checkpoints s a) k))

invariant [WGAux_1]
  ∀ k : Int, comDef k → isValue (comVal k)

-- WGAux_2, split: each clause below is one conjunct of the source clause.
invariant [WGAux_2_lo]
  ∀ k : Int, comDef k → 1 ≤ k

invariant [WGAux_2_hi]
  ∀ k : Int, comDef k → k ≤ mHead

invariant [WGAux_3]
  mHead = 0 ∨ comDef mHead

invariant [WMOK_S2]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  wcp mCpNone mCpSeq ≤ mHead

-- WMOK_S3, split: each clause below is one conjunct of the source clause.
invariant [WMOK_S3_id]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ i f l : Int, mSegs i f l →
    i = f

invariant [WMOK_S3_first]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ i f l : Int, mSegs i f l →
    1 ≤ f

invariant [WMOK_S3_order]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ i f l : Int, mSegs i f l →
    f ≤ l

invariant [WMOK_S3_head]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ i f l : Int, mSegs i f l →
    l ≤ mHead

invariant [WMOK_S3_cp]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ i f l : Int, mSegs i f l →
    wcp mCpNone mCpSeq < f

invariant [WMOK_S4]
  ∀ i1 f1 l1 i2 f2 l2 : Int, mSegs i1 f1 l1 → mSegs i2 f2 l2 →
    ¬ (i1 = i2 ∧ f1 = f2 ∧ l1 = l2) → f1 ≤ f2 → l1 < f2

-- WMOK_St2, split: each clause below is one conjunct of the source clause.
invariant [WMOK_St2_idseq]
  ¬ mCpNone →
    mCpIdSeq ≥ 0

invariant [WMOK_St2_idak]
  ¬ mCpNone →
    mCpIdAk ≥ 0

invariant [WMOK_St2_seq_nonneg]
  ¬ mCpNone →
    mCpSeq ≥ 0

invariant [WMOK_St2_has]
  ¬ mCpNone →
    checkpointHas checkpoints mCpIdSeq mCpIdAk

invariant [WMOK_St2_seq]
  ¬ mCpNone →
    checkpointSeq checkpoints mCpIdSeq mCpIdAk = mCpSeq

invariant [WMOK_St2_def_com]
  ¬ mCpNone →
    ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k → comDef k

invariant [WMOK_St2_def_le]
  ¬ mCpNone →
    ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k → k ≤ mCpSeq

invariant [WMOK_St2_com_def]
  ¬ mCpNone →
    ∀ k : Int, comDef k → k ≤ mCpSeq → directCheckpointDef mCpIdSeq mCpIdAk k

invariant [WMOK_St2_val]
  ¬ mCpNone →
    ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k →
    directCheckpointVal mCpIdSeq mCpIdAk k = comVal k

invariant [WMOK_St2_com]
  ¬ mCpNone →
    comDef mCpSeq

-- WMOK_St3, split: each clause below is one conjunct of the source clause.
invariant [WMOK_St3_seg]
  ∀ i f l : Int, mSegs i f l →
    segDef i

invariant [WMOK_St3_com]
  ∀ i f l : Int, mSegs i f l →
    comDef i

invariant [WMOK_St3_com_range]
  ∀ i f l : Int, mSegs i f l →
    ∀ k : Int, f ≤ k → k ≤ l → comDef k

invariant [WMOK_St3_has_lo]
  ∀ i f l : Int, mSegs i f l →
    ∀ k : Int, FinMap.has k (segmentEntries i) → f ≤ k

invariant [WMOK_St3_has_hi]
  ∀ i f l : Int, mSegs i f l →
    ∀ k : Int, FinMap.has k (segmentEntries i) → k ≤ l

invariant [WMOK_St3_range_has]
  ∀ i f l : Int, mSegs i f l →
    ∀ k : Int, f ≤ k → k ≤ l → FinMap.has k (segmentEntries i)

invariant [WMOK_St3_val]
  ∀ i f l : Int, mSegs i f l →
    ∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k

invariant [WMOK_St3_ak]
  ∀ i f l : Int, mSegs i f l →
    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) → segAk i ≠ psAk q

invariant [WMOK_St4]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ j : Int, comDef j → wcp mCpNone mCpSeq < j → j ≤ mHead →
    ∃ i f l : Int, mSegs i f l ∧ f ≤ j ∧ j ≤ l

invariant [WRInv_1]
  ∀ q : replica, rState q = LIdle ∨ rState q = LReplayWal ∨ rState q = LClaimSlot ∨
    rState q = LCasManifest ∨ rState q = LCheckSlot ∨ rState q = LDeleteOwnSegment ∨
    rState q = LDeleteBurnedSegments ∨ rState q = LReady ∨ rState q = LCommitCheckpoint

invariant [WRInv_2]
  ∀ q : replica, applied q ≤ mHead

-- WRInv_3, split: each clause below is one conjunct of the source clause.
invariant [WRInv_3_md_com]
  ∀ q : replica,
    ∀ k : Int, mdDef q k → comDef k

invariant [WRInv_3_md_le]
  ∀ q : replica,
    ∀ k : Int, mdDef q k → k ≤ applied q

invariant [WRInv_3_com_md]
  ∀ q : replica,
    ∀ k : Int, comDef k → k ≤ applied q → mdDef q k

invariant [WRInv_3_val]
  ∀ q : replica,
    ∀ k : Int, mdDef q k → mdVal q k = comVal k

invariant [WRInv_4]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, applied q ≤ wcp mCpNone mCpSeq ∨ ∃ i f : Int, mSegs i f (applied q)

-- WRInv_5_S1, split: each clause below is one conjunct of the source clause.
invariant [WRInv_5_S1_some]
  ∀ q : replica, rState q ≠ LIdle →
    ¬ rmNone q

invariant [WRInv_5_S1_head]
  ∀ q : replica, rState q ≠ LIdle →
    rmHead q ≥ 0

invariant [WRInv_5_S1_segs_i]
  ∀ q : replica, rState q ≠ LIdle →
    (∀ i f l, rmSegs q i f l → i ≥ 0)

invariant [WRInv_5_S1_segs_f]
  ∀ q : replica, rState q ≠ LIdle →
    (∀ i f l, rmSegs q i f l → f ≥ 0)

invariant [WRInv_5_S1_segs_l]
  ∀ q : replica, rState q ≠ LIdle →
    (∀ i f l, rmSegs q i f l → l ≥ 0)

invariant [WRInv_5_S1_cp]
  ∀ q : replica, rState q ≠ LIdle →
    (rmCpNone q ∨ (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0))

invariant [WRInv_5_S1_version]
  ∀ q : replica, rState q ≠ LIdle →
    rmVersion q ≥ 0

invariant [WRInv_5_S2]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → wcp (rmCpNone q) (rmCpSeq q) ≤ rmHead q

-- WRInv_5_S3, split: each clause below is one conjunct of the source clause.
invariant [WRInv_5_S3_id]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    i = f

invariant [WRInv_5_S3_first]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    1 ≤ f

invariant [WRInv_5_S3_order]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    f ≤ l

invariant [WRInv_5_S3_head]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    l ≤ rmHead q

invariant [WRInv_5_S3_cp]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    wcp (rmCpNone q) (rmCpSeq q) < f

invariant [WRInv_5_S4]
  ∀ q : replica, rState q ≠ LIdle →
    ∀ i1 f1 l1 i2 f2 l2 : Int, rmSegs q i1 f1 l1 → rmSegs q i2 f2 l2 →
      ¬ (i1 = i2 ∧ f1 = f2 ∧ l1 = l2) → f1 ≤ f2 → l1 < f2

invariant [WRInv_5_St1]
  ∀ q : replica, rState q ≠ LIdle → rmHead q = 0 ∨ comDef (rmHead q)

-- WRInv_5_St2, split: each clause below is one conjunct of the source clause.
invariant [WRInv_5_St2_idseq]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    (rmCpIdSeq q) ≥ 0

invariant [WRInv_5_St2_idak]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    (rmCpIdAk q) ≥ 0

invariant [WRInv_5_St2_seq_nonneg]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    (rmCpSeq q) ≥ 0

invariant [WRInv_5_St2_has]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    checkpointHas checkpoints (rmCpIdSeq q) (rmCpIdAk q)

invariant [WRInv_5_St2_seq]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    checkpointSeq checkpoints (rmCpIdSeq q) (rmCpIdAk q) = (rmCpSeq q)

invariant [WRInv_5_St2_def_com]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k → comDef k

invariant [WRInv_5_St2_def_le]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k → k ≤ (rmCpSeq q)

invariant [WRInv_5_St2_com_def]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    ∀ k : Int, comDef k → k ≤ (rmCpSeq q) → directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k

invariant [WRInv_5_St2_val]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k →
    directCheckpointVal (rmCpIdSeq q) (rmCpIdAk q) k = comVal k

invariant [WRInv_5_St2_com]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    comDef (rmCpSeq q)

-- WRInv_5_St3, split: each clause below is one conjunct of the source clause.
invariant [WRInv_5_St3_seg]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    segDef i

invariant [WRInv_5_St3_com]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    comDef i

invariant [WRInv_5_St3_com_range]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ k : Int, f ≤ k → k ≤ l → comDef k

invariant [WRInv_5_St3_has_lo]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ k : Int, FinMap.has k (segmentEntries i) → f ≤ k

invariant [WRInv_5_St3_has_hi]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ k : Int, FinMap.has k (segmentEntries i) → k ≤ l

invariant [WRInv_5_St3_range_has]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ k : Int, f ≤ k → k ≤ l → FinMap.has k (segmentEntries i)

invariant [WRInv_5_St3_val]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k

invariant [WRInv_5_St3_ak]
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    ∀ p : replica, (rState p = LCasManifest ∨ rState p = LDeleteOwnSegment) → segAk i ≠ psAk p

invariant [WRInv_5_St4]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ j : Int, comDef j →
    wcp (rmCpNone q) (rmCpSeq q) < j → j ≤ rmHead q →
    ∃ i f l : Int, rmSegs q i f l ∧ f ≤ j ∧ j ≤ l

invariant [WRInv_5_R1]
  ∀ q : replica, rState q ≠ LIdle → rmHead q ≤ mHead

invariant [WRInv_5_R2]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q ≤ mVersion

-- WRInv_5_R3, split: each clause below is one conjunct of the source clause.
invariant [WRInv_5_R3_some]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    ¬ rmNone q

invariant [WRInv_5_R3_head]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    rmHead q = mHead

invariant [WRInv_5_R3_refs]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    replicaSegmentRefs q = mSegmentRefs

invariant [WRInv_5_R3_cp_none]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    rmCpNone q → mCpNone

invariant [WRInv_5_R3_cp_some]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    mCpNone → rmCpNone q

invariant [WRInv_5_R3_idseq]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    ¬ mCpNone → rmCpIdSeq q = mCpIdSeq

invariant [WRInv_5_R3_idak]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    ¬ mCpNone → rmCpIdAk q = mCpIdAk

invariant [WRInv_5_R3_seq]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    ¬ mCpNone → rmCpSeq q = mCpSeq

invariant [WRInv_5_R3_version]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    rmVersion q = mVersion

invariant [WRInv_5_R4]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → wcp (rmCpNone q) (rmCpSeq q) ≤ wcp mCpNone mCpSeq

invariant [WRInv_5_R5]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
    mSegs i f l ∨ l ≤ wcp mCpNone mCpSeq

invariant [WRInv_5_Bnd]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q ≠ LIdle →
    applied q ≤ wcp (rmCpNone q) (rmCpSeq q) ∨ ∃ i f : Int, rmSegs q i f (applied q)

invariant [WRInv_5_Head]
  ∀ q : replica, rState q ≠ LIdle → applied q ≤ rmHead q

invariant [WRInv_6]
  ∀ q : replica,
    (rState q = LReady ∨ rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨
      rState q = LDeleteBurnedSegments ∨ rState q = LCommitCheckpoint) →
    applied q = rmHead q

invariant [WRInv_7]
  ∀ q : replica, rState q = LReady → rOperation q = LReady

invariant [WRInv_8]
  ∀ q : replica, rState q = LReplayWal → rOperation q = LReplicate ∨ rOperation q = LWrite

invariant [WRInv_9]
  ∀ q : replica, rState q = LReplayWal → rOperation q = LWrite → cand q = rmHead q + 1

-- WRInv_10, split: each clause below is one conjunct of the source clause.
invariant [WRInv_10_some]
  ∀ q : replica,
    ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
      (rState q = LReplayWal ∧ rOperation q = LWrite)) →
    ¬ pvNone q

invariant [WRInv_10_len]
  ∀ q : replica,
    ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
      (rState q = LReplayWal ∧ rOperation q = LWrite)) →
    TSeq.len (pendingValues q) ≥ 0

invariant [WRInv_10_val]
  ∀ q : replica,
    ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
      (rState q = LReplayWal ∧ rOperation q = LWrite)) →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (pendingValues q) → isValue (TSeq.nth (pendingValues q) i)

invariant [WRInv_10_nonempty]
  ∀ q : replica,
    ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
      (rState q = LReplayWal ∧ rOperation q = LWrite)) →
    TSeq.len (pendingValues q) ≥ 1

invariant [WRInv_11]
  ∀ q : replica,
    (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨
      rState q = LDeleteOwnSegment ∨ rState q = LDeleteBurnedSegments) →
    rOperation q = LWrite

-- WRInv_12, split: each clause below is one conjunct of the source clause.
invariant [WRInv_12_cand]
  ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
    applied q < cand q

invariant [WRInv_12_burned_lo]
  ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
    ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → applied q < burnedId (burned q) k

invariant [WRInv_12_burned_hi]
  ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
    ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → burnedId (burned q) k < cand q

-- WRInv_13, split: each clause below is one conjunct of the source clause.
invariant [WRInv_13_id]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psId q ≥ 0

invariant [WRInv_13_first]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psFirst q ≥ 0

invariant [WRInv_13_last]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psLast q ≥ 0

invariant [WRInv_13_id_first]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psId q = psFirst q

invariant [WRInv_13_order]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psFirst q ≤ psLast q

invariant [WRInv_13_has_lo]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    ∀ k : Int, FinMap.has k (pendingEntries q) → psFirst q ≤ k

invariant [WRInv_13_has_hi]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    ∀ k : Int, FinMap.has k (pendingEntries q) → k ≤ psLast q

invariant [WRInv_13_range_has]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    ∀ k : Int, psFirst q ≤ k → k ≤ psLast q → FinMap.has k (pendingEntries q)

invariant [WRInv_13_val]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    ∀ k : Int, psFirst q ≤ k → k ≤ psLast q → isValue (FinMap.lookup (pendingEntries q) k)

invariant [WRInv_13_ak]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psAk q ≥ 0

invariant [WRInv_13_ak_lt]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    psAk q < attemptKey

invariant [WRInv_13_applied]
  ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
    applied q < psFirst q

invariant [WRInv_14]
  ∀ q : replica, rState q = LCasManifest → psFirst q = cand q

-- WRInv_15, split: each clause below is one conjunct of the source clause.
invariant [WRInv_15_seg]
  ∀ q : replica, rState q = LCasManifest → applied q = mHead →
    segDef (psId q)

invariant [WRInv_15_entries]
  ∀ q : replica, rState q = LCasManifest → applied q = mHead →
    segmentEntries (psId q) = pendingEntries q

invariant [WRInv_15_ak]
  ∀ q : replica, rState q = LCasManifest → applied q = mHead →
    segAk (psId q) = psAk q

invariant [WRInv_16]
  ∀ q : replica, ¬ (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) → psNone q

-- WRInv_17, split: each clause below is one conjunct of the source clause.
invariant [WRInv_17_len]
  ∀ q : replica, rState q = LDeleteBurnedSegments →
    burnedLen (burned q) ≥ 1

invariant [WRInv_17_uncommitted]
  ∀ q : replica, rState q = LDeleteBurnedSegments →
    ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → ¬ comDef (burnedId (burned q) k)

invariant [WRInv_17_head]
  ∀ q : replica, rState q = LDeleteBurnedSegments →
    ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → burnedId (burned q) k < mHead

invariant [WRInv_18]
  ∀ q : replica,
    ¬ (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨
      rState q = LDeleteOwnSegment ∨ rState q = LDeleteBurnedSegments) →
    burned q = burnedEmpty

-- WRInv_19, split: each clause below is one conjunct of the source clause.
invariant [WRInv_19_op]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    rOperation q = LCheckpoint

invariant [WRInv_19_some]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ¬ pcpNone q

invariant [WRInv_19_idseq]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    (pcpIdSeq q) ≥ 0

invariant [WRInv_19_idak]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    (pcpIdAk q) ≥ 0

invariant [WRInv_19_seq_nonneg]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    (pcpSeq q) ≥ 0

invariant [WRInv_19_has]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    checkpointHas checkpoints (pcpIdSeq q) (pcpIdAk q)

invariant [WRInv_19_seq]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    checkpointSeq checkpoints (pcpIdSeq q) (pcpIdAk q) = (pcpSeq q)

invariant [WRInv_19_def_com]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k → comDef k

invariant [WRInv_19_def_le]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k → k ≤ (pcpSeq q)

invariant [WRInv_19_com_def]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ∀ k : Int, comDef k → k ≤ (pcpSeq q) → directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k

invariant [WRInv_19_val]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k →
    directCheckpointVal (pcpIdSeq q) (pcpIdAk q) k = comVal k

invariant [WRInv_19_com]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    comDef (pcpSeq q)

invariant [WRInv_19_cp]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    wcp (rmCpNone q) (rmCpSeq q) < pcpSeq q

invariant [WRInv_19_seg]
  let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
  ∀ q : replica, rState q = LCommitCheckpoint →
    ∃ i f : Int, rmSegs q i f (pcpSeq q)

-- Model safety properties, each derived in one state from the given clauses
-- (no given clause is changed; these add only derivation goals).
derive [TypeOK] from [TypeOK_1_idx, TypeOK_1_key, TypeOK_1_val, TypeOK_1_ak, TypeOK_2_s, TypeOK_2_a, TypeOK_2_seq, TypeOK_2_key, TypeOK_2_val, TypeOK_3_head, TypeOK_3_segs_i, TypeOK_3_segs_f, TypeOK_3_segs_l, TypeOK_3_cp, TypeOK_3_version, TypeOK_4, TypeOK_5, TypeOK_6, TypeOK_7_key, TypeOK_7_val, TypeOK_8, TypeOK_9, TypeOK_10, TypeOK_11, TypeOK_12, TypeOK_13_len, TypeOK_13_id, TypeOK_13_key, TypeOK_14, TypeOK_15, TypeOK_16_key, TypeOK_16_val]

derive [ValidReplicas] from [WRInv_1, WRInv_7]

derive [ValidManifest] from [WMOK_S4, WMOK_S2, WMOK_St4, WGAux_3, TypeOK_3_cp, WMOK_S3_head, WMOK_S3_order, WGAux_2_lo, WGAux_2_hi]

derive [ValidLogSegments] from [WMOK_St3_seg, WMOK_S3_order, WMOK_St3_range_has, WMOK_St3_has_lo, WMOK_St3_has_hi]

derive [ReplicaStateIsCommittedPrefix] from [WRInv_3_md_com, WRInv_3_md_le, WRInv_3_com_md, WRInv_3_val]

derive [ManifestRepresentsCommittedState] from [WGAux_2_lo, WGAux_2_hi, TypeOK_3_cp, WMOK_St4, WMOK_St3_seg, WMOK_St3_range_has, WMOK_St3_val, WMOK_St2_com_def, WMOK_St2_val, WMOK_St2_com, WMOK_St2_def_le]

derive [ConsistentReads] from [WRInv_3_md_com, WRInv_3_com_md, WRInv_3_val, WGAux_2_hi]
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
        (@WMOK_St3_seg ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
            burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
            (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
            entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
            (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
            (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
            pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
            manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
            th st) →
          (@WMOK_S3_order ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
              burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
              (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap
              entryMap_dec_eq entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited
              (Finset value) (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
              (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
              pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
              manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
              ρ_sub th st) →
            (@WMOK_St3_range_has ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
                checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq pendingSeq_inhabited
                pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel rlabel_dec_eq
                rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@WMOK_St3_has_lo ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                  burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
                  (@_root_.Walgit.proof_inst.segmentSet_dec_eq) (@_root_.Walgit.proof_inst.segmentSet_inhabited)
                  (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq entryMap_inhabited entries checkpointMap
                  checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
                  (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
                  (@_root_.Walgit.proof_inst.valueSet_inhabited value)
                  (@_root_.Walgit.proof_inst.values value value_dec_eq) pendingSeq pendingSeq_dec_eq
                  pendingSeq_inhabited pending manifestReading manifestReading_dec_eq manifestReading_inhabited rlabel
                  rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@WMOK_St3_has_hi ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited
                    burnedSeq burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef)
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
  unveil_named
  intro hmem
  have hseg := h_WMOK_St3_seg i f l hmem
  have hord := h_WMOK_S3_order i f l hmem
  have hrh := h_WMOK_St3_range_has i f l hmem
  have hlo := h_WMOK_St3_has_lo i f l hmem
  have hhi := h_WMOK_St3_has_hi i f l hmem
  rw [if_pos hseg]
  exact ⟨Or.inl ⟨hrh f (le_refl _) hord, fun y hy => hlo y hy⟩, Or.inl ⟨hrh l hord (le_refl _), fun y hy => hhi y hy⟩⟩

@[veil]
theorem ClaimFreeLogSlot_WRInv_13_has_lo (ρ : Type) (σ : Type) (replica : Type)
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
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WRInv_13_has_lo ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_13_has_lo] (assumptions := [entries_from_seq_domain, entries_from_none_domain])
  intro hst
  split
  · intro q hq k hk
    by_cases hrq : r = q
    · subst hrq; simp at hq; grind
    · simp only [hrq, if_false] at hq; exact h_WRInv_13_has_lo q hq k hk
  · intro q hq k hk
    by_cases hrq : r = q
    · subst hrq
      simp only [if_true] at hk ⊢
      split at hk
      · rw [h_entries_from_none_domain] at hk; simp [inRange] at hk; omega
      · rw [h_entries_from_seq_domain] at hk; simp [inRange] at hk; omega
    · grind

@[veil]
theorem ClaimFreeLogSlot_WGLS_key (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WGLS_key ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WGLS_key, TypeOK_12] (assumptions := [entries_from_seq_domain, entries_from_none_domain])
  intro hst
  split
  · exact h_WGLS_key
  · intro i hi k hk
    by_cases hci : st.cand r = i
    · subst hci
      have h12 := h_TypeOK_12 r
      simp only [if_true] at hk
      split at hk
      · rw [h_entries_from_none_domain] at hk; simp [inRange] at hk; omega
      · rw [h_entries_from_seq_domain] at hk; simp [inRange] at hk; omega
    · simp only [hci, if_false] at hk
      exact h_WGLS_key i (hi hci) k hk

@[veil]
theorem ClaimFreeLogSlot_TypeOK_1_key (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@TypeOK_1_key ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_1_key, TypeOK_12] (assumptions := [entries_from_seq_domain, entries_from_none_domain])
  intro hst
  split
  · exact h_TypeOK_1_key
  · intro i hi k hk
    by_cases hci : st.cand r = i
    · subst hci
      have h12 := h_TypeOK_12 r
      simp only [if_true] at hk
      split at hk
      · rw [h_entries_from_none_domain] at hk; simp [inRange] at hk; omega
      · rw [h_entries_from_seq_domain] at hk; simp [inRange] at hk; omega
    · simp only [hci, if_false] at hk
      exact h_TypeOK_1_key i (hi hci) k hk

@[veil]
theorem ClaimFreeLogSlot_WGLS_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WGLS_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WGLS_val, WRInv_10_some, WRInv_10_val] (assumptions := [entries_from_seq_domain, entries_from_seq_data])
  intro hst
  split
  · exact h_WGLS_val
  · intro i hi k hk
    by_cases hci : st.cand r = i
    · subst hci
      have hpv : st.pvNone r = false := h_WRInv_10_some r (Or.inl (Or.inl hst))
      have hv := h_WRInv_10_val r (Or.inl (Or.inl hst))
      simp only [if_true] at hk ⊢
      rw [if_neg (by simp [hpv])] at hk ⊢
      rw [h_entries_from_seq_domain] at hk
      have hk' := hk
      simp [inRange] at hk'
      rw [h_entries_from_seq_data _ _ _ _ hk]
      exact hv _ (by omega) (by omega)
    · simp only [hci, if_false] at hk ⊢
      exact h_WGLS_val i (hi hci) k hk

@[veil]
theorem ClaimFreeLogSlot_TypeOK_1_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@TypeOK_1_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_1_val, WRInv_10_some, WRInv_10_val] (assumptions := [entries_from_seq_domain, entries_from_seq_data])
  intro hst
  split
  · exact h_TypeOK_1_val
  · intro i hi k hk
    by_cases hci : st.cand r = i
    · subst hci
      have hpv : st.pvNone r = false := h_WRInv_10_some r (Or.inl (Or.inl hst))
      have hv := h_WRInv_10_val r (Or.inl (Or.inl hst))
      simp only [if_true] at hk ⊢
      rw [if_neg (by simp [hpv])] at hk ⊢
      rw [h_entries_from_seq_domain] at hk
      have hk' := hk
      simp [inRange] at hk'
      rw [h_entries_from_seq_data _ _ _ _ hk]
      exact hv _ (by omega) (by omega)
    · simp only [hci, if_false] at hk ⊢
      exact h_TypeOK_1_val i (hi hci) k hk

@[veil]
theorem ClaimFreeLogSlot_TypeOK_10 (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@TypeOK_10 ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_10, TypeOK_12, TypeOK_15, WRInv_10_some, WRInv_10_val, WRInv_10_nonempty] (assumptions := [entries_from_seq_domain, entries_from_seq_data])
  intro hst
  split
  · exact h_TypeOK_10
  · intro q
    by_cases hrq : r = q
    · subst hrq
      right
      have hpv : st.pvNone r = false := h_WRInv_10_some r (Or.inl (Or.inl hst))
      have hne := h_WRInv_10_nonempty r (Or.inl (Or.inl hst))
      have hv := h_WRInv_10_val r (Or.inl (Or.inl hst))
      have h12 := h_TypeOK_12 r
      have h15 := h_TypeOK_15
      simp only [if_true]
      rw [if_neg (by simp [hpv])]
      refine ⟨h12, h12, by omega, ?_, h15⟩
      intro k hk
      rw [h_entries_from_seq_domain] at hk
      have hk' := hk
      simp [inRange] at hk'
      rw [h_entries_from_seq_data _ _ _ _ hk]
      exact ⟨by omega, hv _ (by omega) (by omega)⟩
    · have := h_TypeOK_10 q
      simp only [hrq, if_false, not_false_eq_true, true_and]
      exact this

@[veil]
theorem ClaimFreeLogSlot_WRInv_13_has_hi (ρ : Type) (σ : Type) (replica : Type)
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
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WRInv_13_has_hi ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_13_has_hi] (assumptions := [entries_from_seq_domain, entries_from_none_domain])
  intro hst
  split
  · intro q hq k hk
    by_cases hrq : r = q
    · subst hrq; simp at hq; grind
    · simp only [hrq, if_false] at hq ⊢; exact h_WRInv_13_has_hi q hq k hk
  · intro q hq k hk
    by_cases hrq : r = q
    · subst hrq
      simp only [if_true] at hk ⊢
      split at hk
      · rw [h_entries_from_none_domain] at hk; simp [inRange] at hk; omega
      · rw [h_entries_from_seq_domain] at hk; simp [inRange] at hk; omega
    · grind

@[veil]
theorem ClaimFreeLogSlot_WRInv_13_range_has (ρ : Type) (σ : Type) (replica : Type)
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
        (@ClaimFreeLogSlot.ext ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WRInv_13_range_has ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_13_range_has] (assumptions := [entries_from_seq_domain, entries_from_none_domain])
  intro hst
  split
  · intro q hq k hk1 hk2
    by_cases hrq : r = q
    · subst hrq; simp at hq; grind
    · simp only [hrq, if_false] at hq ⊢; exact h_WRInv_13_range_has q hq k hk1 hk2
  · intro q hq k hk1 hk2
    by_cases hrq : r = q
    · subst hrq
      simp only [if_true] at hk1 hk2 ⊢
      split
      · rw [h_entries_from_none_domain]; simp [inRange]; omega
      · rw [h_entries_from_seq_domain]; simp [inRange]; omega
    · grind

@[veil]
theorem ClaimFreeLogSlot_WRInv_13_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          r)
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
        (@WRInv_13_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_13_val, WRInv_10_some, WRInv_10_val] (assumptions := [entries_from_seq_domain, entries_from_seq_data])
  intro hst
  split
  · intro q hq k hk1 hk2
    by_cases hrq : r = q
    · subst hrq; simp at hq; grind
    · simp only [hrq, if_false] at hq ⊢; exact h_WRInv_13_val q hq k hk1 hk2
  · intro q hq k hk1 hk2
    by_cases hrq : r = q
    · subst hrq
      simp only [if_true] at hk1 hk2 ⊢
      have hpv : st.pvNone r = false := h_WRInv_10_some r (Or.inl (Or.inl hst))
      have hv := h_WRInv_10_val r (Or.inl (Or.inl hst))
      rw [if_neg (by simp [hpv])]
      have hin : inRange (st.cand r) (st.cand r + TSeq.len (st.pendingValues r) - 1) k = true := by simp [inRange]; omega
      rw [h_entries_from_seq_data _ _ _ _ hin]
      exact hv _ (by omega) (by omega)
    · grind

@[veil]
theorem StartPublish_TypeOK_9 (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          StartPublish_dec_0 r)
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
        (@TypeOK_9 ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_9] (assumptions := [set_to_seq])
  intro _ _ _ hvs _ q
  have hvs' := fun v hv => (hvs v hv).1
  obtain ⟨hlen, -, hmem, -⟩ := h_set_to_seq vs hvs'
  by_cases hrq : r = q
  · subst hrq
    right
    simp only [if_true]
    refine ⟨hlen, ?_⟩
    intro i hi1 hi2
    have := hmem i (by simp [inRange]; omega)
    exact (hvs _ this).1
  · have := h_TypeOK_9 q
    simp only [hrq, if_false, not_false_eq_true, true_and]
    exact this

@[veil]
theorem StartPublish_WRInv_10_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub
          StartPublish_dec_0 r)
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
        (@WRInv_10_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_10_val] (assumptions := [set_to_seq])
  intro _ _ _ hvs _ q hq i hi1 hi2
  by_cases hrq : r = q
  · subst hrq
    simp only [if_true] at hi2 ⊢
    have hvs' := fun v hv => (hvs v hv).1
    obtain ⟨hlen, -, hmem, -⟩ := h_set_to_seq vs hvs'
    have := hmem i (by simp [inRange]; omega)
    exact (hvs _ this).1
  · simp only [hrq, if_false] at hq hi2 ⊢
    first
    | exact h_WRInv_10_val q hq i hi1 hi2
    | (simp at hq; exact h_WRInv_10_val q hq i hi1 hi2)
    | grind

@[veil]
theorem ReplayWAL_TypeOK_8 (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@TypeOK_8 ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_8, WRInv_5_St2_has, TypeOK_2_seq] (assumptions := [ref_earliest, segment_choose])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_TypeOK_8
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          exact h_TypeOK_2_seq _ _ hcpH
        · simp only [hrq, if_false]
          exact h_TypeOK_8 q
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          have := h_TypeOK_8 r
          omega
        · simp only [hrq, if_false]
          exact h_TypeOK_8 q
      · exact h_TypeOK_8

@[veil]
theorem ReplayWAL_TypeOK_7_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@TypeOK_7_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_7_val, WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, TypeOK_1_val, TypeOK_2_val, WRInv_5_St2_has] (assumptions := [ref_earliest, segment_choose, entries_concat_domain, entries_concat_left, entries_concat_right])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_TypeOK_7_val
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          exact h_TypeOK_2_val _ _ hcpH k hk
        · simp only [hrq, if_false] at hk ⊢
          exact h_TypeOK_7_val q k hk
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          rw [if_pos hseg] at hk ⊢
          have hk2 := (h_entries_concat_domain _ _ k hdisj).1 hk
          rcases hk2 with hk2 | hk2
          · rw [h_entries_concat_left _ _ _ hdisj hk2]; exact h_TypeOK_7_val r k hk2
          · rw [h_entries_concat_right _ _ _ hdisj hk2]; exact h_TypeOK_1_val _ hseg k hk2
        · simp only [hrq, if_false] at hk ⊢
          exact h_TypeOK_7_val q k hk
      · exact h_TypeOK_7_val

@[veil]
theorem ReplayWAL_TypeOK_7_key (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@TypeOK_7_key ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [TypeOK_7_key, WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, TypeOK_1_key, TypeOK_2_key, WRInv_5_St2_has] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_TypeOK_7_key
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk
          exact h_TypeOK_2_key _ _ hcpH k hk
        · simp only [hrq, if_false] at hk
          exact h_TypeOK_7_key q k hk
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk
          rw [if_pos hseg, h_entries_concat_domain _ _ _ hdisj] at hk
          rcases hk with hk | hk
          · exact h_TypeOK_7_key r k hk
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm k hk; have := h_TypeOK_8 r; omega
        · simp only [hrq, if_false] at hk
          exact h_TypeOK_7_key q k hk
      · exact h_TypeOK_7_key

@[veil]
theorem ReplayWAL_WRInv_3_com_md (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_3_com_md ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_3_com_md, WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, WRInv_5_St3_range_has, WRInv_5_St2_has, WRInv_5_St2_seq, WRInv_5_St2_com_def] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_3_com_md
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk hkq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hkq ⊢
          have hseq := h_WRInv_5_St2_seq r hne hB.1
          have := h_WRInv_5_St2_com_def r hne hB.1 k hk (by omega)
          rw [if_pos hcpH] at this
          exact this
        · simp only [hrq, if_false] at hkq ⊢
          exact h_WRInv_3_com_md q k hk hkq
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk hkq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hkq ⊢
          rw [if_pos hseg, h_entries_concat_domain _ _ _ hdisj]
          by_cases hka : k ≤ st.applied r
          · exact Or.inl (h_WRInv_3_com_md r k hk hka)
          · right
            exact h_WRInv_5_St3_range_has r hne _ _ _ hCm k (hcov k hk (by omega) hkq) hkq
        · simp only [hrq, if_false] at hkq ⊢
          exact h_WRInv_3_com_md q k hk hkq
      · exact h_WRInv_3_com_md

@[veil]
theorem ReplayWAL_WRInv_2 (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_2 ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_2, WRInv_5_St2_has, WRInv_5_St2_seq, WRInv_5_S2, WRInv_5_R1, WRInv_5_S3_head] (assumptions := [ref_earliest, segment_choose])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_2
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          have h1 := h_WRInv_5_St2_seq r hne hB.1
          have h2 := h_WRInv_5_S2 r hne
          have h3 := h_WRInv_5_R1 r hne
          simp [hB.1] at h2
          omega
        · simp only [hrq, if_false]
          exact h_WRInv_2 q
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          have h1 := h_WRInv_5_S3_head r hne _ _ _ hCm
          have h2 := h_WRInv_5_R1 r hne
          omega
        · simp only [hrq, if_false]
          exact h_WRInv_2 q
      · exact h_WRInv_2

@[veil]
theorem ReplayWAL_WRInv_3_md_com (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_3_md_com ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_3_md_com, WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, WRInv_5_St3_has_hi, WRInv_5_St3_com_range, WRInv_5_St2_has, WRInv_5_St2_def_com] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_3_md_com
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk
          have := h_WRInv_5_St2_def_com r hne hB.1 k
          rw [if_pos hcpH] at this
          exact this hk
        · simp only [hrq, if_false] at hk
          exact h_WRInv_3_md_com q k hk
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk
          rw [if_pos hseg, h_entries_concat_domain _ _ _ hdisj] at hk
          rcases hk with hk | hk
          · exact h_WRInv_3_md_com r k hk
          · exact h_WRInv_5_St3_com_range r hne _ _ _ hCm k (h_WRInv_5_St3_has_lo r hne _ _ _ hCm k hk) (h_WRInv_5_St3_has_hi r hne _ _ _ hCm k hk)
        · simp only [hrq, if_false] at hk
          exact h_WRInv_3_md_com q k hk
      · exact h_WRInv_3_md_com

@[veil]
theorem ReplayWAL_WRInv_3_md_le (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_3_md_le ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, WRInv_5_St3_has_hi, WRInv_5_St2_has, WRInv_5_St2_seq, WRInv_5_St2_def_le] (assumptions := [ref_earliest, segment_choose, entries_concat_domain])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_3_md_le
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          have hseq := h_WRInv_5_St2_seq r hne hB.1
          have := h_WRInv_5_St2_def_le r hne hB.1 k
          rw [if_pos hcpH] at this
          have := this hk
          omega
        · simp only [hrq, if_false] at hk ⊢
          exact h_WRInv_3_md_le q k hk
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          rw [if_pos hseg, h_entries_concat_domain _ _ _ hdisj] at hk
          rcases hk with hk | hk
          · have := h_WRInv_3_md_le r k hk; omega
          · exact h_WRInv_5_St3_has_hi r hne _ _ _ hCm k hk
        · simp only [hrq, if_false] at hk ⊢
          exact h_WRInv_3_md_le q k hk
      · exact h_WRInv_3_md_le

@[veil]
theorem ReplayWAL_WRInv_3_val (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_3_val ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_3_val, WRInv_3_md_le, WRInv_5_S4, WRInv_5_S3_order, WRInv_5_S3_cp, WRInv_5_S3_head, WRInv_5_St4, WRInv_5_Bnd, WRInv_5_St3_has_lo, WRInv_5_St3_seg, TypeOK_8, WRInv_5_St3_has_hi, WRInv_5_St3_val, WRInv_5_St2_has, WRInv_5_St2_val] (assumptions := [ref_earliest, segment_choose, entries_concat_domain, entries_concat_left, entries_concat_right])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_3_val
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          have := h_WRInv_5_St2_val r hne hB.1 k
          rw [if_pos hcpH] at this
          exact this hk
        · simp only [hrq, if_false] at hk ⊢
          exact h_WRInv_3_val q k hk
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        have hwa : (if st.rmCpNone r = true then 0 else st.rmCpSeq r) ≤ st.applied r := by
          have h8 := h_TypeOK_8 r
          cases hcn : st.rmCpNone r
          · simp [hcn] at hB ⊢; omega
          · simp; omega
        obtain ⟨hcf, hcov⟩ := replay_seg_facts _ _ _ _ (fun j => FinMap.has j st.committedEntries = true) _
          (h_WRInv_5_S4 r hne) (h_WRInv_5_S3_order r hne) (h_WRInv_5_S3_cp r hne) (h_WRInv_5_S3_head r hne)
          (h_WRInv_5_St4 r hne) (h_WRInv_5_Bnd r hne) hwa hCm hCl hCmin
        have hseg := h_WRInv_5_St3_seg r hne _ _ _ hCm
        have hdisj : ∀ x, FinMap.has x (st.machineEntries r) = true → FinMap.has x (st.segmentEntries c.sid) = false := by
          intro x hx
          have h1 := h_WRInv_3_md_le r x hx
          cases hh : FinMap.has x (st.segmentEntries c.sid)
          · rfl
          · have := h_WRInv_5_St3_has_lo r hne _ _ _ hCm x hh; omega
        intro q k hk
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true] at hk ⊢
          rw [if_pos hseg] at hk ⊢
          have hk2 := (h_entries_concat_domain _ _ k hdisj).1 hk
          rcases hk2 with hk2 | hk2
          · rw [h_entries_concat_left _ _ _ hdisj hk2]; exact h_WRInv_3_val r k hk2
          · rw [h_entries_concat_right _ _ _ hdisj hk2]
            exact h_WRInv_5_St3_val r hne _ _ _ hCm k (h_WRInv_5_St3_has_lo r hne _ _ _ hCm k hk2) (h_WRInv_5_St3_has_hi r hne _ _ _ hCm k hk2)
        · simp only [hrq, if_false] at hk ⊢
          exact h_WRInv_3_val q k hk
      · exact h_WRInv_3_val

@[veil]
theorem ReplayWAL_WRInv_4 (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_4 ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_4, WRInv_5_St2_has, WRInv_5_St2_seq, WRInv_5_R4, WRInv_5_R5] (assumptions := [ref_earliest, segment_choose])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · exact h_WRInv_4
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          left
          have h1 := h_WRInv_5_St2_seq r hne hB.1
          have h2 := h_WRInv_5_R4 r hne
          rw [h1]
          simpa [hB.1] using h2
        · simp only [hrq, if_false]
          exact h_WRInv_4 q
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        intro q
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          rcases h_WRInv_5_R5 r hne _ _ _ hCm with h | h
          · exact Or.inr ⟨_, _, h⟩
          · exact Or.inl h
        · simp only [hrq, if_false]
          exact h_WRInv_4 q
      · exact h_WRInv_4

@[veil]
theorem ReplayWAL_WRInv_5_Bnd (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_5_Bnd ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_5_Bnd, WRInv_5_St2_has, WRInv_5_St2_seq] (assumptions := [ref_earliest, segment_choose])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · intro q hq
    by_cases hrq : r = q
    · subst hrq
      exact h_WRInv_5_Bnd r hne
    · first
      | (simp only [hrq, if_false] at hq; exact h_WRInv_5_Bnd q hq)
      | (simp [hrq] at hq; exact h_WRInv_5_Bnd q hq)
      | grind
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q hq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          left
          have h1 := h_WRInv_5_St2_seq r hne hB.1
          rw [h1]
          simp [hB.1]
        · simp only [hrq, if_false]
          exact h_WRInv_5_Bnd q hq
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        intro q hq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          exact Or.inr ⟨_, _, hCm⟩
        · simp only [hrq, if_false]
          exact h_WRInv_5_Bnd q hq
      · intro q hq
        by_cases hrq : r = q
        · subst hrq
          exact h_WRInv_5_Bnd r hne
        · first
          | (simp only [hrq, if_false] at hq; exact h_WRInv_5_Bnd q hq)
          | (simp [hrq] at hq; exact h_WRInv_5_Bnd q hq)
          | grind

@[veil]
theorem ReplayWAL_WRInv_5_Head (ρ : Type) (σ : Type) (replica : Type) [replica_dec_eq : DecidableEq.{1} replica]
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
        (@WRInv_5_Head ρ σ replica replica_dec_eq replica_inhabited value value_dec_eq value_inhabited burnedSeq
          burnedSeq_dec_eq burnedSeq_inhabited (Finset SegmentRef) (@_root_.Walgit.proof_inst.segmentSet_dec_eq)
          (@_root_.Walgit.proof_inst.segmentSet_inhabited) (@_root_.Walgit.proof_inst.segments) entryMap entryMap_dec_eq
          entryMap_inhabited entries checkpointMap checkpointMap_dec_eq checkpointMap_inhabited (Finset value)
          (@_root_.Walgit.proof_inst.valueSet_dec_eq value value_dec_eq)
          (@_root_.Walgit.proof_inst.valueSet_inhabited value) (@_root_.Walgit.proof_inst.values value value_dec_eq)
          pendingSeq pendingSeq_dec_eq pendingSeq_inhabited pending manifestReading manifestReading_dec_eq
          manifestReading_inhabited rlabel rlabel_dec_eq rlabel_inhabited rlabel_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [WRInv_5_Head, WRInv_5_St2_has, WRInv_5_St2_seq, WRInv_5_S2, WRInv_5_S3_head] (assumptions := [ref_earliest, segment_choose])
  intro hst
  have hne : ¬st.rState r = LIdle := by rw [hst]; grind
  split
  · intro q hq
    by_cases hrq : r = q
    · subst hrq
      exact h_WRInv_5_Head r hne
    · first
      | (simp only [hrq, if_false] at hq; exact h_WRInv_5_Head q hq)
      | (simp [hrq] at hq; exact h_WRInv_5_Head q hq)
      | grind
  · split
    · rename_i hA hB
      split
      · rename_i hcpH
        intro q hq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          have h1 := h_WRInv_5_St2_seq r hne hB.1
          have h2 := h_WRInv_5_S2 r hne
          simp [hB.1] at h2
          omega
        · simp only [hrq, if_false]
          exact h_WRInv_5_Head q hq
      · rename_i hncp
        exact absurd (h_WRInv_5_St2_has r hne hB.1) hncp
    · rename_i hA hB
      split
      · rename_i hex
        obtain ⟨c, hc, hCm, hCl, hCmin⟩ := seg_choice_spec _ _ h_ref_earliest h_segment_choose _ _ hex
        rw [hc]
        intro q hq
        by_cases hrq : r = q
        · subst hrq
          simp only [if_true]
          exact h_WRInv_5_S3_head r hne _ _ _ hCm
        · simp only [hrq, if_false]
          exact h_WRInv_5_Head q hq
      · intro q hq
        by_cases hrq : r = q
        · subst hrq
          exact h_WRInv_5_Head r hne
        · first
          | (simp only [hrq, if_false] at hq; exact h_WRInv_5_Head q hq)
          | (simp [hrq] at hq; exact h_WRInv_5_Head q hq)
          | grind
end InVeilProofs

#shrink_vc_premises "results/ablation/given-invariant/proofs/walgit-wal-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Walgit
