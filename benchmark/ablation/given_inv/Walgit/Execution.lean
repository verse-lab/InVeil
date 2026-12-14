import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.Sequences

/-! Executable interpretation of Walgit.lean for the two-replica,
two-value TLC instance. Integer-keyed columns retain their full domains
through ordered, sparse containers. -/
namespace WalgitData

@[veil_decl] structure SegmentRef where
  sid : Int
  firstSeq : Int
  lastSeq : Int
  deriving Inhabited

def inRange (lo hi k : Int) : Bool := decide (lo ≤ k ∧ k ≤ hi)

end WalgitData

namespace WalgitFinite

open WalgitData
open scoped WalgitData

abbrev replica := Fin 2
abbrev value := Fin 2
abbrev valueSet := Bool × Bool
abbrev pendingSeq := List value
abbrev burnedSeq := List (Int × Int)
abbrev segmentSet := OrdList SegmentRef
abbrev entryMap := Std.ExtTreeMap Int value
abbrev checkpointMap := Std.ExtTreeMap (Int × Int) (Int × entryMap)
abbrev segmentEntryMap := Std.ExtTreeMap Int entryMap
abbrev segmentKeyMap := Std.ExtTreeMap Int Int

def dIx : Int := 0
def dVal : value := 0
def isValue (_ : value) : Bool := true
def nmHead : Int := 0
def nmCpNone : Bool := true
def nmCpIdSeq : Int := 0
def nmCpIdAk : Int := 0
def nmCpSeq : Int := 0
def nmVersion : Int := 0
def ncIdSeq : Int := 0
def ncIdAk : Int := 0
def ncSeq : Int := 0
def npsId : Int := 0
def npsFirst : Int := 0
def npsLast : Int := 0
def npsAk : Int := 0
def emptyChooseInt : Int := 0

def emptyRefs : segmentSet := TSet.empty
def noneSegmentRefs : segmentSet := emptyRefs
def entriesEmpty : entryMap := ∅
def noneEntries : entryMap := entriesEmpty
def nonePendingEntries : entryMap := entriesEmpty
def checkpointsEmpty : checkpointMap := ∅

structure ManifestReading where
  head : Int
  refs : segmentSet
  cpNone : Bool
  cpId : Int
  cpKey : Int
  cpSeq : Int
  version : Int

abbrev manifestHead := ManifestReading.head
abbrev manifestRefs := ManifestReading.refs
abbrev manifestCheckpointNone := ManifestReading.cpNone
abbrev manifestCheckpointId := ManifestReading.cpId
abbrev manifestCheckpointKey := ManifestReading.cpKey
abbrev manifestCheckpointSeq := ManifestReading.cpSeq
abbrev manifestVersion := ManifestReading.version

def noneAfterPublish (head : Int) (refs : segmentSet) (version : Int) : ManifestReading :=
  ⟨head, refs, nmCpNone, nmCpIdSeq, nmCpIdAk, nmCpSeq, version⟩

def noneAfterCheckpoint (refs : segmentSet) (cpNone : Bool) (cpId cpKey cpSeq version : Int) :
    ManifestReading :=
  ⟨nmHead, refs, cpNone, cpId, cpKey, cpSeq, version⟩

def valuesHas (s : valueSet) (v : value) : Bool := if v = 0 then s.1 else s.2

def setSeq (s : valueSet) : pendingSeq := [0, 1].filter (valuesHas s)
def nonePending : pendingSeq := []
def pendingLen (s : pendingSeq) : Int := s.length

def pendingAt (s : pendingSeq) (i : Int) : value :=
  if i ≥ 1 then s[(i - 1).toNat]?.getD dVal else dVal

def nonePendingAt (_ : Int) : value := dVal

def burnedEmpty : burnedSeq := []
def burnedLen (s : burnedSeq) : Int := s.length

def burnedAt (s : burnedSeq) (k : Int) : Int × Int :=
  if k ≥ 1 then s[(k - 1).toNat]?.getD (dIx, dIx) else (dIx, dIx)

def burnedId (s : burnedSeq) (k : Int) : Int := (burnedAt s k).1
def burnedKey (s : burnedSeq) (k : Int) : Int := (burnedAt s k).2
def burnedAppend (s : burnedSeq) (id key : Int) : burnedSeq := s ++ [(id, key)]
def burnedTail (s : burnedSeq) : burnedSeq := s.tail

def addRef (s : segmentSet) (id first last : Int) : segmentSet :=
  TSet.insert (⟨id, first, last⟩ : SegmentRef) s

def refsAfter (s : segmentSet) (bound : Int) : segmentSet :=
  OrdList.ofList (s.val.filter fun ref => ref.firstSeq > bound)

def earliestRefs (s : segmentSet) (bound : Int) : segmentSet :=
  let later := s.val.filter fun ref => ref.lastSeq > bound
  OrdList.ofList <| later.filter fun ref =>
    later.all fun other => ref.lastSeq ≤ other.lastSeq

def segmentChoice (s : segmentSet) : SegmentRef := s.val.headD ⟨0, 0, 0⟩

def hasRefPast (s : segmentSet) (bound : Int) : Bool :=
  s.val.any fun ref => ref.lastSeq > bound

def hasRefEndingAt (s : segmentSet) (seq : Int) : Bool :=
  s.val.any fun ref => ref.lastSeq == seq

def entriesHas (m : entryMap) (k : Int) : Bool := (m[k]?).isSome

def entriesTake (m : entryMap) (bound : Int) : entryMap :=
  TMap.filter m (fun k (_ : value) => k ≤ bound)

def entriesConcat (left right : entryMap) : entryMap :=
  if left.toList.any (fun row => entriesHas right row.1) then entriesEmpty
  else right.toList.foldl (fun acc (k, v) => acc.insert k v) left

def entriesOf (lo hi : Int) (entryAt : Int → value) : entryMap :=
  (List.range (hi - lo + 1).toNat).foldl
    (fun acc (offset : Nat) => acc.insert (lo + offset) (entryAt ((offset : Int) + 1))) ∅

def entriesFromSeq (s : pendingSeq) (lo hi : Int) : entryMap := entriesOf lo hi (pendingAt s)
def entriesFromNone (lo hi : Int) : entryMap := entriesOf lo hi nonePendingAt

def checkpointHas (m : checkpointMap) (seq ak : Int) : Bool := m.contains (seq, ak)
def checkpointSeq (m : checkpointMap) (seq ak : Int) : Int :=
  (m[(seq, ak)]?.getD (0, noneEntries)).1

def checkpointAt (m : checkpointMap) (seq ak : Int) : entryMap :=
  (m[(seq, ak)]?.getD (0, noneEntries)).2

def checkpointPut (m : checkpointMap) (seq ak cpSeq : Int) (entries : entryMap) : checkpointMap :=
  m.insert (seq, ak) (cpSeq, entries)

-- The profile's fixed interpretation of a direct map application at an absent key.
def checkpointOutside (_ : checkpointMap) (_ _ : Int) : entryMap := entriesEmpty

def directCheckpointAt (m : checkpointMap) (seq ak : Int) : entryMap :=
  if checkpointHas m seq ak then checkpointAt m seq ak else checkpointOutside m seq ak

def readSegmentAt (ids : OrdList Int) (segments : segmentEntryMap) (id : Int) : entryMap :=
  if TSet.contains id ids then segments[id]?.getD entriesEmpty else noneEntries

def segmentKeyAt (keys : segmentKeyMap) (id : Int) : Int := keys[id]?.getD dIx

def entriesTypeOK (m : entryMap) : Bool :=
  m.toList.all fun (k, v) => decide (k ≥ 0) && isValue v

def refsTypeOK (s : segmentSet) : Bool :=
  s.val.all fun ref => decide (ref.sid ≥ 0 ∧ ref.firstSeq ≥ 0 ∧ ref.lastSeq ≥ 0)

def segmentsTypeOK (ids : OrdList Int) (segments : segmentEntryMap) (keys : segmentKeyMap) : Bool :=
  ids.val.all fun id =>
    decide (id ≥ 0 ∧ segmentKeyAt keys id ≥ 0) && entriesTypeOK (readSegmentAt ids segments id)

def checkpointsTypeOK (map : checkpointMap) : Bool :=
  map.toList.all fun ((seq, ak), cpSeq, entries) =>
    decide (seq ≥ 0 ∧ ak ≥ 0 ∧ cpSeq ≥ 0) && entriesTypeOK entries

def nonOverlapping (refs : segmentSet) : Bool :=
  refs.val.all fun a => refs.val.all fun b =>
    decide (a.sid = b.sid ∨ a.firstSeq ≥ b.firstSeq ∨ a.lastSeq < b.firstSeq)

def entriesMaximum (m : entryMap) (fallback : Int) : Int :=
  (m.toList.getLast?.map Prod.fst).getD fallback

def entriesMinimum (m : entryMap) : Int :=
  (m.toList.head?.map Prod.fst).getD emptyChooseInt

def validLogSegments (refs : segmentSet) (ids : OrdList Int) (segments : segmentEntryMap) : Bool :=
  refs.val.all fun ref =>
    let entries := readSegmentAt ids segments ref.sid
    ref.firstSeq == entriesMinimum entries && ref.lastSeq == entriesMaximum entries emptyChooseInt

def replicaPrefix (machine committed : entryMap) (applied : Int) : Bool :=
  machine.toList.all (fun (k, v) => committed[k]? == some v) &&
    committed.toList.all (fun (k, v) =>
      if k > applied then !entriesHas machine k else machine[k]? == some v)

def manifestRepresents (committed checkpoint : entryMap) (checkpointLimit : Int) (refs : segmentSet)
    (ids : OrdList Int) (segments : segmentEntryMap) : Bool :=
  committed.toList.all fun (k, v) =>
    if k ≤ checkpointLimit then
      checkpoint[k]? == some v && entriesMaximum checkpoint emptyChooseInt == checkpointLimit
    else
      refs.val.any fun ref =>
        inRange ref.firstSeq ref.lastSeq k && (readSegmentAt ids segments ref.sid)[k]? == some v

end WalgitFinite

open WalgitData WalgitFinite
open scoped WalgitData

veil module Walgit

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.deferVCGeneration true

enum rlabel = {LIdle, LGetManifest, LReplayWal, LClaimSlot, LCasManifest,
              LCheckSlot, LDeleteOwnSegment, LDeleteBurnedSegments, LReady,
              LCommitCheckpoint, LIllegalState, LReplicate, LWrite, LCheckpoint}

-- logSegments : id ⇀ [entries : seq ⇀ Values, attemptKey : Int]
individual segDef : OrdList Int
individual segmentEntries : segmentEntryMap
individual segAk : segmentKeyMap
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

#gen_state

ghost relation hasSegment (id : Int) := TSet.contains id segDef

ghost function readSegment (id : Int) : entryMap :=
  readSegmentAt segDef segmentEntries id

ghost function segmentAttemptKey (id : Int) : Int := segmentKeyAt segAk id

theory ghost function nextCandidateFor (head : Int) : Int := head + 1

theory ghost function lastSeqFor (candidate pendingLength : Int) : Int :=
  candidate + pendingLength - 1

after_init {
  segDef := (TSet.empty : OrdList Int)
  segmentEntries := (∅ : segmentEntryMap)
  segAk := (∅ : segmentKeyMap)
  checkpoints := checkpointsEmpty
  mHead := (0 : Int)
  mSegmentRefs := emptyRefs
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
  machineEntries R := entriesEmpty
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
  committedEntries := entriesEmpty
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
      if hasRefPast (replicaSegmentRefs r) (applied r) then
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
  let sq : Int :| entriesHas (machineEntries r) sq ∧ hasRefEndingAt (replicaSegmentRefs r) sq ∧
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
  let vs : valueSet :| ∀ v : value, valuesHas vs v → isValue v ∧ ¬ used v
  let s := setSeq vs
  require pendingLen s ≥ 1
  pendingValues r := s
  pvNone r := false
  used V := used V || valuesHas vs V
  cand r := nextCandidateFor (rmHead r)
  rState r := LClaimSlot
  rOperation r := LWrite
}

action ClaimFreeLogSlot (r : replica) {
  require rState r = LClaimSlot
  let fs := cand r
  let lsI : Int := lastSeqFor (cand r) (pendingLen (pendingValues r))
  if hasSegment fs then
    rState r := LCheckSlot
  else
    let ls := lsI
    let chunk := if pvNone r then entriesFromNone fs lsI else entriesFromSeq (pendingValues r) fs lsI
    -- logSegments @@ (firstSeq :> segment), Entries(r, firstSeq, lastSeq)
    segDef := TSet.insert fs segDef
    segmentEntries := segmentEntries.insert fs chunk
    segAk := segAk.insert fs attemptKey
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
  -- Report a reached CASE without an arm, as TLC does on this instance.
  assert (applied r) < mHead ∨ cand r > mHead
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
    if ¬ hasSegment (cand r) then
      rState r := LClaimSlot
    else
      burned r := burnedAppend (burned r) (cand r) (segmentAttemptKey (cand r))
      cand r := (((cand r) + 1) : Int)
      rState r := LClaimSlot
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
  mSegmentRefs := addRef (replicaSegmentRefs r) (psId r) (psFirst r) sl
  mCpNone := rmCpNone r
  mCpIdSeq := rmCpIdSeq r
  mCpIdAk := rmCpIdAk r
  mCpSeq := rmCpSeq r
  mVersion := (((rmVersion r) + 1) : Int)
  -- rManifest'[r] = successor
  rmHead r := sl
  replicaSegmentRefs r := addRef (replicaSegmentRefs r) (psId r) (psFirst r) sl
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
  let segments := addRef noneSegmentRefs (psId r) (psFirst r) sl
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
  if hasSegment sid ∧ segmentAttemptKey sid = psAk r then
    segDef := TSet.remove sid segDef
    segmentEntries := segmentEntries.erase sid
    segAk := segAk.erase sid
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
  if hasSegment bid ∧ segmentAttemptKey bid = bak then
    segDef := TSet.remove bid segDef
    segmentEntries := segmentEntries.erase bid
    segAk := segAk.erase bid
  if burnedLen (burned r) = 1 then
    rState r := LReady
    rOperation r := LReady
  burned r := burnedTail (burned r)
}

safety [TypeOK]
  segmentsTypeOK segDef segmentEntries segAk ∧ checkpointsTypeOK checkpoints ∧
  (mHead ≥ 0 ∧ refsTypeOK mSegmentRefs ∧
     (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)) ∧ mVersion ≥ 0) ∧
  (∀ r, rOperation r = LIdle ∨ rOperation r = LReady ∨ rOperation r = LReplicate ∨
        rOperation r = LWrite ∨ rOperation r = LCheckpoint) ∧
  (∀ r, rState r = LIdle ∨ rState r = LGetManifest ∨ rState r = LReplayWal ∨
        rState r = LClaimSlot ∨ rState r = LCasManifest ∨ rState r = LCheckSlot ∨
        rState r = LDeleteOwnSegment ∨ rState r = LDeleteBurnedSegments ∨
        rState r = LReady ∨ rState r = LCommitCheckpoint ∨ rState r = LIllegalState) ∧
  (∀ r, rmNone r ∨
        ((rmHead r) ≥ 0 ∧ refsTypeOK (replicaSegmentRefs r) ∧
         (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
         (rmVersion r) ≥ 0)) ∧
  (∀ r, entriesTypeOK (machineEntries r)) ∧
  (∀ r, (applied r) ≥ 0) ∧
  (∀ r, pvNone r ∨ ((pendingValues r).all isValue)) ∧
  (∀ r, psNone r ∨
        ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
         entriesTypeOK (pendingEntries r) ∧ (psAk r) ≥ 0)) ∧
  (∀ r, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)) ∧
  (∀ r, (cand r) ≥ 0) ∧
  (∀ r, (burned r).all (fun (id, key) => decide (id ≥ 0 ∧ key ≥ 0))) ∧
  (∀ v, used v → isValue v) ∧
  attemptKey ≥ 0 ∧ entriesTypeOK committedEntries

safety [ValidReplicas]
  ∀ r, rState r ≠ LIllegalState ∧ (rState r = LReady → rOperation r = LReady)

safety [ValidManifest]
  nonOverlapping mSegmentRefs ∧
  ((if mCpNone then (0 : Int) else mCpSeq) ≤ mHead ∧
   ((if mCpNone then (0 : Int) else mCpSeq) < mHead → hasRefEndingAt mSegmentRefs mHead)) ∧
  (mSegmentRefs.val.all fun ref => ref.firstSeq ≤ mHead) ∧
  mHead = entriesMaximum committedEntries 0

safety [ValidLogSegments]
  validLogSegments mSegmentRefs segDef segmentEntries

safety [ReplicaStateIsCommittedPrefix]
  ∀ r, replicaPrefix (machineEntries r) committedEntries (applied r)

safety [ManifestRepresentsCommittedState]
  manifestRepresents committedEntries (directCheckpointAt checkpoints mCpIdSeq mCpIdAk)
    (if mCpNone then (0 : Int) else mCpSeq) mSegmentRefs segDef segmentEntries

safety [ConsistentReads]
  ∀ r, applied r = mHead → machineEntries r = committedEntries

-- INVEIL_INVARIANTS
#gen_spec

-- Enumerate exactly the keys satisfying the checkpoint predicate.
instance (m : entryMap) (P : Int → Prop) [DecidablePred P] :
    MultiExtractor.Candidates (fun i => entriesHas m i ∧ P i) where
  find _ := (m.toList.map Prod.fst).filter fun i => decide (P i)
  find_iff i := by
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨key, value⟩, hm, rfl⟩, hp⟩
      have hk := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
      exact ⟨by simp [entriesHas, hk], hp⟩
    · rintro ⟨hm, hp⟩
      cases hk : m[i]? with
      | none => simp [entriesHas, hk] at hm
      | some value =>
        exact ⟨⟨(i, value), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, rfl⟩, hp⟩

-- INVEIL_CHECK
#register_module

end Walgit
