-- Each integer in the inclusive interval lo..hi, once.
private def wRange (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

private def wKeys (m : entryMap) : List Int := m.toList.map Prod.fst

private def wLookup (m : entryMap) (k : Int) : value := m[k]?.getD dVal

private def wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs

-- m = WPre(c, x): DOMAIN m = {j ∈ DOMAIN c : j ≤ x} and m[k] = c[k] on it.
private def wPreEq (m c : entryMap) (x : Int) : Bool :=
  (wKeys m).all (fun k => entriesHas c k && decide (k ≤ x)) &&
  (wKeys c).all (fun k => !decide (k ≤ x) || entriesHas m k) &&
  (wKeys m).all (fun k => wLookup m k == wLookup c k)

-- DOMAIN e = f..l and e[k] = c[k] on it (WSegE).
private def wSegEq (e c : entryMap) (f l : Int) : Bool :=
  (wKeys e).all (fun k => decide (f ≤ k ∧ k ≤ l)) &&
  (wRange f l).all (fun k => entriesHas e k) &&
  (wRange f l).all (fun k => wLookup e k == wLookup c k)

private def wSegEntries (segs : segmentEntryMap) (i : Int) : entryMap := segs[i]?.getD entriesEmpty

private def wRefEq (a b : SegmentRef) : Bool :=
  a.sid == b.sid && a.firstSeq == b.firstSeq && a.lastSeq == b.lastSeq

-- WMStruct, segment facts and disjointness.
private def wSegFacts (refs : segmentSet) (head cp : Int) : Bool :=
  refs.val.all fun r =>
    decide (r.sid = r.firstSeq ∧ 1 ≤ r.firstSeq ∧ r.firstSeq ≤ r.lastSeq ∧ r.lastSeq ≤ head ∧ cp < r.firstSeq)

private def wDisjoint (refs : segmentSet) : Bool :=
  refs.val.all fun a => refs.val.all fun b =>
    wRefEq a b || !decide (a.firstSeq ≤ b.firstSeq) || decide (a.lastSeq < b.firstSeq)

-- WCPOK minus the type and None parts, for checkpoint id (s, a) and seq c.
private def wCpOK (cps : checkpointMap) (com : entryMap) (s a c : Int) : Bool :=
  checkpointHas cps s a && checkpointSeq cps s a == c &&
  wPreEq (directCheckpointAt cps s a) com c && entriesHas com c

-- WCSeg, store facts other than the attempt-key conjunct.
private def wCSeg (refs : segmentSet) (ids : OrdList Int) (segs : segmentEntryMap) (com : entryMap) : Bool :=
  refs.val.all fun r =>
    TSet.contains r.sid ids && entriesHas com r.sid &&
    (wRange r.firstSeq r.lastSeq).all (entriesHas com) &&
    wSegEq (wSegEntries segs r.sid) com r.firstSeq r.lastSeq

private def wCover (refs : segmentSet) (com : entryMap) (head cp : Int) : Bool :=
  (wKeys com).all fun j =>
    !decide (cp < j ∧ j ≤ head) ||
      refs.val.any fun r => decide (r.firstSeq ≤ j ∧ j ≤ r.lastSeq)

private def wHasLast (refs : segmentSet) (x : Int) : Bool :=
  refs.val.any fun r => r.lastSeq == x

theory ghost relation wPend (s : rlabel) := s = LCasManifest ∨ s = LDeleteOwnSegment

invariant [TypeOK_1]
  segmentsTypeOK segDef segmentEntries segAk

invariant [TypeOK_2]
  checkpointsTypeOK checkpoints

invariant [TypeOK_3]
  mHead ≥ 0 ∧ refsTypeOK mSegmentRefs ∧
    (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)) ∧ mVersion ≥ 0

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
    ((rmHead r) ≥ 0 ∧ refsTypeOK (replicaSegmentRefs r) ∧
     (rmCpNone r ∨ ((rmCpIdSeq r) ≥ 0 ∧ (rmCpIdAk r) ≥ 0 ∧ (rmCpSeq r) ≥ 0)) ∧
     (rmVersion r) ≥ 0)

invariant [TypeOK_7]
  ∀ r, entriesTypeOK (machineEntries r)

invariant [TypeOK_8]
  ∀ r, (applied r) ≥ 0

invariant [TypeOK_9]
  ∀ r, pvNone r ∨ ((pendingValues r).all isValue)

invariant [TypeOK_10]
  ∀ r, psNone r ∨
    ((psId r) ≥ 0 ∧ (psFirst r) ≥ 0 ∧ (psLast r) ≥ 0 ∧
     entriesTypeOK (pendingEntries r) ∧ (psAk r) ≥ 0)

invariant [TypeOK_11]
  ∀ r, pcpNone r ∨ ((pcpIdSeq r) ≥ 0 ∧ (pcpIdAk r) ≥ 0 ∧ (pcpSeq r) ≥ 0)

invariant [TypeOK_12]
  ∀ r, (cand r) ≥ 0

invariant [TypeOK_13]
  ∀ r, (burned r).all (fun (id, key) => decide (id ≥ 0 ∧ key ≥ 0))

invariant [TypeOK_14]
  ∀ v, used v → isValue v

invariant [TypeOK_15]
  attemptKey ≥ 0

invariant [TypeOK_16]
  entriesTypeOK committedEntries

invariant [WGKeys]
  ∀ q1 q2 : replica, q1 ≠ q2 → wPend (rState q1) → wPend (rState q2) → psAk q1 ≠ psAk q2

invariant [WGLS]
  segDef.val.all fun i =>
    decide (segmentKeyAt segAk i ≥ 0 ∧ segmentKeyAt segAk i < attemptKey) &&
      entriesTypeOK (wSegEntries segmentEntries i)

invariant [WGCP]
  checkpoints.toList.all fun ((_, a), cs, e) =>
    decide (a < attemptKey ∧ cs ≥ 0) && entriesTypeOK e

invariant [WGAux_1]
  (wKeys committedEntries).all fun k => isValue (wLookup committedEntries k)

invariant [WGAux_2]
  (wKeys committedEntries).all fun k => decide (1 ≤ k ∧ k ≤ mHead)

invariant [WGAux_3]
  mHead = 0 ∨ entriesHas committedEntries mHead

invariant [WMOK_S2]
  wcp mCpNone mCpSeq ≤ mHead

invariant [WMOK_S3]
  wSegFacts mSegmentRefs mHead (wcp mCpNone mCpSeq)

invariant [WMOK_S4]
  wDisjoint mSegmentRefs

invariant [WMOK_St2]
  ¬ mCpNone →
    (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0) ∧ wCpOK checkpoints committedEntries mCpIdSeq mCpIdAk mCpSeq

invariant [WMOK_St3]
  wCSeg mSegmentRefs segDef segmentEntries committedEntries ∧
  ∀ q : replica, wPend (rState q) → mSegmentRefs.val.all (fun r => segmentKeyAt segAk r.sid != psAk q)

invariant [WMOK_St4]
  wCover mSegmentRefs committedEntries mHead (wcp mCpNone mCpSeq)

invariant [WRInv_1]
  ∀ q : replica, rState q = LIdle ∨ rState q = LReplayWal ∨ rState q = LClaimSlot ∨
    rState q = LCasManifest ∨ rState q = LCheckSlot ∨ rState q = LDeleteOwnSegment ∨
    rState q = LDeleteBurnedSegments ∨ rState q = LReady ∨ rState q = LCommitCheckpoint

invariant [WRInv_2]
  ∀ q : replica, applied q ≤ mHead

invariant [WRInv_3]
  ∀ q : replica, wPreEq (machineEntries q) committedEntries (applied q)

invariant [WRInv_4]
  ∀ q : replica, applied q ≤ wcp mCpNone mCpSeq ∨ wHasLast mSegmentRefs (applied q)

invariant [WRInv_5_S1]
  ∀ q : replica, rState q ≠ LIdle →
    ¬ rmNone q ∧ rmHead q ≥ 0 ∧ refsTypeOK (replicaSegmentRefs q) ∧
    (rmCpNone q ∨ (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0)) ∧ rmVersion q ≥ 0

invariant [WRInv_5_S2]
  ∀ q : replica, rState q ≠ LIdle → wcp (rmCpNone q) (rmCpSeq q) ≤ rmHead q

invariant [WRInv_5_S3]
  ∀ q : replica, rState q ≠ LIdle →
    wSegFacts (replicaSegmentRefs q) (rmHead q) (wcp (rmCpNone q) (rmCpSeq q))

invariant [WRInv_5_S4]
  ∀ q : replica, rState q ≠ LIdle → wDisjoint (replicaSegmentRefs q)

invariant [WRInv_5_St1]
  ∀ q : replica, rState q ≠ LIdle → rmHead q = 0 ∨ entriesHas committedEntries (rmHead q)

invariant [WRInv_5_St2]
  ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
    (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0) ∧
    wCpOK checkpoints committedEntries (rmCpIdSeq q) (rmCpIdAk q) (rmCpSeq q)

invariant [WRInv_5_St3]
  ∀ q : replica, rState q ≠ LIdle →
    wCSeg (replicaSegmentRefs q) segDef segmentEntries committedEntries ∧
    ∀ p : replica, wPend (rState p) →
      (replicaSegmentRefs q).val.all (fun r => segmentKeyAt segAk r.sid != psAk p)

invariant [WRInv_5_St4]
  ∀ q : replica, rState q ≠ LIdle →
    wCover (replicaSegmentRefs q) committedEntries (rmHead q) (wcp (rmCpNone q) (rmCpSeq q))

invariant [WRInv_5_R1]
  ∀ q : replica, rState q ≠ LIdle → rmHead q ≤ mHead

invariant [WRInv_5_R2]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q ≤ mVersion

invariant [WRInv_5_R3]
  ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
    ¬ rmNone q ∧ rmHead q = mHead ∧ replicaSegmentRefs q = mSegmentRefs ∧
    (rmCpNone q ↔ mCpNone) ∧
    (¬ mCpNone → rmCpIdSeq q = mCpIdSeq ∧ rmCpIdAk q = mCpIdAk ∧ rmCpSeq q = mCpSeq) ∧
    rmVersion q = mVersion

invariant [WRInv_5_R4]
  ∀ q : replica, rState q ≠ LIdle → wcp (rmCpNone q) (rmCpSeq q) ≤ wcp mCpNone mCpSeq

invariant [WRInv_5_R5]
  ∀ q : replica, rState q ≠ LIdle →
    (replicaSegmentRefs q).val.all fun r =>
      mSegmentRefs.val.any (wRefEq r) || decide (r.lastSeq ≤ wcp mCpNone mCpSeq)

invariant [WRInv_5_Bnd]
  ∀ q : replica, rState q ≠ LIdle →
    applied q ≤ wcp (rmCpNone q) (rmCpSeq q) ∨ wHasLast (replicaSegmentRefs q) (applied q)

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

invariant [WRInv_10]
  ∀ q : replica,
    ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
      (rState q = LReplayWal ∧ rOperation q = LWrite)) →
    (¬ pvNone q ∧ pendingLen (pendingValues q) ≥ 0 ∧ (pendingValues q).all isValue) ∧
    pendingLen (pendingValues q) ≥ 1

invariant [WRInv_11]
  ∀ q : replica,
    (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨
      rState q = LDeleteOwnSegment ∨ rState q = LDeleteBurnedSegments) →
    rOperation q = LWrite

invariant [WRInv_12]
  ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
    applied q < cand q ∧
    (burned q).all (fun (id, _) => decide (applied q < id ∧ id < cand q))

invariant [WRInv_13]
  ∀ q : replica, wPend (rState q) →
    (psId q ≥ 0 ∧ psFirst q ≥ 0 ∧ psLast q ≥ 0) ∧
    psId q = psFirst q ∧
    psFirst q ≤ psLast q ∧
    (wKeys (pendingEntries q)).all (fun k => decide (psFirst q ≤ k ∧ k ≤ psLast q)) ∧
    (wRange (psFirst q) (psLast q)).all (fun k => entriesHas (pendingEntries q) k) ∧
    (wRange (psFirst q) (psLast q)).all (fun k => isValue (wLookup (pendingEntries q) k)) ∧
    psAk q ≥ 0 ∧
    psAk q < attemptKey ∧
    applied q < psFirst q

invariant [WRInv_14]
  ∀ q : replica, rState q = LCasManifest → psFirst q = cand q

invariant [WRInv_15]
  ∀ q : replica, rState q = LCasManifest → applied q = mHead →
    hasSegment (psId q) ∧ wSegEntries segmentEntries (psId q) = pendingEntries q ∧
    segmentAttemptKey (psId q) = psAk q

invariant [WRInv_16]
  ∀ q : replica, ¬ wPend (rState q) → psNone q

invariant [WRInv_17]
  ∀ q : replica, rState q = LDeleteBurnedSegments →
    burnedLen (burned q) ≥ 1 ∧
    (burned q).all (fun (id, _) => !entriesHas committedEntries id && decide (id < mHead))

invariant [WRInv_18]
  ∀ q : replica,
    ¬ (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨
      rState q = LDeleteOwnSegment ∨ rState q = LDeleteBurnedSegments) →
    burned q = burnedEmpty

invariant [WRInv_19]
  ∀ q : replica, rState q = LCommitCheckpoint →
    rOperation q = LCheckpoint ∧
    (¬ pcpNone q ∧ (pcpIdSeq q ≥ 0 ∧ pcpIdAk q ≥ 0 ∧ pcpSeq q ≥ 0) ∧
      wCpOK checkpoints committedEntries (pcpIdSeq q) (pcpIdAk q) (pcpSeq q)) ∧
    wcp (rmCpNone q) (rmCpSeq q) < pcpSeq q ∧
    wHasLast (replicaSegmentRefs q) (pcpSeq q)
