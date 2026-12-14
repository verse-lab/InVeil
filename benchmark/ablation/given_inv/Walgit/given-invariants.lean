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
