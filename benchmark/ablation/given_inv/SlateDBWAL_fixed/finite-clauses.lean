invariant [TypeOK_manifest]
  manifestKeysTyped manifests

invariant [TypeOK_wal]
  walKeysTyped wal

invariant [TypeOK_snapshot]
  snapshotKeysTyped snapshots

-- TypeOK_boundary, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_boundary_mid]
  bMid ≥ 0

invariant [TypeOK_boundary_ver]
  bVer ≥ 0

invariant [TypeOK_wState]
  ∀ w, wState w = LIdle ∨ wState w = LFindNextWalId ∨ wState w = LClaimEpoch ∨ wState w = LCheckBoundary ∨ wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LReady ∨ wState w = LCommitSnapshot ∨ wState w = LFenced ∨ wState w = LNotFound

invariant [TypeOK_wEpoch]
  ∀ w, (wEpoch w) ≥ 0

invariant [TypeOK_wManifest]
  ∀ w, wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w) ∨ ((wmId w) ≥ 0 ∧ (wmEpoch w) ≥ 0 ∧ (wmReplay w) ≥ 0)

invariant [TypeOK_wNext]
  ∀ w, (wNext w) ≥ 0

-- TypeOK_machineData, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_machineData_len]
  ∀ w, (TSeq.len (machineData w)) ≥ 0

invariant [TypeOK_machineData_val]
  ∀ w, ∀ k, 1 ≤ k → k ≤ TSeq.len (machineData w) → inValue (TSeq.nth (machineData w) k)

invariant [TypeOK_wReplay]
  ∀ w, (wReplay w) ≥ 0

invariant [TypeOK_gcType]
  ∀ g, inGC g → gcType g = LManifestGc ∨ gcType g = LWalGc ∨ gcType g = nilL

invariant [TypeOK_gcState]
  ∀ g, inGC g → gcState g = LIdle ∨ gcState g = LLoadBoundary ∨ gcState g = LComputeBoundary ∨ gcState g = LAdvanceBoundary ∨ gcState g = LFindLastWalId ∨ gcState g = LDelete ∨ gcState g = LDone

invariant [TypeOK_gcLastWal]
  ∀ g, inGC g → (gcLastWal g) ≥ 0

invariant [TypeOK_gcBoundary]
  ∀ g, inGC g → gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g) ∨ ((gcbMid g) ≥ 0 ∧ (gcbVer g) ≥ 0)

invariant [TypeOK_gcManifest]
  ∀ g, inGC g → gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g) ∨ ((gcmId g) ≥ 0 ∧ (gcmEpoch g) ≥ 0 ∧ (gcmReplay g) ≥ 0)

invariant [TypeOK_used]
  ∀ v, used v → inValue v

-- TypeOK_history, split: each clause below is one conjunct of the source clause.
invariant [TypeOK_history_len]
  histLen ≥ 0

invariant [TypeOK_history_wal]
  ∀ k, 1 ≤ k → k ≤ histLen → (histWal k) ≥ 0

invariant [TypeOK_history_val]
  ∀ k, 1 ≤ k → k ≤ histLen → inValue (histVal k)

-- NilFields_wManifest, split: each clause below is one conjunct of the source clause.
invariant [NilFields_wManifest_id]
  ∀ w, wmNil w → wmId w = nlId

invariant [NilFields_wManifest_epoch]
  ∀ w, wmNil w → wmEpoch w = nlEpoch

invariant [NilFields_wManifest_replay]
  ∀ w, wmNil w → wmReplay w = nlReplay

-- NilFields_gcManifest, split: each clause below is one conjunct of the source clause.
invariant [NilFields_gcManifest_id]
  ∀ g, inGC g → gcmNil g → gcmId g = nlId

invariant [NilFields_gcManifest_epoch]
  ∀ g, inGC g → gcmNil g → gcmEpoch g = nlEpoch

invariant [NilFields_gcManifest_replay]
  ∀ g, inGC g → gcmNil g → gcmReplay g = nlReplay

-- NilFields_gcBoundary, split: each clause below is one conjunct of the source clause.
invariant [NilFields_gcBoundary_mid]
  ∀ g, inGC g → gcbNil g → gcbMid g = nbMid

invariant [NilFields_gcBoundary_ver]
  ∀ g, inGC g → gcbNil g → gcbVer g = nbVer

-- IvM_Dom, split: each clause below is one conjunct of the source clause.
invariant [IvM_Dom_last]
  FinMap.has lastManifestId manifests

invariant [IvM_Dom_max]
  ∀ k : Int, (¬ useKeyBounds ∨ (manifestKeyLo manifests ≤ k ∧ k ≤ manifestKeyHi manifests)) → FinMap.has k manifests → k ≤ lastManifestId

invariant [IvM_Key]
  ∀ k : Int, (¬ useKeyBounds ∨ (manifestKeyLo manifests ≤ k ∧ k ≤ manifestKeyHi manifests)) → FinMap.has k manifests →
    (k = 0 ∧ (FinMap.lookup manifests k).id = 1) ∨ (k ≥ 2 ∧ (FinMap.lookup manifests k).id = k)

invariant [IvM_Hole]
  ∀ k : Int, 2 ≤ k → k ≤ lastManifestId → ¬ FinMap.has k manifests → k ≤ bMid

invariant [IvM_Bnd]
  bMid < readLastManifestId

invariant [IvM_Rep]
  readLastManifestReplay ≥ 1

-- IvL_Max, split: each clause below is one conjunct of the source clause.
invariant [IvL_Max_last]
  hasWalEntries wal → walHas wal lastWalId

invariant [IvL_Max_max]
  hasWalEntries wal → ∀ i : Int, (¬ useKeyBounds ∨ (walKeyLo wal ≤ i ∧ i ≤ walKeyHi wal)) → walHas wal i → i ≤ lastWalId

invariant [IvL_Rep]
  readLastManifestReplay ≤ lastWalId + 1

invariant [IvL_NH]
  ∀ i : Int, readLastManifestReplay ≤ i → i ≤ lastWalId → walHas wal i

-- IvL_HRange, split: each clause below is one conjunct of the source clause.
invariant [IvL_HRange_lo]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → 1 ≤ histWal i

invariant [IvL_HRange_hi]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → histWal i ≤ lastWalId

invariant [IvL_HInc]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → ∀ k : Int, 1 ≤ k → k ≤ histLen → i < k → histWal i < histWal k

invariant [IvL_DH]
  ∀ j : Int, (¬ useKeyBounds ∨ (walKeyLo wal ≤ j ∧ j ≤ walKeyHi wal)) → walHas wal j → walEntryKind wal j = LData →
    ∃ i : Int, (1 ≤ i ∧ i ≤ histLen) ∧ histWal i = j ∧ histVal i = walEntryValue wal j

-- IvL_WH, split: each clause below is one conjunct of the source clause.
invariant [IvL_WH_dom]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → histWal i ≥ readLastManifestReplay → walHas wal (histWal i)

invariant [IvL_WH_kind]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → histWal i ≥ readLastManifestReplay → (if walHas wal (histWal i) then walEntryKind wal (histWal i) else walOutsideKind wal (histWal i)) = LData

invariant [IvL_WH_value]
  ∀ i : Int, 1 ≤ i → i ≤ histLen → histWal i ≥ readLastManifestReplay → (if walHas wal (histWal i) then walEntryValue wal (histWal i) else walOutsideValue wal (histWal i)) = histVal i

invariant [IvL_Snap]
  readLastManifestReplay = 1 ∨
    (FinMap.has (readLastManifestReplay - 1) snapshots ∧ (TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) ≤ histLen) ∧ (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) → TSeq.nth (FinMap.lookup snapshots (readLastManifestReplay - 1)) i = histVal i) ∧ (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) → histWal i < readLastManifestReplay) ∧ (∀ i : Int, TSeq.len (FinMap.lookup snapshots (readLastManifestReplay - 1)) + 1 ≤ i → i ≤ histLen → histWal i ≥ readLastManifestReplay))

-- IvGc, split: each clause below is one conjunct of the source clause.
invariant [IvGc_Ty]
  ∀ g : gcol, inGC g → gcState g = LFindLastWalId → gcType g ≠ LManifestGc

invariant [IvGc_Man_nil]
  ∀ g : gcol, inGC g → (gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g)) → gcState g = LIdle

invariant [IvGc_Man_id]
  ∀ g : gcol, inGC g → ¬ (gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g)) → gcmId g ≤ readLastManifestId

invariant [IvGc_Man_replay]
  ∀ g : gcol, inGC g → ¬ (gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g)) → gcmReplay g ≤ readLastManifestReplay

invariant [IvGc_Man_pos]
  ∀ g : gcol, inGC g → ¬ (gcmNil g ∨ nilMan (gcmId g) (gcmEpoch g) (gcmReplay g)) → gcmId g ≥ 1

invariant [IvGc_Bnd_nil]
  ∀ g : gcol, inGC g → (gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g)) → (gcState g = LIdle ∨ gcState g = LLoadBoundary)

invariant [IvGc_Bnd_ver]
  ∀ g : gcol, inGC g → ¬ (gcbNil g ∨ nilBnd (gcbMid g) (gcbVer g)) → gcbVer g ≤ bVer

invariant [IvGc_Adv]
  ∀ g : gcol, inGC g → gcState g = LAdvanceBoundary → gcbMid g < gcmId g

invariant [IvGc_Del_pos]
  ∀ g : gcol, inGC g → (gcState g = LDelete ∧ gcType g = LManifestGc) → 1 ≤ gcbMid g

invariant [IvGc_Del_bnd]
  ∀ g : gcol, inGC g → (gcState g = LDelete ∧ gcType g = LManifestGc) → gcbMid g ≤ bMid

invariant [IvGc_Lw]
  ∀ g : gcol, inGC g → gcLastWal g ≤ lastWalId

-- IvW, split: each clause below is one conjunct of the source clause.
invariant [IvW_Nil_state]
  ∀ w : writer, (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wState w = LIdle

invariant [IvW_Nil_loaded]
  ∀ w : writer, (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → ¬ wmlLoaded w

invariant [IvW_Man_id_le]
  ∀ w : writer, ¬ (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wmId w ≤ readLastManifestId

invariant [IvW_Man_id_pos]
  ∀ w : writer, ¬ (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wmId w ≥ 1

invariant [IvW_Man_id_eq]
  ∀ w : writer, ¬ (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wmId w = readLastManifestId → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))

invariant [IvW_Man_replay_pos]
  ∀ w : writer, ¬ (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wmReplay w ≥ 1

invariant [IvW_Man_replay_le]
  ∀ w : writer, ¬ (wmNil w ∨ nilMan (wmId w) (wmEpoch w) (wmReplay w)) → wmReplay w ≤ lastWalId + 1

invariant [IvW_Chk]
  ∀ w : writer, wmlChecked w → wmlLoaded w

invariant [IvW_Reset_loaded]
  ∀ w : writer, ¬ (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LIdle) → ¬ wmlLoaded w

invariant [IvW_Reset_checked]
  ∀ w : writer, ¬ (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LIdle) → ¬ wmlChecked w

invariant [IvW_Reset_valid]
  ∀ w : writer, ¬ (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LIdle) → ¬ wmlValid w

invariant [IvW_NPos]
  ∀ w : writer, wNext w ≥ 1

invariant [IvW_Ep_last]
  ∀ w : writer, (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) → wEpoch w ≤ readLastManifestEpoch

invariant [IvW_Ep_own]
  ∀ w : writer, (wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) → wEpoch w ≤ wmEpoch w

invariant [IvW_EpEq]
  ∀ w : writer, (wState w = LWriteFence ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LReady ∨ wState w = LCommitSnapshot) → wmEpoch w = wEpoch w

invariant [IvW_EpVal]
  ∀ w : writer, ((wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound) ∧ ¬ wmlLoaded w) → wmEpoch w = wEpoch w

invariant [IvW_CB]
  ∀ w : writer, (wState w = LCheckBoundary ∧ wmId w > bMid) → (((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay)) ∨ wmEpoch w < readLastManifestEpoch)

invariant [IvW_Fen]
  ∀ w : writer, wState w = LFenced → wEpoch w < readLastManifestEpoch

invariant [IvW_NxA]
  ∀ w : writer, (wState w = LClaimEpoch ∨ wState w = LCheckBoundary ∨ wState w = LWriteFence) → wNext w ≤ lastWalId + 1

invariant [IvW_NxB]
  ∀ w : writer, wState w = LValidateBeforeRetry → wNext w ≤ lastWalId

invariant [IvW_Claim]
  ∀ w : writer, wState w = LClaimEpoch → wmReplay w ≤ wNext w

invariant [IvW_Front]
  ∀ w : writer, (((wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal) ∧ ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch))) ∨ (wState w = LValidateAfterReplay ∧ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))))) ∨ (wState w = LReady ∨ wState w = LCommitSnapshot)) →
    ((if wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay then wNext w + 1 else wNext w) = lastWalId + 1 ∨ (walHas wal (if wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay then wNext w + 1 else wNext w) ∧ walEntryKind wal (if wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay then wNext w + 1 else wNext w) = LFence))

invariant [IvW_Hist_len]
  ∀ w : writer, ((wState w = LReady ∨ wState w = LCommitSnapshot) ∨ (wState w = LValidateAfterReplay ∧ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay)))))) → TSeq.len (machineData w) ≤ histLen

invariant [IvW_Hist_val]
  ∀ w : writer, ((wState w = LReady ∨ wState w = LCommitSnapshot) ∨ (wState w = LValidateAfterReplay ∧ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay)))))) → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) i = histVal i

invariant [IvW_Hist_wal]
  ∀ w : writer, ((wState w = LReady ∨ wState w = LCommitSnapshot) ∨ (wState w = LValidateAfterReplay ∧ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay)))))) → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → histWal i < wNext w

invariant [IvW_Hist_rest]
  ∀ w : writer, ((wState w = LReady ∨ wState w = LCommitSnapshot) ∨ (wState w = LValidateAfterReplay ∧ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay)))))) → ∀ i : Int, TSeq.len (machineData w) + 1 ≤ i → i ≤ histLen → histWal i ≥ wNext w

invariant [IvW_NF]
  ∀ w : writer, wState w = LValidateBeforeNotFound → ¬ (wmEpoch w = wEpoch w ∧ (wmlChecked w → wmlValid w) ∧ (¬ wmlLoaded w → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))))

invariant [IvO_Man]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))

invariant [IvO_Rep]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → (wState w = LCheckBoundary ∨ wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay) → readLastManifestReplay ≤ wNext w

invariant [IvO_Front]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → (wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) → (if wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay then wNext w + 1 else wNext w) = lastWalId + 1

invariant [IvO_Valid]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → (wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound) → wmlChecked w → wmlValid w

invariant [IvO_NF]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w ≠ LValidateBeforeNotFound

invariant [IvO_Replay_lo]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → readLastManifestReplay ≤ wReplay w

invariant [IvO_Replay_hi]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → wReplay w ≤ wNext w

invariant [IvO_Replay_len]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → TSeq.len (machineData w) ≤ histLen

invariant [IvO_Replay_val]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → TSeq.nth (machineData w) i = histVal i

invariant [IvO_Replay_wal]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (machineData w) → histWal i < wReplay w

invariant [IvO_Replay_rest]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LReplayWal → ∀ i : Int, TSeq.len (machineData w) + 1 ≤ i → i ≤ histLen → histWal i ≥ wReplay w

invariant [IvO_Commit_dom]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LCommitSnapshot → FinMap.has (wNext w - 1) snapshots

invariant [IvO_Commit_snap]
  ∀ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch)) → wState w = LCommitSnapshot → readSnapshot (wNext w - 1) = machineData w

invariant [IvW_NotNF]
  ∀ w : writer, wState w ≠ LNotFound

invariant [IvP_Uniq]
  ∀ w1 w2 : writer, ((wState w1 = LCheckBoundary ∧ ((wmNil w1 ∧ readLastManifestNil = true) ∨ (wmNil w1 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w1 ∧ readLastManifestNil = true ∧ nilMan (wmId w1) (wmEpoch w1) (wmReplay w1)) ∨ (¬ wmNil w1 ∧ ¬ readLastManifestNil = true ∧ wmId w1 = readLastManifestId ∧ wmEpoch w1 = readLastManifestEpoch ∧ wmReplay w1 = readLastManifestReplay))) ∨ ((wState w1 = LWriteFence ∨ wState w1 = LValidateBeforeRetry ∨ wState w1 = LValidateBeforeReplay ∨ wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨ wState w1 = LValidateAfterReplay ∨ wState w1 = LValidateBeforeNotFound ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∧ wEpoch w1 = readLastManifestEpoch)) ∧ ((wState w2 = LCheckBoundary ∧ ((wmNil w2 ∧ readLastManifestNil = true) ∨ (wmNil w2 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w2 ∧ readLastManifestNil = true ∧ nilMan (wmId w2) (wmEpoch w2) (wmReplay w2)) ∨ (¬ wmNil w2 ∧ ¬ readLastManifestNil = true ∧ wmId w2 = readLastManifestId ∧ wmEpoch w2 = readLastManifestEpoch ∧ wmReplay w2 = readLastManifestReplay))) ∨ ((wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨ wState w2 = LValidateBeforeReplay ∨ wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨ wState w2 = LValidateAfterReplay ∨ wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) ∧ wEpoch w2 = readLastManifestEpoch)) → w1 = w2

invariant [IvP_Pre]
  ∀ u o : writer, (((wState u = LCheckBoundary ∧ wmId u > bMid) ∨ wState u = LWriteFence ∨ (wState u = LValidateBeforeRetry ∧ (wmEpoch u = wEpoch u ∧ (wmlChecked u → wmlValid u) ∧ (¬ wmlLoaded u → ((wmNil u ∧ readLastManifestNil = true) ∨ (wmNil u ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil u ∧ readLastManifestNil = true ∧ nilMan (wmId u) (wmEpoch u) (wmReplay u)) ∨ (¬ wmNil u ∧ ¬ readLastManifestNil = true ∧ wmId u = readLastManifestId ∧ wmEpoch u = readLastManifestEpoch ∧ wmReplay u = readLastManifestReplay)))))) ∧ ¬ ((wState u = LCheckBoundary ∧ ((wmNil u ∧ readLastManifestNil = true) ∨ (wmNil u ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil u ∧ readLastManifestNil = true ∧ nilMan (wmId u) (wmEpoch u) (wmReplay u)) ∨ (¬ wmNil u ∧ ¬ readLastManifestNil = true ∧ wmId u = readLastManifestId ∧ wmEpoch u = readLastManifestEpoch ∧ wmReplay u = readLastManifestReplay))) ∨ ((wState u = LWriteFence ∨ wState u = LValidateBeforeRetry ∨ wState u = LValidateBeforeReplay ∨ wState u = LLoadSnapshot ∨ wState u = LReplayWal ∨ wState u = LValidateAfterReplay ∨ wState u = LValidateBeforeNotFound ∨ wState u = LReady ∨ wState u = LCommitSnapshot) ∧ wEpoch u = readLastManifestEpoch)) ∧ ((wState o = LCheckBoundary ∧ ((wmNil o ∧ readLastManifestNil = true) ∨ (wmNil o ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil o ∧ readLastManifestNil = true ∧ nilMan (wmId o) (wmEpoch o) (wmReplay o)) ∨ (¬ wmNil o ∧ ¬ readLastManifestNil = true ∧ wmId o = readLastManifestId ∧ wmEpoch o = readLastManifestEpoch ∧ wmReplay o = readLastManifestReplay))) ∨ ((wState o = LWriteFence ∨ wState o = LValidateBeforeRetry ∨ wState o = LValidateBeforeReplay ∨ wState o = LLoadSnapshot ∨ wState o = LReplayWal ∨ wState o = LValidateAfterReplay ∨ wState o = LValidateBeforeNotFound ∨ wState o = LReady ∨ wState o = LCommitSnapshot) ∧ wEpoch o = readLastManifestEpoch)) ∧ (wState o = LValidateBeforeReplay ∨ wState o = LLoadSnapshot ∨ wState o = LReplayWal ∨ wState o = LValidateAfterReplay ∨ wState o = LValidateBeforeNotFound ∨ wState o = LReady ∨ wState o = LCommitSnapshot)) →
    (if wState u = LValidateBeforeRetry ∨ wState u = LValidateBeforeReplay then wNext u + 1 else wNext u) ≤ lastWalId

invariant [IvP_Post]
  ∀ w1 w2 : writer, ((((wState w1 = LValidateBeforeReplay ∨ wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal) ∧ ((wState w1 = LCheckBoundary ∧ ((wmNil w1 ∧ readLastManifestNil = true) ∨ (wmNil w1 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w1 ∧ readLastManifestNil = true ∧ nilMan (wmId w1) (wmEpoch w1) (wmReplay w1)) ∨ (¬ wmNil w1 ∧ ¬ readLastManifestNil = true ∧ wmId w1 = readLastManifestId ∧ wmEpoch w1 = readLastManifestEpoch ∧ wmReplay w1 = readLastManifestReplay))) ∨ ((wState w1 = LWriteFence ∨ wState w1 = LValidateBeforeRetry ∨ wState w1 = LValidateBeforeReplay ∨ wState w1 = LLoadSnapshot ∨ wState w1 = LReplayWal ∨ wState w1 = LValidateAfterReplay ∨ wState w1 = LValidateBeforeNotFound ∨ wState w1 = LReady ∨ wState w1 = LCommitSnapshot) ∧ wEpoch w1 = readLastManifestEpoch))) ∨ (wState w1 = LValidateAfterReplay ∧ (wmEpoch w1 = wEpoch w1 ∧ (wmlChecked w1 → wmlValid w1) ∧ (¬ wmlLoaded w1 → ((wmNil w1 ∧ readLastManifestNil = true) ∨ (wmNil w1 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w1 ∧ readLastManifestNil = true ∧ nilMan (wmId w1) (wmEpoch w1) (wmReplay w1)) ∨ (¬ wmNil w1 ∧ ¬ readLastManifestNil = true ∧ wmId w1 = readLastManifestId ∧ wmEpoch w1 = readLastManifestEpoch ∧ wmReplay w1 = readLastManifestReplay))))) ∨ (wState w1 = LReady ∨ wState w1 = LCommitSnapshot)) ∧ (((wState w2 = LValidateBeforeReplay ∨ wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal) ∧ ((wState w2 = LCheckBoundary ∧ ((wmNil w2 ∧ readLastManifestNil = true) ∨ (wmNil w2 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w2 ∧ readLastManifestNil = true ∧ nilMan (wmId w2) (wmEpoch w2) (wmReplay w2)) ∨ (¬ wmNil w2 ∧ ¬ readLastManifestNil = true ∧ wmId w2 = readLastManifestId ∧ wmEpoch w2 = readLastManifestEpoch ∧ wmReplay w2 = readLastManifestReplay))) ∨ ((wState w2 = LWriteFence ∨ wState w2 = LValidateBeforeRetry ∨ wState w2 = LValidateBeforeReplay ∨ wState w2 = LLoadSnapshot ∨ wState w2 = LReplayWal ∨ wState w2 = LValidateAfterReplay ∨ wState w2 = LValidateBeforeNotFound ∨ wState w2 = LReady ∨ wState w2 = LCommitSnapshot) ∧ wEpoch w2 = readLastManifestEpoch))) ∨ (wState w2 = LValidateAfterReplay ∧ (wmEpoch w2 = wEpoch w2 ∧ (wmlChecked w2 → wmlValid w2) ∧ (¬ wmlLoaded w2 → ((wmNil w2 ∧ readLastManifestNil = true) ∨ (wmNil w2 ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w2 ∧ readLastManifestNil = true ∧ nilMan (wmId w2) (wmEpoch w2) (wmReplay w2)) ∨ (¬ wmNil w2 ∧ ¬ readLastManifestNil = true ∧ wmId w2 = readLastManifestId ∧ wmEpoch w2 = readLastManifestEpoch ∧ wmReplay w2 = readLastManifestReplay))))) ∨ (wState w2 = LReady ∨ wState w2 = LCommitSnapshot)) ∧
    (if wState w1 = LValidateBeforeRetry ∨ wState w1 = LValidateBeforeReplay then wNext w1 + 1 else wNext w1) = lastWalId + 1 ∧ (if wState w2 = LValidateBeforeRetry ∨ wState w2 = LValidateBeforeReplay then wNext w2 + 1 else wNext w2) = lastWalId + 1) → w1 = w2

invariant [IvP_Ex]
  readLastManifestEpoch ≥ 1 → ∃ w : writer, ((wState w = LCheckBoundary ∧ ((wmNil w ∧ readLastManifestNil = true) ∨ (wmNil w ∧ ¬ readLastManifestNil = true ∧ nilMan readLastManifestId readLastManifestEpoch readLastManifestReplay) ∨ (¬ wmNil w ∧ readLastManifestNil = true ∧ nilMan (wmId w) (wmEpoch w) (wmReplay w)) ∨ (¬ wmNil w ∧ ¬ readLastManifestNil = true ∧ wmId w = readLastManifestId ∧ wmEpoch w = readLastManifestEpoch ∧ wmReplay w = readLastManifestReplay))) ∨ ((wState w = LWriteFence ∨ wState w = LValidateBeforeRetry ∨ wState w = LValidateBeforeReplay ∨ wState w = LLoadSnapshot ∨ wState w = LReplayWal ∨ wState w = LValidateAfterReplay ∨ wState w = LValidateBeforeNotFound ∨ wState w = LReady ∨ wState w = LCommitSnapshot) ∧ wEpoch w = readLastManifestEpoch))

