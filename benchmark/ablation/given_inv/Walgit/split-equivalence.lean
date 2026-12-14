import VeilRefinement.TLA
import VeilRefinement.TLA.FinMap
open TLA

/-! Each source clause of `given-invariants.lean` that was split (the clause as translated
before the split, text copied verbatim) is equivalent to the conjunction of the clauses it was
split into. The model's symbols are left abstract: the equivalences are propositional, so they
hold for every model. -/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

variable {replica value burnedSeq segmentSet entryMap checkpointMap pendingSeq rlabel : Type}
variable [TLA.FinMap Int value entryMap] [TLA.TSeq value pendingSeq]
variable (LIdle LCasManifest LDeleteOwnSegment LClaimSlot LCheckSlot LReplayWal LDeleteBurnedSegments : rlabel)
variable (LWrite LCommitCheckpoint LCheckpoint : rlabel)
variable (isValue : value → Bool) (segDef : Int → Bool) (segmentEntries : Int → entryMap) (segAk : Int → Int)
variable (checkpoints : checkpointMap) (mHead mCpIdSeq mCpIdAk mCpSeq mVersion attemptKey : Int)
variable (mSegmentRefs : segmentSet) (mCpNone : Bool)
variable (rState rOperation : replica → rlabel) (rmNone rmCpNone pvNone psNone pcpNone : replica → Bool)
variable (rmHead rmCpIdSeq rmCpIdAk rmCpSeq rmVersion applied psId psFirst psLast psAk pcpIdSeq pcpIdAk pcpSeq cand : replica → Int)
variable (replicaSegmentRefs : replica → segmentSet) (pendingValues : replica → pendingSeq) (pendingEntries : replica → entryMap)
variable (burned : replica → burnedSeq) (burnedLen : burnedSeq → Int) (burnedId burnedKey : burnedSeq → Int → Int)
variable (checkpointHas : checkpointMap → Int → Int → Bool) (checkpointSeq : checkpointMap → Int → Int → Int)
variable (checkpointAt : checkpointMap → Int → Int → entryMap)
variable (mSegs : Int → Int → Int → Bool) (rmSegs : replica → Int → Int → Int → Bool)
variable (directCheckpointDef : Int → Int → Int → Bool) (directCheckpointVal : Int → Int → Int → value)
variable (comDef : Int → Bool) (comVal : Int → value) (mdDef : replica → Int → Bool) (mdVal : replica → Int → value)


theorem split_TypeOK_1 :
  (    ∀ i, segDef i →
      i ≥ 0 ∧ (∀ k, FinMap.has k (segmentEntries i) → k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k)) ∧ (segAk i) ≥ 0) ↔
  ((    ∀ i, segDef i → i ≥ 0) ∧
  (    ∀ i, segDef i → (∀ k, FinMap.has k (segmentEntries i) → k ≥ 0)) ∧
  (    ∀ i, segDef i → (∀ k, FinMap.has k (segmentEntries i) → isValue (FinMap.lookup (segmentEntries i) k))) ∧
  (    ∀ i, segDef i → (segAk i) ≥ 0)) := by
  grind

theorem split_TypeOK_2 :
  (    ∀ s a, checkpointHas checkpoints s a →
      s ≥ 0 ∧ a ≥ 0 ∧ (checkpointSeq checkpoints s a) ≥ 0 ∧
      (∀ k, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0 ∧ isValue (FinMap.lookup (checkpointAt checkpoints s a) k))) ↔
  ((    ∀ s a, checkpointHas checkpoints s a → s ≥ 0) ∧
  (    ∀ s a, checkpointHas checkpoints s a → a ≥ 0) ∧
  (    ∀ s a, checkpointHas checkpoints s a → (checkpointSeq checkpoints s a) ≥ 0) ∧
  (    ∀ s a, checkpointHas checkpoints s a → (∀ k, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0)) ∧
  (    ∀ s a, checkpointHas checkpoints s a → (∀ k, FinMap.has k (checkpointAt checkpoints s a) → isValue (FinMap.lookup (checkpointAt checkpoints s a) k)))) := by
  grind

theorem split_TypeOK_3 :
  (    mHead ≥ 0 ∧ (∀ i f l, mSegs i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
      (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0)) ∧ mVersion ≥ 0) ↔
  ((    mHead ≥ 0) ∧
  (    (∀ i f l, mSegs i f l → i ≥ 0)) ∧
  (    (∀ i f l, mSegs i f l → f ≥ 0)) ∧
  (    (∀ i f l, mSegs i f l → l ≥ 0)) ∧
  (    (mCpNone ∨ (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0))) ∧
  (    mVersion ≥ 0)) := by
  grind

theorem split_TypeOK_7 :
  (    ∀ r k, mdDef r k → k ≥ 0 ∧ isValue (mdVal r k)) ↔
  ((    ∀ r k, mdDef r k → k ≥ 0) ∧
  (    ∀ r k, mdDef r k → isValue (mdVal r k))) := by
  grind

theorem split_TypeOK_13 :
  (    ∀ r, (burnedLen (burned r)) ≥ 0 ∧
      (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0 ∧ (burnedKey (burned r) k) ≥ 0)) ↔
  ((    ∀ r, (burnedLen (burned r)) ≥ 0) ∧
  (    ∀ r, (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedId (burned r) k) ≥ 0)) ∧
  (    ∀ r, (∀ k, 1 ≤ k ∧ k ≤ (burnedLen (burned r)) → (burnedKey (burned r) k) ≥ 0))) := by
  grind

theorem split_TypeOK_16 :
  (    ∀ k, comDef k → k ≥ 0 ∧ isValue (comVal k)) ↔
  ((    ∀ k, comDef k → k ≥ 0) ∧
  (    ∀ k, comDef k → isValue (comVal k))) := by
  grind

theorem split_WGLS :
  (    ∀ i : Int, segDef i →
      segAk i ≥ 0 ∧ segAk i < attemptKey ∧
      (∀ k : Int, FinMap.has k (segmentEntries i) → k ≥ 0 ∧ isValue (FinMap.lookup (segmentEntries i) k))) ↔
  ((    ∀ i : Int, segDef i →
      segAk i ≥ 0) ∧
  (    ∀ i : Int, segDef i →
      segAk i < attemptKey) ∧
  (    ∀ i : Int, segDef i →
      (∀ k : Int, FinMap.has k (segmentEntries i) → k ≥ 0)) ∧
  (    ∀ i : Int, segDef i →
      (∀ k : Int, FinMap.has k (segmentEntries i) → isValue (FinMap.lookup (segmentEntries i) k)))) := by
  grind

theorem split_WGCP :
  (    ∀ s a : Int, checkpointHas checkpoints s a →
      a < attemptKey ∧ checkpointSeq checkpoints s a ≥ 0 ∧
      (∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) →
        k ≥ 0 ∧ isValue (FinMap.lookup (checkpointAt checkpoints s a) k))) ↔
  ((    ∀ s a : Int, checkpointHas checkpoints s a →
      a < attemptKey) ∧
  (    ∀ s a : Int, checkpointHas checkpoints s a →
      checkpointSeq checkpoints s a ≥ 0) ∧
  (    ∀ s a : Int, checkpointHas checkpoints s a →
      (∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) → k ≥ 0)) ∧
  (    ∀ s a : Int, checkpointHas checkpoints s a →
      (∀ k : Int, FinMap.has k (checkpointAt checkpoints s a) →
        isValue (FinMap.lookup (checkpointAt checkpoints s a) k)))) := by
  grind

theorem split_WGAux_2 :
  (    ∀ k : Int, comDef k → 1 ≤ k ∧ k ≤ mHead) ↔
  ((    ∀ k : Int, comDef k → 1 ≤ k) ∧
  (    ∀ k : Int, comDef k → k ≤ mHead)) := by
  grind

theorem split_WMOK_S3 :
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      i = f ∧ 1 ≤ f ∧ f ≤ l ∧ l ≤ mHead ∧ wcp mCpNone mCpSeq < f) ↔
  ((    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      i = f) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      1 ≤ f) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      f ≤ l) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      l ≤ mHead) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ i f l : Int, mSegs i f l →
      wcp mCpNone mCpSeq < f)) := by
  grind

theorem split_WMOK_St2 :
  (    ¬ mCpNone →
      (mCpIdSeq ≥ 0 ∧ mCpIdAk ≥ 0 ∧ mCpSeq ≥ 0) ∧
      checkpointHas checkpoints mCpIdSeq mCpIdAk ∧
      checkpointSeq checkpoints mCpIdSeq mCpIdAk = mCpSeq ∧
      (∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k ↔ (comDef k ∧ k ≤ mCpSeq)) ∧
      (∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k → directCheckpointVal mCpIdSeq mCpIdAk k = comVal k) ∧
      comDef mCpSeq) ↔
  ((    ¬ mCpNone →
      mCpIdSeq ≥ 0) ∧
  (    ¬ mCpNone →
      mCpIdAk ≥ 0) ∧
  (    ¬ mCpNone →
      mCpSeq ≥ 0) ∧
  (    ¬ mCpNone →
      checkpointHas checkpoints mCpIdSeq mCpIdAk) ∧
  (    ¬ mCpNone →
      checkpointSeq checkpoints mCpIdSeq mCpIdAk = mCpSeq) ∧
  (    ¬ mCpNone →
      ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k → comDef k) ∧
  (    ¬ mCpNone →
      ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k → k ≤ mCpSeq) ∧
  (    ¬ mCpNone →
      ∀ k : Int, comDef k → k ≤ mCpSeq → directCheckpointDef mCpIdSeq mCpIdAk k) ∧
  (    ¬ mCpNone →
      ∀ k : Int, directCheckpointDef mCpIdSeq mCpIdAk k →
      directCheckpointVal mCpIdSeq mCpIdAk k = comVal k) ∧
  (    ¬ mCpNone →
      comDef mCpSeq)) := by
  grind

theorem split_WMOK_St3 :
  (    ∀ i f l : Int, mSegs i f l →
      segDef i ∧ comDef i ∧ (∀ k : Int, f ≤ k → k ≤ l → comDef k) ∧
      (∀ k : Int, FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l)) ∧
      (∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k) ∧
      (∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) → segAk i ≠ psAk q)) ↔
  ((    ∀ i f l : Int, mSegs i f l →
      segDef i) ∧
  (    ∀ i f l : Int, mSegs i f l →
      comDef i) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ k : Int, f ≤ k → k ≤ l → comDef k) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ k : Int, FinMap.has k (segmentEntries i) → f ≤ k) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ k : Int, FinMap.has k (segmentEntries i) → k ≤ l) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ k : Int, f ≤ k → k ≤ l → FinMap.has k (segmentEntries i)) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k) ∧
  (    ∀ i f l : Int, mSegs i f l →
      ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) → segAk i ≠ psAk q)) := by
  grind

theorem split_WRInv_3 :
  (    ∀ q : replica,
      (∀ k : Int, mdDef q k ↔ (comDef k ∧ k ≤ applied q)) ∧
      (∀ k : Int, mdDef q k → mdVal q k = comVal k)) ↔
  ((    ∀ q : replica,
      ∀ k : Int, mdDef q k → comDef k) ∧
  (    ∀ q : replica,
      ∀ k : Int, mdDef q k → k ≤ applied q) ∧
  (    ∀ q : replica,
      ∀ k : Int, comDef k → k ≤ applied q → mdDef q k) ∧
  (    ∀ q : replica,
      ∀ k : Int, mdDef q k → mdVal q k = comVal k)) := by
  grind

theorem split_WRInv_5_S1 :
  (    ∀ q : replica, rState q ≠ LIdle →
      ¬ rmNone q ∧ rmHead q ≥ 0 ∧ (∀ i f l : Int, rmSegs q i f l → i ≥ 0 ∧ f ≥ 0 ∧ l ≥ 0) ∧
      (rmCpNone q ∨ (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0)) ∧ rmVersion q ≥ 0) ↔
  ((    ∀ q : replica, rState q ≠ LIdle → 
      ¬ rmNone q) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      rmHead q ≥ 0) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      (∀ i f l, rmSegs q i f l → i ≥ 0)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      (∀ i f l, rmSegs q i f l → f ≥ 0)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      (∀ i f l, rmSegs q i f l → l ≥ 0)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      (rmCpNone q ∨ (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0))) ∧
  (    ∀ q : replica, rState q ≠ LIdle → 
      rmVersion q ≥ 0)) := by
  grind

theorem split_WRInv_5_S3 :
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      i = f ∧ 1 ≤ f ∧ f ≤ l ∧ l ≤ rmHead q ∧ wcp (rmCpNone q) (rmCpSeq q) < f) ↔
  ((    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      i = f) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      1 ≤ f) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      f ≤ l) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      l ≤ rmHead q) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      wcp (rmCpNone q) (rmCpSeq q) < f)) := by
  grind

theorem split_WRInv_5_St2 :
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      (rmCpIdSeq q ≥ 0 ∧ rmCpIdAk q ≥ 0 ∧ rmCpSeq q ≥ 0) ∧
      checkpointHas checkpoints (rmCpIdSeq q) (rmCpIdAk q) ∧
      checkpointSeq checkpoints (rmCpIdSeq q) (rmCpIdAk q) = rmCpSeq q ∧
      (∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k ↔ (comDef k ∧ k ≤ rmCpSeq q)) ∧
      (∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k →
        directCheckpointVal (rmCpIdSeq q) (rmCpIdAk q) k = comVal k) ∧
      comDef (rmCpSeq q)) ↔
  ((    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      (rmCpIdSeq q) ≥ 0) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      (rmCpIdAk q) ≥ 0) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      (rmCpSeq q) ≥ 0) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      checkpointHas checkpoints (rmCpIdSeq q) (rmCpIdAk q)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      checkpointSeq checkpoints (rmCpIdSeq q) (rmCpIdAk q) = (rmCpSeq q)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k → comDef k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k → k ≤ (rmCpSeq q)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      ∀ k : Int, comDef k → k ≤ (rmCpSeq q) → directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      ∀ k : Int, directCheckpointDef (rmCpIdSeq q) (rmCpIdAk q) k →
      directCheckpointVal (rmCpIdSeq q) (rmCpIdAk q) k = comVal k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ¬ rmCpNone q →
      comDef (rmCpSeq q))) := by
  grind

theorem split_WRInv_5_St3 :
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      segDef i ∧ comDef i ∧ (∀ k : Int, f ≤ k → k ≤ l → comDef k) ∧
      (∀ k : Int, FinMap.has k (segmentEntries i) ↔ (f ≤ k ∧ k ≤ l)) ∧
      (∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k) ∧
      (∀ p : replica, (rState p = LCasManifest ∨ rState p = LDeleteOwnSegment) → segAk i ≠ psAk p)) ↔
  ((    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      segDef i) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      comDef i) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ k : Int, f ≤ k → k ≤ l → comDef k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ k : Int, FinMap.has k (segmentEntries i) → f ≤ k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ k : Int, FinMap.has k (segmentEntries i) → k ≤ l) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ k : Int, f ≤ k → k ≤ l → FinMap.has k (segmentEntries i)) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ k : Int, f ≤ k → k ≤ l → FinMap.lookup (segmentEntries i) k = comVal k) ∧
  (    ∀ q : replica, rState q ≠ LIdle → ∀ i f l : Int, rmSegs q i f l →
      ∀ p : replica, (rState p = LCasManifest ∨ rState p = LDeleteOwnSegment) → segAk i ≠ psAk p)) := by
  grind

theorem split_WRInv_5_R3 :
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      ¬ rmNone q ∧ rmHead q = mHead ∧ replicaSegmentRefs q = mSegmentRefs ∧
      (rmCpNone q ↔ mCpNone) ∧
      (¬ mCpNone → rmCpIdSeq q = mCpIdSeq ∧ rmCpIdAk q = mCpIdAk ∧ rmCpSeq q = mCpSeq) ∧
      rmVersion q = mVersion) ↔
  ((    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      ¬ rmNone q) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      rmHead q = mHead) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      replicaSegmentRefs q = mSegmentRefs) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      rmCpNone q → mCpNone) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      mCpNone → rmCpNone q) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      ¬ mCpNone → rmCpIdSeq q = mCpIdSeq) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      ¬ mCpNone → rmCpIdAk q = mCpIdAk) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      ¬ mCpNone → rmCpSeq q = mCpSeq) ∧
  (    ∀ q : replica, rState q ≠ LIdle → rmVersion q = mVersion →
      rmVersion q = mVersion)) := by
  grind

theorem split_WRInv_10 :
  (    ∀ q : replica,
      ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
        (rState q = LReplayWal ∧ rOperation q = LWrite)) →
      (¬ pvNone q ∧ TSeq.len (pendingValues q) ≥ 0 ∧
        (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (pendingValues q) → isValue (TSeq.nth (pendingValues q) i))) ∧
      TSeq.len (pendingValues q) ≥ 1) ↔
  ((    ∀ q : replica,
      ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
        (rState q = LReplayWal ∧ rOperation q = LWrite)) →
      ¬ pvNone q) ∧
  (    ∀ q : replica,
      ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
        (rState q = LReplayWal ∧ rOperation q = LWrite)) →
      TSeq.len (pendingValues q) ≥ 0) ∧
  (    ∀ q : replica,
      ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
        (rState q = LReplayWal ∧ rOperation q = LWrite)) →
      ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (pendingValues q) → isValue (TSeq.nth (pendingValues q) i)) ∧
  (    ∀ q : replica,
      ((rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) ∨
        (rState q = LReplayWal ∧ rOperation q = LWrite)) →
      TSeq.len (pendingValues q) ≥ 1)) := by
  grind

theorem split_WRInv_12 :
  (    ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
      applied q < cand q ∧
      (∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) →
        applied q < burnedId (burned q) k ∧ burnedId (burned q) k < cand q)) ↔
  ((    ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
      applied q < cand q) ∧
  (    ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
      ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → applied q < burnedId (burned q) k) ∧
  (    ∀ q : replica, (rState q = LClaimSlot ∨ rState q = LCheckSlot ∨ rState q = LCasManifest) →
      ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → burnedId (burned q) k < cand q)) := by
  grind

theorem split_WRInv_13 :
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      (psId q ≥ 0 ∧ psFirst q ≥ 0 ∧ psLast q ≥ 0) ∧
      psId q = psFirst q ∧
      psFirst q ≤ psLast q ∧
      (∀ k : Int, FinMap.has k (pendingEntries q) ↔ (psFirst q ≤ k ∧ k ≤ psLast q)) ∧
      (∀ k : Int, psFirst q ≤ k → k ≤ psLast q → isValue (FinMap.lookup (pendingEntries q) k)) ∧
      psAk q ≥ 0 ∧
      psAk q < attemptKey ∧
      applied q < psFirst q) ↔
  ((    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psId q ≥ 0) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psFirst q ≥ 0) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psLast q ≥ 0) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psId q = psFirst q) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psFirst q ≤ psLast q) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      ∀ k : Int, FinMap.has k (pendingEntries q) → psFirst q ≤ k) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      ∀ k : Int, FinMap.has k (pendingEntries q) → k ≤ psLast q) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      ∀ k : Int, psFirst q ≤ k → k ≤ psLast q → FinMap.has k (pendingEntries q)) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      ∀ k : Int, psFirst q ≤ k → k ≤ psLast q → isValue (FinMap.lookup (pendingEntries q) k)) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psAk q ≥ 0) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      psAk q < attemptKey) ∧
  (    ∀ q : replica, (rState q = LCasManifest ∨ rState q = LDeleteOwnSegment) →
      applied q < psFirst q)) := by
  grind

theorem split_WRInv_15 :
  (    ∀ q : replica, rState q = LCasManifest → applied q = mHead →
      segDef (psId q) ∧ segmentEntries (psId q) = pendingEntries q ∧ segAk (psId q) = psAk q) ↔
  ((    ∀ q : replica, rState q = LCasManifest → applied q = mHead →
      segDef (psId q)) ∧
  (    ∀ q : replica, rState q = LCasManifest → applied q = mHead →
      segmentEntries (psId q) = pendingEntries q) ∧
  (    ∀ q : replica, rState q = LCasManifest → applied q = mHead →
      segAk (psId q) = psAk q)) := by
  grind

theorem split_WRInv_17 :
  (    ∀ q : replica, rState q = LDeleteBurnedSegments →
      burnedLen (burned q) ≥ 1 ∧
      (∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) →
        ¬ comDef (burnedId (burned q) k) ∧ burnedId (burned q) k < mHead)) ↔
  ((    ∀ q : replica, rState q = LDeleteBurnedSegments →
      burnedLen (burned q) ≥ 1) ∧
  (    ∀ q : replica, rState q = LDeleteBurnedSegments →
      ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → ¬ comDef (burnedId (burned q) k)) ∧
  (    ∀ q : replica, rState q = LDeleteBurnedSegments →
      ∀ k : Int, 1 ≤ k → k ≤ burnedLen (burned q) → burnedId (burned q) k < mHead)) := by
  grind

theorem split_WRInv_19 :
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      rOperation q = LCheckpoint ∧
      (¬ pcpNone q ∧ (pcpIdSeq q ≥ 0 ∧ pcpIdAk q ≥ 0 ∧ pcpSeq q ≥ 0) ∧
        checkpointHas checkpoints (pcpIdSeq q) (pcpIdAk q) ∧
        checkpointSeq checkpoints (pcpIdSeq q) (pcpIdAk q) = pcpSeq q ∧
        (∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k ↔ (comDef k ∧ k ≤ pcpSeq q)) ∧
        (∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k →
          directCheckpointVal (pcpIdSeq q) (pcpIdAk q) k = comVal k) ∧
        comDef (pcpSeq q)) ∧
      wcp (rmCpNone q) (rmCpSeq q) < pcpSeq q ∧
      (∃ i f : Int, rmSegs q i f (pcpSeq q))) ↔
  ((    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      rOperation q = LCheckpoint) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ¬ pcpNone q) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      (pcpIdSeq q) ≥ 0) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      (pcpIdAk q) ≥ 0) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      (pcpSeq q) ≥ 0) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      checkpointHas checkpoints (pcpIdSeq q) (pcpIdAk q)) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      checkpointSeq checkpoints (pcpIdSeq q) (pcpIdAk q) = (pcpSeq q)) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k → comDef k) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k → k ≤ (pcpSeq q)) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ∀ k : Int, comDef k → k ≤ (pcpSeq q) → directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ∀ k : Int, directCheckpointDef (pcpIdSeq q) (pcpIdAk q) k →
      directCheckpointVal (pcpIdSeq q) (pcpIdAk q) k = comVal k) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      comDef (pcpSeq q)) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      wcp (rmCpNone q) (rmCpSeq q) < pcpSeq q) ∧
  (    let wcp (cn : Bool) (cs : Int) : Int := if cn then 0 else cs
    ∀ q : replica, rState q = LCommitCheckpoint →
      ∃ i f : Int, rmSegs q i f (pcpSeq q))) := by
  grind
