import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.Sequences
open TLA Classical

/-! Each clause of `given-invariants.lean` that `finite-clauses.lean` changes (both texts copied
verbatim) is equivalent to its finite counterpart under the model's key-bound assumptions
`manifest_key_bounds` and `wal_key_bounds` (stated here as hypotheses, as in the model). The
counterpart only adds the model's key-bound guard to a quantifier over a map's keys. -/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

structure ManifestReading where
  id : Int
  epoch : Int
  replay : Int

inductive slabel
  | LIdle | LFindNextWalId | LClaimEpoch | LCheckBoundary | LWriteFence
  | LValidateBeforeRetry | LValidateBeforeReplay
  | LValidateAfterReplay | LValidateBeforeNotFound | LLoadSnapshot | LReplayWal | LReady
  | LCommitSnapshot | LFenced | LNotFound | LManifestGc | LWalGc
  | LLoadBoundary | LComputeBoundary | LAdvanceBoundary
  | LFindLastWalId | LDelete | LDone | LData | LFence | LIllegalState
  | LNotALabel
open slabel

variable {writer gcol value manifestMap walMap snapshotMap valueSeq : Type}
variable [TSeq value valueSeq] [FinMap Int ManifestReading manifestMap] [FinMap Int valueSeq snapshotMap]
variable (manifests : manifestMap) (wal : walMap) (snapshots : snapshotMap) (bMid bVer : Int)
variable (wState : writer → slabel) (wEpoch wmId wmEpoch wmReplay wNext wReplay : writer → Int)
variable (wmNil wmlLoaded wmlChecked wmlValid : writer → Prop) (machineData : writer → valueSeq)
variable (gcType gcState : gcol → slabel) (gcLastWal gcbMid gcbVer gcmId gcmEpoch gcmReplay : gcol → Int)
variable (gcbNil gcmNil inGC : gcol → Prop) (used inValue : value → Prop)
variable (nilL : slabel) (nilMan : Int → Int → Int → Prop) (nilBnd : Int → Int → Prop)
variable (nlId nlEpoch nlReplay nbMid nbVer : Int)
variable (walHas : walMap → Int → Prop) (hasWalEntries : walMap → Prop) (walEntryKind walOutsideKind : walMap → Int → slabel)
variable (walEntryValue walOutsideValue : walMap → Int → value)
variable (manifestKeysTyped : manifestMap → Prop) (walKeysTyped : walMap → Prop)
variable (snapshotKeysTyped : snapshotMap → Prop)
variable (histLen lastManifestId lastWalId : Int) (histWal : Int → Int) (histVal : Int → value)
variable (readLastManifestNil : Bool) (readLastManifestId readLastManifestEpoch readLastManifestReplay : Int)
variable (readSnapshot : Int → valueSeq)

variable (useKeyBounds : Bool) (manifestKeyLo manifestKeyHi : manifestMap → Int) (walKeyLo walKeyHi : walMap → Int)


theorem finite_IvM_Dom_max
    (manifest_key_bounds : ∀ (m : manifestMap) (i : Int),
      useKeyBounds → FinMap.has i m → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : Int),
      useKeyBounds → walHas m i → walKeyLo m ≤ i ∧ i ≤ walKeyHi m) :
  (∀ k : Int, FinMap.has k manifests → k ≤ lastManifestId) ↔
  (∀ k : Int, (¬ useKeyBounds ∨ (manifestKeyLo manifests ≤ k ∧ k ≤ manifestKeyHi manifests)) → FinMap.has k manifests → k ≤ lastManifestId) := by
  grind

theorem finite_IvM_Key
    (manifest_key_bounds : ∀ (m : manifestMap) (i : Int),
      useKeyBounds → FinMap.has i m → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : Int),
      useKeyBounds → walHas m i → walKeyLo m ≤ i ∧ i ≤ walKeyHi m) :
  (∀ k : Int, FinMap.has k manifests →
    (k = 0 ∧ (FinMap.lookup manifests k).id = 1) ∨ (k ≥ 2 ∧ (FinMap.lookup manifests k).id = k)) ↔
  (∀ k : Int, (¬ useKeyBounds ∨ (manifestKeyLo manifests ≤ k ∧ k ≤ manifestKeyHi manifests)) → FinMap.has k manifests →
    (k = 0 ∧ (FinMap.lookup manifests k).id = 1) ∨ (k ≥ 2 ∧ (FinMap.lookup manifests k).id = k)) := by
  grind

theorem finite_IvL_Max_max
    (manifest_key_bounds : ∀ (m : manifestMap) (i : Int),
      useKeyBounds → FinMap.has i m → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : Int),
      useKeyBounds → walHas m i → walKeyLo m ≤ i ∧ i ≤ walKeyHi m) :
  (hasWalEntries wal → ∀ i : Int, walHas wal i → i ≤ lastWalId) ↔
  (hasWalEntries wal → ∀ i : Int, (¬ useKeyBounds ∨ (walKeyLo wal ≤ i ∧ i ≤ walKeyHi wal)) → walHas wal i → i ≤ lastWalId) := by
  grind

theorem finite_IvL_DH
    (manifest_key_bounds : ∀ (m : manifestMap) (i : Int),
      useKeyBounds → FinMap.has i m → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : Int),
      useKeyBounds → walHas m i → walKeyLo m ≤ i ∧ i ≤ walKeyHi m) :
  (∀ j : Int, walHas wal j → walEntryKind wal j = LData →
    ∃ i : Int, (1 ≤ i ∧ i ≤ histLen) ∧ histWal i = j ∧ histVal i = walEntryValue wal j) ↔
  (∀ j : Int, (¬ useKeyBounds ∨ (walKeyLo wal ≤ j ∧ j ≤ walKeyHi wal)) → walHas wal j → walEntryKind wal j = LData →
    ∃ i : Int, (1 ≤ i ∧ i ≤ histLen) ∧ histWal i = j ∧ histVal i = walEntryValue wal j) := by
  grind
