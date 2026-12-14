import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».V2

/-! ## 4. Why the cached manifest and WAL keys are correct

In v2, `lastM` records the greatest manifest key and `lastW` records the last WAL
key (zero for an empty log). The next step, `ReadLast`, uses these equalities
to replace searches with field reads.

`#check_chain_invariant` at the end proves all 22 clauses from V2.lean together by
induction. Each theorem marked `@[chain_leaf]` proves one case. Its name gives
the action, zero-based execution path and invariant clause. The binders list the
model parameters, assumptions and state facts available on that path.
-/

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 200000
set_option veil.smt.trust false

namespace SlateDBWAL_v2_coupling_LastCoupling2

open TLA Classical SlateDBWAL_v2
open SlateDBWAL_v0 (ManifestReading BoundaryFields BoundaryReading)
set_option linter.unusedVariables false

/-! ### Selecting a manifest below a bound

Deleting a manifest can remove the previous choice. Inserting one can introduce
a better choice. In all three cases we prove the same fact about the updated map.
-/

/-- A predecessor is a key below the bound with no greater key below that bound. -/
private def IsPredecessor {Map : Type} [FinMap Int SlateDBWAL_v0.ManifestReading Map]
    (m : Map) (bound i : Int) : Prop :=
  FinMap.has i m ∧ i < bound ∧ ¬ ∃ j, FinMap.has j m ∧ j < bound ∧ j > i

/-- The `cpl_preceding` clause for an arbitrary manifest map. Whenever a key
exists below the bound, the protocol's selection must return such a key. -/
private theorem precedingManifest_valid
    {Map : Type} [FinMap Int SlateDBWAL_v0.ManifestReading Map]
    (hasEarlierManifest : Map → Int → Bool) (precedingManifest : Map → Int → Int)
    {fallback : Int}
    (earlier : ∀ m b, hasEarlierManifest m b ↔ ∃ i, FinMap.has i m ∧ i < b)
    (choose : ∀ m b, IsPredecessor m b (precedingManifest m b) ∨
      ((¬ ∃ i, IsPredecessor m b i) ∧ precedingManifest m b = fallback))
    (m : Map) (bound : Int) (existsEarlier : hasEarlierManifest m bound) :
    FinMap.has (precedingManifest m bound) m ∧ precedingManifest m bound < bound := by
  rcases choose m bound with selected | ⟨noPredecessor, _⟩
  · exact ⟨selected.1, selected.2.1⟩
  -- The fallback assumes there is no greatest key below the bound.
  -- Starting from any earlier key, a better candidate strictly reduces the gap.
  exfalso
  apply noPredecessor
  obtain ⟨i, present, below⟩ := (earlier m bound).mp existsEarlier
  have search : ∀ (gap : Nat) (k : Int), FinMap.has k m → k < bound →
      bound - k ≤ (gap : Int) → ∃ j, IsPredecessor m bound j := by
    intro gap
    induction gap with
    | zero => intro k _ hk hgap; omega
    | succ gap ih =>
      intro k hk belowK hgap
      by_cases better : ∃ j, FinMap.has j m ∧ j < bound ∧ j > k
      · obtain ⟨j, hj, belowJ, greater⟩ := better
        exact ih j hj belowJ (by omega)
      · exact ⟨k, hk, belowK, better⟩
  exact search (bound - i).toNat i present below (by omega)

-- After deletion, choose a predecessor among the surviving keys.
@[chain_leaf] theorem DeleteManifest.path0.cpl_preceding
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : gcol)
    (x : ℤ)
    (nilWal : slabel → ℤ → value → Bool)
    (inGC : gcol → Bool)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (snapshot_ext : ∀ (m n : snapshotMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → TLA.FinMap.lookup m j = TLA.FinMap.lookup n j) → m
      = n)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (hguard0 : inGC p0 = true)
    (manifests : manifestMap)
    (wal : walMap)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcbMid : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard1 : gcType p0 = slabel_EnumClass.LManifestGc)
    (hguard2 : gcState p0 = slabel_EnumClass.LDelete)
    (hguard4 : TLA.FinMap.has x manifests = true)
    (hguard5 : x ≤ gcbMid p0)
    (hguard3 : ¬useKeyBounds = true ∨ manifestKeyLo manifests ≤ x ∧ x ≤ manifestKeyHi manifests)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (enum_ne_0 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_1 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_2 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_3 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_4 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_5 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_6 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_7 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_8 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_9 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_cases_10 : gcType p0 = slabel_EnumClass.LIdle ∨ gcType p0 = slabel_EnumClass.LFindNextWalId ∨
      gcType p0 = slabel_EnumClass.LClaimEpoch ∨ gcType p0 = slabel_EnumClass.LCheckBoundary ∨ gcType p0
      = slabel_EnumClass.LWriteFence ∨ gcType p0 = slabel_EnumClass.LValidateBeforeRetry ∨ gcType p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ gcType p0 = slabel_EnumClass.LValidateAfterReplay ∨
      gcType p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ gcType p0 = slabel_EnumClass.LLoadSnapshot
      ∨ gcType p0 = slabel_EnumClass.LReplayWal ∨ gcType p0 = slabel_EnumClass.LReady ∨ gcType p0 =
      slabel_EnumClass.LCommitSnapshot ∨ gcType p0 = slabel_EnumClass.LFenced ∨ gcType p0 =
      slabel_EnumClass.LNotFound ∨ gcType p0 = slabel_EnumClass.LManifestGc ∨ gcType p0 =
      slabel_EnumClass.LWalGc ∨ gcType p0 = slabel_EnumClass.LLoadBoundary ∨ gcType p0 =
      slabel_EnumClass.LComputeBoundary ∨ gcType p0 = slabel_EnumClass.LAdvanceBoundary ∨ gcType p0 =
      slabel_EnumClass.LFindLastWalId ∨ gcType p0 = slabel_EnumClass.LDelete ∨ gcType p0 =
      slabel_EnumClass.LDone ∨ gcType p0 = slabel_EnumClass.LData ∨ gcType p0 = slabel_EnumClass.LFence
      ∨ gcType p0 = slabel_EnumClass.LIllegalState ∨ gcType p0 = slabel_EnumClass.LNotALabel)
    (enum_cases_11 : gcState p0 = slabel_EnumClass.LIdle ∨ gcState p0 = slabel_EnumClass.LFindNextWalId
      ∨ gcState p0 = slabel_EnumClass.LClaimEpoch ∨ gcState p0 = slabel_EnumClass.LCheckBoundary ∨
      gcState p0 = slabel_EnumClass.LWriteFence ∨ gcState p0 = slabel_EnumClass.LValidateBeforeRetry ∨
      gcState p0 = slabel_EnumClass.LValidateBeforeReplay ∨ gcState p0 =
      slabel_EnumClass.LValidateAfterReplay ∨ gcState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨
      gcState p0 = slabel_EnumClass.LLoadSnapshot ∨ gcState p0 = slabel_EnumClass.LReplayWal ∨ gcState
      p0 = slabel_EnumClass.LReady ∨ gcState p0 = slabel_EnumClass.LCommitSnapshot ∨ gcState p0 =
      slabel_EnumClass.LFenced ∨ gcState p0 = slabel_EnumClass.LNotFound ∨ gcState p0 =
      slabel_EnumClass.LManifestGc ∨ gcState p0 = slabel_EnumClass.LWalGc ∨ gcState p0 =
      slabel_EnumClass.LLoadBoundary ∨ gcState p0 = slabel_EnumClass.LComputeBoundary ∨ gcState p0 =
      slabel_EnumClass.LAdvanceBoundary ∨ gcState p0 = slabel_EnumClass.LFindLastWalId ∨ gcState p0 =
      slabel_EnumClass.LDelete ∨ gcState p0 = slabel_EnumClass.LDone ∨ gcState p0 =
      slabel_EnumClass.LData ∨ gcState p0 = slabel_EnumClass.LFence ∨ gcState p0 =
      slabel_EnumClass.LIllegalState ∨ gcState p0 = slabel_EnumClass.LNotALabel) :
    ∀ (b : ℤ), hasEarlierManifest (TLA.FinMap.erase manifests x) b = true → TLA.FinMap.has
      (precedingManifest (TLA.FinMap.erase manifests x) b) (TLA.FinMap.erase manifests x) = true ∧
      precedingManifest (TLA.FinMap.erase manifests x) b < b := by
  intro bound existsEarlier
  exact precedingManifest_valid hasEarlierManifest precedingManifest
    manifest_has_earlier preceding_manifest _ bound existsEarlier

-- After claiming an epoch, search the map including the new manifest.
@[chain_leaf] theorem ClaimEpoch.path1.cpl_preceding
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (inGC : gcol → Bool)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterClaim : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (snapshot_ext : ∀ (m n : snapshotMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → TLA.FinMap.lookup m j = TLA.FinMap.lookup n j) → m
      = n)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wal : walMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcbMid : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LClaimEpoch)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LClaimEpoch)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_6 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_7 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LDelete)
    (enum_ne_8 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LData)
    (enum_ne_9 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LFence)
    (enum_ne_10 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_11 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_12 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_13 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_14 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_15 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_16 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_17 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_18 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_19 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_20 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_21 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_22 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    ∀ (b : ℤ), hasEarlierManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0)
      + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else
      wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true
      then nlEpoch else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) b = true →
      TLA.FinMap.has (precedingManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else
      wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else
      wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true
      then nlEpoch else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) b)
      (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk
      (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 =
      true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).1 else
      (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil
      p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil
      p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).3
      else if wmNil p0 = true then nlReplay else wmReplay p0))) = true ∧ precedingManifest
      (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk
      (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 =
      true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).1 else
      (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil
      p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil
      p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).3
      else if wmNil p0 = true then nlReplay else wmReplay p0))) b < b := by
  intro bound existsEarlier
  exact precedingManifest_valid hasEarlierManifest precedingManifest
    manifest_has_earlier preceding_manifest _ bound existsEarlier

-- After a snapshot commit, search the updated manifest map.
@[chain_leaf] theorem CommitSnapshot.path1.cpl_preceding
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (inGC : gcol → Bool)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterCommit : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (snapshot_ext : ∀ (m n : snapshotMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → TLA.FinMap.lookup m j = TLA.FinMap.lookup n j) → m
      = n)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wal : walMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (wNext : writer → ℤ)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcbMid : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LCommitSnapshot)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_wnext_pos : ∀ (w : writer), 1 ≤ wNext w)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LCommitSnapshot)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_6 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_7 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LDelete)
    (enum_ne_8 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LData)
    (enum_ne_9 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LFence)
    (enum_ne_10 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_11 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_12 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_13 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_14 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_15 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_16 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_17 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_18 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_19 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_20 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_21 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_22 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    ∀ (b : ℤ), hasEarlierManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0)
      + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if
      wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2
      else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).3 else wNext p0 - 1 + 1))) b = true → TLA.FinMap.has (precedingManifest (TLA.FinMap.put
      manifests ((if wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 =
      true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId
      else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if
      wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true
      then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2 else if wmNil p0 = true then nlEpoch else
      wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if
      wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) b)
      (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk
      (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 =
      true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if wmNil p0 = true then nlId else
      wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if
      wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2 else if wmNil p0 = true then
      nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).3 else wNext
      p0 - 1 + 1))) = true ∧ precedingManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId
      else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true
      then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else
      (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).2 else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId
      nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) b < b := by
  intro bound existsEarlier
  exact precedingManifest_valid hasEarlierManifest precedingManifest
    manifest_has_earlier preceding_manifest _ bound existsEarlier

/-! ### Tracking the greatest manifest key -/

-- Initially the only manifest key is 0, so lastM = 0 is exact.
@[chain_leaf] theorem initializer.path0.cpl_lastM
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walHas : walMap → ℤ → Bool)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0) :
    0 = greatestManifest (TLA.FinMap.put TLA.FinMap.empty 0 (ManifestReading.mk (1) (0) (1))) := by
  have gen : ∀ (M : manifestMap) (a b c : ℤ), (∀ i, ¬ TLA.FinMap.has i M = true) → 0 = greatestManifest (TLA.FinMap.put M 0 ({ id := a, epoch := b, replay := c } : SlateDBWAL_v0.ManifestReading)) := by
    intro M a b c hM
    have hd : ∀ j, TLA.FinMap.has j (TLA.FinMap.put M 0 ({ id := a, epoch := b, replay := c } : SlateDBWAL_v0.ManifestReading)) = true ↔ 0 = j := by
      intro j
      rw [manifest_put_domain]
      exact ⟨fun h => h.elim id (fun h => absurd h (hM j)), fun h => Or.inl h⟩
    rcases greatest_manifest (TLA.FinMap.put M 0 ({ id := a, epoch := b, replay := c } : SlateDBWAL_v0.ManifestReading)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hd _).1 h1
    · exact absurd ⟨0, (hd 0).2 rfl, fun j hj => by have := (hd j).1 hj; omega⟩ h1
  exact gen _ 1 0 1 manifest_empty

-- Garbage collection deletes only keys below lastM. The maximum survives.
@[chain_leaf] theorem DeleteManifest.path0.cpl_lastM
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : gcol)
    (x : ℤ)
    (numGcols : ℤ)
    (inGC : gcol → Bool)
    (gcolIdx : gcol → ℤ)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walHas : walMap → ℤ → Bool)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (gcols_finite_range : ∀ (g : gcol), inGC g = true → 0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
    (gcols_finite_injective : ∀ (g1 g2 : gcol), inGC g1 = true → inGC g2 = true → gcolIdx g1 = gcolIdx
      g2 → g1 = g2)
    (hguard0 : inGC p0 = true)
    (manifests : manifestMap)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcLastWal : gcol → ℤ)
    (gcbNil : gcol → Bool)
    (gcbMid : gcol → ℤ)
    (gcbVer : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard1 : gcType p0 = slabel_EnumClass.LManifestGc)
    (hguard2 : gcState p0 = slabel_EnumClass.LDelete)
    (hguard4 : TLA.FinMap.has x manifests = true)
    (hguard5 : x ≤ gcbMid p0)
    (hguard3 : ¬useKeyBounds = true ∨ manifestKeyLo manifests ≤ x ∧ x ≤ manifestKeyHi manifests)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_gc_mnil : ∀ (g : gcol), inGC g = true → gcmNil g = true → gcState g = slabel_EnumClass.LIdle)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_type : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → gcType g = slabel_EnumClass.LManifestGc)
    (cpl_gc_bnil : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → ¬gcbNil g = true ∧ 0 ≤ gcbVer g)
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_gc_lastwal : ∀ (g : gcol), inGC g = true → gcLastWal g ≤ lastW)
    (cpl_gc_flw : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LFindLastWalId → gcType g ≠
      slabel_EnumClass.LManifestGc)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_5 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_6 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_7 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_8 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_9 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_10 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_11 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_12 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_13 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_14 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LDelete)
    (enum_cases_15 : gcType p0 = slabel_EnumClass.LIdle ∨ gcType p0 = slabel_EnumClass.LFindNextWalId ∨
      gcType p0 = slabel_EnumClass.LClaimEpoch ∨ gcType p0 = slabel_EnumClass.LCheckBoundary ∨ gcType p0
      = slabel_EnumClass.LWriteFence ∨ gcType p0 = slabel_EnumClass.LValidateBeforeRetry ∨ gcType p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ gcType p0 = slabel_EnumClass.LValidateAfterReplay ∨
      gcType p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ gcType p0 = slabel_EnumClass.LLoadSnapshot
      ∨ gcType p0 = slabel_EnumClass.LReplayWal ∨ gcType p0 = slabel_EnumClass.LReady ∨ gcType p0 =
      slabel_EnumClass.LCommitSnapshot ∨ gcType p0 = slabel_EnumClass.LFenced ∨ gcType p0 =
      slabel_EnumClass.LNotFound ∨ gcType p0 = slabel_EnumClass.LManifestGc ∨ gcType p0 =
      slabel_EnumClass.LWalGc ∨ gcType p0 = slabel_EnumClass.LLoadBoundary ∨ gcType p0 =
      slabel_EnumClass.LComputeBoundary ∨ gcType p0 = slabel_EnumClass.LAdvanceBoundary ∨ gcType p0 =
      slabel_EnumClass.LFindLastWalId ∨ gcType p0 = slabel_EnumClass.LDelete ∨ gcType p0 =
      slabel_EnumClass.LDone ∨ gcType p0 = slabel_EnumClass.LData ∨ gcType p0 = slabel_EnumClass.LFence
      ∨ gcType p0 = slabel_EnumClass.LIllegalState ∨ gcType p0 = slabel_EnumClass.LNotALabel)
    (enum_cases_16 : gcState p0 = slabel_EnumClass.LIdle ∨ gcState p0 = slabel_EnumClass.LFindNextWalId
      ∨ gcState p0 = slabel_EnumClass.LClaimEpoch ∨ gcState p0 = slabel_EnumClass.LCheckBoundary ∨
      gcState p0 = slabel_EnumClass.LWriteFence ∨ gcState p0 = slabel_EnumClass.LValidateBeforeRetry ∨
      gcState p0 = slabel_EnumClass.LValidateBeforeReplay ∨ gcState p0 =
      slabel_EnumClass.LValidateAfterReplay ∨ gcState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨
      gcState p0 = slabel_EnumClass.LLoadSnapshot ∨ gcState p0 = slabel_EnumClass.LReplayWal ∨ gcState
      p0 = slabel_EnumClass.LReady ∨ gcState p0 = slabel_EnumClass.LCommitSnapshot ∨ gcState p0 =
      slabel_EnumClass.LFenced ∨ gcState p0 = slabel_EnumClass.LNotFound ∨ gcState p0 =
      slabel_EnumClass.LManifestGc ∨ gcState p0 = slabel_EnumClass.LWalGc ∨ gcState p0 =
      slabel_EnumClass.LLoadBoundary ∨ gcState p0 = slabel_EnumClass.LComputeBoundary ∨ gcState p0 =
      slabel_EnumClass.LAdvanceBoundary ∨ gcState p0 = slabel_EnumClass.LFindLastWalId ∨ gcState p0 =
      slabel_EnumClass.LDelete ∨ gcState p0 = slabel_EnumClass.LDone ∨ gcState p0 =
      slabel_EnumClass.LData ∨ gcState p0 = slabel_EnumClass.LFence ∨ gcState p0 =
      slabel_EnumClass.LIllegalState ∨ gcState p0 = slabel_EnumClass.LNotALabel) :
    lastM = greatestManifest (TLA.FinMap.erase manifests x) := by
  have hxl : x < lastM := lt_of_le_of_lt hguard5 (cpl_gc_del p0 hguard0 hguard2 hguard1)
  have hmax : ∀ j, TLA.FinMap.has j (TLA.FinMap.erase manifests x) = true → j ≤ lastM := by
    intro j hj
    exact cpl_m_max _ ((manifest_erase_domain _ _ _).1 hj).2
  have hmem : TLA.FinMap.has lastM (TLA.FinMap.erase manifests x) = true :=
    (manifest_erase_domain _ _ _).2 ⟨by omega, cpl_m_has⟩
  rcases greatest_manifest (TLA.FinMap.erase manifests x) with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact le_antisymm (h2 _ hmem) (hmax _ h1)
  · exact absurd ⟨_, hmem, hmax⟩ h1

-- Claiming an epoch at key p updates lastM to max p lastM.
@[chain_leaf] theorem ClaimEpoch.path1.cpl_lastM
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (numGcols : ℤ)
    (inGC : gcol → Bool)
    (gcolIdx : gcol → ℤ)
    (inValue : value → Bool)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterClaim : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walHas : walMap → ℤ → Bool)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (gcols_finite_range : ∀ (g : gcol), inGC g = true → 0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
    (gcols_finite_injective : ∀ (g1 g2 : gcol), inGC g1 = true → inGC g2 = true → gcolIdx g1 = gcolIdx
      g2 → g1 = g2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcLastWal : gcol → ℤ)
    (gcbNil : gcol → Bool)
    (gcbMid : gcol → ℤ)
    (gcbVer : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LClaimEpoch)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_gc_mnil : ∀ (g : gcol), inGC g = true → gcmNil g = true → gcState g = slabel_EnumClass.LIdle)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_type : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → gcType g = slabel_EnumClass.LManifestGc)
    (cpl_gc_bnil : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → ¬gcbNil g = true ∧ 0 ≤ gcbVer g)
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_gc_lastwal : ∀ (g : gcol), inGC g = true → gcLastWal g ≤ lastW)
    (cpl_gc_flw : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LFindLastWalId → gcType g ≠
      slabel_EnumClass.LManifestGc)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LClaimEpoch)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_6 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_7 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_8 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_9 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_10 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_11 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_12 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_13 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LDelete)
    (enum_ne_14 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LData)
    (enum_ne_15 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LFence)
    (enum_ne_16 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_17 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_18 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_19 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_20 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_21 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_22 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_23 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_24 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_25 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_26 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_27 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_28 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_29 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_30 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_31 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_32 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_33 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_34 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_35 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LDelete)
    (enum_ne_36 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LData)
    (enum_ne_37 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LFence)
    (enum_ne_38 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_39 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_40 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_41 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_42 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_43 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_44 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_45 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_46 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    (if (if wmNil p0 = true then nlId else wmId p0) + 1 > lastM then (if wmNil p0 = true then nlId else
      wmId p0) + 1 else lastM) = greatestManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then
      nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true
      then nlEpoch else wmEpoch p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if
      wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true
      then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if
      wmNil p0 = true then nlEpoch else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil
      p0 = true then nlEpoch else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else
      wmReplay p0))) := by
  generalize (if wmNil p0 = true then nlId else wmId p0) + 1 = p at hcond0 ⊢
  have key : ∀ id e r : ℤ, (if p > lastM then p else lastM) = greatestManifest (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) := by
    intro id e r
    have hmax : ∀ j, TLA.FinMap.has j (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) = true → j ≤ max p lastM := by
      intro j hj
      rcases (manifest_put_domain _ _ _ _ _ _).1 hj with hg | hg
      · rw [← hg]; exact le_max_left _ _
      · exact le_trans (cpl_m_max _ hg) (le_max_right _ _)
    have hmem : TLA.FinMap.has (max p lastM) (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) = true := by
      rw [manifest_put_domain]
      rcases le_total p lastM with h | h
      · right; rw [max_eq_right h]; exact cpl_m_has
      · left; exact (max_eq_left h).symm
    have hlhs : (if p > lastM then p else lastM) = max p lastM := by
      split_ifs with h
      · exact (max_eq_left (le_of_lt h)).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    rw [hlhs]
    rcases greatest_manifest (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact le_antisymm (h2 _ hmem) (hmax _ h1)
    · exact absurd ⟨_, hmem, hmax⟩ h1
  exact key _ _ _

-- Committing a snapshot at key p updates lastM to max p lastM.
@[chain_leaf] theorem CommitSnapshot.path1.cpl_lastM
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (numGcols : ℤ)
    (inGC : gcol → Bool)
    (gcolIdx : gcol → ℤ)
    (inValue : value → Bool)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterCommit : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walHas : walMap → ℤ → Bool)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (gcols_finite_range : ∀ (g : gcol), inGC g = true → 0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
    (gcols_finite_injective : ∀ (g1 g2 : gcol), inGC g1 = true → inGC g2 = true → gcolIdx g1 = gcolIdx
      g2 → g1 = g2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (wNext : writer → ℤ)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcLastWal : gcol → ℤ)
    (gcbNil : gcol → Bool)
    (gcbMid : gcol → ℤ)
    (gcbVer : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LCommitSnapshot)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_wnext_pos : ∀ (w : writer), 1 ≤ wNext w)
    (cpl_gc_mnil : ∀ (g : gcol), inGC g = true → gcmNil g = true → gcState g = slabel_EnumClass.LIdle)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_type : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → gcType g = slabel_EnumClass.LManifestGc)
    (cpl_gc_bnil : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → ¬gcbNil g = true ∧ 0 ≤ gcbVer g)
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_gc_lastwal : ∀ (g : gcol), inGC g = true → gcLastWal g ≤ lastW)
    (cpl_gc_flw : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LFindLastWalId → gcType g ≠
      slabel_EnumClass.LManifestGc)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LCommitSnapshot)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_6 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_7 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_8 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_9 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_10 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_11 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_12 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_13 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LDelete)
    (enum_ne_14 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LData)
    (enum_ne_15 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LFence)
    (enum_ne_16 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_17 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_18 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_19 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_20 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_21 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_22 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_23 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_24 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_25 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_26 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_27 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_28 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_29 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_30 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_31 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_32 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_33 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_34 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_35 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LDelete)
    (enum_ne_36 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LData)
    (enum_ne_37 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LFence)
    (enum_ne_38 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_39 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_40 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_41 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_42 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_43 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_44 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_45 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_46 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    (if (if wmNil p0 = true then nlId else wmId p0) + 1 > lastM then (if wmNil p0 = true then nlId else
      wmId p0) + 1 else lastM) = greatestManifest (TLA.FinMap.put manifests ((if wmNil p0 = true then
      nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1
      else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).2 else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId
      nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) := by
  generalize (if wmNil p0 = true then nlId else wmId p0) + 1 = p at hcond0 ⊢
  have key : ∀ id e r : ℤ, (if p > lastM then p else lastM) = greatestManifest (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) := by
    intro id e r
    have hmax : ∀ j, TLA.FinMap.has j (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) = true → j ≤ max p lastM := by
      intro j hj
      rcases (manifest_put_domain _ _ _ _ _ _).1 hj with hg | hg
      · rw [← hg]; exact le_max_left _ _
      · exact le_trans (cpl_m_max _ hg) (le_max_right _ _)
    have hmem : TLA.FinMap.has (max p lastM) (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) = true := by
      rw [manifest_put_domain]
      rcases le_total p lastM with h | h
      · right; rw [max_eq_right h]; exact cpl_m_has
      · left; exact (max_eq_left h).symm
    have hlhs : (if p > lastM then p else lastM) = max p lastM := by
      split_ifs with h
      · exact (max_eq_left (le_of_lt h)).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    rw [hlhs]
    rcases greatest_manifest (TLA.FinMap.put manifests p ({ id := id, epoch := e, replay := r } : SlateDBWAL_v0.ManifestReading)) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact le_antisymm (h2 _ hmem) (hmax _ h1)
    · exact absurd ⟨_, hmem, hmax⟩ h1
  exact key _ _ _

/-! ### Tracking the last WAL key -/

-- A fence at wNext makes the log nonempty. Its last key is max wNext lastW.
@[chain_leaf] theorem WriteFenceWalEntry.path1.cpl_lastW
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ SlateDBWAL_v0.ManifestReading manifestMap]
    [slabel_Enum : slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (numGcols : ℤ)
    (inGC : gcol → Bool)
    (gcolIdx : gcol → ℤ)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (dVal : value)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (gcols_finite_range : ∀ (g : gcol), inGC g = true → 0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
    (gcols_finite_injective : ∀ (g1 g2 : gcol), inGC g1 = true → inGC g2 = true → gcolIdx g1 = gcolIdx
      g2 → g1 = g2)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (wal : walMap)
    (wState : writer → slabel)
    (wEpoch : writer → ℤ)
    (wmNil : writer → Bool)
    (wmlLoaded : writer → Bool)
    (wNext : writer → ℤ)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcLastWal : gcol → ℤ)
    (gcbNil : gcol → Bool)
    (gcbMid : gcol → ℤ)
    (gcbVer : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LWriteFence)
    (hcond0 : ¬walHas wal (wNext p0) = true)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wnext_pos : ∀ (w : writer), 1 ≤ wNext w)
    (cpl_gc_mnil : ∀ (g : gcol), inGC g = true → gcmNil g = true → gcState g = slabel_EnumClass.LIdle)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_type : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → gcType g = slabel_EnumClass.LManifestGc)
    (cpl_gc_bnil : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → ¬gcbNil g = true ∧ 0 ≤ gcbVer g)
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_w_nonneg : 0 ≤ lastW)
    (cpl_gc_lastwal : ∀ (g : gcol), inGC g = true → gcLastWal g ≤ lastW)
    (cpl_gc_flw : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LFindLastWalId → gcType g ≠
      slabel_EnumClass.LManifestGc)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (cpl_lastW : lastW = if hasWalEntries wal = true then greatestWal wal else 0)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LWriteFence)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_6 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_7 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_8 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_9 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_10 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_11 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_12 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_13 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LDelete)
    (enum_ne_14 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LData)
    (enum_ne_15 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LFence)
    (enum_ne_16 : slabel_EnumClass.LWriteFence ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_17 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_18 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_19 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_20 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_21 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_22 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_23 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_24 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_25 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_26 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_27 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_28 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_29 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_30 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_31 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_32 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_33 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_34 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_35 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LDelete)
    (enum_ne_36 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LData)
    (enum_ne_37 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LFence)
    (enum_ne_38 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_39 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_40 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_41 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_42 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_43 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_44 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_45 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_46 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    (if wNext p0 > lastW then wNext p0 else lastW) = if hasWalEntries (walPut wal (wNext p0)
      slabel_EnumClass.LFence (wEpoch p0) dVal) = true then greatestWal (walPut wal (wNext p0)
      slabel_EnumClass.LFence (wEpoch p0) dVal) else 0 := by
  have key : ∀ (k : slabel) (e : ℤ) (v : value), (if wNext p0 > lastW then wNext p0 else lastW) = if hasWalEntries (walPut wal (wNext p0) k e v) = true then greatestWal (walPut wal (wNext p0) k e v) else 0 := by
    intro k e v
    have hne : hasWalEntries (walPut wal (wNext p0) k e v) = true :=
      (wal_has_entries _).2 ⟨wNext p0, (wal_put_domain _ _ _ _ _ _).2 (Or.inl rfl)⟩
    rw [if_pos hne]
    have hpos := cpl_wnext_pos p0
    have hmax : ∀ j, walHas (walPut wal (wNext p0) k e v) j = true → j ≤ max (wNext p0) lastW := by
      intro j hj
      rcases (wal_put_domain _ _ _ _ _ _).1 hj with hg | hg
      · rw [← hg]; exact le_max_left _ _
      · exact le_trans (cpl_w_max _ hg) (le_max_right _ _)
    have hmem : walHas (walPut wal (wNext p0) k e v) (max (wNext p0) lastW) = true := by
      rw [wal_put_domain]
      by_cases hh : hasWalEntries wal = true
      · rcases le_total (wNext p0) lastW with h | h
        · right; rw [max_eq_right h]; exact cpl_w_has hh
        · left; exact (max_eq_left h).symm
      · left
        have h0 : lastW = 0 := by rw [cpl_lastW, if_neg hh]
        exact (max_eq_left (by omega)).symm
    have hlhs : (if wNext p0 > lastW then wNext p0 else lastW) = max (wNext p0) lastW := by
      split_ifs with h
      · exact (max_eq_left (le_of_lt h)).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    rw [hlhs]
    rcases greatest_wal (walPut wal (wNext p0) k e v) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact le_antisymm (h2 _ hmem) (hmax _ h1)
    · exact absurd ⟨_, hmem, hmax⟩ h1
  exact key _ _ _

-- Appending data updates the greatest WAL key in the same way as a fence.
@[chain_leaf] theorem AppendEntryToWAL.path1.cpl_lastW
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ SlateDBWAL_v0.ManifestReading manifestMap]
    [slabel_Enum : slabel_EnumClass slabel]
    (p0 : writer)
    (p1 : value)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (numGcols : ℤ)
    (inGC : gcol → Bool)
    (gcolIdx : gcol → ℤ)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (gcols_finite_range : ∀ (g : gcol), inGC g = true → 0 ≤ gcolIdx g ∧ gcolIdx g < numGcols)
    (gcols_finite_injective : ∀ (g1 g2 : gcol), inGC g1 = true → inGC g2 = true → gcolIdx g1 = gcolIdx
      g2 → g1 = g2)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (hguard0 : inValue p1 = true)
    (wal : walMap)
    (wState : writer → slabel)
    (wEpoch : writer → ℤ)
    (wmNil : writer → Bool)
    (wmlLoaded : writer → Bool)
    (wNext : writer → ℤ)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcLastWal : gcol → ℤ)
    (gcbNil : gcol → Bool)
    (gcbMid : gcol → ℤ)
    (gcbVer : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (used : value → Bool)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard1 : wState p0 = slabel_EnumClass.LReady)
    (hguard2 : ¬used p1 = true)
    (hcond0 : ¬walHas wal (wNext p0) = true)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wnext_pos : ∀ (w : writer), 1 ≤ wNext w)
    (cpl_gc_mnil : ∀ (g : gcol), inGC g = true → gcmNil g = true → gcState g = slabel_EnumClass.LIdle)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_type : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → gcType g = slabel_EnumClass.LManifestGc)
    (cpl_gc_bnil : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LComputeBoundary ∨ gcState
      g = slabel_EnumClass.LAdvanceBoundary → ¬gcbNil g = true ∧ 0 ≤ gcbVer g)
    (cpl_gc_adv : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LAdvanceBoundary → gcbMid g
      < gcmId g)
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_w_nonneg : 0 ≤ lastW)
    (cpl_gc_lastwal : ∀ (g : gcol), inGC g = true → gcLastWal g ≤ lastW)
    (cpl_gc_flw : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LFindLastWalId → gcType g ≠
      slabel_EnumClass.LManifestGc)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (cpl_lastW : lastW = if hasWalEntries wal = true then greatestWal wal else 0)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LReady)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_6 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_7 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_8 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_9 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_10 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_11 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_12 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_13 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LDelete)
    (enum_ne_14 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LData)
    (enum_ne_15 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LFence)
    (enum_ne_16 : slabel_EnumClass.LReady ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_17 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LComputeBoundary)
    (enum_ne_18 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_19 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_20 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_21 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_22 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_23 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_24 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LAdvanceBoundary)
    (enum_ne_25 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_26 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_27 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_28 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_29 : slabel_EnumClass.LComputeBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_30 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFindLastWalId)
    (enum_ne_31 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LDelete)
    (enum_ne_32 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LData)
    (enum_ne_33 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LFence)
    (enum_ne_34 : slabel_EnumClass.LAdvanceBoundary ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_35 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LDelete)
    (enum_ne_36 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LData)
    (enum_ne_37 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LFence)
    (enum_ne_38 : slabel_EnumClass.LFindLastWalId ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_39 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_40 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_41 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_42 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_43 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_44 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_45 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_46 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    (if wNext p0 > lastW then wNext p0 else lastW) = if hasWalEntries (walPut wal (wNext p0)
      slabel_EnumClass.LData (wEpoch p0) p1) = true then greatestWal (walPut wal (wNext p0)
      slabel_EnumClass.LData (wEpoch p0) p1) else 0 := by
  have key : ∀ (k : slabel) (e : ℤ) (v : value), (if wNext p0 > lastW then wNext p0 else lastW) = if hasWalEntries (walPut wal (wNext p0) k e v) = true then greatestWal (walPut wal (wNext p0) k e v) else 0 := by
    intro k e v
    have hne : hasWalEntries (walPut wal (wNext p0) k e v) = true :=
      (wal_has_entries _).2 ⟨wNext p0, (wal_put_domain _ _ _ _ _ _).2 (Or.inl rfl)⟩
    rw [if_pos hne]
    have hpos := cpl_wnext_pos p0
    have hmax : ∀ j, walHas (walPut wal (wNext p0) k e v) j = true → j ≤ max (wNext p0) lastW := by
      intro j hj
      rcases (wal_put_domain _ _ _ _ _ _).1 hj with hg | hg
      · rw [← hg]; exact le_max_left _ _
      · exact le_trans (cpl_w_max _ hg) (le_max_right _ _)
    have hmem : walHas (walPut wal (wNext p0) k e v) (max (wNext p0) lastW) = true := by
      rw [wal_put_domain]
      by_cases hh : hasWalEntries wal = true
      · rcases le_total (wNext p0) lastW with h | h
        · right; rw [max_eq_right h]; exact cpl_w_has hh
        · left; exact (max_eq_left h).symm
      · left
        have h0 : lastW = 0 := by rw [cpl_lastW, if_neg hh]
        exact (max_eq_left (by omega)).symm
    have hlhs : (if wNext p0 > lastW then wNext p0 else lastW) = max (wNext p0) lastW := by
      split_ifs with h
      · exact (max_eq_left (le_of_lt h)).symm
      · exact (max_eq_right (not_lt.1 h)).symm
    rw [hlhs]
    rcases greatest_wal (walPut wal (wNext p0) k e v) with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact le_antisymm (h2 _ hmem) (hmax _ h1)
    · exact absurd ⟨_, hmem, hmax⟩ h1
  exact key _ _ _

/-! ### Preserving bounds on manifest fields -/

-- Check the new manifest ID, epoch and replay bounds. Other entries are unchanged.
@[chain_leaf] theorem ClaimEpoch.path1.cpl_m_keys
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (inGC : gcol → Bool)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterClaim : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (snapshot_ext : ∀ (m n : snapshotMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → TLA.FinMap.lookup m j = TLA.FinMap.lookup n j) → m
      = n)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wal : walMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcbMid : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LClaimEpoch)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LClaimEpoch)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_6 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_7 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LDelete)
    (enum_ne_8 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LData)
    (enum_ne_9 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LFence)
    (enum_ne_10 : slabel_EnumClass.LClaimEpoch ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_11 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_12 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_13 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_14 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_15 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_16 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_17 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_18 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_19 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_20 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_21 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_22 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    ∀ (k : ℤ), TLA.FinMap.has k (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) +
      1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else
      wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true
      then nlEpoch else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) = true → 0 ≤ k
      ∧ 1 ≤ (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) +
      1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else
      wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true
      then nlEpoch else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) k).1 ∧
      ((TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim
      ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1)
      ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) k).1 ≤ k ∨
      (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim
      ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1)
      ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) k).1 ≤ 1) ∧ 0 ≤
      (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim
      ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1)
      ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) k).2 ∧ 0 ≤
      (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterClaim
      ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch else wmEpoch
      p0) + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1)
      ((if wmNil p0 = true then nlEpoch else wmEpoch p0) + 1)).2 else (if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterClaim ((if wmNil p0 = true then nlId else wmId p0) + 1) ((if wmNil p0 = true then nlEpoch
      else wmEpoch p0) + 1)).3 else if wmNil p0 = true then nlReplay else wmReplay p0))) k).3 := by
  have hnn : ¬ wmNil p0 = true := fun h => enum_ne_0 ((cpl_nil_idle p0 h).1.symm.trans hguard0)
  intro k hk
  rw [manifest_put_domain] at hk
  by_cases hkp : (if wmNil p0 = true then nlId else wmId p0) + 1 = k
  · subst hkp
    have h1 := cpl_wm_typed p0 hnn
    simp [manifest_put_here, hnn] <;> omega
  · have hk' : TLA.FinMap.has k manifests = true := hk.resolve_left hkp
    have := cpl_m_keys k hk'
    rw [(manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').1, (manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').2.1, (manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').2.2]
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

-- The snapshot uses a positive next WAL index, preserving the replay bound.
@[chain_leaf] theorem CommitSnapshot.path1.cpl_m_keys
    (writer : Type)
    [inst : Inhabited writer]
    (gcol : Type)
    [inst_1 : Inhabited gcol]
    (value : Type)
    [inst_2 : Inhabited value]
    (manifestMap : Type)
    [inst_3 : Inhabited manifestMap]
    (walMap : Type)
    [inst_4 : Inhabited walMap]
    (snapshotMap : Type)
    [inst_5 : Inhabited snapshotMap]
    (valueSeq : Type)
    [inst_6 : Inhabited valueSeq]
    (historySeq : Type)
    [inst_7 : Inhabited historySeq]
    (slabel : Type)
    [inst_8 : Inhabited slabel]
    [historyOps : TLA.TSeq (ℤ × value) historySeq]
    [values : TLA.TSeq value valueSeq]
    [snapshotMaps : TLA.FinMap ℤ valueSeq snapshotMap]
    [manifestMaps : TLA.FinMap ℤ ManifestReading manifestMap]
    [slabel_Enum : SlateDBWAL_v2.slabel_EnumClass slabel]
    (p0 : writer)
    (nilL : slabel)
    (nilMan : ℤ → ℤ → ℤ → Bool)
    (nilBnd : ℤ → ℤ → Bool)
    (nilWal : slabel → ℤ → value → Bool)
    (inGC : gcol → Bool)
    (numValues : ℤ)
    (inValue : value → Bool)
    (valueIdx : value → ℤ)
    (nlId : ℤ)
    (nlEpoch : ℤ)
    (nlReplay : ℤ)
    (nbMid : ℤ)
    (nbVer : ℤ)
    (nilAfterCommit : ℤ → ℤ → ManifestReading)
    (noIntChoice : ℤ)
    (greatestManifest : manifestMap → ℤ)
    (precedingManifest : manifestMap → ℤ → ℤ)
    (greatestWal : walMap → ℤ)
    (snapshotOutside : snapshotMap → ℤ → valueSeq)
    (walOutsideKind : walMap → ℤ → slabel)
    (walOutsideValue : walMap → ℤ → value)
    (useKeyBounds : Bool)
    (manifestKeyLo : manifestMap → ℤ)
    (manifestKeyHi : manifestMap → ℤ)
    (walKeyLo : walMap → ℤ)
    (walKeyHi : walMap → ℤ)
    (snapshotKeyLo : snapshotMap → ℤ)
    (snapshotKeyHi : snapshotMap → ℤ)
    (hasWalEntries : walMap → Bool)
    (hasEarlierManifest : manifestMap → ℤ → Bool)
    (manifestKeysTyped : manifestMap → Bool)
    (walKeysTyped : walMap → Bool)
    (snapshotKeysTyped : snapshotMap → Bool)
    (committedLogOK : snapshotMap → walMap → historySeq → ℤ → Bool)
    (walEmpty : walMap)
    (walHas : walMap → ℤ → Bool)
    (walEntryKind : walMap → ℤ → slabel)
    (walEntryEpoch : walMap → ℤ → ℤ)
    (walEntryValue : walMap → ℤ → value)
    (walPut : walMap → ℤ → slabel → ℤ → value → walMap)
    (walErase : walMap → ℤ → walMap)
    (manifest_ext : ∀ (m n : manifestMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → Eq (α := ℤ) (TLA.FinMap.lookup m j).1
      (TLA.FinMap.lookup n j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup m j).2 (TLA.FinMap.lookup n j).2 ∧ Eq
      (α := ℤ) (TLA.FinMap.lookup m j).3 (TLA.FinMap.lookup n j).3) → m = n)
    (manifest_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := manifestMap) i TLA.FinMap.empty = true)
    (manifest_put_domain : ∀ (m : manifestMap) (i j id e r : ℤ), TLA.FinMap.has j (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (manifest_put_here : ∀ (m : manifestMap) (i id e r : ℤ), (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).1 = id ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).2 = e ∧ (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) i).3 = r)
    (manifest_put_other : ∀ (m : manifestMap) (i j id e r : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq
      (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk (id) (e) (r))) j).1
      (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk
      (id) (e) (r))) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ) (TLA.FinMap.lookup (TLA.FinMap.put m i
      (ManifestReading.mk (id) (e) (r))) j).3 (TLA.FinMap.lookup m j).3)
    (manifest_erase_domain : ∀ (m : manifestMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (manifest_erase_other : ∀ (m : manifestMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true → Eq (α :=
      ℤ) (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).1 (TLA.FinMap.lookup m j).1 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).2 (TLA.FinMap.lookup m j).2 ∧ Eq (α := ℤ)
      (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).3 (TLA.FinMap.lookup m j).3)
    (wal_ext : ∀ (m n : walMap), (∀ (j : ℤ), walHas m j = true ↔ walHas n j = true) → (∀ (j : ℤ), walHas
      m j = true → walEntryKind m j = walEntryKind n j ∧ walEntryEpoch m j = walEntryEpoch n j ∧
      (walEntryKind n j ≠ slabel_EnumClass.LFence → walEntryValue m j = walEntryValue n j)) → m = n)
    (wal_empty : ∀ (i : ℤ), ¬walHas walEmpty i = true)
    (wal_put_domain : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), walHas (walPut m i k e
      x) j = true ↔ i = j ∨ walHas m j = true)
    (wal_put_here : ∀ (m : walMap) (i : ℤ) (k : slabel) (e : ℤ) (x : value), walEntryKind (walPut m i k
      e x) i = k ∧ walEntryEpoch (walPut m i k e x) i = e ∧ (k ≠ slabel_EnumClass.LFence → walEntryValue
      (walPut m i k e x) i = x))
    (wal_put_other : ∀ (m : walMap) (i j : ℤ) (k : slabel) (e : ℤ) (x : value), j ≠ i → walHas m j =
      true → walEntryKind (walPut m i k e x) j = walEntryKind m j ∧ walEntryEpoch (walPut m i k e x) j =
      walEntryEpoch m j ∧ (walEntryKind m j ≠ slabel_EnumClass.LFence → walEntryValue (walPut m i k e x)
      j = walEntryValue m j))
    (wal_erase_domain : ∀ (m : walMap) (i j : ℤ), walHas (walErase m i) j = true ↔ j ≠ i ∧ walHas m j =
      true)
    (wal_erase_other : ∀ (m : walMap) (i j : ℤ), j ≠ i → walHas m j = true → walEntryKind (walErase m i)
      j = walEntryKind m j ∧ walEntryEpoch (walErase m i) j = walEntryEpoch m j ∧ (walEntryKind m j ≠
      slabel_EnumClass.LFence → walEntryValue (walErase m i) j = walEntryValue m j))
    (snapshot_ext : ∀ (m n : snapshotMap), (∀ (j : ℤ), TLA.FinMap.has j m = true ↔ TLA.FinMap.has j n =
      true) → (∀ (j : ℤ), TLA.FinMap.has j m = true → TLA.FinMap.lookup m j = TLA.FinMap.lookup n j) → m
      = n)
    (snapshot_empty : ∀ (i : ℤ), ¬TLA.FinMap.has (μ := snapshotMap) i TLA.FinMap.empty = true)
    (snapshot_put_domain : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), TLA.FinMap.has j
      (TLA.FinMap.put m i s) = true ↔ i = j ∨ TLA.FinMap.has j m = true)
    (snapshot_put_here : ∀ (m : snapshotMap) (i : ℤ) (s : valueSeq), TLA.FinMap.lookup (TLA.FinMap.put m
      i s) i = s)
    (snapshot_put_other : ∀ (m : snapshotMap) (i j : ℤ) (s : valueSeq), j ≠ i → TLA.FinMap.has j m =
      true → TLA.FinMap.lookup (TLA.FinMap.put m i s) j = TLA.FinMap.lookup m j)
    (snapshot_erase_domain : ∀ (m : snapshotMap) (i j : ℤ), TLA.FinMap.has j (TLA.FinMap.erase m i) =
      true ↔ j ≠ i ∧ TLA.FinMap.has j m = true)
    (snapshot_erase_other : ∀ (m : snapshotMap) (i j : ℤ), j ≠ i → TLA.FinMap.has j m = true →
      TLA.FinMap.lookup (TLA.FinMap.erase m i) j = TLA.FinMap.lookup m j)
    (greatest_manifest : ∀ (m : manifestMap), (TLA.FinMap.has (greatestManifest m) m = true ∧ ∀ (j : ℤ),
      TLA.FinMap.has j m = true → j ≤ greatestManifest m) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ ∀ (j :
      ℤ), TLA.FinMap.has j m = true → j ≤ i) ∧ greatestManifest m = noIntChoice)
    (preceding_manifest : ∀ (m : manifestMap) (bound : ℤ), (TLA.FinMap.has (precedingManifest m bound) m
      = true ∧ precedingManifest m bound < bound ∧ ¬∃ j, TLA.FinMap.has j m = true ∧ j < bound ∧ j >
      precedingManifest m bound) ∨ (¬∃ i, TLA.FinMap.has i m = true ∧ i < bound ∧ ¬∃ j, TLA.FinMap.has j
      m = true ∧ j < bound ∧ j > i) ∧ precedingManifest m bound = noIntChoice)
    (greatest_wal : ∀ (m : walMap), (walHas m (greatestWal m) = true ∧ ∀ (j : ℤ), walHas m j = true → j
      ≤ greatestWal m) ∨ (¬∃ i, walHas m i = true ∧ ∀ (j : ℤ), walHas m j = true → j ≤ i) ∧ greatestWal
      m = noIntChoice)
    (manifest_key_bounds : ∀ (m : manifestMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → manifestKeyLo m ≤ i ∧ i ≤ manifestKeyHi m)
    (wal_key_bounds : ∀ (m : walMap) (i : ℤ), useKeyBounds = true → walHas m i = true → walKeyLo m ≤ i ∧
      i ≤ walKeyHi m)
    (snapshot_key_bounds : ∀ (m : snapshotMap) (i : ℤ), useKeyBounds = true → TLA.FinMap.has i m = true
      → snapshotKeyLo m ≤ i ∧ i ≤ snapshotKeyHi m)
    (manifest_has_earlier : ∀ (m : manifestMap) (bound : ℤ), hasEarlierManifest m bound = true ↔ ∃ i,
      TLA.FinMap.has i m = true ∧ i < bound)
    (wal_has_entries : ∀ (m : walMap), hasWalEntries m = true ↔ ∃ i, walHas m i = true)
    (manifest_keys_typed : ∀ (m : manifestMap), manifestKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ (TLA.FinMap.lookup m i).1 ≥ 0 ∧ (TLA.FinMap.lookup m i).2 ≥ 0 ∧
      (TLA.FinMap.lookup m i).3 ≥ 0)
    (wal_keys_typed : ∀ (m : walMap), walKeysTyped m = true ↔ ∀ (i : ℤ), walHas m i = true → i ≥ 0 ∧
      (walEntryKind m i = slabel_EnumClass.LData ∧ walEntryEpoch m i ≥ 0 ∧ inValue (walEntryValue m i) =
      true ∨ walEntryKind m i = slabel_EnumClass.LFence ∧ walEntryEpoch m i ≥ 0))
    (snapshot_keys_typed : ∀ (m : snapshotMap), snapshotKeysTyped m = true ↔ ∀ (i : ℤ), TLA.FinMap.has i
      m = true → i ≥ 0 ∧ TLA.TSeq.len (TLA.FinMap.lookup m i) ≥ 0 ∧ ∀ (k : ℤ), 1 ≤ k → k ≤ TLA.TSeq.len
      (TLA.FinMap.lookup m i) → inValue (TLA.TSeq.nth (TLA.FinMap.lookup m i) k) = true)
    (values_finite_range : ∀ (v : value), inValue v = true → 0 ≤ valueIdx v ∧ valueIdx v < numValues)
    (values_finite_injective : ∀ (v1 v2 : value), inValue v1 = true → inValue v2 = true → valueIdx v1 =
      valueIdx v2 → v1 = v2)
    (nil_man_outside : ∀ (i e rp : ℤ), nilMan i e rp = true → i < 0 ∨ e < 0 ∨ rp < 0)
    (nil_man_unique : ∀ (i e rp i' e' rp' : ℤ), nilMan i e rp = true → nilMan i' e' rp' = true → i = i'
      ∧ e = e' ∧ rp = rp')
    (nil_bnd_outside : ∀ (m v : ℤ), nilBnd m v = true → m < 0 ∨ v < 0)
    (nil_bnd_unique : ∀ (m v m' v' : ℤ), nilBnd m v = true → nilBnd m' v' = true → m = m' ∧ v = v')
    (nil_wal_outside : ∀ (k : slabel) (e : ℤ) (x : value), nilWal k e x = true → ¬((k =
      slabel_EnumClass.LData ∧ inValue x = true ∨ k = slabel_EnumClass.LFence) ∧ e ≥ 0))
    (nil_wal_unique : ∀ (k k' : slabel) (e e' : ℤ) (x x' : value), nilWal k e x = true → nilWal k' e' x'
      = true → k = k' ∧ e = e' ∧ (x = x' ∨ k = slabel_EnumClass.LFence))
    (nil_wal_fence : ∀ (e : ℤ) (x x' : value), nilWal slabel_EnumClass.LFence e x = true → nilWal
      slabel_EnumClass.LFence e x' = true)
    (assumption : ∀ (i e rp m v : ℤ), nilMan i e rp = true → ¬nilBnd m v = true)
    (assumption_1 : ∀ (i e rp : ℤ) (k : slabel) (e' : ℤ) (x : value), nilMan i e rp = true → ¬nilWal k
      e' x = true)
    (assumption_2 : ∀ (m v : ℤ) (k : slabel) (e : ℤ) (x : value), nilBnd m v = true → ¬nilWal k e x =
      true)
    (nil_record_not_label : ((∃ i e rp, nilMan i e rp = true) ∨ (∃ m v, nilBnd m v = true) ∨ ∃ k e x,
      nilWal k e x = true) → nilL = slabel_EnumClass.LNotALabel)
    (nil_man_fields : ∀ (i e rp : ℤ), nilMan i e rp = true → nlId = i ∧ nlEpoch = e ∧ nlReplay = rp)
    (nil_bnd_fields : ∀ (m v : ℤ), nilBnd m v = true → nbMid = m ∧ nbVer = v)
    (manifests : manifestMap)
    (wal : walMap)
    (wState : writer → slabel)
    (wmNil : writer → Bool)
    (wmId : writer → ℤ)
    (wmEpoch : writer → ℤ)
    (wmReplay : writer → ℤ)
    (wmlLoaded : writer → Bool)
    (wNext : writer → ℤ)
    (gcType : gcol → slabel)
    (gcState : gcol → slabel)
    (gcbMid : gcol → ℤ)
    (gcmNil : gcol → Bool)
    (gcmId : gcol → ℤ)
    (lastM : ℤ)
    (lastW : ℤ)
    (hguard0 : wState p0 = slabel_EnumClass.LCommitSnapshot)
    (cpl_lastM : lastM = greatestManifest manifests)
    (cpl_m_has : TLA.FinMap.has lastM manifests = true)
    (cpl_m_max : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → k ≤ lastM)
    (cpl_m_keys : ∀ (k : ℤ), TLA.FinMap.has k manifests = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup
      manifests k).1 ∧ ((TLA.FinMap.lookup manifests k).1 ≤ k ∨ (TLA.FinMap.lookup manifests k).1 ≤ 1) ∧
      0 ≤ (TLA.FinMap.lookup manifests k).2 ∧ 0 ≤ (TLA.FinMap.lookup manifests k).3)
    (cpl_nil_idle : ∀ (w : writer), wmNil w = true → wState w = slabel_EnumClass.LIdle ∧ ¬wmlLoaded w =
      true)
    (cpl_wm_typed : ∀ (w : writer), ¬wmNil w = true → 0 ≤ wmId w ∧ 0 ≤ wmEpoch w ∧ 0 ≤ wmReplay w)
    (cpl_wnext_pos : ∀ (w : writer), 1 ≤ wNext w)
    (cpl_gc_mid : ∀ (g : gcol), inGC g = true → ¬gcmNil g = true → 1 ≤ gcmId g ∧ (gcmId g ≤ lastM ∨
      gcmId g ≤ 1))
    (cpl_gc_del : ∀ (g : gcol), inGC g = true → gcState g = slabel_EnumClass.LDelete → gcType g =
      slabel_EnumClass.LManifestGc → gcbMid g < lastM)
    (cpl_preceding : ∀ (b : ℤ), hasEarlierManifest manifests b = true → TLA.FinMap.has
      (precedingManifest manifests b) manifests = true ∧ precedingManifest manifests b < b)
    (cpl_w_has : hasWalEntries wal = true → walHas wal lastW = true)
    (cpl_w_max : ∀ (k : ℤ), walHas wal k = true → k ≤ lastW)
    (cpl_wal_kinds : ∀ (k : ℤ), walHas wal k = true → walEntryKind wal k = slabel_EnumClass.LData ∨
      walEntryKind wal k = slabel_EnumClass.LFence)
    (committed_log_encoding : ∀ (snapshots : snapshotMap) (wal : walMap) (hist : historySeq) (replay :
      ℤ), committedLogOK snapshots wal hist replay = true ↔ (TLA.TSeq.len (if replay - 1 = 0 then
      TLA.TSeq.empty else if TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup
      snapshots (replay - 1) else snapshotOutside snapshots (replay - 1)) ≤ TLA.TSeq.len hist ∧ ∀ (i :
      ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) → TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if TLA.FinMap.has (replay
      - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else snapshotOutside snapshots
      (replay - 1)) i = (TLA.TSeq.nth hist i).2) ∧ ∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len hist →
      (TLA.TSeq.nth hist i).1 < replay ∧ TLA.TSeq.nth (if replay - 1 = 0 then TLA.TSeq.empty else if
      TLA.FinMap.has (replay - 1) snapshots = true then TLA.FinMap.lookup snapshots (replay - 1) else
      snapshotOutside snapshots (replay - 1)) i = (TLA.TSeq.nth hist i).2 ∨ (TLA.TSeq.nth hist i).1 ≥
      replay ∧ (if walHas wal (TLA.TSeq.nth hist i).1 = true then walEntryKind wal (TLA.TSeq.nth hist
      i).1 else walOutsideKind wal (TLA.TSeq.nth hist i).1) = slabel_EnumClass.LData ∧ (if walHas wal
      (TLA.TSeq.nth hist i).1 = true then walEntryValue wal (TLA.TSeq.nth hist i).1 else walOutsideValue
      wal (TLA.TSeq.nth hist i).1) = (TLA.TSeq.nth hist i).2)
    (hcond0 : ¬TLA.FinMap.has ((if wmNil p0 = true then nlId else wmId p0) + 1) manifests = true)
    (enum_ne_0 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LCommitSnapshot)
    (enum_ne_1 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_2 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LDelete)
    (enum_ne_3 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LData)
    (enum_ne_4 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LFence)
    (enum_ne_5 : slabel_EnumClass.LIdle ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_6 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LManifestGc)
    (enum_ne_7 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LDelete)
    (enum_ne_8 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LData)
    (enum_ne_9 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LFence)
    (enum_ne_10 : slabel_EnumClass.LCommitSnapshot ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_11 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LDelete)
    (enum_ne_12 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LData)
    (enum_ne_13 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LFence)
    (enum_ne_14 : slabel_EnumClass.LManifestGc ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_15 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LData)
    (enum_ne_16 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LFence)
    (enum_ne_17 : slabel_EnumClass.LDelete ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_18 : slabel_EnumClass.LData ≠ slabel_EnumClass.LFence)
    (enum_ne_19 : slabel_EnumClass.LData ≠ slabel_EnumClass.LNotALabel)
    (enum_ne_20 : slabel_EnumClass.LFence ≠ slabel_EnumClass.LNotALabel)
    (enum_cases_21 : nilL = slabel_EnumClass.LIdle ∨ nilL = slabel_EnumClass.LFindNextWalId ∨ nilL =
      slabel_EnumClass.LClaimEpoch ∨ nilL = slabel_EnumClass.LCheckBoundary ∨ nilL =
      slabel_EnumClass.LWriteFence ∨ nilL = slabel_EnumClass.LValidateBeforeRetry ∨ nilL =
      slabel_EnumClass.LValidateBeforeReplay ∨ nilL = slabel_EnumClass.LValidateAfterReplay ∨ nilL =
      slabel_EnumClass.LValidateBeforeNotFound ∨ nilL = slabel_EnumClass.LLoadSnapshot ∨ nilL =
      slabel_EnumClass.LReplayWal ∨ nilL = slabel_EnumClass.LReady ∨ nilL =
      slabel_EnumClass.LCommitSnapshot ∨ nilL = slabel_EnumClass.LFenced ∨ nilL =
      slabel_EnumClass.LNotFound ∨ nilL = slabel_EnumClass.LManifestGc ∨ nilL = slabel_EnumClass.LWalGc
      ∨ nilL = slabel_EnumClass.LLoadBoundary ∨ nilL = slabel_EnumClass.LComputeBoundary ∨ nilL =
      slabel_EnumClass.LAdvanceBoundary ∨ nilL = slabel_EnumClass.LFindLastWalId ∨ nilL =
      slabel_EnumClass.LDelete ∨ nilL = slabel_EnumClass.LDone ∨ nilL = slabel_EnumClass.LData ∨ nilL =
      slabel_EnumClass.LFence ∨ nilL = slabel_EnumClass.LIllegalState ∨ nilL =
      slabel_EnumClass.LNotALabel)
    (enum_cases_22 : wState p0 = slabel_EnumClass.LIdle ∨ wState p0 = slabel_EnumClass.LFindNextWalId ∨
      wState p0 = slabel_EnumClass.LClaimEpoch ∨ wState p0 = slabel_EnumClass.LCheckBoundary ∨ wState p0
      = slabel_EnumClass.LWriteFence ∨ wState p0 = slabel_EnumClass.LValidateBeforeRetry ∨ wState p0 =
      slabel_EnumClass.LValidateBeforeReplay ∨ wState p0 = slabel_EnumClass.LValidateAfterReplay ∨
      wState p0 = slabel_EnumClass.LValidateBeforeNotFound ∨ wState p0 = slabel_EnumClass.LLoadSnapshot
      ∨ wState p0 = slabel_EnumClass.LReplayWal ∨ wState p0 = slabel_EnumClass.LReady ∨ wState p0 =
      slabel_EnumClass.LCommitSnapshot ∨ wState p0 = slabel_EnumClass.LFenced ∨ wState p0 =
      slabel_EnumClass.LNotFound ∨ wState p0 = slabel_EnumClass.LManifestGc ∨ wState p0 =
      slabel_EnumClass.LWalGc ∨ wState p0 = slabel_EnumClass.LLoadBoundary ∨ wState p0 =
      slabel_EnumClass.LComputeBoundary ∨ wState p0 = slabel_EnumClass.LAdvanceBoundary ∨ wState p0 =
      slabel_EnumClass.LFindLastWalId ∨ wState p0 = slabel_EnumClass.LDelete ∨ wState p0 =
      slabel_EnumClass.LDone ∨ wState p0 = slabel_EnumClass.LData ∨ wState p0 = slabel_EnumClass.LFence
      ∨ wState p0 = slabel_EnumClass.LIllegalState ∨ wState p0 = slabel_EnumClass.LNotALabel) :
    ∀ (k : ℤ), TLA.FinMap.has k (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) +
      1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if
      wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2
      else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).3 else wNext p0 - 1 + 1))) = true → 0 ≤ k ∧ 1 ≤ (TLA.FinMap.lookup (TLA.FinMap.put
      manifests ((if wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 =
      true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId
      else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if
      wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true
      then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2 else if wmNil p0 = true then nlEpoch else
      wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if
      wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) k).1 ∧
      ((TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if
      wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2
      else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).3 else wNext p0 - 1 + 1))) k).1 ≤ k ∨ (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if
      wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) +
      1) (wNext p0 - 1 + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else
      wmId p0) + 1) (wNext p0 - 1 + 1)).2 else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if
      wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true
      then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) k).1 ≤ 1) ∧ 0 ≤
      (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if wmNil p0 = true then nlId else wmId p0) + 1)
      (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then
      (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).1 else (if
      wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay =
      true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).2
      else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if wmNil p0 = true ∧ ¬nilMan nlId nlEpoch
      nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) + 1) (wNext p0 -
      1 + 1)).3 else wNext p0 - 1 + 1))) k).2 ∧ 0 ≤ (TLA.FinMap.lookup (TLA.FinMap.put manifests ((if
      wmNil p0 = true then nlId else wmId p0) + 1) (ManifestReading.mk (if wmNil p0 = true ∧ ¬nilMan
      nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else wmId p0) +
      1) (wNext p0 - 1 + 1)).1 else (if wmNil p0 = true then nlId else wmId p0) + 1) (if wmNil p0 = true
      ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true then nlId else
      wmId p0) + 1) (wNext p0 - 1 + 1)).2 else if wmNil p0 = true then nlEpoch else wmEpoch p0) (if
      wmNil p0 = true ∧ ¬nilMan nlId nlEpoch nlReplay = true then (nilAfterCommit ((if wmNil p0 = true
      then nlId else wmId p0) + 1) (wNext p0 - 1 + 1)).3 else wNext p0 - 1 + 1))) k).3 := by
  have hnn : ¬ wmNil p0 = true := fun h => enum_ne_0 ((cpl_nil_idle p0 h).1.symm.trans hguard0)
  intro k hk
  rw [manifest_put_domain] at hk
  by_cases hkp : (if wmNil p0 = true then nlId else wmId p0) + 1 = k
  · subst hkp
    have h1 := cpl_wm_typed p0 hnn
    have h2 := cpl_wnext_pos p0
    simp [manifest_put_here, hnn] <;> omega
  · have hk' : TLA.FinMap.has k manifests = true := hk.resolve_left hkp
    have := cpl_m_keys k hk'
    rw [(manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').1, (manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').2.1, (manifest_put_other _ _ _ _ _ _ (Ne.symm hkp) hk').2.2]
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

end SlateDBWAL_v2_coupling_LastCoupling2
open SlateDBWAL_v2_coupling_LastCoupling2

/-! ### All reachable v2 states satisfy the coupling invariant -/

set_option chain.relativeProofNames true in
#check_chain_invariant LastCoupling2 : SlateDBWAL_v2
  [cpl_lastM, cpl_m_has, cpl_m_max, cpl_m_keys, cpl_nil_idle, cpl_wm_typed, cpl_wnext_pos,
   cpl_bnd_nonneg, cpl_gc_mnil, cpl_gc_mid, cpl_gc_type, cpl_gc_bnil, cpl_gc_adv,
   cpl_gc_del, cpl_preceding, cpl_lastW, cpl_w_has, cpl_w_max, cpl_w_nonneg, cpl_gc_lastwal,
   cpl_gc_flw, cpl_wal_kinds]
end
