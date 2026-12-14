namespace SlateSignedSeq

/-- Negative lengths retain the symbolic carrier's specified append laws.
    A negative length has no in-domain indices and hence no element storage. -/
inductive Seq (α : Type) where
  | entries : List α → Seq α
  | negative : Nat → Seq α
  deriving DecidableEq, Inhabited, Repr, BEq, Hashable

def Seq.asList : Seq α → List α
  | .entries xs => xs
  | .negative _ => []

def Seq.length : Seq α → Int
  | .entries xs => xs.length
  | .negative k => -((k : Int) + 1)

def Seq.snoc : Seq α → α → Seq α
  | .entries xs, x => .entries (xs ++ [x])
  | .negative 0, _ => .entries []
  | .negative (k + 1), _ => .negative k

instance [Inhabited α] : TLA.TSeq α (Seq α) where
  empty := .entries []
  len := Seq.length
  nth s i := TLA.TSeq.nth s.asList i
  append := Seq.snoc
  concat s t := .entries (s.asList ++ t.asList)
  head s := TLA.TSeq.head s.asList
  tail s := .entries (TLA.TSeq.tail s.asList)
  subSeq s m n := .entries (TLA.TSeq.subSeq s.asList m n)

open TLA

@[simp] theorem len_empty [Inhabited α] : TSeq.len (TSeq.empty : Seq α) = 0 := rfl

theorem len_append [Inhabited α] (s : Seq α) (x : α) :
    TSeq.len (TSeq.append s x) = TSeq.len s + 1 := by
  change (s.snoc x).length = s.length + 1
  cases s with
  | entries xs => simp [Seq.snoc, Seq.length]
  | negative k =>
    cases k <;> simp [Seq.snoc, Seq.length]

theorem nth_append_old [Inhabited α] (s : Seq α) (x : α) (i : Int) :
    1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s x) i = TSeq.nth s i := by
  intro lo hi
  cases s with
  | entries xs => exact (inferInstance : LawfulTSeq α (List α)).nth_append_lt xs x i lo hi
  | negative k =>
    change i ≤ -((k : Int) + 1) at hi
    omega

theorem nth_append_new [Inhabited α] (s : Seq α) (x : α) :
    0 ≤ TSeq.len s → TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x := by
  intro h
  cases s with
  | entries xs => exact (inferInstance : LawfulTSeq α (List α)).nth_append_last xs x
  | negative k =>
    change 0 ≤ -((k : Int) + 1) at h
    omega

theorem ext [Inhabited α] (s t : Seq α) (h : TSeq.len s = TSeq.len t)
    (atEq : ∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) : s = t := by
  change s.length = t.length at h
  cases s with
  | entries xs =>
    cases t with
    | entries ys =>
      apply congrArg Seq.entries
      exact (inferInstance : LawfulTSeq α (List α)).ext xs ys h atEq
    | negative k => simp [Seq.length] at h; omega
  | negative k =>
    cases t with
    | entries ys => simp [Seq.length] at h; omega
    | negative k' =>
      apply congrArg Seq.negative
      simp [Seq.length] at h
      omega

end SlateSignedSeq


namespace SparseMaps

abbrev IntMap (α : Type) := Std.ExtTreeMap Int α

instance intMapFinMap {α : Type} [Inhabited α] : TLA.FinMap Int α (IntMap α) where
  empty := ∅
  has k m := m.contains k
  lookup m k := m.getD k default
  put m k v := m.insert k v
  erase m k := m.erase k

theorem map_ext (fallback : α) (a b : IntMap α)
    (hd : ∀ k, a.contains k = b.contains k)
    (hv : ∀ k, a.contains k → a.getD k fallback = b.getD k fallback) : a = b := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  have sameDomain := hd k
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?] at sameDomain
  cases ha : a[k]? <;> cases hb : b[k]?
  · rfl
  · simp [ha, hb] at sameDomain
  · simp [ha, hb] at sameDomain
  · have present : a.contains k := by simp [Std.ExtTreeMap.contains_eq_isSome_getElem?, ha]
    have equal := hv k present
    simpa [Std.ExtTreeMap.getD_eq_getD_getElem?, ha, hb] using equal

theorem map_put_domain (m : IntMap α) (k k' : Int) (v : α) :
    (m.insert k' v).contains k ↔ k = k' ∨ m.contains k := by
  simp only [Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.mem_insert, Std.compare_eq_eq_iff_eq]
  exact or_congr eq_comm Iff.rfl

theorem map_erase_domain (m : IntMap α) (k k' : Int) :
    (m.erase k').contains k ↔ k ≠ k' ∧ m.contains k := by
  simp only [Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.mem_erase]
  exact and_congr (not_congr (Int.compare_eq_eq.trans eq_comm)) Iff.rfl

instance intMapLawful {α : Type} [Inhabited α] : TLA.LawfulFinMap Int α (IntMap α) where
  ext a b hd hv := map_ext default a b hd hv
  has_empty := by intro k; simp [TLA.FinMap.has, TLA.FinMap.empty]
  has_put := map_put_domain
  lookup_put_self := by
    intro m k v
    simp [TLA.FinMap.lookup, TLA.FinMap.put]
  lookup_put_other := by
    intro m k k' v h
    simp [TLA.FinMap.lookup, TLA.FinMap.put, Std.ExtTreeMap.getD_insert, Ne.symm h]
  has_erase := map_erase_domain
  lookup_erase_other := by
    intro m k k' h
    simp [TLA.FinMap.lookup, TLA.FinMap.erase, Std.ExtTreeMap.getD_erase, Ne.symm h]

def greatest (fallback : Int) (m : IntMap α) : Int := m.maxKey?.getD fallback

def below (m : IntMap α) (bound : Int) : IntMap α :=
  m.filter fun k _ => decide (k < bound)

def preceding (fallback : Int) (m : IntMap α) (bound : Int) : Int :=
  greatest fallback (below m bound)

theorem mem_below (m : IntMap α) (bound k : Int) :
    k ∈ below m bound ↔ k ∈ m ∧ k < bound := by
  simp [below, Std.ExtTreeMap.mem_filter]

theorem greatest_spec (fallback : Int) (m : IntMap α) :
    (m.contains (greatest fallback m) ∧
      ∀ k, m.contains k → k ≤ greatest fallback m) ∨
    ((¬ ∃ t, m.contains t ∧ ∀ k, m.contains k → k ≤ t) ∧ greatest fallback m = fallback) := by
  cases h : m.maxKey? with
  | none =>
    have empty := Std.ExtTreeMap.maxKey?_eq_none_iff.mp h
    subst m
    simp [greatest]
  | some j =>
    obtain ⟨present, maximal⟩ := Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall.mp h
    left
    refine ⟨by simpa [greatest, h] using present, ?_⟩
    intro k hk
    simpa [greatest, h] using Int.isLE_compare.mp (maximal k hk)

theorem preceding_spec (fallback : Int) (m : IntMap α) (bound : Int) :
    (m.contains (preceding fallback m bound) ∧ preceding fallback m bound < bound ∧
      ¬ ∃ j, m.contains j ∧ j < bound ∧ j > preceding fallback m bound) ∨
    ((¬ ∃ t, m.contains t ∧ t < bound ∧ ¬ ∃ j, m.contains j ∧ j < bound ∧ j > t) ∧
      preceding fallback m bound = fallback) := by
  rcases greatest_spec fallback (below m bound) with ⟨present, maximal⟩ | ⟨absent, fallbackEq⟩
  · obtain ⟨present, bound_lt⟩ := (mem_below m bound _).mp present
    refine Or.inl ⟨present, bound_lt, ?_⟩
    rintro ⟨j, hj, jbound, above⟩
    exact (Int.not_lt.mpr (maximal j ((mem_below m bound j).mpr ⟨hj, jbound⟩))) above
  · refine Or.inr ⟨?_, fallbackEq⟩
    rintro ⟨j, hj, jbound, maximal⟩
    apply absent
    refine ⟨j, (mem_below m bound j).mpr ⟨hj, jbound⟩, ?_⟩
    intro k hk
    obtain ⟨hk, kbound⟩ := (mem_below m bound k).mp hk
    exact Int.not_lt.mp fun above => maximal ⟨k, hk, kbound, above⟩

/-- Inclusive bounds covering every stored key. The empty interval is `0..-1`. -/
def lowerKey (m : IntMap α) : Int := m.minKey?.getD 0
def upperKey (m : IntMap α) : Int := m.maxKey?.getD (-1)

theorem contains_bounds (m : IntMap α) (k : Int) (present : m.contains k) :
    lowerKey m ≤ k ∧ k ≤ upperKey m := by
  have mem : k ∈ m := present
  have lowSome := Std.ExtTreeMap.isSome_minKey?_of_mem mem
  have highSome := Std.ExtTreeMap.isSome_maxKey?_of_mem mem
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp lowSome
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp highSome
  rw [lowerKey, upperKey, hlo, hhi]
  have hlo' := (Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp hlo).2 k mem
  have hhi' := (Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall.mp hhi).2 k mem
  exact ⟨Int.isLE_compare.mp hlo', Int.isLE_compare.mp hhi'⟩

theorem mem_intKeys (m : IntMap α) (k : Int) : k ∈ m.keys ↔ m.contains k :=
  Std.ExtTreeMap.mem_keys.trans Std.ExtTreeMap.mem_iff_contains

section Wal
variable {tag value : Type} [DecidableEq tag]

/-- Fence records do not have a value field. Their stored value is canonical. -/
abbrev WalEntry (fence : tag) (fallback : value) :=
  { row : tag × Int × value // row.1 = fence → row.2.2 = fallback }

abbrev WalMap (fence : tag) (fallback : value) := IntMap (WalEntry fence fallback)

def walRecord (fence : tag) (fallback : value) (kind : tag) (epoch : Int) (v : value) :
    WalEntry fence fallback :=
  ⟨(kind, epoch, if kind = fence then fallback else v), by
    intro h
    exact ite_eq_left (show kind = fence from h)⟩

def walAt (fence : tag) (fallback : value) (defaultTag : tag) (defaultEpoch : Int)
    (m : WalMap fence fallback) (k : Int) : WalEntry fence fallback :=
  m.getD k (walRecord fence fallback defaultTag defaultEpoch fallback)

def walPut (fence : tag) (fallback : value) (m : WalMap fence fallback) (k : Int)
    (kind : tag) (epoch : Int) (v : value) : WalMap fence fallback :=
  m.insert k (walRecord fence fallback kind epoch v)

theorem wal_ext (fence : tag) (fallback : value) (defaultTag : tag) (defaultEpoch : Int)
    (m n : WalMap fence fallback) (hd : ∀ j, m.contains j ↔ n.contains j)
    (hv : ∀ j, m.contains j →
      (walAt fence fallback defaultTag defaultEpoch m j).val.1 = (walAt fence fallback defaultTag defaultEpoch n j).val.1 ∧
      (walAt fence fallback defaultTag defaultEpoch m j).val.2.1 = (walAt fence fallback defaultTag defaultEpoch n j).val.2.1 ∧
      ((walAt fence fallback defaultTag defaultEpoch n j).val.1 ≠ fence →
       (walAt fence fallback defaultTag defaultEpoch m j).val.2.2 = (walAt fence fallback defaultTag defaultEpoch n j).val.2.2)) :
    m = n := by
  apply map_ext (walRecord fence fallback defaultTag defaultEpoch fallback) m n (fun j => Bool.eq_iff_iff.mpr (hd j))
  intro j hj
  change walAt fence fallback defaultTag defaultEpoch m j = walAt fence fallback defaultTag defaultEpoch n j
  have ⟨kind, epoch, val⟩ := hv j hj
  apply Subtype.ext
  apply Prod.ext kind
  apply Prod.ext epoch
  by_cases h : (walAt fence fallback defaultTag defaultEpoch n j).val.1 = fence
  · rw [(walAt fence fallback defaultTag defaultEpoch m j).property (kind.trans h),
      (walAt fence fallback defaultTag defaultEpoch n j).property h]
  · exact val h

theorem wal_put_here (fence : tag) (fallback : value) (defaultTag : tag) (defaultEpoch : Int)
    (m : WalMap fence fallback) (k : Int) (kind : tag) (e : Int) (v : value) :
    (walAt fence fallback defaultTag defaultEpoch (walPut fence fallback m k kind e v) k).val.1 = kind ∧
    (walAt fence fallback defaultTag defaultEpoch (walPut fence fallback m k kind e v) k).val.2.1 = e ∧
    (kind ≠ fence → (walAt fence fallback defaultTag defaultEpoch (walPut fence fallback m k kind e v) k).val.2.2 = v) := by
  simp only [walAt, walPut, Std.ExtTreeMap.getD_insert_self]
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact ite_eq_right h

theorem wal_read_put_other (fence : tag) (fallback : value) (defaultTag : tag) (defaultEpoch : Int)
    (m : WalMap fence fallback) (i j : Int) (kind : tag) (e : Int) (v : value) (h : j ≠ i) :
    walAt fence fallback defaultTag defaultEpoch (walPut fence fallback m i kind e v) j =
      walAt fence fallback defaultTag defaultEpoch m j := by
  simp [walAt, walPut, Std.ExtTreeMap.getD_insert, Ne.symm h]

theorem wal_read_erase_other (fence : tag) (fallback : value) (defaultTag : tag) (defaultEpoch : Int)
    (m : WalMap fence fallback) (i j : Int) (h : j ≠ i) :
    walAt fence fallback defaultTag defaultEpoch (m.erase i) j =
      walAt fence fallback defaultTag defaultEpoch m j := by
  simp [walAt, Std.ExtTreeMap.getD_erase, Ne.symm h]
end Wal

end SparseMaps


deriving instance DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr for ManifestReading

namespace SparseMaps

abbrev ManifestMap := IntMap ManifestReading

theorem manifest_ext (a b : ManifestMap)
    (hd : ∀ k, TLA.FinMap.has k a ↔ TLA.FinMap.has k b)
    (hv : ∀ k, TLA.FinMap.has k a →
      (TLA.FinMap.lookup a k).id = (TLA.FinMap.lookup b k).id ∧
      (TLA.FinMap.lookup a k).epoch = (TLA.FinMap.lookup b k).epoch ∧
      (TLA.FinMap.lookup a k).replay = (TLA.FinMap.lookup b k).replay) : a = b := by
  apply TLA.LawfulFinMap.ext a b (fun k => Bool.eq_iff_iff.mpr (hd k))
  intro k hk
  obtain ⟨hid, hepoch, hreplay⟩ := hv k hk
  generalize TLA.FinMap.lookup a k = x at *
  generalize TLA.FinMap.lookup b k = y at *
  cases x; cases y
  simp_all

theorem put_domain (m : IntMap α) [Inhabited α] (i j : Int) (v : α) :
    TLA.FinMap.has j (TLA.FinMap.put m i v) ↔ i = j ∨ TLA.FinMap.has j m :=
  (TLA.LawfulFinMap.has_put m j i v).trans (or_congr eq_comm Iff.rfl)

theorem manifest_put_here (m : ManifestMap) (i id e r : Int) :
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) i).id = id ∧
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) i).epoch = e ∧
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) i).replay = r := by
  rw [TLA.LawfulFinMap.lookup_put_self]
  exact ⟨rfl, rfl, rfl⟩

theorem manifest_put_other (m : ManifestMap) (i j id e r : Int) (h : j ≠ i)
    (_ : TLA.FinMap.has j m) :
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) j).id = (TLA.FinMap.lookup m j).id ∧
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) j).epoch = (TLA.FinMap.lookup m j).epoch ∧
    (TLA.FinMap.lookup (TLA.FinMap.put m i (ManifestReading.mk id e r)) j).replay = (TLA.FinMap.lookup m j).replay := by
  rw [TLA.LawfulFinMap.lookup_put_other m j i _ h]
  exact ⟨rfl, rfl, rfl⟩

theorem manifest_erase_other (m : ManifestMap) (i j : Int) (h : j ≠ i)
    (_ : TLA.FinMap.has j m) :
    (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).id = (TLA.FinMap.lookup m j).id ∧
    (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).epoch = (TLA.FinMap.lookup m j).epoch ∧
    (TLA.FinMap.lookup (TLA.FinMap.erase m i) j).replay = (TLA.FinMap.lookup m j).replay := by
  rw [TLA.LawfulFinMap.lookup_erase_other m j i h]
  exact ⟨rfl, rfl, rfl⟩

-- Snapshot lookups observe the entire stored value.
theorem snapshot_ext [Inhabited α] (a b : IntMap α)
    (hd : ∀ k, TLA.FinMap.has k a ↔ TLA.FinMap.has k b)
    (hv : ∀ k, TLA.FinMap.has k a → TLA.FinMap.lookup a k = TLA.FinMap.lookup b k) :
    a = b :=
  TLA.LawfulFinMap.ext a b (fun k => Bool.eq_iff_iff.mpr (hd k)) hv

end SparseMaps


namespace SlateRanges

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun (i : Nat) => lo + (i : Int))

theorem mem_indices (lo hi x : Int) : x ∈ indices lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro h
    exact ⟨(x - lo).toNat, by omega, by omega⟩

instance (priority := high + 300) boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → p i) :=
  decidable_of_iff ((indices lo hi).all fun i => decide (p i)) (by
    simp only [List.all_eq_true, mem_indices, decide_eq_true_eq]
    exact ⟨fun h i hlo hhi => h i ⟨hlo, hhi⟩, fun h i hi => h i hi.1 hi.2⟩)

def guardedIndices (enabled : Bool) (lo hi : Int) (p : Int → Prop) [DecidablePred p] : List Int :=
  if enabled then (indices lo hi).filter (fun i => decide (p i)) else []

theorem mem_guardedIndices (enabled : Bool) (lo hi i : Int) (p : Int → Prop) [DecidablePred p] :
    i ∈ guardedIndices enabled lo hi p ↔ enabled ∧ (lo ≤ i ∧ i ≤ hi) ∧ p i := by
  cases enabled <;> simp [guardedIndices, mem_indices]

instance (priority := high + 300) guardedCandidates (enabled : Bool) (lo hi : Int) (p : Int → Prop)
    [DecidablePred p] :
    MultiExtractor.PartialCandidates (fun i : Int => (¬ enabled ∨ (lo ≤ i ∧ i ≤ hi)) ∧ p i) where
  find _ := guardedIndices enabled lo hi p
  find_then i found := by
    obtain ⟨_, bounds, valid⟩ := (mem_guardedIndices enabled lo hi i p).1 found
    exact ⟨Or.inr bounds, valid⟩

theorem guardedCandidates_complete (lo hi i : Int) (p : Int → Prop) [DecidablePred p] :
    i ∈ guardedIndices true lo hi p ↔ (¬ (true : Bool) ∨ (lo ≤ i ∧ i ≤ hi)) ∧ p i := by
  simp [mem_guardedIndices]

end SlateRanges



namespace SlateExecution

open TLA SparseMaps
abbrev Label := slabel_IndT
abbrev Writers (n : Nat) := Fin (n + 1)
abbrev Values (n : Nat) := Fin (n + 1)
abbrev ValueSeq (n : Nat) := SlateSignedSeq.Seq (Values n)
abbrev HistorySeq (n : Nat) := SlateSignedSeq.Seq (Int × Values n)
abbrev SnapshotMap (n : Nat) := IntMap (ValueSeq n)
abbrev WalStorage (n : Nat) := WalMap slabel_IndT.LFence (0 : Values n)

def readWal {n : Nat} (m : WalStorage n) (i : Int) :=
  (walAt slabel_IndT.LFence (0 : Values n) slabel_IndT.LNotALabel 0 m i).val

def typedManifest (m : ManifestMap) : Bool :=
  m.keys.all fun i =>
    let entry := FinMap.lookup m i
    decide (i ≥ 0 ∧ entry.id ≥ 0 ∧ entry.epoch ≥ 0 ∧ entry.replay ≥ 0)

def typedWal {n : Nat} (m : WalStorage n) : Bool :=
  m.keys.all fun i =>
    let entry := readWal m i
    decide (i ≥ 0 ∧ ((entry.1 = slabel_IndT.LData ∧ entry.2.1 ≥ 0) ∨
      (entry.1 = slabel_IndT.LFence ∧ entry.2.1 ≥ 0)))

def typedSnapshot {n : Nat} (m : SnapshotMap n) : Bool :=
  m.keys.all fun i => decide (i ≥ 0 ∧ TSeq.len (FinMap.lookup m i) ≥ 0)

def committedLog {n : Nat} (snapshots : SnapshotMap n) (wal : WalStorage n)
    (hist : HistorySeq n) (replay : Int) : Prop :=
  let sid := replay - 1
  let snap := if sid = 0 then (TSeq.empty : ValueSeq n) else
    if FinMap.has sid snapshots then FinMap.lookup snapshots sid else TSeq.empty
  let size := TSeq.len snap
  let hlen := TSeq.len hist
  (size ≤ hlen ∧
    ∀ i, 1 ≤ i → i ≤ size → TSeq.nth snap i = (TSeq.nth hist i).2) ∧
  (∀ i, 1 ≤ i → i ≤ hlen →
    let entry := TSeq.nth hist i
    let k := entry.1
    let kind := if wal.contains k then (readWal wal k).1 else slabel_IndT.LNotALabel
    let value := if wal.contains k then (readWal wal k).2.2 else 0
    (k < replay ∧ TSeq.nth snap i = entry.2) ∨
    (k ≥ replay ∧ kind = slabel_IndT.LData ∧ value = entry.2))

instance {n : Nat} (snapshots : SnapshotMap n) (wal : WalStorage n)
    (hist : HistorySeq n) (replay : Int) : Decidable (committedLog snapshots wal hist replay) := by
  unfold committedLog
  infer_instance

def configuredTheory (w n : Nat) :
    Theory (Writers w) (Fin 1) (Values n) ManifestMap (WalStorage n)
      (SnapshotMap n) (ValueSeq n) (HistorySeq n) Label where
  nilL := .LNotALabel
  caseNoArm := false
  nilMan _ _ _ := false
  nilBnd _ _ := false
  nilWal _ _ _ := false
  numWriters := (w : Int) + 1
  writerIdx i := i.val
  numGcols := 1
  inGC _ := true
  gcolIdx i := i.val
  numValues := (n : Int) + 1
  inValue _ := true
  valueIdx i := i.val
  dIx := 0
  dVal := 0
  nlId := 0
  nlEpoch := 0
  nlReplay := 0
  nbMid := 0
  nbVer := 0
  nilAfterClaim _ _ := default
  nilAfterCommit _ _ := default
  nilAfterBoundaryId _ := default
  nilAfterBoundaryVersion _ := default
  noIntChoice := 0
  greatestManifest := greatest 0
  precedingManifest := preceding 0
  greatestWal := greatest 0
  manifestOutsideNil _ _ := true
  manifestOutsideId _ _ := 0
  manifestOutsideEpoch _ _ := 0
  manifestOutsideReplay _ _ := 0
  snapshotOutside _ _ := TSeq.empty
  walOutsideKind _ _ := .LNotALabel
  walOutsideValue _ _ := 0
  useKeyBounds := true
  manifestKeyLo := lowerKey
  manifestKeyHi := upperKey
  walKeyLo := lowerKey
  walKeyHi := upperKey
  snapshotKeyLo := lowerKey
  snapshotKeyHi := upperKey
  hasWalEntries m := !m.keys.isEmpty
  hasEarlierManifest m bound := m.keys.any fun i => decide (i < bound)
  manifestKeysTyped := typedManifest
  walKeysTyped := typedWal
  snapshotKeysTyped := typedSnapshot
  committedLogOK snapshots wal hist replay := decide (committedLog snapshots wal hist replay)
  walEmpty := ∅
  walHas m i := m.contains i
  walEntryKind m i := (readWal m i).1
  walEntryEpoch m i := (readWal m i).2.1
  walEntryValue m i := (readWal m i).2.2
  walPut := SparseMaps.walPut slabel_IndT.LFence 0
  walErase m i := m.erase i

end SlateExecution


namespace SlateExecution

open TLA SparseMaps

private theorem allKeys (m : IntMap α) (p : Int → Prop) [DecidablePred p] :
    (m.keys.all fun k => decide (p k)) ↔ ∀ k, m.contains k → p k := by
  simp [List.all_eq_true]

private theorem hasKeys (m : IntMap α) : !m.keys.isEmpty ↔ ∃ i, m.contains i := by
  simp only [Bool.not_eq_true']
  cases hk : m.keys with
  | nil =>
    simp only [List.isEmpty_nil, Bool.true_eq_false, false_iff]
    rintro ⟨i, hi⟩
    have := (mem_intKeys m i).mpr hi
    simp [hk] at this
  | cons key rest =>
    simp only [List.isEmpty_cons, true_iff]
    exact ⟨key, (mem_intKeys m key).mp (by simp [hk])⟩

abbrev ConfiguredAssumptions (w n : Nat) :=
  Assumptions (ρ := Theory (Writers w) (Fin 1) (Values n) ManifestMap (WalStorage n)
    (SnapshotMap n) (ValueSeq n) (HistorySeq n) Label)
    (Writers w) (Fin 1) (Values n) ManifestMap (WalStorage n)
    (SnapshotMap n) (ValueSeq n) (HistorySeq n) Label (configuredTheory w n)

theorem configuredAssumptions (w n : Nat) : ConfiguredAssumptions w n := by
  unfold ConfiguredAssumptions Assumptions
  refine ⟨
    SlateSignedSeq.ext, SlateSignedSeq.len_empty, SlateSignedSeq.len_append,
    SlateSignedSeq.nth_append_old, SlateSignedSeq.nth_append_new,
    SlateSignedSeq.ext, SlateSignedSeq.len_empty, SlateSignedSeq.len_append,
    SlateSignedSeq.nth_append_old, SlateSignedSeq.nth_append_new,
    SparseMaps.manifest_ext, LawfulFinMap.has_empty, ?_, SparseMaps.manifest_put_here,
    SparseMaps.manifest_put_other, ?_, SparseMaps.manifest_erase_other,
    SparseMaps.wal_ext slabel_IndT.LFence 0 slabel_IndT.LNotALabel 0,
    ?_, ?_, SparseMaps.wal_put_here slabel_IndT.LFence 0 slabel_IndT.LNotALabel 0, ?_,
    ?_, ?_,
    SparseMaps.snapshot_ext, LawfulFinMap.has_empty, ?_, ?_, ?_,
    ?_, ?_,
    greatest_spec 0, preceding_spec 0, greatest_spec 0,
    ?_, ?_, ?_, ?_, hasKeys, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i j id epoch replay
    exact put_domain m i j (ManifestReading.mk id epoch replay)
  · intro m i j
    exact LawfulFinMap.has_erase m j i
  · intro i
    change ¬ (∅ : WalStorage n).contains i
    simp
  · intro m i j kind epoch v
    exact (map_put_domain m j i _).trans (or_congr eq_comm Iff.rfl)
  · intro m i j kind epoch v different _
    have same := congrArg Subtype.val
      (wal_read_put_other slabel_IndT.LFence (0 : Values n) slabel_IndT.LNotALabel 0 m i j kind epoch v different)
    dsimp only
    rw [show readWal (SparseMaps.walPut slabel_IndT.LFence 0 m i kind epoch v) j =
        readWal m j from same]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro m i j
    exact map_erase_domain m j i
  · intro m i j different _
    have same := congrArg Subtype.val
      (wal_read_erase_other slabel_IndT.LFence (0 : Values n) slabel_IndT.LNotALabel 0 m i j different)
    dsimp only
    rw [show readWal (m.erase i) j = readWal m j from same]
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro m i j seq
    exact @put_domain (ValueSeq n) m inferInstance i j seq
  · intro m i seq
    exact LawfulFinMap.lookup_put_self m i seq
  · intro m i j value different _
    exact LawfulFinMap.lookup_put_other m j i value different
  · intro m i j
    exact LawfulFinMap.has_erase m j i
  · intro m i j different _
    exact LawfulFinMap.lookup_erase_other m j i different
  · intro m i _ h
    exact contains_bounds m i h
  · intro m i _ h
    exact contains_bounds m i h
  · intro m i _ h
    exact contains_bounds m i h
  · intro m bound
    change (m.keys.any fun i => decide (i < bound)) ↔ ∃ i, m.contains i ∧ i < bound
    simp only [List.any_eq_true, mem_intKeys, decide_eq_true_eq]
  · intro m
    exact allKeys m _
  · intro m
    change (typedWal m ↔ ∀ i, m.contains i → i ≥ 0 ∧
      (((readWal m i).1 = slabel_IndT.LData ∧ (readWal m i).2.1 ≥ 0 ∧ true = true) ∨
        ((readWal m i).1 = slabel_IndT.LFence ∧ (readWal m i).2.1 ≥ 0)))
    simpa only [typedWal, true_and, and_true] using allKeys m (fun i =>
      let entry := readWal m i
      i ≥ 0 ∧ ((entry.1 = slabel_IndT.LData ∧ entry.2.1 ≥ 0) ∨
        (entry.1 = slabel_IndT.LFence ∧ entry.2.1 ≥ 0)))
  · intro m
    change (typedSnapshot m ↔ ∀ i, m.contains i → i ≥ 0 ∧
      TSeq.len (FinMap.lookup m i) ≥ 0 ∧ ∀ k : Int,
        1 ≤ k → k ≤ TSeq.len (FinMap.lookup m i) → true = true)
    simpa only [typedSnapshot, implies_true, forall_const, and_true] using
      allKeys m (fun i => i ≥ 0 ∧ TSeq.len (FinMap.lookup m i) ≥ 0)
  · intro snapshots wal hist replay
    exact decide_eq_true_iff
  · intro i
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < (w : Int) + 1
    have := i.isLt
    omega
  · intro i j h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  · intro i _
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < 1
    have := i.isLt
    omega
  · intro i j _ _ _
    exact Subsingleton.elim i j
  · intro i _
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < (n : Int) + 1
    have := i.isLt
    omega
  · intro i j _ _ h
    apply Fin.ext
    exact Int.ofNat_inj.mp h
  · exact ⟨0, rfl⟩
  all_goals
    simp [configuredTheory, readFrom, nil_man_outside, nil_man_unique,
      nil_bnd_outside, nil_bnd_unique, nil_wal_outside, nil_wal_unique, nil_wal_fence,
      nil_one_shape, nil_record_not_label, nil_man_fields, nil_bnd_fields]

instance (w n : Nat) : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions w n) :=
  ⟨configuredAssumptions w n⟩

end SlateExecution


-- These choices are used only by the source's unspecified no-arm CASE.
-- The executable theories set that CASE's Boolean value to false.
instance (priority := high + 400) {α β : Type} (enabled : Bool) :
    MultiExtractor.PartialCandidates (fun (_ : α → β) => enabled = true) where
  find _ := []
  find_then _ := by simp

namespace SlateExecution

abbrev BaseTheory := configuredTheory 1 1
abbrev BaseWal := WalStorage 1
abbrev BaseSnapshot := SnapshotMap 1
abbrev BaseValueSeq := ValueSeq 1
abbrev BaseHistorySeq := HistorySeq 1

end SlateExecution

open SlateExecution

#refinement_partial_executable
