-- The initial timestamp carrier is separate from the growing timestamp values.
abbrev initialTimestamps : OrdList Int := TSet.insert 1 TSet.empty

@[veil_decl] structure ExecutableOperation (key version : Type) where
  kind : OpKind
  key : key
  value : version

@[veil_decl] inductive ExecutableRequest (key shard : Type) where
  | normal (key : key) (op : ReqOp) (shard : shard) (coordinator start : Bool) (ts : Int)
  | coordinate (coordinator : shard) (participants : List shard)

@[veil_decl] inductive ExecutableLogEntry (txid writeMap : Type) where
  | prepare (ts : Int) (tid : txid)
  | commit (data : writeMap) (ts : Int) (tid : txid)
  | durable (data : writeMap) (ts : Int) (tid : txid) (durableTs : Int)

namespace Executable

abbrev Writes (key version : Type) [Ord key] := Std.ExtTreeMap key version compare

-- A snapshot's values and writes are distinct. A logged write of NoValue has a key.
abbrev Snapshot (key version : Type) [Ord key] := Writes key version × OrdList key

instance [Ord key] [Std.TransOrd key] [Inhabited version] :
    TLA.FinMap key version (Writes key version) where
  empty := ∅
  has k m := m.contains k
  lookup m k := m.getD k default
  put m k v := m.insert k v
  erase m k := m.erase k

def requestKey [Inhabited key] : ExecutableRequest key shard → key
  | .normal k .. => k
  | .coordinate .. => default

def requestOp : ExecutableRequest key shard → ReqOp
  | .normal _ op .. => op
  | .coordinate .. => .coordCommit

def requestShard : ExecutableRequest key shard → shard
  | .normal _ _ s .. | .coordinate s _ => s

def requestIsCoord : ExecutableRequest key shard → Bool
  | .coordinate .. => true
  | .normal .. => false

def requestCoord : ExecutableRequest key shard → Bool
  | .normal _ _ _ c _ _ => c
  | .coordinate .. => false

def requestStart : ExecutableRequest key shard → Bool
  | .normal _ _ _ _ f _ => f
  | .coordinate .. => false

def requestReadTs : ExecutableRequest key shard → Int
  | .normal _ _ _ _ _ ts => ts
  | .coordinate .. => 0

def requestParticipants : ExecutableRequest key shard → List shard
  | .normal .. => []
  | .coordinate _ participants => participants

def logKind : ExecutableLogEntry txid map → LogKind
  | .prepare .. => .prepare
  | .commit .. => .commit
  | .durable .. => .commitDurable

def logTs : ExecutableLogEntry txid map → Int
  | .prepare ts _ | .commit _ ts _ | .durable _ ts _ _ => ts

def logTxn : ExecutableLogEntry txid map → txid
  | .prepare _ t | .commit _ _ t | .durable _ _ t _ => t

def logData [Inhabited map] : ExecutableLogEntry txid map → map
  | .prepare .. => default
  | .commit d .. | .durable d .. => d

def logDurableTs : ExecutableLogEntry txid map → Int
  | .durable _ _ _ ts => ts
  | _ => 0

def commitTimestamps (entries : List (ExecutableLogEntry txid map)) : List Int :=
  (entries.filter fun e => decide (logKind e ≠ .prepare)).map logTs

def hasParticipant [DecidableEq shard] (p : List (shard × OpSet)) (x : shard) : Bool :=
  p.any fun e => decide (e.1 = x)

def updateParticipant [DecidableEq shard]
    (p : List (shard × OpSet)) (s : shard) (op : ReqOp) : List (shard × OpSet) :=
  if hasParticipant p s then
    p.map fun (x, ops) => (x, if x = s then ops.insert op else ops)
  else
    p ++ [(s, OpSet.singleton op)]

private def applyLog [Ord key] [Std.TransOrd key] (k : key) (ts : Int)
    (previous : Option txid) (item : ExecutableLogEntry txid (Writes key (Option txid))) :
    Option txid :=
  let data := logData item
  if logKind item ≠ .prepare ∧ data.contains k ∧ logTs item ≤ ts then
    data.getD k none
  else previous

def logReadPrefix [Ord key] [Std.TransOrd key]
    (entries : List (ExecutableLogEntry txid (Writes key (Option txid))))
    (key : key) (ts i : Int) : Option txid :=
  (entries.take i.toNat).foldl (applyLog key ts) none

private def mapFrom [Ord α] [Std.TransOrd α] (keys : List α) (f : α → Option β) : Writes α β :=
  keys.foldr (fun key data => match f key with
    | some value => data.insert key value
    | none => data) ∅

def readSnapshot (n : Nat) (entries : List (ExecutableLogEntry txid (Writes (Fin n) (Option txid))))
    (ts : Int) : Snapshot (Fin n) txid :=
  (mapFrom (List.finRange n) (fun k => logReadPrefix entries k ts entries.length), TSet.empty)

def snapshotPut [Ord key] [Std.TransOrd key] [Std.LawfulEqOrd key] [DecidableEq key]
    (snapshot : Snapshot key txid) (k : key) (v : Option txid) :
    Snapshot key txid :=
  (match v with
    | none => snapshot.1.erase k
    | some t => snapshot.1.insert k t,
    TSet.insert k snapshot.2)

def snapshotWrites [Ord key] [Std.TransOrd key] [Std.LawfulEqOrd key]
    (snapshot : Snapshot key txid) : Writes key (Option txid) :=
  mapFrom snapshot.2.val fun k => some (snapshot.1.get? k)

end Executable

abbrev configuredSorts (key txid router shard : Type) [Ord key] : Instantiation :=
  { key := key, txid := txid, router := router, shard := shard
    operation := ExecutableOperation key (Option txid)
    opSeq := List (ExecutableOperation key (Option txid))
    commitStamp := Option Int, txnOrder := List txid
    versionValue := Option txid, participantSeq := List (shard × OpSet)
    shardSeq := List shard
    request := ExecutableRequest key shard
    requestSeq := List (ExecutableRequest key shard)
    logEntry := ExecutableLogEntry txid (Executable.Writes key (Option txid))
    logSeq := List (ExecutableLogEntry txid (Executable.Writes key (Option txid)))
    writeMap := Executable.Writes key (Option txid)
    snapshotMap := Executable.Snapshot key txid
    timestampSet := OrdList Int, stampSet := OrdList (Option Int) }

instance : TLA.FinSet Int (OrdList Int) := TLA.FinSet.ofLawfulTSet
instance : TLA.FinSet (Option Int) (OrdList (Option Int)) := TLA.FinSet.ofLawfulTSet
instance : TLA.LawfulFinSet Int (OrdList Int) := TLA.FinSet.ofLawfulTSet_lawful
instance : TLA.LawfulFinSet (Option Int) (OrdList (Option Int)) := TLA.FinSet.ofLawfulTSet_lawful
instance : TLA.FinSetMembers Int (OrdList Int) := TLA.FinSetMembers.ofLawfulTSet
instance : TLA.FinSetMembers (Option Int) (OrdList (Option Int)) := TLA.FinSetMembers.ofLawfulTSet

abbrev ConfiguredTheory (k t : Nat) (router : Type) (s : Nat) : Type :=
  Theory (Fin k) (Fin t) router (Fin s)
    (ExecutableOperation (Fin k) (Option (Fin t))) (List (ExecutableOperation (Fin k) (Option (Fin t))))
    (Option Int) (List (Fin t)) (Option (Fin t)) (List (Fin s × OpSet)) (List (Fin s))
    (ExecutableRequest (Fin k) (Fin s)) (List (ExecutableRequest (Fin k) (Fin s)))
    (ExecutableLogEntry (Fin t) (Executable.Writes (Fin k) (Option (Fin t))))
    (List (ExecutableLogEntry (Fin t) (Executable.Writes (Fin k) (Option (Fin t)))))
    (Executable.Writes (Fin k) (Option (Fin t))) (Executable.Snapshot (Fin k) (Fin t))
    (OrdList Int) (OrdList (Option Int)) status_IndT

-- No immutable field mentions router, so record elaboration needs that sort explicitly.
abbrev configuredTheory (router : Type) {k t s : Nat} [NeZero k] [NeZero s] :
    ConfiguredTheory k t router s :=
  { noVersion := none, txnVersion := some
    participantsEmpty := [], participantsLen := fun p => p.length
    participantShard := fun p i => (TLA.listNth p i).1
    participantOps := fun p i => (TLA.listNth p i).2
    hasParticipant := Executable.hasParticipant, updateParticipants := Executable.updateParticipant
    participantShards := List.map Prod.fst, hasShard := fun l s => l.contains s
    makeRequest := ExecutableRequest.normal, makeCoordRequest := ExecutableRequest.coordinate
    isCoordEntry := Executable.requestIsCoord, reqKey := Executable.requestKey
    reqOp := Executable.requestOp, reqShard := Executable.requestShard
    reqCoord := Executable.requestCoord, reqStart := Executable.requestStart
    reqReadTs := Executable.requestReadTs, reqParticipants := Executable.requestParticipants
    makePrepare := ExecutableLogEntry.prepare, makeCommit := ExecutableLogEntry.commit
    makeDurableCommit := ExecutableLogEntry.durable, logKind := Executable.logKind
    logTs := Executable.logTs, logTxn := Executable.logTxn
    logData := Executable.logData, logDurableTs := Executable.logDurableTs
    snapshotEmpty := (∅, TSet.empty), readSnapshot := Executable.readSnapshot k
    snapshotAt := fun p k => p.1.get? k, snapshotHasWrite := fun p k => TSet.contains k p.2
    snapshotPut := Executable.snapshotPut, snapshotWrites := Executable.snapshotWrites
    logReadPrefix := Executable.logReadPrefix
    maxCommittedTimestamp := fun entries => (Executable.commitTimestamps entries).max?.getD 0
    allowedTimestamps := initialTimestamps, noValueTs := none, emptyMaxChoice := 0
    makeOperation := ExecutableOperation.mk
    operationKind := ExecutableOperation.kind, operationKey := ExecutableOperation.key
    operationValue := ExecutableOperation.value
    noCommitStamp := none, timestamped := some, stampValue := fun c => c.getD 0 }

-- Resolve index quantifiers over exactly the bounded integer interval.
namespace Executable

def indices (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem mem_indices (lo hi k : Int) : k ∈ indices lo hi ↔ lo ≤ k ∧ k ≤ hi := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(k - lo).toNat, by omega, by omega⟩

end Executable

instance (priority := high) boundedIntForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ k : Int, lo ≤ k → k ≤ hi → p k) :=
  decidable_of_iff (∀ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_imp])

instance (priority := high) boundedIntExists (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ k : Int, lo ≤ k ∧ k ≤ hi ∧ p k) :=
  decidable_of_iff (∃ k ∈ Executable.indices lo hi, p k) (by simp [Executable.mem_indices, and_assoc])

instance (priority := high) boundedIntCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi ∧ p k) where
  find _ := (Executable.indices lo hi).filter fun k => decide (p k)
  find_iff k := by simp [Executable.mem_indices, and_assoc]


instance (priority := high) intIntervalCandidates (lo hi : Int) :
    MultiExtractor.Candidates (fun k : Int => lo ≤ k ∧ k ≤ hi) where
  find _ := Executable.indices lo hi
  find_iff := Executable.mem_indices lo hi

instance (priority := high) storedSetForall {α κ : Type} [TSet α κ]
    (s : κ) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ x, TSet.contains x s = true → p x) :=
  decidable_of_iff (∀ x ∈ TSet.toList s, p x) (by
    simp only [← TSet.toList_contains_iff])

instance (priority := high) storedSetExists {α κ : Type} [TSet α κ]
    (s : κ) (p : α → Prop) [DecidablePred p] :
    Decidable (∃ x, TSet.contains x s = true ∧ p x) :=
  decidable_of_iff (∃ x ∈ TSet.toList s, p x) (by
    simp only [← TSet.toList_contains_iff])

open MultiExtractor in
instance (priority := high + 30) storedSetUnionCandidates {α κ : Type}
    [Veil.Enumeration α] [TSet Int κ] (rows : α → κ) :
    Candidates (fun ts => ∃ a, TSet.contains ts (rows a) = true) where
  find _ := (Veil.Enumeration.allValues : List α).flatMap fun a => TSet.toList (rows a)
  find_iff ts := by
    simp only [List.mem_flatMap, ← TSet.toList_contains_iff]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Veil.Enumeration.complete a, h⟩⟩

open MultiExtractor in
instance (priority := high + 20) storedSetCandidates {α κ : Type} [TSet α κ] (s : κ) :
    Candidates (fun a => TSet.contains a s = true) where
  find _ := TSet.toList s
  find_iff a := (TSet.toList_contains_iff a s).symm

-- Timestamp ranges are images of finite sources. Compose their exact
-- candidate lists without putting a global bound on Int.
open MultiExtractor in
instance (priority := high + 10) intImageCandidates {α : Type} [Veil.Enumeration α]
    (f : α → Int) :
    Candidates (fun ts => ∃ a, f a = ts) where
  find _ := (Veil.Enumeration.allValues : List α).map f
  find_iff ts := by
    simp only [List.mem_map]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Veil.Enumeration.complete a, h⟩⟩

open MultiExtractor in
instance (priority := high + 10) boundedImageCandidates (lo hi : Int)
    (f : Int → Int) (p : Int → Prop) [DecidablePred p] :
    Candidates (fun ts => ∃ i : Int, lo ≤ i ∧ i ≤ hi ∧ p i ∧ f i = ts) where
  find _ := ((Executable.indices lo hi).filter p).map f
  find_iff ts := by simp [Executable.mem_indices, and_assoc]

open MultiExtractor in
instance (priority := high + 10) intervalImageCandidates (lo hi : Int) (f : Int → Int) :
    Candidates (fun ts => ∃ i : Int, lo ≤ i ∧ i ≤ hi ∧ f i = ts) where
  find _ := (Executable.indices lo hi).map f
  find_iff ts := by simp [Executable.mem_indices, and_assoc]

open MultiExtractor in
instance (priority := high + 10) finiteUnionCandidates {α : Type} [Veil.Enumeration α]
    (p : α → Int → Prop) [cs : ∀ a, Candidates (p a)] :
    Candidates (fun ts => ∃ a, p a ts) where
  find _ := (Veil.Enumeration.allValues : List α).flatMap fun a => (cs a).find ()
  find_iff ts := by
    simp only [List.mem_flatMap, Candidates.find_iff]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Veil.Enumeration.complete a, h⟩⟩

open MultiExtractor in
instance (priority := high + 10) unionCandidates (p q : Int → Prop)
    [hp : Candidates p] [hq : Candidates q] : Candidates (fun ts => p ts ∨ q ts) where
  find _ := hp.find () ++ hq.find ()
  find_iff ts := by simp only [List.mem_append, Candidates.find_iff]

open MultiExtractor in
instance (priority := low) intCandidateExists (p : Int → Prop) [cp : Candidates p] :
    Decidable (∃ ts, p ts) :=
  decidable_of_iff ((cp.find ()).isEmpty = false) (show ((cp.find ()).isEmpty = false) ↔ ∃ ts, p ts from by
    cases hl : cp.find () with
    | nil =>
        constructor
        · intro h
          simp [hl] at h
        · rintro ⟨ts, hts⟩
          have h := (cp.find_iff ts).mpr hts
          simp [hl] at h
    | cons a rest =>
        exact ⟨fun _ => ⟨a, (cp.find_iff a).mp (by simp [hl])⟩, fun _ => rfl⟩)

open MultiExtractor in
instance (priority := low) intCandidateForall (p q : Int → Prop) [cp : Candidates p]
    [DecidablePred q] : Decidable (∀ ts, p ts → q ts) :=
  decidable_of_iff (∀ ts ∈ cp.find (), q ts) (by simp only [Candidates.find_iff])

open MultiExtractor in
instance (priority := high + 10) maximumCandidates (p : Int → Prop) [cp : Candidates p]
    (fallback : Int) :
    Candidates (IsTimestampMaximum p fallback) where
  find _ := [((cp.find ()).max?).getD fallback]
  find_iff m := by
    have isMax (x : Int) : (cp.find ()).max? = some x ↔ p x ∧ ∀ y, p y → y ≤ x := by
      simp only [List.max?_eq_some_iff, Candidates.find_iff]
    unfold IsTimestampMaximum
    simp only [← isMax]
    cases hm : (cp.find ()).max? <;> simp [eq_comm]

open MultiExtractor in
instance (priority := high + 10) decideMaximum (p : Int → Prop) [Candidates p] (fallback m : Int) :
    Decidable (IsTimestampMaximum p fallback m) :=
  decidable_of_iff (m ∈ (maximumCandidates p fallback).find ())
    ((maximumCandidates p fallback).find_iff m)

namespace Executable

section Participants
variable {α : Type} [DecidableEq α] [Inhabited α]

private theorem listNth_eq_getElem (xs : List α) (i : Int)
    (lo : 1 ≤ i) (hi : i ≤ (xs.length : Int)) :
    TLA.listNth xs i = xs[(i - 1).toNat]'(by omega) := by
  rw [TLA.listNth_of_pos xs lo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem mem_iff_index (xs : List α) (x : α) :
    x ∈ xs ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ (xs.length : Int) ∧ TLA.listNth xs i = x := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨(j : Int) + 1, by omega, by omega, ?_⟩
    rw [listNth_eq_getElem xs _ (by omega) (by omega)]
    simp
  · rintro ⟨i, hi, hlen, rfl⟩
    rw [listNth_eq_getElem xs i hi hlen]
    exact List.getElem_mem _

private theorem nth_map {β : Type} [Inhabited β] [DecidableEq β] (xs : List α) (f : α → β)
    (i : Int) (lo : 1 ≤ i) (hi : i ≤ (xs.length : Int)) :
    TLA.listNth (xs.map f) i = f (TLA.listNth xs i) := by
  rw [listNth_eq_getElem _ i lo (by simpa using hi), List.getElem_map, listNth_eq_getElem xs i lo hi]

private theorem participant_member (xs : List (α × OpSet)) (x : α) :
    hasParticipant xs x ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ (xs.length : Int) ∧ (TLA.listNth xs i).1 = x := by
  have has_iff : hasParticipant xs x ↔ x ∈ xs.map Prod.fst := by
    simp only [hasParticipant, List.any_eq_true, decide_eq_true_eq, List.mem_map]
  rw [has_iff, mem_iff_index]
  constructor
  · rintro ⟨i, lo, hi, h⟩
    simp only [List.length_map] at hi
    rw [nth_map xs Prod.fst i lo hi] at h
    exact ⟨i, lo, hi, h⟩
  · rintro ⟨i, lo, hi, h⟩
    exact ⟨i, lo, by simpa using hi, by rw [nth_map xs Prod.fst i lo hi, h]⟩

private theorem participant_update_read (xs : List (α × OpSet)) (x : α) (op : ReqOp)
    (i : Int) (lo : 1 ≤ i) (hi : i ≤ (xs.length : Int)) :
    let before := TLA.listNth xs i
    TLA.listNth (updateParticipant xs x op) i =
      (before.1, if before.1 = x then before.2.insert op else before.2) := by
  dsimp
  unfold updateParticipant
  split
  · rw [nth_map xs _ i lo hi]
  · rename_i h
    have hne : (TLA.listNth xs i).1 ≠ x :=
      fun he => h ((participant_member xs x).mpr ⟨i, lo, hi, he⟩)
    have entry := TLA.LawfulTSeq.nth_append_lt xs (x, OpSet.singleton op) i lo hi
    change TLA.listNth (xs ++ [(x, OpSet.singleton op)]) i = TLA.listNth xs i at entry
    simp [entry, hne]

end Participants

private theorem mapFrom_lookup [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]
    (keys : List α) (f : α → Option β) (key : α) :
    (mapFrom keys f)[key]? = if key ∈ keys then f key else none := by
  induction keys with
  | nil => simp [mapFrom, Std.ExtTreeMap.getElem?_empty]
  | cons x xs ih =>
      change (match f x with
        | some value => (mapFrom xs f).insert x value
        | none => mapFrom xs f)[key]? = _
      by_cases h : x = key
      · subst x
        cases hf : f key <;> simp [hf, ih, Std.ExtTreeMap.getElem?_insert_self]
      · cases hf : f x <;> simp [hf, ih, List.mem_cons, h, Ne.symm h,
          Std.ExtTreeMap.getElem?_insert, Std.compare_eq_eq_iff_eq]

private theorem map_ext {n : Nat} (a b : Writes (Fin n) (Option τ))
    (hd : ∀ k, a.contains k ↔ b.contains k)
    (hv : ∀ k, a.contains k → a.getD k none = b.getD k none) : a = b := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  specialize hd k
  specialize hv k
  simp only [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?] at *
  cases ha : a[k]? <;> cases hb : b[k]? <;> simp_all

private theorem snapshot_ext {n : Nat} (a b : Snapshot (Fin n) τ)
    (hd : ∀ k, TSet.contains k a.2 ↔ TSet.contains k b.2)
    (hv : ∀ k, a.1.get? k = b.1.get? k) : a = b := by
  apply Prod.ext
  · exact Std.ExtTreeMap.ext_getElem? hv
  · exact TLA.LawfulTSet.ext a.2 b.2 (fun k => Bool.eq_iff_iff.mpr (hd k))

end Executable

namespace Executable

-- Full transaction orders use distinct IDs. A finite carrier of n IDs has
-- no distinct order longer than n, regardless of the lengths of the transactions.
private theorem orderNodup {n : Nat} [NeZero n] (xs : List (Fin n)) :
    xs.Nodup ↔ ∀ i j : Int, 1 ≤ i → i ≤ TSeq.len xs → 1 ≤ j → j ≤ TSeq.len xs →
      TSeq.nth xs i = TSeq.nth xs j → i = j := by
  change xs.Nodup ↔ ∀ i j : Int, 1 ≤ i → i ≤ (xs.length : Int) → 1 ≤ j → j ≤ (xs.length : Int) →
    TLA.listNth xs i = TLA.listNth xs j → i = j
  constructor
  · intro h i j hi hil hj hjl he
    rw [listNth_eq_getElem xs i hi hil, listNth_eq_getElem xs j hj hjl] at he
    have := h.eq_of_getElem_eq (by omega) (by omega) he
    omega
  · intro h
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    have := h ((i : Int) + 1) ((j : Int) + 1) (by omega) (by omega) (by omega) (by omega)
    rw [listNth_eq_getElem xs _ (by omega) (by omega),
      listNth_eq_getElem xs _ (by omega) (by omega)] at this
    have hh : (((i : Int) + 1 - 1).toNat) = i := by omega
    have hj' : (((j : Int) + 1 - 1).toNat) = j := by omega
    have equality := this (by simpa only [hh, hj'] using he)
    omega

private def ordersOfLength (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun id => (ordersOfLength n k).map (id :: ·)

private theorem mem_ordersOfLength {n k : Nat} (xs : List (Fin n)) :
    xs ∈ ordersOfLength n k ↔ xs.length = k := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [ordersOfLength]
  | succ k ih =>
    cases xs <;> simp [ordersOfLength, List.mem_flatMap, List.mem_map, ih, List.mem_finRange]

private def transactionOrders (n : Nat) : List (List (Fin n)) :=
  ((List.range (n + 1)).flatMap (ordersOfLength n)).filter fun xs => decide xs.Nodup

private theorem mem_transactionOrders {n : Nat} (xs : List (Fin n)) :
    xs ∈ transactionOrders n ↔ xs.Nodup := by
  simp only [transactionOrders, List.mem_filter, List.mem_flatMap, List.mem_range,
    mem_ordersOfLength, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    have hs : xs ⊆ List.finRange n := fun ⦃a⦄ _ => List.mem_finRange a
    have hl := h.length_le_of_subset hs
    exact ⟨⟨xs.length, by simpa using Nat.lt_succ_of_le (by simpa using hl), rfl⟩, h⟩

end Executable

instance (priority := high) finiteTransactionOrder {n : Nat} [NeZero n]
    (p : List (Fin n) → Prop) [DecidablePred p] :
    Decidable (∃ xs : List (Fin n),
      (∀ i j : Int, 1 ≤ i → i ≤ TSeq.len xs → 1 ≤ j → j ≤ TSeq.len xs →
        TSeq.nth xs i = TSeq.nth xs j → i = j) ∧ p xs) :=
  decidable_of_iff (∃ xs ∈ Executable.transactionOrders n, p xs) (by
    simp only [Executable.mem_transactionOrders, Executable.orderNodup])

-- Give each layer a decision procedure so checker elaboration can reuse the
-- instances for the nested bounded predicates in SnapshotIsolation.
private abbrev ConfiguredState (k t r s : Nat) : Type :=
  let cfg := configuredSorts (Fin k) (Fin t) (Fin r) (Fin s)
  State (FieldConcreteType cfg.key cfg.txid cfg.router cfg.shard cfg.operation cfg.opSeq
    cfg.commitStamp cfg.txnOrder cfg.versionValue cfg.participantSeq cfg.shardSeq cfg.request
    cfg.requestSeq cfg.logEntry cfg.logSeq cfg.writeMap cfg.snapshotMap cfg.timestampSet
    cfg.stampSet cfg.status)

local instance (priority := high + 50) snapshotValueDecider
    {k t r s : Nat} [NeZero k] [NeZero t] [NeZero r] [NeZero s]
    (order : List (Fin t)) (cut : Int) (key : Fin k) (value : Option (Fin t))
    (th : ConfiguredTheory k t (Fin r) s) (st : ConfiguredState k t r s) :
    Decidable (SnapshotValue order cut key value th st) := by
  unfold SnapshotValue
  infer_instance

local instance (priority := high + 50) snapshotReadValidDecider
    {k t r s : Nat} [NeZero k] [NeZero t] [NeZero r] [NeZero s]
    (order : List (Fin t)) (cut : Int)
    (localOps : List (ExecutableOperation (Fin k) (Option (Fin t)))) (i : Int)
    (th : ConfiguredTheory k t (Fin r) s) (st : ConfiguredState k t r s) :
    Decidable (SnapshotReadValid order cut localOps i th st) := by
  unfold SnapshotReadValid
  infer_instance

local instance (priority := high + 50) snapshotAtCutDecider
    {k t r s : Nat} [NeZero k] [NeZero t] [NeZero r] [NeZero s]
    (order : List (Fin t)) (j cut : Int)
    (localOps : List (ExecutableOperation (Fin k) (Option (Fin t))))
    (th : ConfiguredTheory k t (Fin r) s) (st : ConfiguredState k t r s) :
    Decidable (SnapshotAtCut order j cut localOps th st) := by
  unfold SnapshotAtCut
  infer_instance

local instance (priority := high + 50) snapshotIsolationDecider
    {k t r s : Nat} [NeZero k] [NeZero t] [NeZero r] [NeZero s]
    (th : ConfiguredTheory k t (Fin r) s) (st : ConfiguredState k t r s) :
    Decidable (SnapshotIsolation th st) := by
  unfold SnapshotIsolation
  infer_instance

namespace Executable

private theorem logReadPrefix_step {n t : Nat} [NeZero t]
    (entries : List (ExecutableLogEntry (Fin t) (Writes (Fin n) (Option (Fin t)))))
    (k : Fin n) (ts i : Int) (h₁ : 1 ≤ i) (h₂ : i ≤ (entries.length : Int)) :
    logReadPrefix entries k ts i =
      applyLog k ts (logReadPrefix entries k ts (i - 1)) (TLA.listNth entries i) := by
  have indexValid : (i - 1).toNat < entries.length := by omega
  have indexSucc : i.toNat = (i - 1).toNat + 1 := by omega
  rw [listNth_eq_getElem entries i h₁ h₂]
  simp only [logReadPrefix, indexSucc, List.take_succ_eq_append_getElem indexValid, List.foldl_append]
  rfl

end Executable

abbrev ConfiguredAssumptions (k t r s : Nat) [NeZero k] [NeZero t] [NeZero r] [NeZero s] : Prop :=
  Assumptions (ρ := ConfiguredTheory k t (Fin r) s) (Fin k) (Fin t) (Fin r) (Fin s)
    (ExecutableOperation (Fin k) (Option (Fin t))) (List (ExecutableOperation (Fin k) (Option (Fin t))))
    (Option Int) (List (Fin t)) (Option (Fin t)) (List (Fin s × OpSet)) (List (Fin s))
    (ExecutableRequest (Fin k) (Fin s)) (List (ExecutableRequest (Fin k) (Fin s)))
    (ExecutableLogEntry (Fin t) (Executable.Writes (Fin k) (Option (Fin t))))
    (List (ExecutableLogEntry (Fin t) (Executable.Writes (Fin k) (Option (Fin t)))))
    (Executable.Writes (Fin k) (Option (Fin t))) (Executable.Snapshot (Fin k) (Fin t))
    (OrdList Int) (OrdList (Option Int)) status_IndT
    (configuredTheory (Fin r) (k := k) (t := t) (s := s))

theorem configuredAssumptions (k t r s : Nat) [NeZero k] [NeZero t] [NeZero r] [NeZero s] :
    ConfiguredAssumptions k t r s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TLA.LawfulFinSet.mem_empty
  · exact TLA.LawfulFinSet.mem_insert
  · exact TLA.LawfulFinSet.mem_remove
  · exact TLA.LawfulFinSet.mem_empty
  · exact TLA.LawfulFinSet.mem_insert
  · exact TLA.LawfulFinSet.mem_remove
  · intro v
    cases v with
    | none => exact Or.inl rfl
    | some id => exact Or.inr ⟨id, rfl⟩
  · intro id h
    cases h
  · exact fun _ _ h => Option.some.inj h
  · exact TLA.LawfulTSeq.len_nonneg
  · rfl
  · intro xs ys hl h
    apply TLA.LawfulTSeq.ext xs ys hl
    exact fun i hlo hhi => Prod.ext (h i hlo hhi).1 (h i hlo hhi).2
  · exact Executable.participant_member
  · intro xs id op
    show ((Executable.updateParticipant xs id op).length : Int) =
      xs.length + if Executable.hasParticipant xs id then 0 else 1
    unfold Executable.updateParticipant
    split <;> simp
  · intro xs id op i lo hi
    have h := Executable.participant_update_read xs id op i lo hi
    have result := congrArg Prod.fst h
    exact result
  · intro xs id op i lo hi
    exact congrArg Prod.snd (Executable.participant_update_read xs id op i lo hi)
  · intro xs id op h
    have hp := TLA.LawfulTSeq.nth_append_last xs (id, OpSet.singleton op)
    change TLA.listNth (xs ++ [(id, OpSet.singleton op)]) ((xs.length : Int) + 1) = _ at hp
    change (TLA.listNth (Executable.updateParticipant xs id op) ((xs.length : Int) + 1)).1 = id ∧
      (TLA.listNth (Executable.updateParticipant xs id op) ((xs.length : Int) + 1)).2 = OpSet.singleton op
    simp [Executable.updateParticipant, h, hp]
  · intro xs
    change ((xs.map Prod.fst).length : Int) = xs.length
    simp
  · exact fun xs i lo hi => Executable.nth_map xs Prod.fst i lo hi
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · intro xs x
    exact (List.contains_iff_mem).trans (Executable.mem_iff_index xs x)
  · exact fun _ _ _ _ _ _ => ⟨(by intro h; cases h), rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · intro e
    cases e with
    | normal => exact ⟨fun _ => rfl, by intro h; cases h⟩
    | coordinate => exact ⟨by intro h; exact False.elim (h rfl), fun _ => rfl⟩
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact TLA.LawfulTSeq.len_tail
  · intro xs i lo hi
    exact TLA.LawfulTSeq.nth_tail xs i (by omega) lo (by omega)
  · exact fun _ _ => ⟨rfl, rfl, rfl⟩
  · exact fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro e
    cases e <;> (refine ⟨?_, ?_, ?_⟩ <;> intro h <;> (first | rfl | cases h))
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact Executable.map_ext
  · exact Executable.snapshot_ext
  · intro x
    change ¬ TSet.contains x (TSet.empty : OrdList (Fin k)) ∧ (∅ : Executable.Writes (Fin k) (Fin t)).get? x = none
    simp [TSet.empty_contains, Std.ExtTreeMap.getElem?_empty]
  · intro entries ts x
    change ¬ TSet.contains x (TSet.empty : OrdList (Fin k)) ∧
      (Executable.mapFrom (List.finRange k) (fun key => Executable.logReadPrefix entries key ts entries.length))[x]? =
      Executable.logReadPrefix entries x ts entries.length
    rw [Executable.mapFrom_lookup]
    simp [List.mem_finRange, TSet.empty_contains]
  · intro m x y v
    change TSet.contains y (TSet.insert x m.2) ↔ y = x ∨ TSet.contains y m.2
    by_cases h : y = x
    · subst y
      simp [TSet.contains_insert_self]
    · simp [h, TSet.contains_insert_other y x m.2 h]
  · intro m x y v
    change (Executable.snapshotPut m x v).1[y]? = (if y = x then v else m.1[y]?)
    by_cases h : x = y
    · subst y
      cases v <;> simp [Executable.snapshotPut]
    · have hc : compare x y ≠ .eq := fun he => h (Std.compare_eq_eq_iff_eq.mp he)
      cases v <;> simp [Executable.snapshotPut, Std.ExtTreeMap.getElem?_erase,
        Std.ExtTreeMap.getElem?_insert, hc, Ne.symm h]
  · intro m x
    change (Executable.snapshotWrites m).contains x ↔ TSet.contains x m.2
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?]
    change ((Executable.mapFrom m.2.val fun k => some m.1[k]?)[x]?).isSome = true ↔ _
    rw [Executable.mapFrom_lookup]
    rw [show TSet.contains x m.2 = true ↔ x ∈ m.2.val from TSet.toList_contains_iff x m.2]
    by_cases h : x ∈ m.2.val <;> simp [h]
  · intro m x h
    change (Executable.snapshotWrites m).getD x none = m.1[x]?
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
    change ((Executable.mapFrom m.2.val fun k => some m.1[k]?)[x]?).getD none = m.1[x]?
    rw [Executable.mapFrom_lookup]
    have hx : x ∈ m.2.val := (TSet.toList_contains_iff x m.2).mp h
    rw [if_pos hx]
    rfl
  · exact fun _ _ _ => rfl
  · intro entries key ts i lo hi e h
    rw [Executable.logReadPrefix_step entries key ts i lo hi]
    exact if_pos ⟨h.1, h.2.1, h.2.2⟩
  · intro entries key ts i lo hi e h
    rw [Executable.logReadPrefix_step entries key ts i lo hi]
    exact if_neg h
  · intro ts h
    have hm : FinSet.mem ts (FinSet.insert 1 (FinSet.empty : OrdList Int)) := h
    have h1 := (TLA.LawfulFinSet.mem_insert ts 1 (FinSet.empty : OrdList Int)).mp hm
    rcases h1 with hEq | hEmpty
    · omega
    · exact False.elim (TLA.LawfulFinSet.mem_empty ts hEmpty)
  · exact fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · intro op
    cases op
    rfl
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · exact TLA.LawfulTSeq.len_concat
  · exact TLA.LawfulTSeq.nth_concat_left
  · exact TLA.LawfulTSeq.nth_concat_right
  · intro c
    cases c with
    | none => exact Or.inl rfl
    | some ts => exact Or.inr ⟨ts, rfl⟩
  · intro n h
    cases h
  · exact fun _ => rfl
  · exact TLA.LawfulTSeq.len_nonneg
  · exact TLA.LawfulTSeq.len_empty
  · exact TLA.LawfulTSeq.ext
  · exact TLA.LawfulTSeq.len_append
  · exact TLA.LawfulTSeq.nth_append_lt
  · exact TLA.LawfulTSeq.nth_append_last
  · intro entries
    let ts := Executable.commitTimestamps entries
    have member (x : Int) : x ∈ ts ↔ ∃ i : Int,
        1 ≤ i ∧ i ≤ (entries.length : Int) ∧
        Executable.logKind (TLA.listNth entries i) ≠ LogKind.prepare ∧
        Executable.logTs (TLA.listNth entries i) = x := by
      simp only [ts, Executable.commitTimestamps, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨e, ⟨he, hkind⟩, hts⟩
        obtain ⟨i, lo, hi, heq⟩ := (Executable.mem_iff_index entries e).mp he
        exact ⟨i, lo, hi, heq ▸ hkind, heq ▸ hts⟩
      · rintro ⟨i, lo, hi, hkind, hts⟩
        refine ⟨TLA.listNth entries i, ⟨?_, hkind⟩, hts⟩
        exact (Executable.mem_iff_index entries _).mpr ⟨i, lo, hi, rfl⟩
    let hasTimestamp (x : Int) : Prop := ∃ i : Int,
      1 ≤ i ∧ i ≤ (entries.length : Int) ∧
      Executable.logKind (TLA.listNth entries i) ≠ LogKind.prepare ∧
      Executable.logTs (TLA.listNth entries i) = x
    simp only [IsCommitTimestamp, instIsSubReaderOfRefl.readFrom_id]
    change (hasTimestamp (ts.max?.getD 0) ∧ ∀ x, hasTimestamp x → x ≤ ts.max?.getD 0) ∨
      ((¬ ∃ x, hasTimestamp x) ∧ ts.max?.getD 0 = 0)
    rw [show hasTimestamp = (· ∈ ts) from funext fun x => propext (member x).symm]
    cases h : ts.max? with
    | none =>
      have empty : ts = [] := List.max?_eq_none_iff.mp h
      simp [h, empty]
    | some m =>
      have hm := List.max?_eq_some_iff.mp h
      exact Or.inl (by simpa [h] using hm)

instance {k t r s : Nat} [NeZero k] [NeZero t] [NeZero r] [NeZero s] :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions k t r s) :=
  ⟨configuredAssumptions k t r s⟩
