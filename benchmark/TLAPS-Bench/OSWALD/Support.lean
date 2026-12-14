namespace Executable

open TLA

abbrev LsnMap (α : Type) := Std.ExtTreeMap Int α

instance [Inhabited α] : TLA.FinMap Int α (LsnMap α) where
  empty := ∅
  has k m := (m.get? k).isSome
  lookup m k := (m.get? k).getD default
  put m k v := m.insert k v
  erase m k := m.erase k

instance [Inhabited α] : TLA.LawfulFinMap Int α (LsnMap α) where
  ext a b hdom hval := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    specialize hdom k
    specialize hval k
    change (a.get? k).isSome = (b.get? k).isSome at hdom
    change (a.get? k).isSome = true →
      (a.get? k).getD default = (b.get? k).getD default at hval
    change a.get? k = b.get? k
    cases ha : a.get? k <;> cases hb : b.get? k <;>
      simp only [ha, hb, Option.isSome_none, Option.isSome_some, Option.getD_some,
        Bool.false_eq_true, Bool.true_eq_false, false_implies, true_implies] at hdom hval ⊢
    exact congrArg some hval
  has_empty k := by change ¬ (Std.ExtTreeMap.empty.get? k : Option α).isSome; simp
  has_put m k j v := by
    change (m.insert j v |>.get? k).isSome ↔ k = j ∨ (m.get? k).isSome
    simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
    by_cases h : k = j
    · subst j; simp
    · simp [h, Ne.symm h]
  lookup_put_self m k v := by
    change (m.insert k v |>.get? k).getD default = v
    simp
  lookup_put_other m k j v h := by
    change (m.insert j v |>.get? k).getD default = (m.get? k).getD default
    simp [Std.ExtTreeMap.getElem?_insert, Ne.symm h]
  has_erase m k j := by
    change (m.erase j |>.get? k).isSome ↔ k ≠ j ∧ (m.get? k).isSome
    by_cases h : k = j
    · subst j; simp
    · simp [Std.ExtTreeMap.getElem?_erase, h, Ne.symm h]
  lookup_erase_other m k j h := by
    change (m.erase j |>.get? k).getD default = (m.get? k).getD default
    simp [Std.ExtTreeMap.getElem?_erase, Ne.symm h]

instance : TLA.FinSet Int (OrdList Int) := TLA.FinSet.ofLawfulTSet
instance : TLA.LawfulFinSet Int (OrdList Int) := TLA.FinSet.ofLawfulTSet_lawful

/-- The writable LSN domain is 0..Cardinality(Values). -/
abbrev Observations (n : Nat) := OrdList (Fin (n + 1) × List (Fin n))

def hasObservation (m : Observations n) (i : Int) (s : List (Fin n)) : Bool :=
  if h : 0 ≤ i ∧ i ≤ (n : Int) then
    TSet.contains (⟨i.toNat, by omega⟩, s) m
  else false

def addObservation (m : Observations n) (i : Int) (s : List (Fin n)) : Observations n :=
  if h : 0 ≤ i ∧ i ≤ (n : Int) then
    TSet.insert (⟨i.toNat, by omega⟩, s) m
  else m

theorem observation_mem_iff (m : Observations n) (lsn : Fin (n + 1)) (s : List (Fin n)) :
    hasObservation m (lsn.val : Int) s ↔ (lsn, s) ∈ m.val := by
  rw [hasObservation, dite_eq_left (by have := lsn.isLt; omega)]
  change TSet.contains (lsn, s) m ↔ _
  exact TSet.toList_contains_iff _ _

theorem observed_range (m : Observations n) (i : Int) (s : List (Fin n)) :
    hasObservation m i s → 0 ≤ i ∧ i ≤ (n : Int) := by
  by_cases h : 0 ≤ i ∧ i ≤ (n : Int)
  · exact fun _ => h
  · simp [hasObservation, h]

theorem addObservation_spec (m : Observations n) (i j : Int) (s t : List (Fin n)) :
    hasObservation (addObservation m i s) j t ↔
      hasObservation m j t ∨ (0 ≤ i ∧ i ≤ (n : Int) ∧ j = i ∧ t = s) := by
  by_cases hi : 0 ≤ i ∧ i ≤ (n : Int)
  · by_cases hj : 0 ≤ j ∧ j ≤ (n : Int)
    · simp only [hasObservation, addObservation, dite_eq_left hi, dite_eq_left hj]
      by_cases h : j = i ∧ t = s
      · rcases h with ⟨rfl, rfl⟩
        simp [TSet.contains_insert_self, hi]
      · have hne : ((⟨j.toNat, by omega⟩ : Fin (n + 1)), t) ≠ (⟨i.toNat, by omega⟩, s) := by
          intro hEq
          exact h ⟨by have := congrArg (fun p => p.1.val) hEq; dsimp at this; omega,
            congrArg Prod.snd hEq⟩
        rw [TSet.contains_insert_other _ _ _ hne]
        simp [hi, h]
    · simp only [hasObservation, dite_eq_right hj, Bool.false_eq_true, false_or, false_iff]
      rintro ⟨_, _, rfl, _⟩
      exact hj hi
  · simp only [addObservation, dite_eq_right hi]
    exact ⟨Or.inl, fun h => h.elim id (fun h => False.elim (hi ⟨h.1, h.2.1⟩))⟩

def indexRange (lo hi : Int) : List Int :=
  (List.range (hi + 1 - lo).toNat).map fun (n : Nat) => lo + (n : Int)

theorem mem_indexRange (lo hi i : Int) : i ∈ indexRange lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [indexRange, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hlt := List.mem_range.mp hj
    omega
  · intro h
    exact ⟨(i - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

instance boundedForall (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → p i) :=
  decidable_of_iff (∀ i ∈ indexRange lo hi, p i) (by simp [mem_indexRange, and_imp])

def observationsConsistent (m : Observations (n + 1)) : Bool :=
  m.val.all fun (i, s) => decide ((s.length : Int) = (i.val : Int)) &&
    m.val.all fun (j, t) => decide ((i = j → s = t) ∧
      (i ≤ j → (s.length : Int) ≤ (t.length : Int) ∧
        ∀ k : Int, 1 ≤ k → k ≤ (s.length : Int) → TLA.listNth s k = TLA.listNth t k))

theorem observationsConsistent_spec (m : Observations (n + 1)) :
    observationsConsistent m ↔
      (∀ i : Int, ∀ s t : List (Fin (n + 1)), hasObservation m i s → hasObservation m i t → s = t) ∧
      (∀ i : Int, ∀ s : List (Fin (n + 1)), hasObservation m i s → (s.length : Int) = i) ∧
      (∀ i j : Int, i ≤ j → ∀ s t : List (Fin (n + 1)), hasObservation m i s →
        hasObservation m j t → (s.length : Int) ≤ (t.length : Int) ∧
          ∀ k : Int, 1 ≤ k → k ≤ (s.length : Int) → TLA.listNth s k = TLA.listNth t k) := by
  have obs (i : Int) (s : List (Fin (n + 1))) (h : hasObservation m i s) :
      ∃ j : Fin (n + 2), (j.val : Int) = i ∧ (j, s) ∈ m.val := by
    have hh := observed_range m i s h
    let j : Fin (n + 2) := ⟨i.toNat, by omega⟩
    have he : (j.val : Int) = i := by dsimp [j]; omega
    exact ⟨j, he, (observation_mem_iff m j s).mp (he ▸ h)⟩
  simp only [observationsConsistent, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Prod.forall]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i s t hs ht
      obtain ⟨j, hj, hsj⟩ := obs i s hs
      obtain ⟨k, hk, htk⟩ := obs i t ht
      exact (h j s hsj).2 k t htk |>.1 (Fin.ext (by omega))
    · intro i s hs
      obtain ⟨j, hj, hsj⟩ := obs i s hs
      exact (h j s hsj).1.trans hj
    · intro i j hij s t hs ht
      obtain ⟨a, ha, hsa⟩ := obs i s hs
      obtain ⟨b, hb, htb⟩ := obs j t ht
      exact (h a s hsa).2 b t htb |>.2 (by change a.val ≤ b.val; omega)
  · rintro ⟨unique, lengths, order⟩ i s hs
    have hsi := (observation_mem_iff m i s).mpr hs
    refine ⟨lengths i.val s hsi, ?_⟩
    intro j t ht
    have htj := (observation_mem_iff m j t).mpr ht
    exact ⟨fun h => unique i.val s t hsi (h ▸ htj),
      fun h => order i.val j.val (by change i.val ≤ j.val at h; omega) s t hsi htj⟩

def mapKeys {α : Type} (m : LsnMap α) : List Int := m.keys

theorem mem_mapKeys {α : Type} [Inhabited α] (m : LsnMap α) (i : Int) :
    i ∈ mapKeys m ↔ FinMap.has i m := by
  change i ∈ m.keys ↔ (m.get? i).isSome
  exact (Std.ExtTreeMap.mem_keys).trans Std.ExtTreeMap.mem_iff_isSome_getElem?

instance mapExists [Inhabited α] (m : LsnMap α) (p : Int → Prop) [DecidablePred p] :
    Decidable (∃ i : Int, FinMap.has i m ∧ p i) :=
  decidable_of_iff (∃ i ∈ mapKeys m, p i) (by simp [mem_mapKeys])

instance mapForall [Inhabited α] (m : LsnMap α) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, FinMap.has i m → p i) :=
  decidable_of_iff (∀ i ∈ mapKeys m, p i) (by simp [mem_mapKeys])

instance (priority := high) boundedCandidates (lo hi : Int) (p : Int → Prop) [DecidablePred p] :
    MultiExtractor.Candidates (fun i : Int => lo ≤ i ∧ i ≤ hi ∧ p i) where
  find _ := (indexRange lo hi).filter fun i => decide (p i)
  find_iff i := by simp [mem_indexRange, and_assoc]

def extentOfKeys : List Int → Nat
  | [] => 0
  | i :: keys => max i.natAbs (extentOfKeys keys)

theorem le_extentOfKeys (i : Int) (keys : List Int) (h : i ∈ keys) :
    i.natAbs ≤ extentOfKeys keys := by
  induction keys with
  | nil => simp at h
  | cons j js ih =>
    change i.natAbs ≤ max j.natAbs (extentOfKeys js)
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)

def keyExtent (m : LsnMap α) : Int := extentOfKeys (mapKeys m)

theorem keyExtent_bounds [Inhabited α] (m : LsnMap α) (i : Int) (h : FinMap.has i m) :
    -keyExtent m ≤ i ∧ i ≤ keyExtent m := by
  have := le_extentOfKeys i (mapKeys m) ((mem_mapKeys m i).mpr h)
  unfold keyExtent
  omega

instance setForall (s : OrdList Int) (p : Int → Prop) [DecidablePred p] :
    Decidable (∀ i : Int, FinSet.mem i s → p i) :=
  decidable_of_iff (∀ i ∈ s.val, p i) (by
    have h (i : Int) : i ∈ s.val ↔ FinSet.mem i s :=
      (TSet.toList_contains_iff i s).symm
    simp [h])

end Executable

class ValueCount (α : Type) where
  size : Nat

instance (n : Nat) : ValueCount (Fin n) := ⟨n⟩

abbrev configuredSorts (w g v : Type) [ValueCount v] : Instantiation :=
  { writer := w
    gc := g
    value := v
    valueSeq := List v
    snapshotMap := Executable.LsnMap (List v)
    chunkMap := Executable.LsnMap v
    lsnSet := OrdList Int
    observedMap := Executable.Observations (ValueCount.size v) }

abbrev configuredTheory {w g n : Nat} :
    Theory (Fin w) (Fin g) (Fin (n + 1)) (List (Fin (n + 1)))
      (Executable.LsnMap (List (Fin (n + 1)))) (Executable.LsnMap (Fin (n + 1)))
      (OrdList Int) (Executable.Observations (n + 1)) WriterState_IndT GCState_IndT where
  numWriters := w
  writerIdx i := i.val
  numGcs := g
  gcIdx i := i.val
  numValues := n + 1
  valueIdx i := i.val
  indexValue i := if h : i.toNat < n + 1 then ⟨i.toNat, h⟩ else 0
  defaultValue := 0
  unspecSnapshot _ _ := []
  emptyObserved := TSet.empty
  hasObservation := Executable.hasObservation
  addObservation := Executable.addObservation
  unspecObserved _ _ _ := false
  observationsConsistent := Executable.observationsConsistent
  chunkKeyExtent := Executable.keyExtent
  snapshotKeyExtent := Executable.keyExtent

theorem configuredAssumptions (w g n : Nat) [NeZero w] [NeZero g] :
    Assumptions
      (ρ := Theory (Fin w) (Fin g) (Fin (n + 1)) (List (Fin (n + 1)))
        (Executable.LsnMap (List (Fin (n + 1)))) (Executable.LsnMap (Fin (n + 1)))
        (OrdList Int) (Executable.Observations (n + 1)) WriterState_IndT GCState_IndT)
      (Fin w) (Fin g) (Fin (n + 1)) (List (Fin (n + 1)))
      (Executable.LsnMap (List (Fin (n + 1)))) (Executable.LsnMap (Fin (n + 1)))
      (OrdList Int) (Executable.Observations (n + 1)) WriterState_IndT GCState_IndT
      (configuredTheory (w := w) (g := g) (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    TLA.LawfulTSeq.len_nonneg, TLA.LawfulTSeq.len_empty, TLA.LawfulTSeq.ext,
    TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_lt, TLA.LawfulTSeq.nth_append_last,
    TLA.LawfulTSeq.len_concat, TLA.LawfulTSeq.nth_concat_left, TLA.LawfulTSeq.nth_concat_right,
    ?_, TLA.LawfulFinMap.has_empty, ?_, TLA.LawfulFinMap.lookup_put_self,
    ?_, ?_, ?_,
    TLA.LawfulFinMap.has_empty, ?_, TLA.LawfulFinMap.lookup_put_self,
    ?_, ?_, ?_, TLA.LawfulFinSet.mem_empty, ?_,
    Executable.observed_range, ?_, ?_, Executable.addObservation_spec,
    Executable.observationsConsistent_spec, Executable.keyExtent_bounds,
    Executable.keyExtent_bounds⟩
  · intro i
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < (w : Int)
    have := i.isLt
    exact ⟨by omega, by omega⟩
  · intro i j h
    exact Fin.ext (Int.ofNat.inj h)
  · intro i
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < (g : Int)
    have := i.isLt
    exact ⟨by omega, by omega⟩
  · intro i j h
    exact Fin.ext (Int.ofNat.inj h)
  · intro i
    change 0 ≤ (i.val : Int) ∧ (i.val : Int) < ((n + 1 : Nat) : Int)
    have := i.isLt
    exact ⟨by omega, by omega⟩
  · intro i
    exact Fin.ext (by simp [i.isLt])
  · intro i hi hi'
    have h : i.toNat < n + 1 := by omega
    change ((if h : i.toNat < n + 1 then (⟨i.toNat, h⟩ : Fin (n + 1)) else 0).val : Int) = i
    rw [dite_eq_left h]
    exact Int.toNat_of_nonneg hi
  · intro m k hdom heq
    exact TLA.LawfulFinMap.ext m k (fun i => Bool.eq_iff_iff.mpr (hdom i)) heq
  · intro m i j s
    exact TLA.LawfulFinMap.has_put m j i s
  · intro m i j s h _
    exact TLA.LawfulFinMap.lookup_put_other m j i s h
  · intro m i j
    exact TLA.LawfulFinMap.has_erase m j i
  · intro m i j h _
    exact TLA.LawfulFinMap.lookup_erase_other m j i h
  · intro m i j v
    exact TLA.LawfulFinMap.has_put m j i v
  · intro m i j v h
    exact TLA.LawfulFinMap.lookup_put_other m j i v h
  · intro m i j
    exact TLA.LawfulFinMap.has_erase m j i
  · intro m i j h
    exact TLA.LawfulFinMap.lookup_erase_other m j i h
  · intro s i j
    exact TLA.LawfulFinSet.mem_insert j i s
  · intro m m' h
    apply TLA.LawfulTSet.ext
    rintro ⟨lsn, s⟩
    apply Bool.eq_iff_iff.mpr
    exact (TSet.toList_contains_iff (lsn, s) m).trans
      ((Executable.observation_mem_iff m lsn s).symm.trans
        ((h lsn.val s).trans ((Executable.observation_mem_iff m' lsn s).trans
          (TSet.toList_contains_iff (lsn, s) m').symm)))
  · intro i s
    change ¬ Executable.hasObservation (TSet.empty : Executable.Observations (n + 1)) i s
    simp [Executable.hasObservation, TSet.empty_contains]


instance (w g n : Nat) [NeZero w] [NeZero g] :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions
      (Assumptions
        (ρ := Theory (Fin w) (Fin g) (Fin (n + 1)) (List (Fin (n + 1)))
          (Executable.LsnMap (List (Fin (n + 1)))) (Executable.LsnMap (Fin (n + 1)))
          (OrdList Int) (Executable.Observations (n + 1)) WriterState_IndT GCState_IndT)
        (Fin w) (Fin g) (Fin (n + 1)) (List (Fin (n + 1)))
        (Executable.LsnMap (List (Fin (n + 1)))) (Executable.LsnMap (Fin (n + 1)))
        (OrdList Int) (Executable.Observations (n + 1)) WriterState_IndT GCState_IndT
        (configuredTheory (w := w) (g := g) (n := n))) :=
  ⟨configuredAssumptions w g n⟩
