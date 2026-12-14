/-! Executable support for `CordialMiners.lean`.

* Processes are `Fin n`, rounds `Fin (5*w+1)` (`rv` the value), waves `Fin w` (`wv` the value plus
  one), blocks `Fin 2`: block 0 is the TLC instance's `b1` and block 1 is "Empty"; `Blocks` is both.
* Sets of processes and of vertices are `OrdList`s: processes through their `TSet` operations as a
  `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), vertices as Veil's `TSet` itself; sequences are lists
  (`TLA.listSeq`).
* `VertexSet` is the constant of the TLC instance (reference/tlc/MC_cm.tla's `MCVertexSet`, with one
  block): the round-0 `DummyVertex(q)`, and at each round `r` in `1..R` (`R = 5*w`) the record of
  each source `q`, block `b1`, whose parents are the `n` vertices of round `r-1`, one per process.
  A vertex `(r, q) : Fin (R+2) × Fin n` with `r ≤ R` is that record; `(R+1, 0)` is the string
  "Nil", and the other `(R+1, q)` are values of the sort that no state holds.
* `Observes` is computed in closed form (a vertex observes itself and every vertex of a lower
  round), and satisfies the model's unfolding law for every `n` and `w` (`Witness.observes_def`).
  `Approves`, `Ratifies` and `RatifiableWaveLeaders` are the source's definitions, decided by the
  instances below, so their laws hold by `decide_eq_true_iff`.
* No choice or quantifier over vertices enumerates the vertex sort: they visit the stored members of
  a set (the instances below). `\E A \in SUBSET(S)` with a cardinality condition visits the subsets
  of the members of `S` that satisfy its `\A z \in A` condition (`subsetsDec`), and
  `\E Q \in SUBSET(Proc)` the subsets of the processes that satisfy its condition (`procSubsetsDec`). -/

namespace CMExec

/-- The vertex sort: `(r, q)` with `r ≤ R` is the round-`r` vertex of source `q`; `(R+1, 0)` is
"Nil". -/
abbrev CV (n R : Nat) := Fin (R+2) × Fin n

section Sets
variable {α κ : Type} [TSet α κ]

/-- The set of the members of a list. -/
def setOf (l : List α) : κ := l.foldr TSet.insert TSet.empty

theorem mem_setOf [DecidableEq α] (l : List α) (x : α) : TSet.contains x (setOf l : κ) = true ↔ x ∈ l := by
  induction l with
  | nil => simp [setOf, TSet.empty_contains]
  | cons a t ih =>
    show TSet.contains x (TSet.insert a (setOf t : κ)) = true ↔ x ∈ a :: t
    by_cases h : x = a
    · subst h; simp [TSet.contains_insert_self]
    · rw [TSet.contains_insert_other x a _ h, ih]; simp [h]
end Sets

variable {n R : Nat}

/-- The `n` vertices of round `r`. -/
def level (r : Fin (R+2)) : OrdList (CV n R) := setOf ((List.finRange n).map fun q => (r, q))

theorem mem_level (r : Fin (R+2)) (x : CV n R) : TSet.contains x (level r) = true ↔ x.1 = r := by
  unfold level
  rw [mem_setOf]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨q, rfl⟩; rfl
  · intro h; exact ⟨x.2, by rw [← h]⟩

/-- The round of a vertex (0 for the values beyond round `R`). -/
def vRound (x : CV n R) : Fin (R+1) := if h : x.1.val ≤ R then ⟨x.1.val, by omega⟩ else 0

def vBlock (x : CV n R) : Fin 2 := if x.1.val = 0 ∨ R < x.1.val then 1 else 0

def vParents (x : CV n R) : OrdList (CV n R) :=
  if h : 1 ≤ x.1.val ∧ x.1.val ≤ R then level ⟨x.1.val - 1, by omega⟩ else TSet.empty

/-- VertexSet: the vertices of rounds `0..R`. -/
def vertexSet (n R : Nat) : OrdList (CV n R) :=
  setOf ((List.finRange (R+1)).flatMap fun r => (List.finRange n).map fun q => ((⟨r.val, by omega⟩ : Fin (R+2)), q))

theorem mem_vertexSet (x : CV n R) : TSet.contains x (vertexSet n R) = true ↔ x.1.val ≤ R := by
  unfold vertexSet
  rw [mem_setOf]
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  constructor
  · rintro ⟨r, q, rfl⟩; simp only; omega
  · intro h; exact ⟨⟨x.1.val, by omega⟩, x.2, rfl⟩

def observes (v u : CV n R) : Bool := decide (v = u ∨ (v.1.val ≤ R ∧ u.1.val < v.1.val))

def sourcesOf (A : OrdList (CV n R)) : OrdList (Fin n) := setOf ((TSet.toList A).map Prod.snd)

end CMExec

open CMExec

/-! ### Sets: `OrdList`s with their own operations -/

instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

section Members
variable {α κ : Type} [TSet α κ]

theorem mem_iff_toList (a : α) (k : κ) : a ∈ k ↔ a ∈ TSet.toList k := TSet.toList_contains_iff a k

/-- `let a :| a \in k`: the stored members. -/
instance (priority := high + 300) tsetMemberCandidates (k : κ) :
    MultiExtractor.Candidates (fun a : α => a ∈ k) where
  find _ := TSet.toList k
  find_iff a := (mem_iff_toList a k).symm

/-- `\A a \in k : P(a)`, on the stored members. -/
instance (priority := high + 300) tsetBall (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a : α, a ∈ k → P a) :=
  decidable_of_iff ((TSet.toList k).all fun a => decide (P a)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `\E a \in k : P(a)`, on the stored members. -/
instance (priority := high + 300) tsetBex (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a : α, a ∈ k ∧ P a) :=
  decidable_of_iff ((TSet.toList k).any fun a => decide (P a)) (by
    simp only [List.any_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `\E A \in SUBSET(S) : R(A) /\ \A z \in A : P(z)` (Ratifies, ReadyWave, RatifyVertexTn's `A`):
over the subsets of the members of `S` that satisfy `P` (`TSet.subsets`, all of them by
`TSet.subsets_iff`). -/
instance (priority := high + 300) subsetsDec [DecidableEq α] (S : κ) (R : κ → Prop) [DecidablePred R]
    (P : α → Prop) [DecidablePred P] :
    Decidable (∃ A : κ, (∀ z : α, z ∈ A → z ∈ S) ∧ R A ∧ ∀ z : α, z ∈ A → P z) :=
  decidable_of_iff ((TSet.subsets (setOf ((TSet.toList S).filter fun z => decide (P z)) : κ)).any
      fun A => decide (R A)) (by
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨A, hA, hR⟩
      have hsub := (TSet.subsets_iff A _).mp hA
      refine ⟨A, fun z hz => ?_, hR, fun z hz => ?_⟩
      · have := (mem_setOf _ z).mp (hsub z hz)
        rw [List.mem_filter] at this
        exact (mem_iff_toList z S).mpr this.1
      · have := (mem_setOf _ z).mp (hsub z hz)
        rw [List.mem_filter, decide_eq_true_eq] at this
        exact this.2
    · rintro ⟨A, hS, hR, hP⟩
      refine ⟨A, (TSet.subsets_iff A _).mpr fun z hz => ?_, hR⟩
      rw [mem_setOf, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_iff_toList z S).mp (hS z hz), hP z hz⟩)

end Members

/-- AddVertexTn's `\E Q \in SUBSET(Proc) : Cardinality(Q) = c /\ \A q \in Q : P(q)`: over the
subsets of the processes that satisfy `P`. -/
instance (priority := high + 300) procSubsetsDec {β : Type} [Ord β] [Std.TransOrd β]
    [Std.LawfulEqOrd β] [DecidableEq β] [Veil.Enumeration β] (c : Int) (P : β → Prop)
    [DecidablePred P] :
    Decidable (∃ Q : OrdList β, TLA.FinSet.card Q = c ∧ ∀ q : β, TLA.FinSet.mem q Q → P q) :=
  decidable_of_iff ((TSet.subsets (setOf ((Veil.Enumeration.allValues (α := β)).filter
      fun q => decide (P q)) : OrdList β)).any fun Q => decide ((TSet.count Q : Int) = c)) (by
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨Q, hQ, hc⟩
      have hsub := (TSet.subsets_iff Q _).mp hQ
      refine ⟨Q, hc, fun q hq => ?_⟩
      have := (mem_setOf _ q).mp (hsub q hq)
      rw [List.mem_filter, decide_eq_true_eq] at this
      exact this.2
    · rintro ⟨Q, hc, hP⟩
      refine ⟨Q, (TSet.subsets_iff Q _).mpr fun q hq => ?_, hc⟩
      rw [mem_setOf, List.mem_filter, decide_eq_true_eq]
      exact ⟨Veil.Enumeration.complete q, hP q hq⟩)

/-- The integers `lo..hi`. -/
def intRange (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + (k : Int)

theorem mem_intRange (lo hi i : Int) : i ∈ intRange lo hi ↔ lo ≤ i ∧ i ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨(i - lo).toNat, by omega, by omega⟩

/-- `\A i \in lo..hi : P(i)` (IsPrefix's entries), on `lo..hi`. -/
instance (priority := high + 300) intRangeBall (lo hi : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ i : Int, lo ≤ i → i ≤ hi → P i) :=
  decidable_of_iff (∀ i ∈ intRange lo hi, P i) (by simp [mem_intRange, and_imp])

/-! ### The theory -/

namespace CMExec
variable {n R : Nat}

/-- Approves(v, u), with the repair `x # u`. -/
def approves (v u : CV n R) : Bool :=
  decide (observes v u = true ∧ ∀ x : CV n R, x ∈ vertexSet n R →
    (x ≠ u ∧ vRound x = vRound u ∧ x.2 = u.2) → ¬ observes v x = true)

/-- Ratifies(v, u), for `n - f` the integer `c`. -/
def ratifies (c : Int) (v u : CV n R) : Bool :=
  decide (∃ A : OrdList (CV n R), (∀ z : CV n R, z ∈ A → z ∈ vertexSet n R) ∧
    TLA.FinSet.card (sourcesOf A) = c ∧ ∀ z : CV n R, z ∈ A → observes v z = true ∧ approves z u = true)

/-- RatifiableWaveLeaders(v), for `w` waves and the leader function `leader`. -/
def ratifiableWaveLeaders {w : Nat} (c : Int) (leader : Fin w → Fin n) (v : CV n R) (z : Fin w) : Bool :=
  decide (∃ u : CV n R, u ∈ vertexSet n R ∧
    (ratifies c v u = true ∧ ((vRound u).val : Int) = 5 * ((z.val : Int) + 1) - 4 ∧ u.2 = leader z))

end CMExec

abbrev Vx (n w : Nat) := CV n (5*w)

abbrev ConfiguredTheory (n w : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin (5*w+1)) (Fin w) (Fin 2) (Vx n w) (OrdList (Vx n w)) (List (Fin w))

/-- `n` processes (`allProcs` all of them), `f`, `w` waves, and `leader` as ChooseLeader. -/
abbrev theoryOf (n : Nat) (f : Int) (w : Nat) [NeZero n] (allProcs : OrdList (Fin n))
    (leader : Fin w → Fin n) : ConfiguredTheory n w :=
  { n := n, AllProcs := allProcs, procUnion := TSet.union, f := f, w := w,
    rv := fun r => (r.val : Int), wv := fun x => (x.val : Int) + 1,
    leaderRound := fun x => ⟨5 * x.val + 1, by omega⟩,
    Blocks := fun _ => true, EmptyBlock := 1,
    VertexSet := vertexSet n (5*w), vBlock := CMExec.vBlock, vSource := Prod.snd,
    vRound := CMExec.vRound, vParents := CMExec.vParents,
    DummyVertex := fun p => (0, p), Nil := (⟨5*w+1, by omega⟩, 0), ChooseLeader := leader,
    Observes := observes, Sources := sourcesOf,
    Approves := approves, Ratifies := ratifies ((n : Int) - f),
    RatifiableWaveLeaders := ratifiableWaveLeaders ((n : Int) - f) leader }

/-- reference/tlc/MC_n2.cfg: Proc = 1..2 as 0..1, f = 0, w = 1, Blocks = {"Empty", "b1"},
ChooseLeader(1) = 2 (process 1). -/
abbrev n2w1Theory : ConfiguredTheory 2 1 :=
  theoryOf 2 0 1 ⟨[0, 1], by decide⟩ (fun _ => 1)

/-- reference/tlc/MC_n4f1.cfg: Proc = 1..4 as 0..3, f = 1, w = 1, Blocks = {"Empty", "b1"},
ChooseLeader(1) = 2 (process 1). Faulty processes; no decision within the depths checked. -/
abbrev n4f1w1Theory : ConfiguredTheory 4 1 :=
  theoryOf 4 1 1 ⟨[0, 1, 2, 3], by decide⟩ (fun _ => 1)

abbrev configuredSorts (n w : Nat) : Instantiation :=
  { proc := Fin n, procSet := OrdList (Fin n), rnd := Fin (5*w+1), wave := Fin w, block := Fin 2,
    vertex := Vx n w, vset := OrdList (Vx n w), wseq := List (Fin w) }
abbrev n2w1Sorts : Instantiation := configuredSorts 2 1
abbrev VxN2W1 := Vx 2 1
abbrev n4f1w1Sorts : Instantiation := configuredSorts 4 1
abbrev VxN4W1 := Vx 4 1

/-! ### The model's assumptions hold for every such theory -/

namespace Witness
open TLA

section Sets
variable {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]

theorem lawfulSets : @LawfulFinSet α (OrdList α) configuredFinSets := TLA.FinSet.ofLawfulTSet_lawful

theorem procSet_mem_union (x : α) (a b : OrdList α) :
    FinSet.mem x (TSet.union a b) = true ↔ FinSet.mem x a = true ∨ FinSet.mem x b = true := by
  change TSet.contains x (TSet.union a b) = true ↔
    TSet.contains x a = true ∨ TSet.contains x b = true
  rw [TSet.contains_union, Bool.or_eq_true]

theorem procSet_card_zero (s : OrdList α) :
    FinSet.card s = 0 ↔ ∀ x : α, ¬ FinSet.mem x s = true := by
  change (TSet.count s : Int) = 0 ↔ ∀ x : α, TSet.contains x s ≠ true
  simpa using LawfulTSet.count_eq_zero s

theorem procSet_card_subset (a b : OrdList α)
    (h : ∀ x : α, FinSet.mem x a = true → FinSet.mem x b = true) :
    FinSet.card a ≤ FinSet.card b := by
  change (TSet.count a : Int) ≤ (TSet.count b : Int)
  exact_mod_cast LawfulTSet.count_le_of_subset a b h

theorem procSet_card_union_inter (a b : OrdList α) :
    FinSet.card (TSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b := by
  change (TSet.count (TSet.union a b) : Int) + (TSet.count (TSet.intersection a b) : Int) =
    (TSet.count a : Int) + (TSet.count b : Int)
  exact_mod_cast LawfulTSet.count_union_add_count_intersection a b
end Sets

theorem lawfulSeqs {α : Type} [Inhabited α] : LawfulTSeq α (List α) := TLA.listLawful

section Vertices
variable {n R : Nat}

/-- Sources(A) == {q \in Proc : \E z \in A : z.source = q}, for every `n` and `R`. -/
theorem sources_def (A : OrdList (CV n R)) (q : Fin n) :
    TSet.contains q (sourcesOf A) = true ↔ ∃ z : CV n R, TSet.contains z A = true ∧ z.2 = q := by
  unfold sourcesOf
  rw [mem_setOf]
  simp only [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, (TSet.toList_contains_iff z A).mpr hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, (TSet.toList_contains_iff z A).mp hz, rfl⟩

theorem rv_vRound (x : CV n R) : ((CMExec.vRound x).val : Int) = if x.1.val ≤ R then (x.1.val : Int) else 0 := by
  unfold CMExec.vRound
  split <;> simp_all

/-- The unfolding law of Observes, for every `n` and `R`. -/
theorem observes_def (v u : CV n R) :
    observes v u = true ↔ v = u ∨ (((CMExec.vRound v).val : Int) ≠ 0 ∧
      ∃ x : CV n R, TSet.contains x (CMExec.vParents v) = true ∧ observes x u = true) := by
  simp only [observes, decide_eq_true_eq, rv_vRound]
  by_cases hv : 1 ≤ v.1.val ∧ v.1.val ≤ R
  · have hp : CMExec.vParents v = level ⟨v.1.val - 1, by omega⟩ := by
      unfold CMExec.vParents; rw [dite_eq_left hv]
    rw [hp, ite_eq_left hv.2]
    simp only [mem_level]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact Or.inl h
      · refine Or.inr ⟨by omega, (⟨v.1.val - 1, by omega⟩, u.2), rfl, ?_⟩
        by_cases he : u.1.val = v.1.val - 1
        · left; exact Prod.ext (Fin.ext (by simp only; omega)) rfl
        · right; simp only; omega
    · rintro (h | ⟨_, x, hx, h⟩)
      · exact Or.inl h
      · right
        have hx1 : x.1.val = v.1.val - 1 := by rw [hx]
        rcases h with h | ⟨_, h⟩
        · subst h; omega
        · omega
  · have hp : CMExec.vParents v = TSet.empty := by
      unfold CMExec.vParents; rw [dite_eq_right hv]
    rw [hp]
    simp only [TSet.empty_contains, Bool.false_eq_true, false_and, exists_false, and_false, or_false]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · omega
    · intro h; exact Or.inl h


/-- The source's ASSUMEs on VertexSet and the vertex laws, for every `n` and `R`. -/
theorem dvInVS (p : Fin n) : TSet.contains ((0, p) : CV n R) (vertexSet n R) = true :=
  (mem_vertexSet _).mpr (by simp)

theorem vsType (v : CV n R) (_ : TSet.contains v (vertexSet n R) = true) :
    ∀ x : CV n R, TSet.contains x (CMExec.vParents v) = true → TSet.contains x (vertexSet n R) = true := by
  intro x hx
  unfold CMExec.vParents at hx
  split at hx
  · rename_i h
    rw [mem_level] at hx
    rw [mem_vertexSet, hx]; simp only; omega
  · simp [TSet.empty_contains] at hx

theorem dummy_fields (p : Fin n) :
    CMExec.vBlock ((0, p) : CV n R) = 1 ∧ ((CMExec.vRound ((0, p) : CV n R)).val : Int) = 0 ∧
      CMExec.vParents ((0, p) : CV n R) = TSet.empty := by
  refine ⟨by simp [CMExec.vBlock], by rw [rv_vRound]; simp, ?_⟩
  unfold CMExec.vParents; rw [dite_eq_right (by simp)]

theorem vertex_ext (u v : CV n R) (hu : TSet.contains u (vertexSet n R) = true)
    (hv : TSet.contains v (vertexSet n R) = true) (hs : u.2 = v.2)
    (hr : CMExec.vRound u = CMExec.vRound v) : u = v := by
  rw [mem_vertexSet] at hu hv
  have := congrArg (fun r : Fin (R+1) => (r.val : Int)) hr
  simp only [rv_vRound, hu, hv, ↓reduceIte] at this
  exact Prod.ext (Fin.ext (by omega)) hs

theorem nil_notin [NeZero n] : ¬ TSet.contains ((⟨R+1, by omega⟩, 0) : CV n R) (vertexSet n R) = true := by
  rw [mem_vertexSet]; simp

end Vertices
end Witness

abbrev ConfiguredAssumptions (n w : Nat) [NeZero n] [NeZero w] (th : ConfiguredTheory n w) : Prop :=
  Assumptions (ρ := ConfiguredTheory n w) (Fin n) (OrdList (Fin n)) (Fin (5*w+1)) (Fin w) (Fin 2)
    (Vx n w) (OrdList (Vx n w)) (List (Fin w)) th

theorem n2w1Assumptions : ConfiguredAssumptions 2 1 n2w1Theory :=
  ⟨by decide, by decide, by decide, by decide,
   fun p => Witness.dvInVS p, fun v hv => ⟨rfl, Witness.vsType v hv⟩,
   by decide, by decide,
   by decide, fun x h1 h2 => ⟨⟨x.toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide, fun x h1 h2 => ⟨⟨(x - 1).toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide,
   fun p => ⟨(Witness.dummy_fields p).1, rfl, (Witness.dummy_fields p).2.1, (Witness.dummy_fields p).2.2⟩,
   fun u v hu hv _ hs hr _ => Witness.vertex_ext u v hu hv hs hr, Witness.nil_notin,
   fun A q => Witness.sources_def A q,
   fun v u => Witness.observes_def v u,
   fun _ _ => decide_eq_true_iff, fun _ _ => decide_eq_true_iff, fun _ _ => decide_eq_true_iff,
   Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
   Witness.lawfulSets.card_nonneg, Witness.lawfulSets.card_empty, Witness.lawfulSets.card_insert,
   Witness.lawfulSets.mem_inter, Witness.procSet_mem_union, Witness.procSet_card_zero,
   Witness.procSet_card_subset, Witness.procSet_card_union_inter,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.lawfulSeqs.len_append,
   Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 1 n2w1Theory) :=
  ⟨n2w1Assumptions⟩

theorem n4f1w1Assumptions : ConfiguredAssumptions 4 1 n4f1w1Theory :=
  ⟨by decide, by decide, by decide, by decide,
   fun p => Witness.dvInVS p, fun v hv => ⟨rfl, Witness.vsType v hv⟩,
   by decide, by decide,
   by decide, fun x h1 h2 => ⟨⟨x.toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide, fun x h1 h2 => ⟨⟨(x - 1).toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide,
   fun p => ⟨(Witness.dummy_fields p).1, rfl, (Witness.dummy_fields p).2.1, (Witness.dummy_fields p).2.2⟩,
   fun u v hu hv _ hs hr _ => Witness.vertex_ext u v hu hv hs hr, Witness.nil_notin,
   fun A q => Witness.sources_def A q,
   fun v u => Witness.observes_def v u,
   fun _ _ => decide_eq_true_iff, fun _ _ => decide_eq_true_iff, fun _ _ => decide_eq_true_iff,
   Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
   Witness.lawfulSets.card_nonneg, Witness.lawfulSets.card_empty, Witness.lawfulSets.card_insert,
   Witness.lawfulSets.mem_inter, Witness.procSet_mem_union, Witness.procSet_card_zero,
   Witness.procSet_card_subset, Witness.procSet_card_union_inter,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.lawfulSeqs.len_append,
   Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 1 n4f1w1Theory) :=
  ⟨n4f1w1Assumptions⟩
