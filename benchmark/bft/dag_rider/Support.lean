/-! Executable support for `DagRider.lean`.

* Processes are `Fin n`, rounds `Fin (4*nw+1)` (`rv` the value), waves `Fin nw` (`wv` the value plus
  one), blocks `Fin (nb+2)`: `BlockSet` is `0..nb-1`, "Nil" is `nb` and "Empty" is `nb+1`.
* Sets of processes and of vertices are `OrdList`s: processes through their `TSet` operations as a
  `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), vertices as Veil's `TSet` itself; sequences are lists
  (`TLA.listSeq`).
* A vertex is a value of the "ladder" `V n b R` (`R = 4*nw`): level 0 holds the round-0 records
  (source, block, no edges), and level `k+1` adds the records of round `k+1`, whose edges are strictly
  sorted lists of level-`k` vertices. A vertex is its content: equal fields are equal vertices
  (`eta`), and for fields with edges at lower rounds the reads recover the arguments (`fields`).
* `VertexSet`, `Path` and `StrongPath` are computed by recursion on the round (`fix`), and satisfy the
  model's unfolding laws (`fix_eq`).
* No choice or quantifier over vertices enumerates the vertex sort: they visit the stored members of a
  set or the vertices of a DAG (the instances below). `FaultyBcastTn`'s choice of any
  `v \in VertexSet` has no candidate (`noByzantineVertex`): Veil's searches do not take it, and the
  TLC runs compared with them leave it out (PORTING_NOTES.md). -/

namespace DagExec

section Ladder

/-- Level `k`: the vertices of round at most `k`, with their order. Level 0 holds the round-0
records (source, block; no edges); level `k+1` adds the records of round `k+1`, whose edges are
sets of level-`k` vertices. -/
def Lv (n b : Nat) : Nat → (T : Type) × Ord T
  | 0 => ⟨Fin n × Fin b, inferInstance⟩
  | k+1 =>
    letI : Ord (Lv n b k).1 := (Lv n b k).2
    ⟨(Lv n b k).1 ⊕ (Fin n × Fin b × OrdList (Lv n b k).1 × OrdList (Lv n b k).1), Veil.sumOrd⟩

def V (n b k : Nat) : Type := (Lv n b k).1

instance instOrdV (n b k : Nat) : Ord (V n b k) := (Lv n b k).2

variable {n b : Nat}

/-- The node of a level-`k+1` vertex of round `k+1`. -/
abbrev Node (n b k : Nat) := Fin n × Fin b × OrdList (V n b k) × OrdList (V n b k)

/-- The order of a level-`k+1` vertex, as a sum: level-`k` vertices first, then the new nodes. -/
instance sumOrdV (k : Nat) : Ord (V n b k ⊕ Node n b k) := Veil.sumOrd

theorem V_succ (k : Nat) : V n b (k+1) = (V n b k ⊕ Node n b k) := rfl

def toSum {k : Nat} (x : V n b (k+1)) : V n b k ⊕ Node n b k := x
def ofSum {k : Nat} (x : V n b k ⊕ Node n b k) : V n b (k+1) := x

theorem compare_succ {k : Nat} (x y : V n b (k+1)) :
    compare x y = compare (toSum x) (toSum y) := rfl

theorem lawful : ∀ k, Std.TransOrd (V n b k) ∧ Std.LawfulEqOrd (V n b k)
  | 0 => ⟨inferInstanceAs (Std.TransOrd (Fin n × Fin b)),
          inferInstanceAs (Std.LawfulEqOrd (Fin n × Fin b))⟩
  | k+1 => by
    obtain ⟨h1, h2⟩ := lawful k
    exact ⟨inferInstanceAs (Std.TransOrd (V n b k ⊕ Node n b k)),
           inferInstanceAs (Std.LawfulEqOrd (V n b k ⊕ Node n b k))⟩

instance instTransOrdV (k : Nat) : Std.TransOrd (V n b k) := (lawful k).1
instance instLawfulEqOrdV (k : Nat) : Std.LawfulEqOrd (V n b k) := (lawful k).2

instance instDecEqV (k : Nat) : DecidableEq (V n b k) := fun x y =>
  decidable_of_iff (compare x y = .eq) Std.LawfulEqOrd.compare_eq_iff_eq

def hashV : ∀ k, Hashable (V n b k)
  | 0 => inferInstanceAs (Hashable (Fin n × Fin b))
  | k+1 =>
    letI := hashV k
    inferInstanceAs (Hashable (V n b k ⊕ Node n b k))

instance instHashableV (k : Nat) : Hashable (V n b k) := hashV k

def reprV : ∀ k, Repr (V n b k)
  | 0 => inferInstanceAs (Repr (Fin n × Fin b))
  | k+1 =>
    letI := reprV k
    inferInstanceAs (Repr (V n b k ⊕ Node n b k))

instance instReprV (k : Nat) : Repr (V n b k) := reprV k

/-! ### Fields -/

/-- The round of a level-`k` vertex. -/
def rnd : (k : Nat) → V n b k → Nat
  | 0, _ => 0
  | k+1, x => match toSum x with
    | .inl y => rnd k y
    | .inr _ => k+1

def src : (k : Nat) → V n b k → Fin n
  | 0, x => (show Fin n × Fin b from x).1
  | k+1, x => match toSum x with
    | .inl y => src k y
    | .inr nd => nd.1

def blk : (k : Nat) → V n b k → Fin b
  | 0, x => (show Fin n × Fin b from x).2
  | k+1, x => match toSum x with
    | .inl y => blk k y
    | .inr nd => nd.2.1

/-- Lift a set of level-`k` vertices to level `k+1`. -/
def upL (k : Nat) (s : OrdList (V n b k)) : OrdList (V n b (k+1)) :=
  ⟨s.val.map (fun y => ofSum (Sum.inl y)), by
    rw [List.pairwise_map]
    exact s.property.imp (fun {x y} h => (h : compare x y = .lt))⟩

/-- The level-`k` members of a set of level-`k+1` vertices. -/
def downL (k : Nat) (s : OrdList (V n b (k+1))) : OrdList (V n b k) :=
  ⟨s.val.filterMap (fun x => (toSum x).getLeft?), by
    refine s.property.filterMap _ ?_
    intro a a' h y hy y' hy'
    cases ha : toSum a <;> cases ha' : toSum a' <;> simp_all [Sum.getLeft?]
    subst hy; subst hy'
    have : compare a a' = compare (toSum a) (toSum a') := rfl
    simp only [OrdList.cmpLt] at h ⊢
    rw [this, ha, ha'] at h
    exact h⟩

def strong : (k : Nat) → V n b k → OrdList (V n b k)
  | 0, _ => OrdList.empty
  | k+1, x => match toSum x with
    | .inl y => upL k (strong k y)
    | .inr nd => upL k nd.2.2.1

def weak : (k : Nat) → V n b k → OrdList (V n b k)
  | 0, _ => OrdList.empty
  | k+1, x => match toSum x with
    | .inl y => upL k (weak k y)
    | .inr nd => upL k nd.2.2.2

/-- The record [round |-> r, source |-> p, block |-> c, strongedges |-> s, weakedges |-> w] at level
`k`, for `r <= k` and edges of lower rounds; other arguments give some vertex. -/
def mk : (k : Nat) → Nat → Fin n → Fin b → OrdList (V n b k) → OrdList (V n b k) → V n b k
  | 0, _, p, c, _, _ => (show V n b 0 from (p, c))
  | k+1, r, p, c, s, w =>
    if r = k+1 then ofSum (.inr (p, c, downL k s, downL k w))
    else ofSum (.inl (mk k r p c (downL k s) (downL k w)))

/-! ### Laws -/

section Unfold
variable {k : Nat} (y : V n b k) (nd : Node n b k)
theorem rnd_inl : rnd (k+1) (ofSum (.inl y)) = rnd k y := rfl
theorem rnd_inr : rnd (k+1) (ofSum (.inr nd)) = k+1 := rfl
theorem src_inl : src (k+1) (ofSum (.inl y)) = src k y := rfl
theorem src_inr : src (k+1) (ofSum (.inr nd)) = nd.1 := rfl
theorem blk_inl : blk (k+1) (ofSum (.inl y)) = blk k y := rfl
theorem blk_inr : blk (k+1) (ofSum (.inr nd)) = nd.2.1 := rfl
theorem strong_inl : strong (k+1) (ofSum (.inl y)) = upL k (strong k y) := rfl
theorem strong_inr : strong (k+1) (ofSum (.inr nd)) = upL k nd.2.2.1 := rfl
theorem weak_inl : weak (k+1) (ofSum (.inl y)) = upL k (weak k y) := rfl
theorem weak_inr : weak (k+1) (ofSum (.inr nd)) = upL k nd.2.2.2 := rfl
theorem mk_succ (r : Nat) (p : Fin n) (c : Fin b) (s w : OrdList (V n b (k+1))) :
    mk (k+1) r p c s w = if r = k+1 then ofSum (.inr (p, c, downL k s, downL k w))
      else ofSum (.inl (mk k r p c (downL k s) (downL k w))) := rfl
theorem ofSum_toSum (x : V n b (k+1)) : ofSum (toSum x) = x := rfl
end Unfold


theorem rnd_le : ∀ (k : Nat) (x : V n b k), rnd k x ≤ k
  | 0, _ => Nat.le_refl _
  | k+1, x => by
    unfold rnd
    cases h : toSum x with
    | inl y => simp only; have := rnd_le k y; omega
    | inr _ => simp only; omega

theorem filterMap_eq_self {α : Type} {l : List α} (f : α → Option α) (h : ∀ x ∈ l, f x = some x) :
    l.filterMap f = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, h a (by simp)]
    simp only
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem down_up (k : Nat) (s : OrdList (V n b k)) : downL k (upL k s) = s := by
  apply OrdList.ext
  simp only [downL, upL, List.filterMap_map]
  have : ∀ y ∈ s.val, ((fun x => (toSum x).getLeft?) ∘ fun y => ofSum (Sum.inl y)) y = some y :=
    fun _ _ => rfl
  exact filterMap_eq_self _ this

theorem up_down (k : Nat) (s : OrdList (V n b (k+1)))
    (h : ∀ x ∈ s.val, (toSum x).isLeft) : upL k (downL k s) = s := by
  apply OrdList.ext
  simp only [downL, upL, List.map_filterMap]
  have : ∀ x ∈ s.val, Option.map (fun y => ofSum (Sum.inl y)) (toSum x).getLeft? = some x := by
    intro x hx
    have := h x hx
    cases hx' : toSum x with
    | inl y =>
      have : x = ofSum (.inl y) := by rw [← hx']; rfl
      simp [Sum.getLeft?, this]
    | inr nd => simp [hx'] at this
  exact filterMap_eq_self _ this

theorem mem_up (k : Nat) (s : OrdList (V n b k)) (x : V n b (k+1)) :
    x ∈ (upL k s).val ↔ ∃ y ∈ s.val, x = ofSum (.inl y) := by
  simp only [upL, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem mem_down (k : Nat) (s : OrdList (V n b (k+1))) (y : V n b k) :
    y ∈ (downL k s).val ↔ ofSum (.inl y) ∈ s.val := by
  simp only [downL, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases hx' : toSum x with
    | inl z =>
      rw [hx'] at h; simp [Sum.getLeft?] at h; subst h
      have : x = ofSum (.inl z) := hx'
      rw [← this]; exact hx
    | inr _ => rw [hx'] at h; simp [Sum.getLeft?] at h
  · intro h; exact ⟨_, h, rfl⟩

/-- A vertex is the record of its fields. -/
theorem eta : ∀ (k : Nat) (v : V n b k),
    mk k (rnd k v) (src k v) (blk k v) (strong k v) (weak k v) = v
  | 0, _ => rfl
  | k+1, v => by
    rw [← ofSum_toSum v]
    cases toSum v with
    | inl y =>
      have hr := rnd_le k y
      rw [rnd_inl, src_inl, blk_inl, strong_inl, weak_inl, mk_succ, if_neg (by omega), down_up,
        down_up, eta k y]
    | inr nd =>
      obtain ⟨p, c, s, w⟩ := nd
      rw [rnd_inr, src_inr, blk_inr, strong_inr, weak_inr, mk_succ, if_pos rfl, down_up, down_up]

/-- The edges of a vertex are at lower rounds. -/
theorem edges_lower : ∀ (k : Nat) (v x : V n b k),
    x ∈ (strong k v).val ∨ x ∈ (weak k v).val → rnd k x < rnd k v
  | 0, _, _, h => by simp [strong, weak, OrdList.empty] at h
  | k+1, v, x, h => by
    rw [← ofSum_toSum v] at h ⊢
    generalize toSum v = t at h ⊢
    cases t with
    | inl y =>
      rw [strong_inl, weak_inl] at h
      rw [rnd_inl]
      rcases h with h | h <;>
      · obtain ⟨z, hz, rfl⟩ := (mem_up k _ x).mp h
        rw [rnd_inl]
        exact edges_lower k y z (by simp_all)
    | inr nd =>
      rw [strong_inr, weak_inr] at h
      rw [rnd_inr]
      rcases h with h | h <;>
      · obtain ⟨z, _, rfl⟩ := (mem_up k _ x).mp h
        rw [rnd_inl]
        have := rnd_le k z
        omega

/-- For fields with edges at lower rounds, the reads recover the arguments. -/
theorem fields : ∀ (k r : Nat) (p : Fin n) (c : Fin b) (s w : OrdList (V n b k)), r ≤ k →
    (∀ x, x ∈ s.val ∨ x ∈ w.val → rnd k x < r) →
    rnd k (mk k r p c s w) = r ∧ src k (mk k r p c s w) = p ∧ blk k (mk k r p c s w) = c ∧
      strong k (mk k r p c s w) = s ∧ weak k (mk k r p c s w) = w
  | 0, r, p, c, s, w, hr, h => by
    have hs : s = OrdList.empty := by
      apply OrdList.ext
      cases hl : s.val with
      | nil => rfl
      | cons x _ => have := h x (Or.inl (by rw [hl]; simp)); omega
    have hw : w = OrdList.empty := by
      apply OrdList.ext
      cases hl : w.val with
      | nil => rfl
      | cons x _ => have := h x (Or.inr (by rw [hl]; simp)); omega
    subst hs; subst hw
    exact ⟨by simp [rnd]; omega, rfl, rfl, rfl, rfl⟩
  | k+1, r, p, c, s, w, hr, h => by
    -- every edge is at round <= k, a level-k vertex
    have hleft : ∀ x, x ∈ s.val ∨ x ∈ w.val → (toSum x).isLeft := by
      intro x hx
      have := h x hx
      cases hx' : toSum x with
      | inl _ => rfl
      | inr nd =>
        have h2 : rnd (k+1) x = k+1 := by rw [← ofSum_toSum x, hx', rnd_inr]
        omega
    have hs := up_down k s (fun x hx => hleft x (Or.inl hx))
    have hw := up_down k w (fun x hx => hleft x (Or.inr hx))
    by_cases hrk : r = k+1
    · subst hrk
      rw [mk_succ, if_pos rfl, rnd_inr, src_inr, blk_inr, strong_inr, weak_inr]
      exact ⟨rfl, rfl, rfl, hs, hw⟩
    · have hr' : r ≤ k := by omega
      have h' : ∀ y, y ∈ (downL k s).val ∨ y ∈ (downL k w).val → rnd k y < r := by
        intro y hy
        rw [mem_down, mem_down] at hy
        have := h _ hy
        rwa [rnd_inl] at this
      obtain ⟨h1, h2, h3, h4, h5⟩ := fields k r p c (downL k s) (downL k w) hr' h'
      rw [mk_succ, if_neg hrk, rnd_inl, src_inl, blk_inl, strong_inl, weak_inl]
      exact ⟨h1, h2, h3, by rw [h4, hs], by rw [h5, hw]⟩


/-! ### Recursion over the edges -/

section Fix
variable {k : Nat}

def edges (k : Nat) (v : V n b k) : List (V n b k) := (strong k v).val ++ (weak k v).val

/-- A step reads its argument function only at the edges of the vertex. -/
def Local (step : (V n b k → Bool) → V n b k → Bool) : Prop :=
  ∀ g g' v, (∀ x ∈ edges k v, g x = g' x) → step g v = step g' v

def iter (step : (V n b k → Bool) → V n b k → Bool) : Nat → V n b k → Bool
  | 0 => step (fun _ => false)
  | f+1 => step (iter step f)

theorem edges_lt (v x : V n b k) (h : x ∈ edges k v) : rnd k x < rnd k v :=
  edges_lower k v x (List.mem_append.mp h)

theorem iter_stable (step : (V n b k → Bool) → V n b k → Bool) (hl : Local step) :
    ∀ (m : Nat) (v : V n b k) (f f' : Nat), rnd k v ≤ m → m ≤ f → m ≤ f' →
      iter step f v = iter step f' v
  | 0, v, f, f', hv, _, _ => by
    have hnone : ∀ x ∈ edges k v, False := fun x hx => by have := edges_lt v x hx; omega
    cases f <;> cases f' <;> exact hl _ _ v (fun x hx => (hnone x hx).elim)
  | m+1, v, f, f', hv, hf, hf' => by
    obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 1 := ⟨f - 1, by omega⟩
    obtain ⟨f0', rfl⟩ : ∃ f0', f' = f0' + 1 := ⟨f' - 1, by omega⟩
    exact hl _ _ v (fun x hx => iter_stable step hl m x f0 f0'
      (by have := edges_lt v x hx; omega) (by omega) (by omega))

/-- The function the step defines, by recursion on the round. -/
def fix (step : (V n b k → Bool) → V n b k → Bool) (v : V n b k) : Bool := iter step (rnd k v) v

theorem fix_eq (step : (V n b k → Bool) → V n b k → Bool) (hl : Local step) (v : V n b k) :
    fix step v = step (fix step) v := by
  unfold fix
  generalize hm : rnd k v = m
  cases m with
  | zero =>
    have hnone : ∀ x ∈ edges k v, False := fun x hx => by have := edges_lt v x hx; omega
    exact hl _ _ v (fun x hx => (hnone x hx).elim)
  | succ m' =>
    show step (iter step m') v = step (fun x => iter step (rnd k x) x) v
    exact hl _ _ v (fun x hx => iter_stable step hl (rnd k x) x m' (rnd k x) (Nat.le_refl _)
      (by have := edges_lt v x hx; omega) (Nat.le_refl _))

end Fix


end Ladder

/-! ### Steps of VertexSet, Path and StrongPath -/

section Steps
variable {n k : Nat}

theorem all_congr_mem {α : Type} (l : List α) (g g' : α → Bool) (h : ∀ x ∈ l, g x = g' x) :
    l.all g = l.all g' := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem any_congr_mem {α : Type} (l : List α) (g g' : α → Bool) (h : ∀ x ∈ l, g x = g' x) :
    l.any g = l.any g' := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- One unfolding of `VertexSet` (`nb` blocks in BlockSet, "Empty" the block `nb+1`). -/
def vsStep (nb : Nat) (g : V n (nb+2) k → Bool) (v : V n (nb+2) k) : Bool :=
  (decide (rnd k v = 0) && decide ((blk k v).val = nb + 1) && (strong k v).val.isEmpty &&
      (weak k v).val.isEmpty) ||
    (decide (1 ≤ rnd k v) && decide ((blk k v).val < nb) && (edges k v).all g)

/-- One unfolding of `Path(_, t)`. -/
def pathStep {b : Nat} (t : V n b k) (g : V n b k → Bool) (u : V n b k) : Bool :=
  decide (u = t) || (decide (rnd k u ≠ 0) && ((weak k u).val ++ (strong k u).val).any g)

/-- One unfolding of `StrongPath(_, t)`. -/
def strongPathStep {b : Nat} (t : V n b k) (g : V n b k → Bool) (u : V n b k) : Bool :=
  decide (u = t) || (decide (rnd k u ≠ 0) && (strong k u).val.any g)

theorem vsStep_local (nb : Nat) : Local (vsStep (n := n) (k := k) nb) := by
  intro g g' v h
  simp only [vsStep]
  rw [all_congr_mem _ g g' h]

theorem pathStep_local {b : Nat} (t : V n b k) : Local (pathStep t) := by
  intro g g' v h
  simp only [pathStep]
  rw [any_congr_mem _ g g' (fun x hx => h x (by
    simp only [edges, List.mem_append] at hx ⊢; tauto))]

theorem strongPathStep_local {b : Nat} (t : V n b k) : Local (strongPathStep t) := by
  intro g g' v h
  simp only [strongPathStep]
  rw [any_congr_mem _ g g' (fun x hx => h x (by simp only [edges, List.mem_append]; exact Or.inl hx))]

end Steps

end DagExec

open DagExec

/-! ### Sets: `OrdList`s with their own operations -/

instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

section Members
variable {α κ : Type} [TSet α κ] [DecidableEq α]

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

/-- `\A a : (\E q : g(q) = a) => P(a)`, on the values of `g`. -/
instance (priority := high + 300) imageBall {β : Type} [Veil.Enumeration β] (g : β → α) (P : α → Prop)
    [DecidablePred P] : Decidable (∀ a : α, (∃ q : β, g q = a) → P a) :=
  decidable_of_iff ((Veil.Enumeration.allValues (α := β)).all fun q => decide (P (g q))) (by
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro h a ⟨q, rfl⟩; exact h q (Veil.Enumeration.complete q)
    · intro h q _; exact h _ ⟨q, rfl⟩)

/-- The set of the members `a` of `l` with `P a`, kept only if it checks: every member satisfies
`Q`, and every `a \in l` with `P a` is a member. -/
def checkedSet (l : List α) (P : α → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q] :
    List κ :=
  [(l.filter fun a => decide (P a)).foldr TSet.insert TSet.empty].filter fun s =>
    (TSet.toList s).all (fun a => decide (Q a)) && l.all (fun a => !decide (P a) || decide (a ∈ s))

theorem checkedSet_spec (l : List α) (P : α → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (s : κ) (hs : s ∈ checkedSet l P Q) :
    (∀ a, a ∈ s → Q a) ∧ ∀ a ∈ l, P a → a ∈ s := by
  simp only [checkedSet, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
  obtain ⟨_, h1, h2⟩ := hs
  refine ⟨fun a ha => h1 a ((mem_iff_toList a s).mp ha), fun a ha hp => ?_⟩
  rcases h2 a ha with h | h
  · exact absurd hp h
  · exact h

/-- `let s :| \A a : a \in s <=> (\E q : g(q) = a) /\ P(a)`: the values of `g` with `P`. -/
instance (priority := high + 400) imageSetCandidates {β : Type} [Veil.Enumeration β] (g : β → α)
    (P : α → Prop) [DecidablePred P] :
    MultiExtractor.PartialCandidates
      (fun s : κ => ∀ a : α, a ∈ s ↔ (∃ q : β, g q = a) ∧ P a) where
  find _ := checkedSet ((Veil.Enumeration.allValues (α := β)).map g) P (fun a => (∃ q : β, g q = a) ∧ P a)
  find_then s hs a := by
    obtain ⟨h1, h2⟩ := checkedSet_spec _ _ _ s hs
    refine ⟨h1 a, ?_⟩
    rintro ⟨⟨q, rfl⟩, hp⟩
    exact h2 (g q) (List.mem_map.mpr ⟨q, Veil.Enumeration.complete q, rfl⟩) hp

/-- `let s :| \A a : a \in s <=> (\E k, q : g(k, q) = a) /\ P(a)`: the values of `g` with `P`. -/
instance (priority := high + 400) image2SetCandidates {β γ : Type} [Veil.Enumeration β]
    [Veil.Enumeration γ] (g : β → γ → α) (P : α → Prop) [DecidablePred P] :
    MultiExtractor.PartialCandidates
      (fun s : κ => ∀ a : α, a ∈ s ↔ (∃ (k : β) (q : γ), g k q = a) ∧ P a) where
  find _ := checkedSet ((Veil.Enumeration.allValues (α := β)).flatMap fun k =>
      (Veil.Enumeration.allValues (α := γ)).map (g k)) P (fun a => (∃ (k : β) (q : γ), g k q = a) ∧ P a)
  find_then s hs a := by
    obtain ⟨h1, h2⟩ := checkedSet_spec _ _ _ s hs
    refine ⟨h1 a, ?_⟩
    rintro ⟨⟨k, q, rfl⟩, hp⟩
    exact h2 (g k q) (List.mem_flatMap.mpr ⟨k, Veil.Enumeration.complete k,
      List.mem_map.mpr ⟨q, Veil.Enumeration.complete q, rfl⟩⟩) hp

/-- `\A a : a \in s <=> (\E q : g(q) = a) /\ P(a)`: the members of `s` satisfy the right side, and
every value of `g` that satisfies `P` is a member. -/
instance (priority := high + 300) imageSetDec {β : Type} [Veil.Enumeration β] (s : κ) (g : β → α)
    (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a : α, a ∈ s ↔ (∃ q : β, g q = a) ∧ P a) :=
  decidable_of_iff ((∀ a ∈ TSet.toList s, ∃ q ∈ (Veil.Enumeration.allValues (α := β)), g q = a ∧ P a) ∧
      ∀ q ∈ (Veil.Enumeration.allValues (α := β)), P (g q) → g q ∈ s) (by
    constructor
    · rintro ⟨h1, h2⟩ a
      constructor
      · intro ha
        obtain ⟨q, _, hq, hp⟩ := h1 a ((mem_iff_toList a s).mp ha)
        exact ⟨⟨q, hq⟩, hp⟩
      · rintro ⟨⟨q, rfl⟩, hp⟩
        exact h2 q (Veil.Enumeration.complete q) hp
    · intro h
      refine ⟨fun a ha => ?_, fun q _ hp => (h (g q)).mpr ⟨⟨q, rfl⟩, hp⟩⟩
      obtain ⟨⟨q, hq⟩, hp⟩ := (h a).mp ((mem_iff_toList a s).mpr ha)
      exact ⟨q, Veil.Enumeration.complete q, hq, hp⟩)

/-- `\A a : a \in s <=> (\E k, q : g(k, q) = a) /\ P(a)`, likewise. -/
instance (priority := high + 300) image2SetDec {β γ : Type} [Veil.Enumeration β] [Veil.Enumeration γ]
    (s : κ) (g : β → γ → α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a : α, a ∈ s ↔ (∃ (k : β) (q : γ), g k q = a) ∧ P a) :=
  decidable_of_iff ((∀ a ∈ TSet.toList s, ∃ k ∈ (Veil.Enumeration.allValues (α := β)),
        ∃ q ∈ (Veil.Enumeration.allValues (α := γ)), g k q = a ∧ P a) ∧
      ∀ k ∈ (Veil.Enumeration.allValues (α := β)), ∀ q ∈ (Veil.Enumeration.allValues (α := γ)),
        P (g k q) → g k q ∈ s) (by
    constructor
    · rintro ⟨h1, h2⟩ a
      constructor
      · intro ha
        obtain ⟨k, _, q, _, hq, hp⟩ := h1 a ((mem_iff_toList a s).mp ha)
        exact ⟨⟨k, q, hq⟩, hp⟩
      · rintro ⟨⟨k, q, rfl⟩, hp⟩
        exact h2 k (Veil.Enumeration.complete k) q (Veil.Enumeration.complete q) hp
    · intro h
      refine ⟨fun a ha => ?_, fun k _ q _ hp => (h (g k q)).mpr ⟨⟨k, q, rfl⟩, hp⟩⟩
      obtain ⟨⟨k, q, hq⟩, hp⟩ := (h a).mp ((mem_iff_toList a s).mpr ha)
      exact ⟨k, Veil.Enumeration.complete k, q, Veil.Enumeration.complete q, hq, hp⟩)

/-- ReadyWave's `\E Q \in SUBSET(k) : Cardinality(Q) > c /\ \A u \in Q : P(u)`, over the subsets
of `k` (`TSet.subsets`, all of them by `TSet.subsets_iff`). -/
instance (priority := high + 300) subsetCardDec (k : κ) (c : Int) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ Q : κ, (∀ u : α, u ∈ Q → u ∈ k) ∧ (TSet.count Q : Int) > c ∧ ∀ u : α, u ∈ Q → P u) :=
  decidable_of_iff ((TSet.subsets k).any fun Q =>
      decide ((TSet.count Q : Int) > c) && (TSet.toList Q).all fun u => decide (P u)) (by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨Q, hQ, hc, hp⟩
      exact ⟨Q, (TSet.subsets_iff Q k).mp hQ, hc, fun u hu => hp u ((mem_iff_toList u Q).mp hu)⟩
    · rintro ⟨Q, hs, hc, hp⟩
      exact ⟨Q, (TSet.subsets_iff Q k).mpr hs, hc, fun u hu => hp u ((mem_iff_toList u Q).mpr hu)⟩)

end Members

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

theorem tmem_iff {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] (x : α) (s : OrdList α) :
    TSet.contains x s = true ↔ x ∈ s.val :=
  OrdList.sortedContains_iff x s.val s.property

/-! ### The theory -/

abbrev Vx (n nb nw : Nat) := V n (nb+2) (4*nw)

abbrev ConfiguredTheory (n nb nw : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin (4*nw+1)) (Fin nw) (Fin (nb+2)) (Vx n nb nw)
    (OrdList (Vx n nb nw)) (List (Fin (nb+2))) (List (Fin nw))

instance {n : Nat} [NeZero n] {b k : Nat} [NeZero b] : Inhabited (V n b k) :=
  ⟨mk k 0 0 0 OrdList.empty OrdList.empty⟩

/-- `n` processes (`allProcs` all of them), `nb` blocks, `nw` waves, and `leader` as ChooseLeader. -/
abbrev theoryOf (n nb nw : Nat) [NeZero n] (allProcs : OrdList (Fin n)) (leader : Fin nw → Fin n) :
    ConfiguredTheory n nb nw :=
  { NumProcessors := n, AllProcs := allProcs, f := ((n : Int) - 1) / 3, NumWaves := nw,
    rv := fun r => (r.val : Int), wv := fun w => (w.val : Int) + 1,
    leaderRound := fun w => ⟨4 * w.val + 1, by omega⟩,
    BlockSet := fun c => decide (c.val < nb), NilBlock := ⟨nb, by omega⟩,
    EmptyBlock := ⟨nb + 1, by omega⟩, ChooseLeader := leader,
    mkV := fun r p c s w => mk (4*nw) r.val p c s w,
    vRound := fun v => ⟨rnd (4*nw) v, by have := rnd_le (4*nw) v; omega⟩,
    vSource := src (4*nw), vBlock := blk (4*nw), vStrong := strong (4*nw), vWeak := weak (4*nw),
    VertexSet := fix (vsStep nb), Path := fun u t => fix (pathStep t) u,
    StrongPath := fun u t => fix (strongPathStep t) u }

/-- `let v :| VertexSet v` (FaultyBcastTn): no candidate. The only finite source Veil could use is the
enumeration of the whole sort, which the compiled search would build at startup and which is far
too large; so Veil's searches do not take FaultyBcastTn, and the TLC runs compared
with them leave it out too (PORTING_NOTES.md). The only choice of this shape is FaultyBcastTn's. -/
instance (priority := high + 250) noByzantineVertex {α : Type} (P : α → Bool) :
    MultiExtractor.PartialCandidates (fun v : α => P v = true) where
  find _ := []
  find_then _ h := by simp at h

/-- reference/tlc/MC_n4w1b1.cfg and MC_n4w1b1_nobcast.cfg: ProcessorSet = {p1, ..., p4} as 0..3 (f = 1), NumWaves = 1, BlockSet = {b1}
as block 0, ChooseLeader(1) = 2 (process 1). -/
abbrev n4w1b1Theory : ConfiguredTheory 4 1 1 :=
  theoryOf 4 1 1 ⟨[0, 1, 2, 3], by decide⟩ (fun _ => 1)

/-- reference/tlc/MC_n3w1b1.cfg: ProcessorSet = {p1, p2, p3} as 0..2 (f = 0), NumWaves = 1,
BlockSet = {b1} as block 0, ChooseLeader(1) = p2 (process 1). -/
abbrev n3w1b1Theory : ConfiguredTheory 3 1 1 :=
  theoryOf 3 1 1 ⟨[0, 1, 2], by decide⟩ (fun _ => 1)

/-- The constants of reference/tlc/MC_n2w2b1.cfg (whose ProposalBound constraint Veil does not
have): ProcessorSet = {p1, p2} as 0..1 (f = 0), NumWaves = 2, BlockSet = {b1} as block 0,
ChooseLeader(1) = p2 (process 1), ChooseLeader(2) = p1 (process 0). -/
abbrev n2w2b1Theory : ConfiguredTheory 2 1 2 :=
  theoryOf 2 1 2 ⟨[0, 1], by decide⟩ (fun w => if w.val = 0 then 1 else 0)

abbrev configuredSorts (n nb nw : Nat) : Instantiation :=
  { proc := Fin n, procSet := OrdList (Fin n), rnd := Fin (4*nw+1), wave := Fin nw, block := Fin (nb+2),
    vertex := Vx n nb nw, vset := OrdList (Vx n nb nw), bseq := List (Fin (nb+2)), wseq := List (Fin nw) }
abbrev n4w1b1Sorts : Instantiation := configuredSorts 4 1 1
abbrev VxN4W1B1 := Vx 4 1 1
abbrev n3w1b1Sorts : Instantiation := configuredSorts 3 1 1
abbrev VxN3W1B1 := Vx 3 1 1
abbrev n2w2b1Sorts : Instantiation := configuredSorts 2 1 2
abbrev VxN2W2B1 := Vx 2 1 2

/-! ### The model's assumptions hold for every such theory -/

namespace Witness
open TLA

section Sets
variable {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]

theorem lawfulSets : @LawfulFinSet α (OrdList α) configuredFinSets := TLA.FinSet.ofLawfulTSet_lawful

theorem empty_val : (TSet.empty : OrdList α).val = [] := rfl

theorem eq_empty_iff (s : OrdList α) : s = TSet.empty ↔ s.val = [] := by
  constructor
  · rintro rfl; rfl
  · intro h; exact OrdList.ext h
end Sets

section Seqs
variable {α : Type} [Inhabited α]
theorem lawfulSeqs : LawfulTSeq α (List α) := TLA.listLawful

theorem empty_of_len (s : List α) (h : TSeq.len s = 0) : s = TSeq.empty :=
  lawfulSeqs.ext s TSeq.empty (by rw [h, lawfulSeqs.len_empty]) (fun i h1 h2 => by
    rw [h] at h2; omega)
end Seqs

section Vertices
variable {n nb nw : Nat}

theorem val_onto (m : Nat) (x : Int) (h1 : 0 ≤ x) (h2 : x ≤ (m : Int) - 1) :
    ∃ i : Fin m, (i.val : Int) = x :=
  ⟨⟨x.toNat, by omega⟩, by simp only; omega⟩

theorem vertex_fields (r : Fin (4*nw+1)) (p : Fin n) (c : Fin (nb+2)) (s w : OrdList (Vx n nb nw))
    (h : ∀ x : Vx n nb nw, TSet.contains x s = true ∨ TSet.contains x w = true →
      ((rnd (4*nw) x : Nat) : Int) < (r.val : Int)) :
    (⟨rnd (4*nw) (mk (4*nw) r.val p c s w), by have := rnd_le (4*nw) (mk (4*nw) r.val p c s w); omega⟩ :
        Fin (4*nw+1)) = r ∧
      src (4*nw) (mk (4*nw) r.val p c s w) = p ∧ blk (4*nw) (mk (4*nw) r.val p c s w) = c ∧
      strong (4*nw) (mk (4*nw) r.val p c s w) = s ∧ weak (4*nw) (mk (4*nw) r.val p c s w) = w := by
  have h' : ∀ x, x ∈ s.val ∨ x ∈ w.val → rnd (4*nw) x < r.val := by
    intro x hx
    have := h x (by rw [tmem_iff, tmem_iff]; exact hx)
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := fields (4*nw) r.val p c s w (by omega) h'
  exact ⟨Fin.ext h1, h2, h3, h4, h5⟩

theorem vertex_edges_lower (v x : Vx n nb nw)
    (h : TSet.contains x (strong (4*nw) v) = true ∨ TSet.contains x (weak (4*nw) v) = true) :
    ((rnd (4*nw) x : Nat) : Int) < ((rnd (4*nw) v : Nat) : Int) := by
  have := edges_lower (4*nw) v x (by rw [tmem_iff, tmem_iff] at h; exact h)
  omega

theorem vertexSet_def (v : Vx n nb nw) :
    fix (vsStep nb) v = true ↔
      (((rnd (4*nw) v : Nat) : Int) = 0 ∧ blk (4*nw) v = ⟨nb + 1, by omega⟩ ∧
        strong (4*nw) v = TSet.empty ∧ weak (4*nw) v = TSet.empty) ∨
      (1 ≤ ((rnd (4*nw) v : Nat) : Int) ∧ decide ((blk (4*nw) v).val < nb) = true ∧
        ∀ x : Vx n nb nw, TSet.contains x (strong (4*nw) v) = true ∨ TSet.contains x (weak (4*nw) v) = true →
          fix (vsStep nb) x = true) := by
  rw [fix_eq _ (vsStep_local nb)]
  simp only [vsStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.all_eq_true, edges, List.mem_append, eq_empty_iff, tmem_iff, Fin.ext_iff]

  constructor
  · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl ⟨by omega, h2, h3, h4⟩
    · exact Or.inr ⟨by omega, h2, fun x hx => h3 x (by tauto)⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨⟨⟨by omega, h2⟩, h3⟩, h4⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, fun x hx => h3 x (by tauto)⟩

theorem path_def (u t : Vx n nb nw) :
    fix (pathStep t) u = true ↔ u = t ∨ (((rnd (4*nw) u : Nat) : Int) ≠ 0 ∧
      ∃ x : Vx n nb nw, (TSet.contains x (weak (4*nw) u) = true ∨ TSet.contains x (strong (4*nw) u) = true) ∧
        fix (pathStep t) x = true) := by
  rw [fix_eq _ (pathStep_local t)]
  simp only [pathStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_append, tmem_iff]
  constructor
  · rintro (h | ⟨h1, x, hx, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, x, hx, h2⟩
  · rintro (h | ⟨h1, x, hx, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, x, hx, h2⟩

theorem strongPath_def (u t : Vx n nb nw) :
    fix (strongPathStep t) u = true ↔ u = t ∨ (((rnd (4*nw) u : Nat) : Int) ≠ 0 ∧
      ∃ x : Vx n nb nw, TSet.contains x (strong (4*nw) u) = true ∧ fix (strongPathStep t) x = true) := by
  rw [fix_eq _ (strongPathStep_local t)]
  simp only [strongPathStep, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    tmem_iff]
  constructor
  · rintro (h | ⟨h1, x, hx, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, x, hx, h2⟩
  · rintro (h | ⟨h1, x, hx, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, x, hx, h2⟩

end Vertices
end Witness

abbrev ConfiguredAssumptions (n nb nw : Nat) [NeZero n] [NeZero nw] (th : ConfiguredTheory n nb nw) : Prop :=
  Assumptions (ρ := ConfiguredTheory n nb nw) (Fin n) (OrdList (Fin n)) (Fin (4*nw+1)) (Fin nw) (Fin (nb+2))
    (Vx n nb nw) (OrdList (Vx n nb nw)) (List (Fin (nb+2))) (List (Fin nw)) th

theorem n4w1b1Assumptions : ConfiguredAssumptions 4 1 1 n4w1b1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   fun x h1 h2 => Witness.val_onto 5 x h1 (by simp at h2 ⊢; omega), by decide,
   by decide, fun x h1 h2 => ⟨⟨(x - 1).toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide, by decide, by decide,
   Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
   Witness.lawfulSets.card_nonneg, Witness.lawfulSets.card_empty, Witness.lawfulSets.card_insert,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.empty_of_len,
   Witness.lawfulSeqs.len_append, Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.lawfulSeqs.head_eq, Witness.lawfulSeqs.len_tail, Witness.lawfulSeqs.nth_tail,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.lawfulSeqs.len_append,
   Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.vertex_fields, fun v => eta 4 v, Witness.vertex_edges_lower, Witness.vertexSet_def,
   fun u t => Witness.path_def u t, fun u t => Witness.strongPath_def u t⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 1 1 n4w1b1Theory) :=
  ⟨n4w1b1Assumptions⟩

theorem n3w1b1Assumptions : ConfiguredAssumptions 3 1 1 n3w1b1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   fun x h1 h2 => Witness.val_onto 5 x h1 (by simp at h2 ⊢; omega), by decide,
   by decide, fun x h1 h2 => ⟨⟨(x - 1).toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide, by decide, by decide,
   Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
   Witness.lawfulSets.card_nonneg, Witness.lawfulSets.card_empty, Witness.lawfulSets.card_insert,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.empty_of_len,
   Witness.lawfulSeqs.len_append, Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.lawfulSeqs.head_eq, Witness.lawfulSeqs.len_tail, Witness.lawfulSeqs.nth_tail,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.lawfulSeqs.len_append,
   Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.vertex_fields, fun v => eta 4 v, Witness.vertex_edges_lower, Witness.vertexSet_def,
   fun u t => Witness.path_def u t, fun u t => Witness.strongPath_def u t⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 3 1 1 n3w1b1Theory) :=
  ⟨n3w1b1Assumptions⟩

theorem n2w2b1Assumptions : ConfiguredAssumptions 2 1 2 n2w2b1Theory :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   fun x h1 h2 => Witness.val_onto 9 x h1 (by simp at h2 ⊢; omega), by decide,
   by decide, fun x h1 h2 => ⟨⟨(x - 1).toNat, by simp at h2; omega⟩, by simp; omega⟩, by decide,
   by decide, by decide, by decide,
   Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
   Witness.lawfulSets.card_nonneg, Witness.lawfulSets.card_empty, Witness.lawfulSets.card_insert,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.empty_of_len,
   Witness.lawfulSeqs.len_append, Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.lawfulSeqs.head_eq, Witness.lawfulSeqs.len_tail, Witness.lawfulSeqs.nth_tail,
   Witness.lawfulSeqs.len_nonneg, Witness.lawfulSeqs.len_empty, Witness.lawfulSeqs.len_append,
   Witness.lawfulSeqs.nth_append_lt, Witness.lawfulSeqs.nth_append_last,
   Witness.vertex_fields, fun v => eta 8 v, Witness.vertex_edges_lower, Witness.vertexSet_def,
   fun u t => Witness.path_def u t, fun u t => Witness.strongPath_def u t⟩

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 1 2 n2w2b1Theory) :=
  ⟨n2w2b1Assumptions⟩

