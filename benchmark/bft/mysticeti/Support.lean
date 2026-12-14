/-! Executable support for `Mysticeti.lean`.

* Validators are `Fin n`, payloads `Fin np`, rounds `Fin (R+1)` (`rv` the value, `MaxRound = R`),
  slots `Fin S` (`sv` the value, `MaxSlot = S - 1`); `slotRound` and `leader` are instance data.
* Sets of validators and of blocks are `OrdList`s: validators through their `TSet` operations as a
  `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), blocks as Veil's `TSet` itself.
* A block is a value of the "ladder" `B n np R` (the ladder of the DAG-Rider and Bullshark
  packages, with one reference list): level 0 holds the round-0 records (creator, payload, no
  references), and level `k+1` adds the records of round `k+1`, whose references are strictly
  sorted lists of level-`k` blocks. A block is its content: equal fields are equal blocks (`eta`),
  and for references at lower rounds the reads recover the arguments (`fields`).
* `Reaches` is computed level by level below a block (`lvl`, each level a set); `decidedCommit` and
  `decidedSkip` read a table over the slots, filled from the last slot down, each entry computed
  once from the entries above it (`tblL`). Each satisfies the model's unfolding law for every
  instance size (`Witness`, `assumptionsOf`).
* No choice or quantifier over blocks enumerates the block sort: the reference choice of the two
  creation actions enumerates the subsets of the previous round's blocks of `created` (complete,
  `refsCandidates`), `AddToView` the members of `created`, and the goals quantify over members of
  `created` (the instances below). -/

namespace MystExec

section Ladder

/-- Level `k`: the blocks of round at most `k`, with their order. Level 0 holds the round-0
records (creator, payload; no references); level `k+1` adds the records of round `k+1`, whose
references are sets of level-`k` blocks. -/
def Lv (n b : Nat) : Nat → (T : Type) × Ord T
  | 0 => ⟨Fin n × Fin b, inferInstance⟩
  | k+1 =>
    letI : Ord (Lv n b k).1 := (Lv n b k).2
    ⟨(Lv n b k).1 ⊕ (Fin n × Fin b × OrdList (Lv n b k).1), Veil.sumOrd⟩

def V (n b k : Nat) : Type := (Lv n b k).1

instance instOrdV (n b k : Nat) : Ord (V n b k) := (Lv n b k).2

variable {n b : Nat}

/-- The node of a level-`k+1` block of round `k+1`: creator, payload, references. -/
abbrev Node (n b k : Nat) := Fin n × Fin b × OrdList (V n b k)

instance sumOrdV (k : Nat) : Ord (V n b k ⊕ Node n b k) := Veil.sumOrd

theorem V_succ (k : Nat) : V n b (k+1) = (V n b k ⊕ Node n b k) := rfl

def toSum {k : Nat} (x : V n b (k+1)) : V n b k ⊕ Node n b k := x
def ofSum {k : Nat} (x : V n b k ⊕ Node n b k) : V n b (k+1) := x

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

/-- The round of a level-`k` block. -/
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

def pay : (k : Nat) → V n b k → Fin b
  | 0, x => (show Fin n × Fin b from x).2
  | k+1, x => match toSum x with
    | .inl y => pay k y
    | .inr nd => nd.2.1

/-- Lift a set of level-`k` blocks to level `k+1`. -/
def upL (k : Nat) (s : OrdList (V n b k)) : OrdList (V n b (k+1)) :=
  ⟨s.val.map (fun y => ofSum (Sum.inl y)), by
    rw [List.pairwise_map]
    exact s.property.imp (fun {x y} h => (h : compare x y = .lt))⟩

/-- The level-`k` members of a set of level-`k+1` blocks. -/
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

def refs : (k : Nat) → V n b k → OrdList (V n b k)
  | 0, _ => OrdList.empty
  | k+1, x => match toSum x with
    | .inl y => upL k (refs k y)
    | .inr nd => upL k nd.2.2

/-- The record {round |-> r, creator |-> p, payload |-> c, refs |-> s} at level `k`, for `r <= k`
and references of lower rounds; other arguments give some block. -/
def mk : (k : Nat) → Nat → Fin n → Fin b → OrdList (V n b k) → V n b k
  | 0, _, p, c, _ => (show V n b 0 from (p, c))
  | k+1, r, p, c, s =>
    if r = k+1 then ofSum (.inr (p, c, downL k s))
    else ofSum (.inl (mk k r p c (downL k s)))

/-! ### Laws -/

section Unfold
variable {k : Nat} (y : V n b k) (nd : Node n b k)
theorem rnd_inl : rnd (k+1) (ofSum (.inl y)) = rnd k y := rfl
theorem rnd_inr : rnd (k+1) (ofSum (.inr nd)) = k+1 := rfl
theorem src_inl : src (k+1) (ofSum (.inl y)) = src k y := rfl
theorem src_inr : src (k+1) (ofSum (.inr nd)) = nd.1 := rfl
theorem pay_inl : pay (k+1) (ofSum (.inl y)) = pay k y := rfl
theorem pay_inr : pay (k+1) (ofSum (.inr nd)) = nd.2.1 := rfl
theorem refs_inl : refs (k+1) (ofSum (.inl y)) = upL k (refs k y) := rfl
theorem refs_inr : refs (k+1) (ofSum (.inr nd)) = upL k nd.2.2 := rfl
theorem mk_succ (r : Nat) (p : Fin n) (c : Fin b) (s : OrdList (V n b (k+1))) :
    mk (k+1) r p c s = if r = k+1 then ofSum (.inr (p, c, downL k s))
      else ofSum (.inl (mk k r p c (downL k s))) := rfl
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

/-- A block is the record of its fields. -/
theorem eta : ∀ (k : Nat) (v : V n b k), mk k (rnd k v) (src k v) (pay k v) (refs k v) = v
  | 0, _ => rfl
  | k+1, v => by
    rw [← ofSum_toSum v]
    cases toSum v with
    | inl y =>
      have hr := rnd_le k y
      rw [rnd_inl, src_inl, pay_inl, refs_inl, mk_succ, if_neg (by omega), down_up, eta k y]
    | inr nd =>
      obtain ⟨p, c, s⟩ := nd
      rw [rnd_inr, src_inr, pay_inr, refs_inr, mk_succ, if_pos rfl, down_up]

/-- The references of a block are at lower rounds. -/
theorem refs_lower : ∀ (k : Nat) (v x : V n b k), x ∈ (refs k v).val → rnd k x < rnd k v
  | 0, _, _, h => by simp [refs, OrdList.empty] at h
  | k+1, v, x, h => by
    rw [← ofSum_toSum v] at h ⊢
    generalize toSum v = t at h ⊢
    cases t with
    | inl y =>
      rw [refs_inl] at h
      rw [rnd_inl]
      obtain ⟨z, hz, rfl⟩ := (mem_up k _ x).mp h
      rw [rnd_inl]
      exact refs_lower k y z hz
    | inr nd =>
      rw [refs_inr] at h
      rw [rnd_inr]
      obtain ⟨z, _, rfl⟩ := (mem_up k _ x).mp h
      rw [rnd_inl]
      have := rnd_le k z
      omega

/-- For references at lower rounds, the reads recover the arguments. -/
theorem fields : ∀ (k r : Nat) (p : Fin n) (c : Fin b) (s : OrdList (V n b k)), r ≤ k →
    (∀ x, x ∈ s.val → rnd k x < r) →
    rnd k (mk k r p c s) = r ∧ src k (mk k r p c s) = p ∧ pay k (mk k r p c s) = c ∧
      refs k (mk k r p c s) = s
  | 0, r, p, c, s, hr, h => by
    have hs : s = OrdList.empty := by
      apply OrdList.ext
      cases hl : s.val with
      | nil => rfl
      | cons x _ => have := h x (by rw [hl]; simp); omega
    subst hs
    exact ⟨by simp [rnd]; omega, rfl, rfl, rfl⟩
  | k+1, r, p, c, s, hr, h => by
    have hleft : ∀ x, x ∈ s.val → (toSum x).isLeft := by
      intro x hx
      have := h x hx
      cases hx' : toSum x with
      | inl _ => rfl
      | inr nd =>
        have h2 : rnd (k+1) x = k+1 := by rw [← ofSum_toSum x, hx', rnd_inr]
        omega
    have hs := up_down k s hleft
    by_cases hrk : r = k+1
    · subst hrk
      rw [mk_succ, if_pos rfl, rnd_inr, src_inr, pay_inr, refs_inr]
      exact ⟨rfl, rfl, rfl, hs⟩
    · have hr' : r ≤ k := by omega
      have h' : ∀ y, y ∈ (downL k s).val → rnd k y < r := by
        intro y hy
        rw [mem_down] at hy
        have := h _ hy
        rwa [rnd_inl] at this
      obtain ⟨h1, h2, h3, h4⟩ := fields k r p c (downL k s) hr' h'
      rw [mk_succ, if_neg hrk, rnd_inl, src_inl, pay_inl, refs_inl]
      exact ⟨h1, h2, h3, by rw [h4, hs]⟩

end Ladder


/-! ### Sets -/

section Sets
variable {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]

theorem tmem_iff (x : α) (s : OrdList α) : TSet.contains x s = true ↔ x ∈ s.val :=
  OrdList.sortedContains_iff x s.val s.property

/-- The set of the members of a list. -/
def ofL (l : List α) : OrdList α := l.foldr TSet.insert TSet.empty

theorem contains_ofL (l : List α) (x : α) : TSet.contains x (ofL l) = true ↔ x ∈ l := by
  induction l with
  | nil => simp [ofL, TSet.empty_contains]
  | cons a t ih =>
    show TSet.contains x (TSet.insert a (ofL t)) = true ↔ x ∈ a :: t
    by_cases h : x = a
    · subst h; simp [TSet.contains_insert_self]
    · rw [TSet.contains_insert_other x a _ h, ih]; simp [h]

end Sets

/-! ### The rule, executably -/

section Rule
variable {n np R S : Nat}
/-- The instance data the rule reads: `quorumCard` (as `N - f`), `slotRound` and `leader`. -/
structure Cfg (n R S : Nat) where
  Nf : Int
  slotRound : Fin S → Fin (R+1)
  leader : Fin S → Fin n

variable (cf : Cfg n R S)

instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

abbrev Bk (n np R : Nat) := V n np R

/-- `creatorsOf blk s = s.image creator`. -/
def creatorsE (s : OrdList (Bk n np R)) : OrdList (Fin n) := ofL (s.val.map (src R))

/-- `carriedVotes U (IsVote U) C L`: the references of `C` that reference `L`. -/
def votesE (c l : Bk n np R) : OrdList (Bk n np R) :=
  ofL ((refs R c).val.filter (fun x => TSet.contains l (refs R x)))

/-- `CarriesVotes U (IsVote U) quorumCard C L`. -/
def certifiesE (c l : Bk n np R) : Bool := decide (cf.Nf ≤ TLA.FinSet.card (creatorsE (votesE c l)))

/-- `certificatesAt U (IsVote U) quorumCard L (r + 2)`. -/
def certificatesE (u : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) : OrdList (Bk n np R) :=
  ofL (u.val.filter (fun c => decide (rnd R c = r.val + 2) && certifiesE cf c l))

/-- `IsLeaderBlock U k L`. -/
def isLeaderE (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Bool :=
  TSet.contains l u && decide (rnd R l = (cf.slotRound k).val) && decide (src R l = cf.leader k)

/-- `slotBlamers U k`. -/
def slotBlamersE (u : OrdList (Bk n np R)) (k : Fin S) : OrdList (Bk n np R) :=
  ofL (u.val.filter (fun q => decide (rnd R q = (cf.slotRound k).val + 1) &&
    (refs R q).val.all (fun j => !(isLeaderE cf u k j))))

/-- The blocks `i` reference steps below `a`, level by level (each level a set, so a block shared
by several paths is visited once). -/
def lvl (a : Bk n np R) : Nat → OrdList (Bk n np R)
  | 0 => ofL [a]
  | i+1 => ofL ((lvl a i).val.flatMap (fun x => (refs R x).val))

/-- `Reaches a t`: `t` is on some level of `a` (levels below `rnd a` are empty). -/
def reachesE (a t : Bk n np R) : Bool :=
  (List.range (rnd R a + 1)).any (fun i => TSet.contains t (lvl a i))

/-- `CertifiedIn U A L r`. -/
def certifiedInE (u : OrdList (Bk n np R)) (a l : Bk n np R) (r : Fin (R+1)) : Bool :=
  (certificatesE cf u l r).val.any (fun c => reachesE a c)

/-- `DirectCommitIn U V L r`. -/
def directCommitE (u v : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) : Bool :=
  decide (cf.Nf ≤ TLA.FinSet.card (creatorsE (TSet.intersection (certificatesE cf u l r) v)))

/-- `DirectSkipSlotIn U V k`. -/
def directSkipE (u v : OrdList (Bk n np R)) (k : Fin S) : Bool :=
  decide (cf.Nf ≤ TLA.FinSet.card (creatorsE (TSet.intersection (slotBlamersE cf u k) v)))

/-- `EligibleAt 2 k j`. -/
def eligibleE (k j : Fin S) : Bool := decide ((cf.slotRound k).val + 2 < (cf.slotRound j).val)

/-- Slot `j` may anchor slot `k` given the verdicts `hi` of the slots above `k`: `k < j`, `j` is
eligible, and every eligible slot strictly between is skipped. -/
def anchorOk (hi : Fin S → List (Bk n np R) × Bool) (k j : Fin S) : Bool :=
  decide (k.val < j.val) && eligibleE cf k j &&
    (List.finRange S).all (fun m => !(decide (k.val < m.val) && decide (m.val < j.val) &&
      eligibleE cf k m) || (hi m).2)

/-- The anchors of slot `k`: the pairs `(j, A)` with `j` an admissible anchor slot and `A` committed
at `j`. -/
def anchorsE (hi : Fin S → List (Bk n np R) × Bool) (k : Fin S) : List (Fin S × Bk n np R) :=
  ((List.finRange S).filter (fun j => anchorOk cf hi k j)).flatMap
    (fun j => (hi j).1.map (fun a => (j, a)))

/-- One slot's verdicts from the verdicts `hi` of the slots above it: the committed blocks (the
directCommit and indirectCommit constructors) and whether it is skipped (directSkip and
indirectSkip). -/
def stepE (u v : OrdList (Bk n np R)) (k : Fin S) (hi : Fin S → List (Bk n np R) × Bool) :
    List (Bk n np R) × Bool :=
  let anc := anchorsE cf hi k
  (u.val.filter (fun l => isLeaderE cf u k l &&
      (directCommitE cf u v l (cf.slotRound k) ||
        anc.any (fun ja => certifiedInE cf u ja.2 l (cf.slotRound k)))),
   directSkipE cf u v k ||
     anc.any (fun ja =>
       u.val.all (fun l => !(isLeaderE cf u k l) ||
         !(certifiedInE cf u ja.2 l (cf.slotRound k)))))

/-- The verdicts of the last `c` slots (indices `S - c ..< S`), first the lowest, each entry
computed once from the entries above it. -/
def tblL (u v : OrdList (Bk n np R)) : Nat → List (List (Bk n np R) × Bool)
  | 0 => []
  | c+1 =>
    let t := tblL u v c
    (if h : S - (c+1) < S then
      stepE cf u v ⟨S - (c+1), h⟩ (fun j => t.getD (j.val - (S - c)) ([], false))
     else ([], false)) :: t

/-- The entry of slot index `i` in the table of the last `c` slots. -/
def tbl (u v : OrdList (Bk n np R)) (c i : Nat) : List (Bk n np R) × Bool :=
  (tblL cf u v c).getD (i - (S - c)) ([], false)

/-- The verdicts of slot `k` from the views `U.ids = u` and `V.ids = v`. -/
def entry (u v : OrdList (Bk n np R)) (k : Fin S) : List (Bk n np R) × Bool :=
  tbl cf u v S k.val

def decidedCommitE (u v : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Bool :=
  decide (l ∈ (entry cf u v k).1)

def decidedSkipE (u v : OrdList (Bk n np R)) (k : Fin S) : Bool :=
  (entry cf u v k).2

/-! #### The table satisfies the one-unfolding laws -/

theorem tbl_succ (u v : OrdList (Bk n np R)) (c i : Nat) (hc : c + 1 ≤ S) (hi : S - (c+1) ≤ i) :
    tbl cf u v (c+1) i = if i = S - (c+1) then
      stepE cf u v ⟨S - (c+1), by omega⟩ (fun j => tbl cf u v c j.val) else tbl cf u v c i := by
  unfold tbl
  by_cases h : i = S - (c+1)
  · subst h
    rw [if_pos rfl, Nat.sub_self]
    simp only [tblL, dif_pos (show S - (c+1) < S by omega), List.getD_cons_zero]
  · rw [if_neg h, show i - (S - (c+1)) = (i - (S - c)) + 1 by omega]
    simp only [tblL, List.getD_cons_succ]

theorem tbl_stable (u v : OrdList (Bk n np R)) (c i : Nat) (hi : S - c ≤ i) :
    ∀ d, c + d ≤ S → tbl cf u v (c + d) i = tbl cf u v c i
  | 0, _ => rfl
  | d+1, h => by
    show tbl cf u v (c + d + 1) i = _
    rw [tbl_succ cf u v (c + d) i (by omega) (by omega), if_neg (by omega)]
    exact tbl_stable u v c i hi d (by omega)

theorem tbl_new (u v : OrdList (Bk n np R)) (c : Nat) (hc : c + 1 ≤ S) (h : S - (c+1) < S) :
    tbl cf u v (c+1) (S - (c+1)) =
      stepE cf u v ⟨S - (c+1), h⟩ (fun j => tbl cf u v c j.val) := by
  rw [tbl_succ cf u v c (S - (c+1)) hc (Nat.le_refl _), if_pos rfl]

theorem anchorOk_congr (hi hi' : Fin S → List (Bk n np R) × Bool) (k j : Fin S)
    (h : ∀ m : Fin S, k.val < m.val → hi m = hi' m) :
    anchorOk cf hi k j = anchorOk cf hi' k j := by
  unfold anchorOk
  congr 1
  apply List.all_congr rfl
  intro m
  by_cases hm : k.val < m.val
  · rw [h m hm]
  · simp [hm]

theorem anchorsE_congr (hi hi' : Fin S → List (Bk n np R) × Bool) (k : Fin S)
    (h : ∀ m : Fin S, k.val < m.val → hi m = hi' m) :
    anchorsE cf hi k = anchorsE cf hi' k := by
  unfold anchorsE
  have hf : (List.finRange S).filter (fun j => anchorOk cf hi k j) =
      (List.finRange S).filter (fun j => anchorOk cf hi' k j) :=
    List.filter_congr (fun j _ => anchorOk_congr cf hi hi' k j h)
  rw [hf]
  apply List.flatMap_congr
  intro j hj
  have hj' := (List.mem_filter.mp hj).2
  unfold anchorOk at hj'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
  rw [h j hj'.1.1]

theorem stepE_congr (u v : OrdList (Bk n np R)) (k : Fin S) (hi hi' : Fin S → List (Bk n np R) × Bool)
    (h : ∀ m : Fin S, k.val < m.val → hi m = hi' m) :
    stepE cf u v k hi = stepE cf u v k hi' := by
  unfold stepE
  rw [anchorsE_congr cf hi hi' k h]

/-- Every slot's entry is one step from the entries above it. -/
theorem entry_eq (u v : OrdList (Bk n np R)) (k : Fin S) :
    entry cf u v k =
      stepE cf u v k (fun j => entry cf u v j) := by
  have hk := k.isLt
  obtain ⟨c, hc⟩ : ∃ c, S - (c+1) = k.val ∧ c + 1 ≤ S := ⟨S - k.val - 1, by omega, by omega⟩
  unfold entry
  have h1 : tbl cf u v S k.val = tbl cf u v (c+1) k.val := by
    have := tbl_stable cf u v (c+1) k.val (by omega) (S - (c+1)) (by omega)
    rwa [show c + 1 + (S - (c+1)) = S by omega] at this
  rw [h1]
  have hk' : S - (c+1) < S := by omega
  have h2 := tbl_new cf u v c hc.2 hk'
  have hfin : (⟨S - (c+1), hk'⟩ : Fin S) = k := Fin.ext hc.1
  rw [← hc.1, h2, hfin]
  apply stepE_congr
  intro m hm
  have := tbl_stable cf u v c m.val (by omega) (S - c) (by omega)
  rw [show c + (S - c) = S by omega] at this
  exact this.symm

end Rule

end MystExec


open MystExec

/-! ### Quantifiers and choices over sets of blocks -/

section Members
variable {α κ : Type} [TSet α κ] [DecidableEq α]

theorem mem_iff_toList (a : α) (k : κ) : a ∈ k ↔ a ∈ TSet.toList k := TSet.toList_contains_iff a k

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

/-- `let a :| a \in k /\ P(a)` (AddToView): the stored members with `P`. -/
instance (priority := high + 300) tsetMemberAndCandidates (k : κ) (P : α → Prop) [DecidablePred P] :
    MultiExtractor.Candidates (fun a : α => a ∈ k ∧ P a) where
  find _ := (TSet.toList k).filter fun a => decide (P a)
  find_iff a := by simp only [List.mem_filter, decide_eq_true_eq, mem_iff_toList]

end Members

/-- The set of the members of a list, in any `TSet`. -/
def ofT {α κ : Type} [TSet α κ] (l : List α) : κ := l.foldr TSet.insert TSet.empty

theorem contains_ofT {α κ : Type} [TSet α κ] [DecidableEq α] (l : List α) (x : α) :
    TSet.contains x (ofT (κ := κ) l) = true ↔ x ∈ l := by
  induction l with
  | nil => simp [ofT, TSet.empty_contains]
  | cons a t ih =>
    show TSet.contains x (TSet.insert a (ofT t)) = true ↔ x ∈ a :: t
    by_cases h : x = a
    · subst h; simp [TSet.contains_insert_self]
    · rw [TSet.contains_insert_other x a _ h, ih]; simp [h]

/-- `let refs :| (\A x \in refs : x \in u) /\ (\A x \in refs : g(x) + 1 = t) /\ Q(refs)` (the
reference choice of the creation actions): the subsets of the members `x` of `u` with
`g(x) + 1 = t` that satisfy `Q`. Complete: a solution's members are such members of `u`, so it is
one of their subsets (`TSet.subsets_iff`). -/
instance (priority := high + 400) refsCandidates {α κ : Type} [TSet α κ] [DecidableEq α]
    (u : κ) (g : α → Int) (t : Int) (Q : κ → Prop) [DecidablePred Q] :
    MultiExtractor.Candidates (fun s : κ => (∀ x : α, x ∈ s → x ∈ u) ∧
      (∀ x : α, x ∈ s → g x + 1 = t) ∧ Q s) where
  find _ := (TSet.subsets (ofT (κ := κ) ((TSet.toList u).filter fun x => decide (g x + 1 = t)))).filter
    fun s => decide ((∀ x : α, x ∈ s → x ∈ u) ∧ (∀ x : α, x ∈ s → g x + 1 = t) ∧ Q s)
  find_iff s := by
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [TSet.subsets_iff]
      intro x hx
      rw [contains_ofT, List.mem_filter, decide_eq_true_eq, ← mem_iff_toList]
      exact ⟨h.1 x hx, h.2.1 x hx⟩

/-! ### The theory -/

abbrev ConfiguredTheory (n np R S : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin (R+1)) (Fin S) (Fin np) (Bk n np R) (OrdList (Bk n np R))

instance {n np k : Nat} [NeZero n] [NeZero np] : Inhabited (V n np k) :=
  ⟨mk k 0 0 0 OrdList.empty⟩

/-- `n` validators (`allNodes` all of them), `np` payloads, rounds `0..R`, slots `0..S-1`, the
fault bound `f`, the Byzantine set `byz`, and the schedule `slotRound`, `leader`. -/
abbrev theoryOf (n np R S f : Nat) (allNodes byz : OrdList (Fin n))
    (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n) : ConfiguredTheory n np R S :=
  let cf : Cfg n R S := ⟨(n : Int) - f, slotRound, leader⟩
  { N := n, AllNodes := allNodes, nodeUnion := TSet.union, f := f, byz := byz, MaxRound := R, MaxSlot := (S : Int) - 1,
    rv := fun r => (r.val : Int), sv := fun k => (k.val : Int), slotRound := slotRound,
    leader := leader, mkB := fun r v s p => mk R r.val v p s,
    bRound := fun b => ⟨rnd R b, by have := rnd_le R b; omega⟩,
    bCreator := src R, bRefs := refs R, bPayload := pay R,
    creatorsOf := creatorsE, votesIn := votesE, certificates := certificatesE cf,
    slotBlamers := slotBlamersE cf, Reaches := reachesE,
    decidedCommit := decidedCommitE cf, decidedSkip := decidedSkipE cf }

/-- The schedule `Slots.uniformSingle 1 elect`: slot `k` at round `k` (`S = R + 1`). -/
abbrev pipelined (R : Nat) : Fin (R+1) → Fin (R+1) := fun k => k

/-- `n` validators `0..n-1`. -/
def allOf (n : Nat) : OrdList (Fin n) := ofL (List.finRange n)

abbrev configuredSorts (n np R S : Nat) : Instantiation :=
  { node := Fin n, nset := OrdList (Fin n), rnd := Fin (R+1), slot := Fin S, payload := Fin np,
    block := Bk n np R, bset := OrdList (Bk n np R) }

/-- The closing instance: `n = 2`, `f = 0`, no Byzantine validator, one payload, rounds `0..2`,
slot `k` at round `k` led by `k mod 2`. -/
abbrev n2r2Theory : ConfiguredTheory 2 1 2 3 :=
  theoryOf 2 1 2 3 0 (allOf 2) (ofL []) (pipelined 2) (fun k => ⟨k.val % 2, by omega⟩)
abbrev n2r2Sorts : Instantiation := configuredSorts 2 1 2 3
abbrev BkN2R2 := Bk 2 1 2

/-- The validation instance: `n = 4`, `f = 1`, validator 3 Byzantine, one payload, round 0 only
(one slot, led by validator 0). Every action fires and the search closes. -/
abbrev n4r0Theory : ConfiguredTheory 4 1 0 1 :=
  theoryOf 4 1 0 1 1 (allOf 4) (ofL [3]) (pipelined 0) (fun _ => 0)
abbrev n4r0Sorts : Instantiation := configuredSorts 4 1 0 1
abbrev BkN4R0 := Bk 4 1 0

/-- `n = 2`, `f = 0`, one payload, rounds `0..3`, slot `k` at round `k` led by `k mod 2`. -/
abbrev n2r3Theory : ConfiguredTheory 2 1 3 4 :=
  theoryOf 2 1 3 4 0 (allOf 2) (ofL []) (pipelined 3) (fun k => ⟨k.val % 2, by omega⟩)
abbrev n2r3Sorts : Instantiation := configuredSorts 2 1 3 4
abbrev BkN2R3 := Bk 2 1 3

/-- `n = 4`, `f = 1`, validator 3 Byzantine, one payload, rounds `0..3`, slot `k` at round `k`
led by `k mod 4`. -/
abbrev n4r3Theory : ConfiguredTheory 4 1 3 4 :=
  theoryOf 4 1 3 4 1 (allOf 4) (ofL [3]) (pipelined 3) (fun k => ⟨k.val % 4, by omega⟩)
abbrev n4r3Sorts : Instantiation := configuredSorts 4 1 3 4
abbrev BkN4R3 := Bk 4 1 3

/-! ### The model's assumptions hold for every such theory -/

namespace Witness
open TLA

section Generic
variable {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α]

theorem lawfulSets : @LawfulFinSet α (OrdList α) configuredFinSets := TLA.FinSet.ofLawfulTSet_lawful

theorem nset_mem_union (x : α) (a b : OrdList α) :
    FinSet.mem x (TSet.union a b) = true ↔ FinSet.mem x a = true ∨ FinSet.mem x b = true := by
  change TSet.contains x (TSet.union a b) = true ↔
    TSet.contains x a = true ∨ TSet.contains x b = true
  rw [TSet.contains_union, Bool.or_eq_true]

theorem nset_card_zero (s : OrdList α) :
    FinSet.card s = 0 ↔ ∀ x : α, ¬ FinSet.mem x s = true := by
  change (TSet.count s : Int) = 0 ↔ ∀ x : α, TSet.contains x s ≠ true
  simpa using LawfulTSet.count_eq_zero s

theorem nset_card_subset (a b : OrdList α)
    (h : ∀ x : α, FinSet.mem x a = true → FinSet.mem x b = true) :
    FinSet.card a ≤ FinSet.card b := by
  change (TSet.count a : Int) ≤ (TSet.count b : Int)
  exact_mod_cast LawfulTSet.count_le_of_subset a b h

theorem nset_card_union_inter (a b : OrdList α) :
    FinSet.card (TSet.union a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b := by
  change (TSet.count (TSet.union a b) : Int) + (TSet.count (TSet.intersection a b) : Int) =
    (TSet.count a : Int) + (TSet.count b : Int)
  exact_mod_cast LawfulTSet.count_union_add_count_intersection a b

theorem bset_ext (a b : OrdList α) (h : ∀ x : α, x ∈ a ↔ x ∈ b) : a = b :=
  LawfulTSet.ext a b (fun x => by
    have := h x
    simp only [Membership.mem] at this
    cases ha : TSet.contains x a <;> cases hb : TSet.contains x b <;> simp_all)

theorem bset_mem_empty (x : α) : ¬ x ∈ (TSet.empty : OrdList α) := by
  simp [Membership.mem, TSet.empty_contains]

theorem bset_mem_insert (x y : α) (s : OrdList α) : x ∈ TSet.insert y s ↔ x = y ∨ x ∈ s := by
  simp only [Membership.mem]
  by_cases h : x = y
  · subst h; simp [TSet.contains_insert_self]
  · simp [TSet.contains_insert_other x y s h, h]

theorem bset_mem_intersection (x : α) (s t : OrdList α) :
    x ∈ TSet.intersection s t ↔ x ∈ s ∧ x ∈ t := by
  simp [Membership.mem, LawfulTSet.intersection_contains]

theorem mem_val (x : α) (s : OrdList α) : x ∈ s ↔ x ∈ s.val := tmem_iff x s

end Generic

section Rule
variable {n np R S : Nat} (cf : Cfg n R S)

theorem creatorsOf_def (s : OrdList (Bk n np R)) (v : Fin n) :
    FinSet.mem v (creatorsE s) = true ↔ ∃ b : Bk n np R, b ∈ s ∧ src R b = v := by
  show TSet.contains v (creatorsE s) = true ↔ _
  rw [creatorsE, contains_ofL, List.mem_map]
  simp only [mem_val]

theorem votesIn_def (c l x : Bk n np R) : x ∈ votesE c l ↔ x ∈ refs R c ∧ l ∈ refs R x := by
  rw [mem_val, votesE, ← tmem_iff, contains_ofL, List.mem_filter, ← tmem_iff]
  rfl

theorem certificates_def (u : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) (c : Bk n np R) :
    c ∈ certificatesE cf u l r ↔ c ∈ u ∧ ((rnd R c : Nat) : Int) = (r.val : Int) + 2 ∧
      cf.Nf ≤ FinSet.card (creatorsE (votesE c l)) := by
  rw [mem_val, certificatesE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [certifiesE, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩

theorem isLeaderE_iff (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) :
    isLeaderE cf u k l = true ↔ l ∈ u ∧ (⟨rnd R l, by have := rnd_le R l; omega⟩ : Fin (R+1)) =
      cf.slotRound k ∧ src R l = cf.leader k := by
  simp only [isLeaderE, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem slotBlamers_def (u : OrdList (Bk n np R)) (k : Fin S) (q : Bk n np R) :
    q ∈ slotBlamersE cf u k ↔ q ∈ u ∧ ((rnd R q : Nat) : Int) = ((cf.slotRound k).val : Int) + 1 ∧
      ∀ j : Bk n np R, j ∈ refs R q →
        ¬ (j ∈ u ∧ (⟨rnd R j, by have := rnd_le R j; omega⟩ : Fin (R+1)) = cf.slotRound k ∧
          src R j = cf.leader k) := by
  rw [mem_val, slotBlamersE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← mem_val]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by omega, fun j hj hl => ?_⟩
    have := h3 j hj
    rw [← isLeaderE_iff] at hl
    simp_all
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by omega, fun j hj => ?_⟩
    have := h3 j hj
    rw [← isLeaderE_iff] at this
    simpa using this

theorem mem_lvl_zero (a t : Bk n np R) : t ∈ (lvl a 0).val ↔ t = a := by
  rw [lvl, ← tmem_iff, contains_ofL]; simp

theorem mem_lvl_step (a t : Bk n np R) (i : Nat) :
    t ∈ (lvl a (i+1)).val ↔ ∃ y ∈ (lvl a i).val, t ∈ (refs R y).val := by
  rw [lvl, ← tmem_iff, contains_ofL, List.mem_flatMap]

/-- One level down from `a` is one level down from a reference of `a`. -/
theorem mem_lvl_succ (a t : Bk n np R) : ∀ i : Nat,
    t ∈ (lvl a (i+1)).val ↔ ∃ x ∈ (refs R a).val, t ∈ (lvl x i).val
  | 0 => by
    rw [mem_lvl_step]
    simp only [mem_lvl_zero]
    constructor
    · rintro ⟨y, rfl, h⟩; exact ⟨t, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨a, rfl, hx⟩
  | i+1 => by
    rw [mem_lvl_step]
    constructor
    · rintro ⟨y, hy, ht⟩
      obtain ⟨x, hx, hy'⟩ := (mem_lvl_succ a y i).mp hy
      exact ⟨x, hx, (mem_lvl_step x t i).mpr ⟨y, hy', ht⟩⟩
    · rintro ⟨x, hx, ht⟩
      obtain ⟨y, hy, ht'⟩ := (mem_lvl_step x t i).mp ht
      exact ⟨y, (mem_lvl_succ a y i).mpr ⟨x, hx, hy⟩, ht'⟩

theorem rnd_of_mem_lvl (a : Bk n np R) : ∀ (i : Nat) (t : Bk n np R),
    t ∈ (lvl a i).val → rnd R t + i ≤ rnd R a
  | 0, t, h => by rw [mem_lvl_zero] at h; subst h; omega
  | i+1, t, h => by
    obtain ⟨y, hy, ht⟩ := (mem_lvl_step a t i).mp h
    have := rnd_of_mem_lvl a i y hy
    have := refs_lower R y t ht
    omega

theorem Reaches_def (a t : Bk n np R) :
    reachesE a t = true ↔ a = t ∨ ∃ x : Bk n np R, x ∈ refs R a ∧ reachesE x t = true := by
  simp only [reachesE, List.any_eq_true, List.mem_range, tmem_iff, mem_val]
  constructor
  · rintro ⟨i, hi, ht⟩
    cases i with
    | zero => left; exact ((mem_lvl_zero a t).mp ht).symm
    | succ j =>
      right
      obtain ⟨x, hx, ht'⟩ := (mem_lvl_succ a t j).mp ht
      have := rnd_of_mem_lvl x j t ht'
      exact ⟨x, hx, j, by omega, ht'⟩
  · rintro (rfl | ⟨x, hx, j, hj, ht⟩)
    · exact ⟨0, by omega, (mem_lvl_zero a a).mpr rfl⟩
    · have := refs_lower R a x hx
      exact ⟨j + 1, by omega, (mem_lvl_succ a t j).mpr ⟨x, hx, ht⟩⟩

theorem certifiedIn_iff (u : OrdList (Bk n np R)) (a l : Bk n np R) (r : Fin (R+1)) :
    certifiedInE cf u a l r = true ↔ ∃ c : Bk n np R, c ∈ certificatesE cf u l r ∧ reachesE a c = true := by
  simp only [certifiedInE, List.any_eq_true, mem_val]

theorem mem_anchors (hi : Fin S → List (Bk n np R) × Bool) (k j : Fin S) (a : Bk n np R) :
    (j, a) ∈ anchorsE cf hi k ↔ k.val < j.val ∧ eligibleE cf k j = true ∧
      (∀ m : Fin S, k.val < m.val → m.val < j.val → eligibleE cf k m = true → (hi m).2 = true) ∧
      a ∈ (hi j).1 := by
  simp only [anchorsE, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    List.mem_map, Prod.mk.injEq, anchorOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨j', ⟨⟨h1, h2⟩, h3⟩, a', ha', rfl, rfl⟩
    refine ⟨h1, h2, fun m hm1 hm2 hm3 => ?_, ha'⟩
    rcases h3 m trivial with h | h
    · simp_all
    · exact h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨j, ⟨⟨h1, h2⟩, fun m _ => ?_⟩, a, h4, rfl, rfl⟩
    by_cases hm : k.val < m.val ∧ m.val < j.val ∧ eligibleE cf k m = true
    · exact Or.inr (h3 m hm.1 hm.2.1 hm.2.2)
    · left
      cases h5 : eligibleE cf k m <;> simp_all

theorem any_anchors (hi : Fin S → List (Bk n np R) × Bool) (k : Fin S)
    (P : Fin S × Bk n np R → Bool) :
    (anchorsE cf hi k).any P = true ↔ ∃ j a, (j, a) ∈ anchorsE cf hi k ∧ P (j, a) = true := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨j, a⟩, h1, h2⟩; exact ⟨j, a, h1, h2⟩
  · rintro ⟨j, a, h1, h2⟩; exact ⟨(j, a), h1, h2⟩

/-- `IsLeaderBlock U k L` on the ladder. -/
abbrev IsLeader (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Prop :=
  l ∈ u ∧ (⟨rnd R l, by have := rnd_le R l; omega⟩ : Fin (R+1)) = cf.slotRound k ∧
    src R l = cf.leader k

theorem decidedCommit_def (u v : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) :
    decidedCommitE cf u v k l = true ↔
      (IsLeader cf u k l ∧
        cf.Nf ≤ FinSet.card (creatorsE (TSet.intersection (certificatesE cf u l (cf.slotRound k)) v))) ∨
      (∃ (j : Fin S) (a : Bk n np R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        IsLeader cf u k l ∧
        ∃ c : Bk n np R, c ∈ certificatesE cf u l (cf.slotRound k) ∧ reachesE a c = true) := by
  simp only [decidedCommitE, decidedSkipE, decide_eq_true_eq]
  rw [entry_eq]
  simp only [stepE, List.mem_filter, ← mem_val, Bool.and_eq_true, Bool.or_eq_true,
    isLeaderE_iff, directCommitE, decide_eq_true_eq, any_anchors, mem_anchors, certifiedIn_iff,
    eligibleE]
  constructor
  · rintro ⟨-, hL, hdc | ⟨j, a, ⟨h1, h2, h3, h4⟩, h5⟩⟩
    · exact Or.inl ⟨hL, hdc⟩
    · exact Or.inr ⟨j, a, by omega, by omega, h4,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), hL, h5⟩
  · rintro (⟨hL, hdc⟩ | ⟨j, a, h1, h2, h4, h3, hL, h5⟩)
    · exact ⟨hL.1, hL, Or.inl hdc⟩
    · exact ⟨hL.1, hL, Or.inr ⟨j, a, ⟨by omega, by omega,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), h4⟩, h5⟩⟩

theorem decidedSkip_def (u v : OrdList (Bk n np R)) (k : Fin S) :
    decidedSkipE cf u v k = true ↔
      cf.Nf ≤ FinSet.card (creatorsE (TSet.intersection (slotBlamersE cf u k) v)) ∨
      (∃ (j : Fin S) (a : Bk n np R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        ∀ l : Bk n np R, IsLeader cf u k l →
          ¬ ∃ c : Bk n np R, c ∈ certificatesE cf u l (cf.slotRound k) ∧ reachesE a c = true) := by
  simp only [decidedCommitE, decidedSkipE, decide_eq_true_eq]
  rw [entry_eq]
  simp only [stepE, Bool.or_eq_true, directSkipE, decide_eq_true_eq, any_anchors, mem_anchors,
    eligibleE, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, ← mem_val]
  constructor
  · rintro (hds | ⟨j, a, ⟨h1, h2, h3, h4⟩, h5⟩)
    · exact Or.inl hds
    · refine Or.inr ⟨j, a, by omega, by omega, h4,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), fun l hL hci => ?_⟩
      have hL' := (isLeaderE_iff cf u k l).mpr hL
      have hci' := (certifiedIn_iff cf u a l (cf.slotRound k)).mpr hci
      rcases h5 l hL.1 with h | h <;> simp_all
  · rintro (hds | ⟨j, a, h1, h2, h4, h3, h5⟩)
    · exact Or.inl hds
    · refine Or.inr ⟨j, a, ⟨by omega, by omega,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), h4⟩, fun l hl => ?_⟩
      by_cases hL : isLeaderE cf u k l = true
      · right
        have := h5 l ((isLeaderE_iff cf u k l).mp hL)
        rw [← certifiedIn_iff] at this
        simpa using this
      · left; simpa using hL

end Rule
end Witness

abbrev ConfiguredAssumptions (n np R S : Nat) [NeZero n] [NeZero np] [NeZero S]
    (th : ConfiguredTheory n np R S) : Prop :=
  Assumptions (ρ := ConfiguredTheory n np R S) (Fin n) (OrdList (Fin n)) (Fin (R+1)) (Fin S) (Fin np)
    (Bk n np R) (OrdList (Bk n np R)) th

/-- The model's assumptions hold for `theoryOf`, for every size, given the instance's own facts:
the validator set, the fault bounds and the schedule's `mono` and `keyed`. -/
theorem assumptionsOf (n np R S f : Nat) [NeZero n] [NeZero np] [NeZero S]
    (allNodes byz : OrdList (Fin n)) (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n)
    (hall : ∀ v : Fin n, TLA.FinSet.mem v allNodes = true)
    (hcard : TLA.FinSet.card allNodes = (n : Int)) (hval : 3 * f + 1 ≤ n)
    (hbyz : TLA.FinSet.card byz ≤ (f : Int))
    (hmono : ∀ k j : Fin S, k.val ≤ j.val → (slotRound k).val ≤ (slotRound j).val)
    (hkeyed : ∀ k j : Fin S, slotRound k = slotRound j ∧ leader k = leader j → k = j) :
    ConfiguredAssumptions n np R S (theoryOf n np R S f allNodes byz slotRound leader) := by
  have hS : 0 < S := Nat.pos_of_neZero S
  refine ⟨hall, hcard, Int.natCast_nonneg f, ?_, hbyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkeyed,
    Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
    Witness.lawfulSets.mem_inter, Witness.nset_mem_union, Witness.lawfulSets.card_nonneg,
    Witness.nset_card_zero, Witness.lawfulSets.card_insert, Witness.nset_card_subset,
    Witness.nset_card_union_inter,
    Witness.bset_ext, Witness.bset_mem_empty, Witness.bset_mem_insert, Witness.bset_mem_intersection,
    ?_, fun b => eta R b, ?_,
    Witness.creatorsOf_def, Witness.votesIn_def, ?_, ?_, Witness.Reaches_def, ?_, ?_⟩
  · show 3 * (f : Int) + 1 ≤ (n : Int); omega
  · intro r; show 0 ≤ (r.val : Int) ∧ (r.val : Int) ≤ (R : Int); have := r.isLt; omega
  · intro x h1 h2
    exact ⟨⟨x.toNat, by have : x ≤ (R : Int) := h2; omega⟩, show ((x.toNat : Nat) : Int) = x by omega⟩
  · intro r s h; exact Fin.ext (by have : (r.val : Int) = s.val := h; omega)
  · intro k; show 0 ≤ (k.val : Int) ∧ (k.val : Int) ≤ (S : Int) - 1; have := k.isLt; omega
  · intro x h1 h2
    exact ⟨⟨x.toNat, by have : x ≤ (S : Int) - 1 := h2; omega⟩, show ((x.toNat : Nat) : Int) = x by omega⟩
  · intro k j h; exact Fin.ext (by have : (k.val : Int) = j.val := h; omega)
  · intro k j h
    have h' : (k.val : Int) ≤ j.val := h
    show ((slotRound k).val : Int) ≤ (slotRound j).val
    have := hmono k j (by omega); omega
  · intro r v s p h
    have h' : ∀ x, x ∈ s.val → rnd R x < r.val := fun x hx => by
      have := h x ((Witness.mem_val x s).mpr hx); simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := fields R r.val v p s (by have := r.isLt; omega) h'
    exact ⟨Fin.ext h1, h2, h4, h3⟩
  · intro b x h
    have := refs_lower R b x ((Witness.mem_val x _).mp h)
    simpa using this
  · intro u l r c
    exact Witness.certificates_def _ u l r c
  · intro u k q
    exact Witness.slotBlamers_def _ u k q
  · intro u v k l
    exact Witness.decidedCommit_def _ u v k l
  · intro u v k
    exact Witness.decidedSkip_def _ u v k

theorem pipelined_mono (R : Nat) :
    ∀ k j : Fin (R+1), k.val ≤ j.val → (pipelined R k).val ≤ (pipelined R j).val :=
  fun _ _ h => h

theorem pipelined_keyed (R n : Nat) (leader : Fin (R+1) → Fin n) :
    ∀ k j : Fin (R+1), pipelined R k = pipelined R j ∧ leader k = leader j → k = j :=
  fun _ _ h => h.1

theorem n2r2Assumptions : ConfiguredAssumptions 2 1 2 3 n2r2Theory :=
  assumptionsOf 2 1 2 3 0 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (pipelined_mono 2) (pipelined_keyed 2 2 _)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 1 2 3 n2r2Theory) :=
  ⟨n2r2Assumptions⟩

theorem n4r3Assumptions : ConfiguredAssumptions 4 1 3 4 n4r3Theory :=
  assumptionsOf 4 1 3 4 1 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (pipelined_mono 3) (pipelined_keyed 3 4 _)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 1 3 4 n4r3Theory) :=
  ⟨n4r3Assumptions⟩

theorem n4r0Assumptions : ConfiguredAssumptions 4 1 0 1 n4r0Theory :=
  assumptionsOf 4 1 0 1 1 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (pipelined_mono 0) (pipelined_keyed 0 4 _)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 1 0 1 n4r0Theory) :=
  ⟨n4r0Assumptions⟩

theorem n2r3Assumptions : ConfiguredAssumptions 2 1 3 4 n2r3Theory :=
  assumptionsOf 2 1 3 4 0 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (pipelined_mono 3) (pipelined_keyed 3 2 _)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 1 3 4 n2r3Theory) :=
  ⟨n2r3Assumptions⟩

