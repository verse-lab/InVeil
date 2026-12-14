/-! Executable support for `DugongDecider.lean`.

* Validators are `Fin n`, payloads `Fin np`, rounds `Fin (R+1)` (`rv` the value, `MaxRound = R`),
  slots `Fin S` (`sv` the value, `MaxSlot = S - 1`), observers `Fin O`; the parameters, `q`, `f`,
  `byz`, `slotRound` and `leader` are instance data (`theoryOf`).
* Sets of validators and of blocks are `OrdList`s: validators through their `TSet` operations as a
  `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), blocks as Veil's `TSet` itself.
* A block is a value of the "ladder" `V n np R` (the ladder of the Mysticeti, DAG-Rider and
  Bullshark packages): level 0 holds the round-0 records (creator, payload, no references), and
  level `k+1` adds the records of round `k+1`, whose references are strictly sorted lists of
  level-`k` blocks. A block is its content: equal fields are equal blocks (`eta`), and for
  references at lower rounds the reads recover the arguments (`fields`).
* The order of block ids is the ladder's `compare`; the vote-selection rule is the scheme's
  depth-first `VotedBlock` (`votedSel`) over a block's references in their stored order.
  The rule's functions take both as data (`Cfg.lt`, `Cfg.sel`), so that the differential test can
  pass lean-dag's id order and its `leastSel`.
* `Reaches` is computed level by level below a block (`lvl`, each level a set); `decidedCommit` and
  `decidedSkip` read a table over the slots, filled from the last slot down, each entry computed
  once from the entries above it (`tblL`). Each satisfies the model's law for every instance size
  (`Witness`, `assumptionsOf`).
* No choice or quantifier over blocks enumerates the block sort: the reference choice of the two
  creation actions enumerates the subsets of the previous round's blocks of `created` (complete,
  `refsCandidates`), `AddToView` the members of `created`, and the goals quantify over members of
  `created` (the instances below). -/

namespace DugExec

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

abbrev Bk (n np R : Nat) := V n np R

instance {n np k : Nat} [NeZero n] [NeZero np] : Inhabited (V n np k) :=
  ⟨mk k 0 0 0 OrdList.empty⟩

/-- The instance data the rule reads: the parameters, `Params.voteOffset`, the schedule, the
order of block ids (`lt`), the vote-selection rule (`sel b a r`, `σ.sel U b a r`), and the order in
which a block lists its references (`ordRefs`, which the scheme's depth-first vote reads). -/
structure Cfg (n np R S : Nat) where
  W : Int
  voteIsCert : Bool
  commitT : Int
  skipT : Int
  certT : Int
  linkT : Int
  voteOff : Int
  slotRound : Fin S → Fin (R+1)
  leader : Fin S → Fin n
  lt : Bk n np R → Bk n np R → Bool
  sel : Bk n np R → Fin n → Nat → Option (Bk n np R)

variable (cf : Cfg n np R S)

instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

/-- The scheme's `VotedBlock` (`votedBlockUpto`) with `m` levels: a depth-first search of the
references, listed by `ordRefs`, for the first block of `(a, r)`. -/
def votedUpto (ordRefs : Bk n np R → List (Bk n np R)) :
    Nat → Bk n np R → Fin n → Nat → Option (Bk n np R)
  | 0, _, _, _ => none
  | m+1, b, a, r =>
    if rnd R b ≤ r then none
    else (ordRefs b).findSome? fun b' =>
      if src R b' = a ∧ rnd R b' = r then some b' else votedUpto ordRefs m b' a r

/-- `votedBlock`: the search to the depth of `b`'s round. -/
def votedSel (ordRefs : Bk n np R → List (Bk n np R)) (b : Bk n np R) (a : Fin n) (r : Nat) :
    Option (Bk n np R) :=
  votedUpto ordRefs (rnd R b + 1) b a r

/-- `creatorsOf blk s = s.image creator`. -/
def creatorsE (s : OrdList (Bk n np R)) : OrdList (Fin n) := ofL (s.val.map (src R))

/-- `σ.Votes U b L`. -/
def votesE (b l : Bk n np R) : Bool := decide (cf.sel b (src R l) (rnd R l) = some l)

/-- `carriedVotes U (σ.Votes U) C L`: the references of `C` that vote for `L`. -/
def carriedE (c l : Bk n np R) : OrdList (Bk n np R) :=
  ofL ((refs R c).val.filter (fun x => votesE cf x l))

/-- `IsCert p σ U C L`. -/
def isCertE (c l : Bk n np R) : Bool :=
  if cf.voteIsCert then votesE cf c l
  else decide (cf.certT ≤ TLA.FinSet.card (creatorsE (carriedE cf c l)))

/-- `certsAt p σ U L r`: the blocks of round `r + (W - 1)` certifying `L`. -/
def certsAtE (u : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) : OrdList (Bk n np R) :=
  ofL (u.val.filter (fun c => decide (((rnd R c : Nat) : Int) = (r.val : Int) + (cf.W - 1)) &&
    isCertE cf c l))

/-- The blocks `i` reference steps below `a`, level by level (each level a set, so a block shared
by several paths is visited once). -/
def lvl (a : Bk n np R) : Nat → OrdList (Bk n np R)
  | 0 => ofL [a]
  | i+1 => ofL ((lvl a i).val.flatMap (fun x => (refs R x).val))

/-- `Reaches a t`: `t` is on some level of `a` (levels below `rnd a` are empty). -/
def reachesE (a t : Bk n np R) : Bool :=
  (List.range (rnd R a + 1)).any (fun i => TSet.contains t (lvl a i))

/-- `linkCerts p σ U A L r`: the certificates of `L` in the history of `A`. -/
def linkCertsE (u : OrdList (Bk n np R)) (a l : Bk n np R) (r : Fin (R+1)) : OrdList (Bk n np R) :=
  ofL ((certsAtE cf u l r).val.filter (fun c => reachesE a c))

/-- `blamersAt p σ U k`: the blocks of the vote round that vote for no block of slot `k`. -/
def blamersAtE (u : OrdList (Bk n np R)) (k : Fin S) : OrdList (Bk n np R) :=
  ofL (u.val.filter (fun b =>
    decide (((rnd R b : Nat) : Int) = ((cf.slotRound k).val : Int) + cf.voteOff) &&
      (cf.sel b (cf.leader k) (cf.slotRound k).val).isNone))

/-- `IsLeaderBlock U k L`. -/
def isLeaderE (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Bool :=
  TSet.contains l u && decide (rnd R l = (cf.slotRound k).val) && decide (src R l = cf.leader k)

/-- `schemeAnchored.Commit U V L r _`. -/
def commitE (u v : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) : Bool :=
  decide (cf.commitT ≤ TLA.FinSet.card (creatorsE (TSet.intersection (certsAtE cf u l r) v)))

/-- `schemeAnchored.Skip U V _ k`. -/
def skipE (u v : OrdList (Bk n np R)) (k : Fin S) : Bool :=
  decide (cf.skipT ≤ TLA.FinSet.card (creatorsE (TSet.intersection (blamersAtE cf u k) v)))

/-- `schemeAnchored.Link _ U A L S k`. -/
def linkE (u : OrdList (Bk n np R)) (a l : Bk n np R) (k : Fin S) : Bool :=
  decide (cf.linkT ≤ TLA.FinSet.card (creatorsE (linkCertsE cf u a l (cf.slotRound k))))

/-- `Least U A 0 k L`: no linked leader block of slot `k` is below `L`. -/
def leastE (u : OrdList (Bk n np R)) (a : Bk n np R) (k : Fin S) (l : Bk n np R) : Bool :=
  u.val.all (fun l2 => !(isLeaderE cf u k l2 && linkE cf u a l2 k) || !(cf.lt l2 l))

/-- `EligibleAt (W - 1) k j`. -/
def eligibleE (k j : Fin S) : Bool :=
  decide (((cf.slotRound k).val : Int) + (cf.W - 1) < ((cf.slotRound j).val : Int))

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
      (commitE cf u v l (cf.slotRound k) ||
        anc.any (fun ja => linkE cf u ja.2 l k && leastE cf u ja.2 k l))),
   skipE cf u v k ||
     anc.any (fun ja => u.val.all (fun l => !(isLeaderE cf u k l) || !(linkE cf u ja.2 l k))))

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

/-- The verdicts of slot `k` from the views `U.ids = u` and `V.ids = v`: the table of the slots
from `k` up. -/
def entry (u v : OrdList (Bk n np R)) (k : Fin S) : List (Bk n np R) × Bool :=
  tbl cf u v (S - k.val) k.val

def decidedCommitE (u v : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Bool :=
  decide (l ∈ (entry cf u v k).1)

def decidedSkipE (u v : OrdList (Bk n np R)) (k : Fin S) : Bool :=
  (entry cf u v k).2

/-! ### Rows -/

/-- The six parameters (naturals): wave length, whether a vote is its certificate, and the commit,
skip, certificate and link thresholds. -/
structure Params where
  W : Nat
  voteIsCert : Bool
  commitT : Nat
  skipT : Nat
  certT : Nat
  linkT : Nat
deriving Repr, DecidableEq

namespace Params
/-! The rows of Table 1 of the paper, as functions of `n`, `f` and `c` (natural subtraction). -/
def cordialMinersPS (n f : Nat) : Params := ⟨3, false, n - f, n, n - f, 1⟩
def cordialMinersAsync (n f : Nat) : Params := ⟨5, false, n - f, n, n - f, 1⟩
def mysticeti (n f : Nat) : Params := ⟨3, false, n - f, n - f, n - f, 1⟩
def mahiMahi (w n f : Nat) : Params := ⟨w, false, n - f, n - f, n - f, 1⟩
def blueBottlePS (n f : Nat) : Params := ⟨2, true, n - f, n - f, n - f, n - 3 * f⟩
def blueBottleAsync (n f : Nat) : Params := ⟨3, true, n - f, n - f, n - f, n - 3 * f⟩
def orcaella (n f c : Nat) : Params :=
  ⟨2, true, n - f - c, 4 * f + 2 * c + 1, n - f - c, n - 3 * f - 2 * c⟩
def asyncOrcaella (n f c : Nat) : Params :=
  ⟨3, true, n - f - c, 4 * f + 2 * c + 1, n - f - c, n - 3 * f - 2 * c⟩
def nemoNemo (n c : Nat) : Params := ⟨2, true, n - c, n, n - c, 1⟩
def asyncNemoNemo (n c : Nat) : Params := ⟨3, true, n - c, n, n - c, 1⟩
def hybridMysticeti (n f c : Nat) : Params :=
  ⟨3, false, 2 * f + c + 1, (n + f + 1) / 2, (n + f + 2) / 2, 1⟩
def hybridMahiMahi (w n f c : Nat) : Params :=
  ⟨w, false, 2 * f + c + 1, (n + f + 1) / 2, (n + f + 2) / 2, 1⟩

/-- The vote round's offset above the proposal round: the decision round when a vote is its
certificate, else the round below it, and at least one. -/
def voteOffset (p : Params) : Nat := if p.voteIsCert then p.W - 1 else max 1 (p.W - 2)
end Params

/-- The rule's data for parameters `p`, a schedule, an order of blocks and a vote rule. -/
def cfgOf {n np R S : Nat} (p : Params) (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n)
    (lt : Bk n np R → Bk n np R → Bool) (sel : Bk n np R → Fin n → Nat → Option (Bk n np R)) :
    Cfg n np R S :=
  ⟨p.W, p.voteIsCert, p.commitT, p.skipT, p.certT, p.linkT, p.voteOffset, slotRound, leader, lt, sel⟩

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

theorem entry_eq_full (u v : OrdList (Bk n np R)) (k : Fin S) :
    entry cf u v k = tbl cf u v S k.val := by
  unfold entry
  have hk := k.isLt
  have := tbl_stable cf u v (S - k.val) k.val (by omega) k.val (by omega)
  rw [show S - k.val + k.val = S by omega] at this
  exact this.symm

/-- Every slot's entry is one step from the entries above it. -/
theorem entry_eq (u v : OrdList (Bk n np R)) (k : Fin S) :
    entry cf u v k =
      stepE cf u v k (fun j => entry cf u v j) := by
  have hk := k.isLt
  obtain ⟨c, hc⟩ : ∃ c, S - (c+1) = k.val ∧ c + 1 ≤ S := ⟨S - k.val - 1, by omega, by omega⟩
  simp only [entry_eq_full]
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

end DugExec

open DugExec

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

abbrev ConfiguredTheory (n np R S O : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin (R+1)) (Fin S) (Fin np) (Bk n np R) (OrdList (Bk n np R))
    (Fin O)

/-- The rule's data of the instances: the order of block ids is the ladder's `compare`, and the
vote is the scheme's depth-first `VotedBlock` over the references in their stored order. -/
abbrev cfgStd {n np R S : Nat} (p : Params) (slotRound : Fin S → Fin (R+1))
    (leader : Fin S → Fin n) : Cfg n np R S :=
  cfgOf p slotRound leader (fun x y => compare x y == .lt) (votedSel (fun b => (refs R b).val))

/-- `n` validators (`allNodes` all of them), `np` payloads, rounds `0..R`, slots `0..S-1`, `O`
observers, the fault bound `f`, the set `byz`, the parent quorum `q`, the parameters `p`, and the
schedule `slotRound`, `leader`. -/
abbrev theoryOf (n np R S O f q : Nat) (p : Params) (allNodes byz : OrdList (Fin n))
    (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n) : ConfiguredTheory n np R S O :=
  let cf : Cfg n np R S := cfgStd p slotRound leader
  { N := n, AllNodes := allNodes, nodeUnion := TSet.union, f := f, byz := byz, q := q,
    W := cf.W, voteIsCert := cf.voteIsCert, commitT := cf.commitT, skipT := cf.skipT,
    certT := cf.certT, linkT := cf.linkT, voteOff := cf.voteOff,
    MaxRound := R, MaxSlot := (S : Int) - 1,
    rv := fun r => (r.val : Int), sv := fun k => (k.val : Int), slotRound := slotRound,
    leader := leader, mkB := fun r v s pl => mk R r.val v pl s,
    bRound := fun b => ⟨rnd R b, by have := rnd_le R b; omega⟩,
    bCreator := src R, bRefs := refs R, bPayload := pay R,
    bLt := cf.lt, creatorsOf := creatorsE, Reaches := reachesE,
    selects := fun _ b a r x => decide (cf.sel b a r.val = some x),
    carried := fun _ c l => carriedE cf c l,
    certsAt := certsAtE cf, linkCerts := linkCertsE cf, blamersAt := blamersAtE cf,
    decidedCommit := decidedCommitE cf, decidedSkip := decidedSkipE cf }

/-- `n` validators `0..n-1`. -/
def allOf (n : Nat) : OrdList (Fin n) := ofL (List.finRange n)

abbrev configuredSorts (n np R S O : Nat) : Instantiation :=
  { node := Fin n, nset := OrdList (Fin n), rnd := Fin (R+1), slot := Fin S, payload := Fin np,
    block := Bk n np R, bset := OrdList (Bk n np R), obs := Fin O }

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

/-- `compare _ _ = .lt` is a strict linear order. -/
theorem lt_irrefl (x : α) : ¬ (compare x x == .lt) = true := by
  have : compare x x = .eq := Std.LawfulEqOrd.compare_eq_iff_eq.mpr rfl
  simp [this]

theorem lt_trans (x y z : α) : (compare x y == .lt) = true → (compare y z == .lt) = true →
    (compare x z == .lt) = true := by
  simp only [beq_iff_eq]
  exact Std.TransCmp.lt_trans

theorem lt_total (x y : α) : x ≠ y → (compare x y == .lt) = true ∨ (compare y x == .lt) = true := by
  intro h
  simp only [beq_iff_eq]
  cases hc : compare x y with
  | lt => exact Or.inl rfl
  | eq => exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc) h
  | gt => exact Or.inr (Std.OrientedCmp.gt_iff_lt.mp hc)

end Generic

section Rule
variable {n np R S : Nat} (cf : Cfg n np R S)

theorem creatorsOf_def (s : OrdList (Bk n np R)) (v : Fin n) :
    FinSet.mem v (creatorsE s) = true ↔ ∃ b : Bk n np R, b ∈ s ∧ src R b = v := by
  show TSet.contains v (creatorsE s) = true ↔ _
  rw [creatorsE, contains_ofL, List.mem_map]
  simp only [mem_val]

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

theorem reaches_rnd (a t : Bk n np R) (h : reachesE a t = true) : rnd R t ≤ rnd R a := by
  simp only [reachesE, List.any_eq_true, tmem_iff] at h
  obtain ⟨i, -, hi⟩ := h
  have := rnd_of_mem_lvl a i t hi
  omega

/-! #### The depth-first vote is a vote-selection rule -/

section Vote
variable (ord : Bk n np R → List (Bk n np R)) (hord : ∀ b x, x ∈ ord b ↔ x ∈ (refs R b).val)
include hord

theorem votedUpto_sound (a : Fin n) (r : Nat) : ∀ (m : Nat) (b x : Bk n np R),
    votedUpto ord m b a r = some x → reachesE b x = true ∧ src R x = a ∧ rnd R x = r
  | 0, _, _, h => by simp [votedUpto] at h
  | m+1, b, x, h => by
    unfold votedUpto at h
    split at h
    · exact absurd h (by simp)
    · obtain ⟨b', hb', hf⟩ := List.exists_of_findSome?_eq_some h
      have hb'r := (hord b b').mp hb'
      split at hf
      · rename_i hc
        cases hf
        exact ⟨(Reaches_def b x).mpr (Or.inr ⟨x, (mem_val x _).mpr hb'r,
          (Reaches_def x x).mpr (Or.inl rfl)⟩), hc.1, hc.2⟩
      · obtain ⟨h1, h2, h3⟩ := votedUpto_sound a r m b' x hf
        exact ⟨(Reaches_def b x).mpr (Or.inr ⟨b', (mem_val b' _).mpr hb'r, h1⟩), h2, h3⟩

theorem votedUpto_complete (a : Fin n) (r : Nat) : ∀ (m : Nat) (b x : Bk n np R),
    rnd R b < m → votedUpto ord m b a r = none → reachesE b x = true → x ≠ b → src R x = a →
      rnd R x ≠ r
  | 0, _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m+1, b, x, hm, h, hx, hxb, hsrc => by
    obtain ⟨y, hy, hyx⟩ : ∃ y, y ∈ refs R b ∧ reachesE y x = true := by
      rcases (Reaches_def b x).mp hx with h' | h'
      · exact absurd h'.symm hxb
      · exact h'
    have hy' := (mem_val y _).mp hy
    have hylow := refs_lower R b y hy'
    have hxy := reaches_rnd y x hyx
    unfold votedUpto at h
    split at h
    · omega
    · have hf := List.findSome?_eq_none_iff.mp h y ((hord b y).mpr hy')
      split at hf
      · exact absurd hf (by simp)
      · rename_i hc
        by_cases hxy' : x = y
        · subst hxy'
          intro hr; exact hc ⟨hsrc, hr⟩
        · exact votedUpto_complete a r m y x (by omega) hf hyx hxy' hsrc

theorem votedSel_below (b : Bk n np R) (a : Fin n) (r : Nat) (h : rnd R b ≤ r) :
    votedSel ord b a r = none := by
  simp [votedSel, votedUpto, h]

theorem votedSel_sound (b x : Bk n np R) (a : Fin n) (r : Nat) (h : votedSel ord b a r = some x) :
    reachesE b x = true ∧ src R x = a ∧ rnd R x = r :=
  votedUpto_sound ord hord a r _ b x h

theorem votedSel_complete (b x : Bk n np R) (a : Fin n) (r : Nat) (hr : r < rnd R b)
    (h : votedSel ord b a r = none) (hx : reachesE b x = true) (hsrc : src R x = a) :
    rnd R x ≠ r := by
  by_cases hxb : x = b
  · subst hxb; omega
  · exact votedUpto_complete ord hord a r _ b x (by omega) h hx hxb hsrc

end Vote

theorem carried_def (c l x : Bk n np R) :
    x ∈ carriedE cf c l ↔ x ∈ refs R c ∧ votesE cf x l = true := by
  rw [mem_val, carriedE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]

theorem certsAt_def (u : OrdList (Bk n np R)) (l : Bk n np R) (r : Fin (R+1)) (c : Bk n np R) :
    c ∈ certsAtE cf u l r ↔ c ∈ u ∧ ((rnd R c : Nat) : Int) = (r.val : Int) + (cf.W - 1) ∧
      ((cf.voteIsCert = true → votesE cf c l = true) ∧
        (¬ cf.voteIsCert = true → cf.certT ≤ FinSet.card (creatorsE (carriedE cf c l)))) := by
  rw [mem_val, certsAtE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [isCertE, Bool.and_eq_true, decide_eq_true_eq]
  cases hv : cf.voteIsCert <;> simp [and_assoc]

theorem linkCerts_def (u : OrdList (Bk n np R)) (a l : Bk n np R) (r : Fin (R+1))
    (c : Bk n np R) :
    c ∈ linkCertsE cf u a l r ↔ c ∈ certsAtE cf u l r ∧ reachesE a c = true := by
  rw [mem_val, linkCertsE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]

theorem blamersAt_def (u : OrdList (Bk n np R)) (k : Fin S) (b : Bk n np R) :
    b ∈ blamersAtE cf u k ↔ b ∈ u ∧
      ((rnd R b : Nat) : Int) = ((cf.slotRound k).val : Int) + cf.voteOff ∧
      ∀ x : Bk n np R, ¬ (decide (cf.sel b (cf.leader k) (cf.slotRound k).val = some x) = true) := by
  rw [mem_val, blamersAtE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x hx => by simp [h3] at hx⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    cases hs : cf.sel b (cf.leader k) (cf.slotRound k).val with
    | none => rfl
    | some x => exact absurd hs (h3 x)

theorem isLeaderE_iff (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) :
    isLeaderE cf u k l = true ↔ l ∈ u ∧ (⟨rnd R l, by have := rnd_le R l; omega⟩ : Fin (R+1)) =
      cf.slotRound k ∧ src R l = cf.leader k := by
  simp only [isLeaderE, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- `IsLeaderBlock U k L` on the ladder. -/
abbrev IsLeader (u : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) : Prop :=
  l ∈ u ∧ (⟨rnd R l, by have := rnd_le R l; omega⟩ : Fin (R+1)) = cf.slotRound k ∧
    src R l = cf.leader k

theorem leastE_iff (u : OrdList (Bk n np R)) (a : Bk n np R) (k : Fin S) (l : Bk n np R) :
    leastE cf u a k l = true ↔
      ∀ l2 : Bk n np R, IsLeader cf u k l2 → linkE cf u a l2 k = true → ¬ cf.lt l2 l = true := by
  simp only [leastE, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h l2 hL hlk hlt
    have hl2 := (mem_val l2 u).mp hL.1
    rcases h l2 hl2 with (h1 | h1) | h1
    · rw [(isLeaderE_iff cf u k l2).mpr hL] at h1; exact absurd h1 (by simp)
    · rw [hlk] at h1; exact absurd h1 (by simp)
    · rw [hlt] at h1; exact absurd h1 (by simp)
  · intro h l2 hl2
    by_cases hL : isLeaderE cf u k l2 = true
    · by_cases hlk : linkE cf u a l2 k = true
      · right
        have := h l2 ((isLeaderE_iff cf u k l2).mp hL) hlk
        simpa using this
      · left; right; simpa using hlk
    · left; left; simpa using hL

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

theorem decidedCommit_def (u v : OrdList (Bk n np R)) (k : Fin S) (l : Bk n np R) :
    decidedCommitE cf u v k l = true ↔
      (IsLeader cf u k l ∧
        cf.commitT ≤ FinSet.card (creatorsE (TSet.intersection (certsAtE cf u l (cf.slotRound k)) v))) ∨
      (∃ (j : Fin S) (a : Bk n np R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + (cf.W - 1) < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + (cf.W - 1) < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        IsLeader cf u k l ∧
        cf.linkT ≤ FinSet.card (creatorsE (linkCertsE cf u a l (cf.slotRound k))) ∧
        ∀ l2 : Bk n np R, IsLeader cf u k l2 →
          cf.linkT ≤ FinSet.card (creatorsE (linkCertsE cf u a l2 (cf.slotRound k))) →
            ¬ cf.lt l2 l = true) := by
  simp only [decidedCommitE, decidedSkipE, decide_eq_true_eq]
  rw [entry_eq]
  have hlk : ∀ a l', linkE cf u a l' k = true ↔
      cf.linkT ≤ FinSet.card (creatorsE (linkCertsE cf u a l' (cf.slotRound k))) := by
    intro a l'; simp [linkE]
  simp only [stepE, List.mem_filter, ← mem_val, Bool.and_eq_true, Bool.or_eq_true,
    isLeaderE_iff, commitE, decide_eq_true_eq, any_anchors, mem_anchors, eligibleE, hlk,
    leastE_iff]
  constructor
  · rintro ⟨-, hL, hdc | ⟨j, a, ⟨h1, h2, h3, h4⟩, h5, h6⟩⟩
    · exact Or.inl ⟨hL, hdc⟩
    · exact Or.inr ⟨j, a, by omega, by omega, h4,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), hL, h5, h6⟩
  · rintro (⟨hL, hdc⟩ | ⟨j, a, h1, h2, h4, h3, hL, h5, h6⟩)
    · exact ⟨hL.1, hL, Or.inl hdc⟩
    · exact ⟨hL.1, hL, Or.inr ⟨j, a, ⟨by omega, by omega,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), h4⟩, h5, h6⟩⟩

theorem decidedSkip_def (u v : OrdList (Bk n np R)) (k : Fin S) :
    decidedSkipE cf u v k = true ↔
      cf.skipT ≤ FinSet.card (creatorsE (TSet.intersection (blamersAtE cf u k) v)) ∨
      (∃ (j : Fin S) (a : Bk n np R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + (cf.W - 1) < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + (cf.W - 1) < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        ∀ l : Bk n np R, IsLeader cf u k l →
          ¬ cf.linkT ≤ FinSet.card (creatorsE (linkCertsE cf u a l (cf.slotRound k)))) := by
  simp only [decidedCommitE, decidedSkipE, decide_eq_true_eq]
  rw [entry_eq]
  have hlk : ∀ a l', linkE cf u a l' k = true ↔
      cf.linkT ≤ FinSet.card (creatorsE (linkCertsE cf u a l' (cf.slotRound k))) := by
    intro a l'; simp [linkE]
  simp only [stepE, Bool.or_eq_true, skipE, decide_eq_true_eq, any_anchors, mem_anchors,
    eligibleE, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, ← mem_val]
  constructor
  · rintro (hds | ⟨j, a, ⟨h1, h2, h3, h4⟩, h5⟩)
    · exact Or.inl hds
    · refine Or.inr ⟨j, a, by omega, by omega, h4,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), fun l hL hci => ?_⟩
      have hL' := (isLeaderE_iff cf u k l).mpr hL
      have hci' := (hlk a l).mpr hci
      rcases h5 l hL.1 with h | h <;> simp_all
  · rintro (hds | ⟨j, a, h1, h2, h4, h3, h5⟩)
    · exact Or.inl hds
    · refine Or.inr ⟨j, a, ⟨by omega, by omega,
        fun m hm1 hm2 hm3 => h3 m (by omega) (by omega) (by omega), h4⟩, fun l hl => ?_⟩
      by_cases hL : isLeaderE cf u k l = true
      · right
        have := h5 l ((isLeaderE_iff cf u k l).mp hL)
        rw [← hlk] at this
        simpa using this
      · left; simpa using hL

end Rule
end Witness

abbrev ConfiguredAssumptions (n np R S O : Nat) [NeZero n] [NeZero np] [NeZero S] [NeZero O]
    (th : ConfiguredTheory n np R S O) : Prop :=
  Assumptions (ρ := ConfiguredTheory n np R S O) (Fin n) (OrdList (Fin n)) (Fin (R+1)) (Fin S)
    (Fin np) (Bk n np R) (OrdList (Bk n np R)) (Fin O) th

/-- `Params.Covered n f q`, read in the integers as the model states it. -/
abbrev coveredProp (p : Params) (n f q : Nat) : Prop :=
  (p.voteIsCert = true ∧ 2 ≤ (p.W : Int) ∧ 1 ≤ (p.linkT : Int) ∧
    (n : Int) + f + 1 ≤ p.skipT + p.linkT ∧ (n : Int) + f + 1 ≤ p.commitT + p.linkT ∧
    (p.linkT : Int) + n + f ≤ p.commitT + q) ∨
  (¬ p.voteIsCert = true ∧ 3 ≤ (p.W : Int) ∧ (p.linkT : Int) = 1 ∧
    (n : Int) + f + 1 ≤ 2 * p.certT ∧ (n : Int) + f + 1 ≤ p.skipT + p.certT ∧
    (n : Int) + f + 1 ≤ p.commitT + q) ∨
  (p.voteIsCert = true ∧ 2 ≤ (p.W : Int) ∧ 1 ≤ (p.linkT : Int) ∧ (f : Int) = 0 ∧
    (n : Int) + 1 ≤ p.skipT + p.linkT ∧ (p.linkT : Int) + n ≤ p.commitT + q) ∨
  (¬ p.voteIsCert = true ∧ 3 ≤ (p.W : Int) ∧ (p.linkT : Int) = 1 ∧ 1 ≤ (p.certT : Int) ∧
    (f : Int) = 0 ∧ (n : Int) + 1 ≤ p.skipT + p.certT ∧ (n : Int) + 1 ≤ p.commitT + q)

/-- The model's assumptions hold for `theoryOf`, for every size, given the instance's own facts:
the validator set, `Params.Tolerates` (`|byz| ≤ f`, `q ≤ n`, `Covered`), `0 < q`, and the
schedule's `mono` and `keyed`. -/
theorem assumptionsOf (n np R S O f q : Nat) [NeZero n] [NeZero np] [NeZero S] [NeZero O]
    (p : Params) (allNodes byz : OrdList (Fin n)) (slotRound : Fin S → Fin (R+1))
    (leader : Fin S → Fin n)
    (hall : ∀ v : Fin n, TLA.FinSet.mem v allNodes = true)
    (hcard : TLA.FinSet.card allNodes = (n : Int))
    (hbyz : TLA.FinSet.card byz ≤ (f : Int)) (hq : q ≤ n) (hcov : coveredProp p n f q)
    (hqpos : 0 < q)
    (hmono : ∀ k j : Fin S, k.val ≤ j.val → (slotRound k).val ≤ (slotRound j).val)
    (hkeyed : ∀ k j : Fin S, slotRound k = slotRound j ∧ leader k = leader j → k = j) :
    ConfiguredAssumptions n np R S O (theoryOf n np R S O f q p allNodes byz slotRound leader) := by
  have hS : 0 < S := Nat.pos_of_neZero S
  have hW : 2 ≤ p.W := by
    rcases hcov with h | h | h | h <;> omega
  have hord : ∀ (b x : Bk n np R), x ∈ (refs R b).val ↔ x ∈ (refs R b).val := fun _ _ => Iff.rfl
  refine ⟨hall, hcard, ?_, hbyz, ?_, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkeyed,
    Witness.lawfulSets.ext, Witness.lawfulSets.mem_empty, Witness.lawfulSets.mem_insert,
    Witness.lawfulSets.mem_inter, Witness.nset_mem_union, Witness.lawfulSets.card_nonneg,
    Witness.nset_card_zero, Witness.lawfulSets.card_insert, Witness.nset_card_subset,
    Witness.nset_card_union_inter,
    Witness.bset_ext, Witness.bset_mem_empty, Witness.bset_mem_insert, Witness.bset_mem_intersection,
    ?_, fun b => eta R b, ?_, Witness.lt_irrefl, Witness.lt_trans, Witness.lt_total,
    Witness.creatorsOf_def, Witness.Reaches_def, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ (f : Int) ∧ 0 ≤ (q : Int) ∧ 0 ≤ (p.W : Int) ∧ 0 ≤ (p.commitT : Int) ∧
      0 ≤ (p.skipT : Int) ∧ 0 ≤ (p.certT : Int) ∧ 0 ≤ (p.linkT : Int)
    omega
  · show (q : Int) ≤ (n : Int); omega
  · show 0 < (q : Int); omega
  · show (p.voteIsCert = true → ((p.voteOffset : Nat) : Int) = (p.W : Int) - 1) ∧
      (¬ p.voteIsCert = true → (3 ≤ (p.W : Int) → ((p.voteOffset : Nat) : Int) = (p.W : Int) - 2) ∧
        ((p.W : Int) < 3 → ((p.voteOffset : Nat) : Int) = 1))
    unfold Params.voteOffset
    cases hv : p.voteIsCert <;> simp <;> omega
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
  · intro r v s pl h
    have h' : ∀ x, x ∈ s.val → rnd R x < r.val := fun x hx => by
      have := h x ((Witness.mem_val x s).mpr hx); simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := fields R r.val v pl s (by have := r.isLt; omega) h'
    exact ⟨Fin.ext h1, h2, h4, h3⟩
  · intro b x h
    have := refs_lower R b x ((Witness.mem_val x _).mp h)
    simpa using this
  · intro u b a r x y hx hy
    simp only [decide_eq_true_eq] at hx hy
    rw [hx] at hy; exact Option.some.inj hy
  · intro u b a r x h
    have h' : rnd R b ≤ r.val := by simpa using h
    have hv : (cfgStd (n := n) (np := np) (R := R) p slotRound leader).sel b a r.val = none :=
      Witness.votedSel_below _ hord b a r.val h'
    simp [hv]
  · intro u b a r x h
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := Witness.votedSel_sound _ hord b x a r.val h
    exact ⟨h1, h2, Fin.ext h3⟩
  · intro u b a r _ hr hnone x hx hsrc heq
    have hr' : r.val < rnd R b := by simpa using hr
    have hn : votedSel (fun b => (refs R b).val) b a r.val = none := by
      cases hs : votedSel (fun b => (refs R b).val) b a r.val with
      | none => rfl
      | some y =>
        have hs' : (cfgStd (n := n) (np := np) (R := R) p slotRound leader).sel b a r.val = some y := hs
        exact absurd (by simp [hs']) (hnone y)
    exact Witness.votedSel_complete _ hord b x a r.val hr' hn hx hsrc (by rw [← heq])
  · intro u c l x
    exact Witness.carried_def _ c l x
  · intro u l r c
    exact Witness.certsAt_def _ u l r c
  · intro u a l r c
    exact Witness.linkCerts_def _ u a l r c
  · intro u k b
    exact Witness.blamersAt_def _ u k b
  · intro u v k l
    exact Witness.decidedCommit_def _ u v k l
  · intro u v k
    exact Witness.decidedSkip_def _ u v k

/-! ### Instances -/

/-- `Slots.uniform per m` restricted to rounds `0..R`: slot `k` at round `per * (k / m)`. -/
abbrev uniformRound (per m R S : Nat) : Fin S → Fin (R+1) :=
  fun k => ⟨(per * (k.val / m)) % (R+1), Nat.mod_lt _ (by omega)⟩

/-- Slot `k` led by validator `(k / m + k % m) % n`: the `m` leaders of a round are consecutive,
starting one further each round. -/
abbrev rotLeader (n m S : Nat) [NeZero n] : Fin S → Fin n :=
  fun k => ⟨(k.val / m + k.val % m) % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩

/-- Mysticeti (`n = 2`, `f = 0`, `q = 2`): wave 3, every threshold 2, link 1; two observers, one
payload, rounds `0..3`, two leaders per round (slots `0..7`). -/
abbrev mystN2Theory : ConfiguredTheory 2 1 3 8 2 :=
  theoryOf 2 1 3 8 2 0 2 (Params.mysticeti 2 0) (allOf 2) (ofL []) (uniformRound 1 2 3 8)
    (rotLeader 2 2 8)
abbrev mystN2Sorts : Instantiation := configuredSorts 2 1 3 8 2
abbrev BkN2R3 := Bk 2 1 3

theorem mystN2Assumptions : ConfiguredAssumptions 2 1 3 8 2 mystN2Theory :=
  assumptionsOf 2 1 3 8 2 0 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 2 1 3 8 2 mystN2Theory) := ⟨mystN2Assumptions⟩

/-- Blue Bottle (`n = 2`, `f = 0`, `q = 2`): wave 2, a vote is its certificate, commit, skip and
link 2; as `mystN2Theory` otherwise. -/
abbrev bbN2Theory : ConfiguredTheory 2 1 3 8 2 :=
  theoryOf 2 1 3 8 2 0 2 (Params.blueBottlePS 2 0) (allOf 2) (ofL []) (uniformRound 1 2 3 8)
    (rotLeader 2 2 8)

theorem bbN2Assumptions : ConfiguredAssumptions 2 1 3 8 2 bbN2Theory :=
  assumptionsOf 2 1 3 8 2 0 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 2 1 3 8 2 bbN2Theory) := ⟨bbN2Assumptions⟩

/-- Mahi-Mahi at wave 4 (`n = 2`, `f = 0`, `q = 2`): a buffer round, the vote round two rounds above
the proposal; as `mystN2Theory` otherwise. -/
abbrev mahiN2Theory : ConfiguredTheory 2 1 3 8 2 :=
  theoryOf 2 1 3 8 2 0 2 (Params.mahiMahi 4 2 0) (allOf 2) (ofL []) (uniformRound 1 2 3 8)
    (rotLeader 2 2 8)

theorem mahiN2Assumptions : ConfiguredAssumptions 2 1 3 8 2 mahiN2Theory :=
  assumptionsOf 2 1 3 8 2 0 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 2 1 3 8 2 mahiN2Theory) := ⟨mahiN2Assumptions⟩

/-- Nemo-Nemo (`n = 3`, `c = 1`, `f = 0`, `q = 2`): wave 2, a vote is its certificate, commit 2,
skip 3, link 1; two observers, one payload, rounds `0..1`, two leaders per round (slots `0..3`). -/
abbrev nemoN3Theory : ConfiguredTheory 3 1 1 4 2 :=
  theoryOf 3 1 1 4 2 0 2 (Params.nemoNemo 3 1) (allOf 3) (ofL []) (uniformRound 1 2 1 4)
    (rotLeader 3 2 4)
abbrev nemoN3Sorts : Instantiation := configuredSorts 3 1 1 4 2
abbrev BkN3R1 := Bk 3 1 1

theorem nemoN3Assumptions : ConfiguredAssumptions 3 1 1 4 2 nemoN3Theory :=
  assumptionsOf 3 1 1 4 2 0 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 3 1 1 4 2 nemoN3Theory) := ⟨nemoN3Assumptions⟩

/-- Hybrid Mysticeti (`n = 3`, `f = 0`, `c = 1`, `q = 2`): wave 3, commit, skip and certificate
threshold 2, link 1; two observers, one payload, rounds `0..2`, one leader per round. The search
does not close; it is run to a depth bound. -/
abbrev hybN3Theory : ConfiguredTheory 3 1 2 3 2 :=
  theoryOf 3 1 2 3 2 0 2 (Params.hybridMysticeti 3 0 1) (allOf 3) (ofL []) (uniformRound 1 1 2 3)
    (rotLeader 3 1 3)
abbrev hybN3Sorts : Instantiation := configuredSorts 3 1 2 3 2
abbrev BkN3R2 := Bk 3 1 2

theorem hybN3Assumptions : ConfiguredAssumptions 3 1 2 3 2 hybN3Theory :=
  assumptionsOf 3 1 2 3 2 0 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 3 1 2 3 2 hybN3Theory) := ⟨hybN3Assumptions⟩

/-- Mysticeti (`n = 4`, `f = 1`, validator 3 outside the honest set, `q = 3`): round 0 only, one
slot; every action fires. -/
abbrev mystN4R0Theory : ConfiguredTheory 4 1 0 1 2 :=
  theoryOf 4 1 0 1 2 1 3 (Params.mysticeti 4 1) (allOf 4) (ofL [3]) (uniformRound 1 1 0 1)
    (rotLeader 4 1 1)
abbrev mystN4R0Sorts : Instantiation := configuredSorts 4 1 0 1 2
abbrev BkN4R0 := Bk 4 1 0

theorem mystN4R0Assumptions : ConfiguredAssumptions 4 1 0 1 2 mystN4R0Theory :=
  assumptionsOf 4 1 0 1 2 1 3 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 4 1 0 1 2 mystN4R0Theory) := ⟨mystN4R0Assumptions⟩

/-- Mysticeti (`n = 4`, `f = 1`, validator 3 outside the honest set, `q = 3`): two payloads,
rounds `0..2`, one leader per round. The search does not close; it is run to a depth bound. -/
abbrev mystN4R2Theory : ConfiguredTheory 4 2 2 3 2 :=
  theoryOf 4 2 2 3 2 1 3 (Params.mysticeti 4 1) (allOf 4) (ofL [3]) (uniformRound 1 1 2 3)
    (rotLeader 4 1 3)
abbrev mystN4R2Sorts : Instantiation := configuredSorts 4 2 2 3 2
abbrev BkN4P2R2 := Bk 4 2 2

theorem mystN4R2Assumptions : ConfiguredAssumptions 4 2 2 3 2 mystN4R2Theory :=
  assumptionsOf 4 2 2 3 2 1 3 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 4 2 2 3 2 mystN4R2Theory) := ⟨mystN4R2Assumptions⟩

/-- Mysticeti's thresholds at `n = 2` (wave 3, commit, skip and certificate threshold 2, link 1)
with `f = 1`, validator 1 outside the honest set, `q = 2`: two payloads, rounds `0..2`, one leader
per round. `Covered 2 1 2` holds. -/
abbrev byzN2Theory : ConfiguredTheory 2 2 2 3 2 :=
  theoryOf 2 2 2 3 2 1 2 (Params.mysticeti 2 0) (allOf 2) (ofL [1]) (uniformRound 1 1 2 3)
    (rotLeader 2 1 3)
abbrev byzN2Sorts : Instantiation := configuredSorts 2 2 2 3 2
abbrev BkN2P2R2 := Bk 2 2 2

theorem byzN2Assumptions : ConfiguredAssumptions 2 2 2 3 2 byzN2Theory :=
  assumptionsOf 2 2 2 3 2 1 2 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (ConfiguredAssumptions 2 2 2 3 2 byzN2Theory) := ⟨byzN2Assumptions⟩
