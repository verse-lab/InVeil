/-! Executable support for `Hydrozoan.lean`.

* Replicas are `Fin n`, tags `Fin nt`, rounds `Fin (R+1)` (`rv` the value, `MaxRound = R`), slots
  `Fin S` (`sv` the value, `MaxSlot = S - 1`); `slotRound` and `leader` are instance data, and the
  thresholds are computed from `n`, `f`, `c` and `k` by their definitions.
* Sets of replicas and of blocks are `OrdList`s: replicas through their `TSet` operations as a
  `TLA.FinSet` (`TLA.FinSet.ofLawfulTSet`), blocks as Veil's `TSet` itself.
* A block id is a value of the "ladder" `V n nt R` of the DAG-Rider and Bullshark packages, with one
  parent list: level 0 holds the round-0 records (author, tag, no parents), and level `k+1` adds the
  records of round `k+1`, whose parents are strictly sorted lists of level-`k` blocks. An id is its
  fields (`eta`), and for parents at lower rounds the reads recover the arguments (`fields`). The
  order `blt` is the ladder's `Ord`.
* `Reaches` is computed level by level below a block (`lvl`, each level a set); `decidedCommit` and
  `decidedSkip` read a table over the slots, filled from the last slot down, each entry computed
  once from the entries above it (`tblL`). Each satisfies the model's unfolding law for every
  instance size (`Witness`, `assumptionsOf`).
* No choice or quantifier over blocks enumerates the block sort: the parent choice of the two
  creation actions enumerates the subsets of the previous round's blocks of `created`
  (`refsCandidates`), `AddToView` the members of `created`, and the goals quantify over members of
  `created`. -/

namespace HydroExec

section Ladder

/-- Level `k`: the blocks of round at most `k`, with their order. Level 0 holds the round-0
records (author, tag; no references); level `k+1` adds the records of round `k+1`, whose
references are sets of level-`k` blocks. -/
def Lv (n b : Nat) : Nat → (T : Type) × Ord T
  | 0 => ⟨Fin n × Fin b, inferInstance⟩
  | k+1 =>
    letI : Ord (Lv n b k).1 := (Lv n b k).2
    ⟨(Lv n b k).1 ⊕ (Fin n × Fin b × OrdList (Lv n b k).1), Veil.sumOrd⟩

def V (n b k : Nat) : Type := (Lv n b k).1

instance instOrdV (n b k : Nat) : Ord (V n b k) := (Lv n b k).2

variable {n b : Nat}

/-- The node of a level-`k+1` block of round `k+1`: author, tag, references. -/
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

def auth : (k : Nat) → V n b k → Fin n
  | 0, x => (show Fin n × Fin b from x).1
  | k+1, x => match toSum x with
    | .inl y => auth k y
    | .inr nd => nd.1

def tg : (k : Nat) → V n b k → Fin b
  | 0, x => (show Fin n × Fin b from x).2
  | k+1, x => match toSum x with
    | .inl y => tg k y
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

/-- The record {round |-> r, author |-> p, tag |-> c, refs |-> s} at level `k`, for `r <= k`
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
theorem auth_inl : auth (k+1) (ofSum (.inl y)) = auth k y := rfl
theorem auth_inr : auth (k+1) (ofSum (.inr nd)) = nd.1 := rfl
theorem tg_inl : tg (k+1) (ofSum (.inl y)) = tg k y := rfl
theorem tg_inr : tg (k+1) (ofSum (.inr nd)) = nd.2.1 := rfl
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
theorem eta : ∀ (k : Nat) (v : V n b k), mk k (rnd k v) (auth k v) (tg k v) (refs k v) = v
  | 0, _ => rfl
  | k+1, v => by
    rw [← ofSum_toSum v]
    cases toSum v with
    | inl y =>
      have hr := rnd_le k y
      rw [rnd_inl, auth_inl, tg_inl, refs_inl, mk_succ, if_neg (by omega), down_up, eta k y]
    | inr nd =>
      obtain ⟨p, c, s⟩ := nd
      rw [rnd_inr, auth_inr, tg_inr, refs_inr, mk_succ, if_pos rfl, down_up]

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
    rnd k (mk k r p c s) = r ∧ auth k (mk k r p c s) = p ∧ tg k (mk k r p c s) = c ∧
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
      rw [mk_succ, if_pos rfl, rnd_inr, auth_inr, tg_inr, refs_inr]
      exact ⟨rfl, rfl, rfl, hs⟩
    · have hr' : r ≤ k := by omega
      have h' : ∀ y, y ∈ (downL k s).val → rnd k y < r := by
        intro y hy
        rw [mem_down] at hy
        have := h _ hy
        rwa [rnd_inl] at this
      obtain ⟨h1, h2, h3, h4⟩ := fields k r p c (downL k s) hr' h'
      rw [mk_succ, if_neg hrk, rnd_inl, auth_inl, tg_inl, refs_inl]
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
variable {n nt R S : Nat}
/-- The instance data the rule reads: the thresholds, `slotRound` and `leader`. -/
structure Cfg (n R S : Nat) where
  qDag : Int
  qFast : Int
  qCert : Int
  qSlow : Int
  qWeak : Int
  slotRound : Fin S → Fin (R+1)
  leader : Fin S → Fin n

variable (cf : Cfg n R S)

instance configuredFinSets {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [DecidableEq α] :
    TLA.FinSet α (OrdList α) :=
  TLA.FinSet.ofLawfulTSet

abbrev Bk (n nt R : Nat) := V n nt R

/-- `authorsOf`: the authors of a set of ids. -/
def authorsE (s : OrdList (Bk n nt R)) : OrdList (Fin n) := ofL (s.val.map (auth R))

/-- `voteBlocks C L`: the parents of `C` that have `L` among their parents. -/
def voteBlocksE (cb l : Bk n nt R) : OrdList (Bk n nt R) :=
  ofL ((refs R cb).val.filter (fun x => TSet.contains l (refs R x)))

/-- `IsCertificate C L`. -/
def isCertE (cb l : Bk n nt R) : Bool :=
  decide (cf.qCert ≤ TLA.FinSet.card (authorsE (voteBlocksE cb l)))

/-- The members of `u` at round `r + 1` that vote for `l`. -/
def votesAtE (u : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) : OrdList (Bk n nt R) :=
  ofL (u.val.filter (fun x => decide (rnd R x = r.val + 1) && TSet.contains l (refs R x)))

/-- `certificates U L r`. -/
def certificatesE (u : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) : OrdList (Bk n nt R) :=
  ofL (u.val.filter (fun x => decide (rnd R x = r.val + 2) && isCertE cf x l))

/-- `IsLeaderBlock U k L`. -/
def isLeaderE (u : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) : Bool :=
  TSet.contains l u && decide (rnd R l = (cf.slotRound k).val) && decide (auth R l = cf.leader k)

/-- The members of `u` at slot `k`'s voting round that blame `k`. -/
def blamersE (u : OrdList (Bk n nt R)) (k : Fin S) : OrdList (Bk n nt R) :=
  ofL (u.val.filter (fun x => decide (rnd R x = (cf.slotRound k).val + 1) &&
    (refs R x).val.all (fun j => !(isLeaderE cf u k j))))

/-- The blocks `i` parent steps below `a`, level by level (each level a set). -/
def lvl (a : Bk n nt R) : Nat → OrdList (Bk n nt R)
  | 0 => ofL [a]
  | i+1 => ofL ((lvl a i).val.flatMap (fun x => (refs R x).val))

/-- `Reaches a t`: `t` is on some level of `a` (levels below `rnd a` are empty). -/
def reachesE (a t : Bk n nt R) : Bool :=
  (List.range (rnd R a + 1)).any (fun i => TSet.contains t (lvl a i))

/-- The members of `u` at round `r + 1` that vote for `l` and that `a` reaches. -/
def weakVotesE (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) : OrdList (Bk n nt R) :=
  ofL (u.val.filter (fun x => decide (rnd R x = r.val + 1) && TSet.contains l (refs R x) &&
    reachesE a x))

/-- `FastCommitInView U V L r`. -/
def fastE (u v : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) : Bool :=
  decide (cf.qFast ≤ TLA.FinSet.card (authorsE (TSet.intersection (votesAtE u l r) v)))

/-- `SlowCommitInView U V L r`. -/
def slowE (u v : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) : Bool :=
  decide (cf.qSlow ≤ TLA.FinSet.card (authorsE (TSet.intersection (certificatesE cf u l r) v)))

/-- `SkippedLeaderInView U V k`. -/
def skipE (u v : OrdList (Bk n nt R)) (k : Fin S) : Bool :=
  decide (cf.qFast ≤ TLA.FinSet.card (authorsE (TSet.intersection (blamersE cf u k) v)))

/-- `CertifiedIn U A L r`. -/
def certifiedInE (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) : Bool :=
  (certificatesE cf u l r).val.any (fun c => reachesE a c)

/-- `WeakLinked U A L r`. -/
def weakE (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) : Bool :=
  decide (cf.qWeak ≤ TLA.FinSet.card (authorsE (weakVotesE u a l r)))

/-- The linear order on ids: the ladder's `Ord`. -/
def bltE (x y : Bk n nt R) : Bool := compare x y == .lt

/-- `EligibleAsAnchor k j`. -/
def eligibleE (k j : Fin S) : Bool := decide ((cf.slotRound k).val + 2 < (cf.slotRound j).val)

/-- No leader block of slot `k` has a certificate in the history of `a` (rung 1 empty). -/
def noCertE (u : OrdList (Bk n nt R)) (k : Fin S) (a : Bk n nt R) : Bool :=
  u.val.all (fun l => !(isLeaderE cf u k l) || !(certifiedInE cf u a l (cf.slotRound k)))

/-- No leader block of slot `k` clears the weak rung at `a` (rung 2 empty). -/
def noWeakE (u : OrdList (Bk n nt R)) (k : Fin S) (a : Bk n nt R) : Bool :=
  u.val.all (fun l => !(isLeaderE cf u k l) || !(weakE cf u a l (cf.slotRound k)))

/-- `l` is the least leader block of slot `k` that clears the weak rung at `a`. -/
def leastWeakE (u : OrdList (Bk n nt R)) (k : Fin S) (a l : Bk n nt R) : Bool :=
  u.val.all (fun l' => !(isLeaderE cf u k l') || !(weakE cf u a l' (cf.slotRound k)) || !(bltE l' l))

/-- Slot `j` may anchor slot `k` given the verdicts `hi` of the slots above `k`: `k < j`, `j` is
eligible, and every eligible slot strictly between is skipped. -/
def anchorOk (hi : Fin S → List (Bk n nt R) × Bool) (k j : Fin S) : Bool :=
  decide (k.val < j.val) && eligibleE cf k j &&
    (List.finRange S).all (fun m => !(decide (k.val < m.val) && decide (m.val < j.val) &&
      eligibleE cf k m) || (hi m).2)

/-- The anchors of slot `k`: the pairs `(j, A)` with `j` an admissible anchor slot and `A` committed
at `j`. -/
def anchorsE (hi : Fin S → List (Bk n nt R) × Bool) (k : Fin S) : List (Fin S × Bk n nt R) :=
  ((List.finRange S).filter (fun j => anchorOk cf hi k j)).flatMap
    (fun j => (hi j).1.map (fun a => (j, a)))

/-- One slot's verdicts from the verdicts `hi` of the slots above it: the committed blocks
(directFast, directSlow, indirectCert, indirectWeak) and whether it is skipped (directSkip,
indirectSkip). -/
def stepE (u v : OrdList (Bk n nt R)) (k : Fin S) (hi : Fin S → List (Bk n nt R) × Bool) :
    List (Bk n nt R) × Bool :=
  let anc := anchorsE cf hi k
  (u.val.filter (fun l => isLeaderE cf u k l &&
      (fastE cf u v l (cf.slotRound k) || slowE cf u v l (cf.slotRound k) ||
        anc.any (fun ja => certifiedInE cf u ja.2 l (cf.slotRound k)) ||
        anc.any (fun ja => noCertE cf u k ja.2 && weakE cf u ja.2 l (cf.slotRound k) &&
          leastWeakE cf u k ja.2 l))),
   skipE cf u v k || anc.any (fun ja => noCertE cf u k ja.2 && noWeakE cf u k ja.2))

/-- The verdicts of the last `c` slots (indices `S - c ..< S`), first the lowest, each entry
computed once from the entries above it. -/
def tblL (u v : OrdList (Bk n nt R)) : Nat → List (List (Bk n nt R) × Bool)
  | 0 => []
  | c+1 =>
    let t := tblL u v c
    (if h : S - (c+1) < S then
      stepE cf u v ⟨S - (c+1), h⟩ (fun j => t.getD (j.val - (S - c)) ([], false))
     else ([], false)) :: t

/-- The entry of slot index `i` in the table of the last `c` slots. -/
def tbl (u v : OrdList (Bk n nt R)) (c i : Nat) : List (Bk n nt R) × Bool :=
  (tblL cf u v c).getD (i - (S - c)) ([], false)

/-- The verdicts of slot `k` from `U.ids = u` and `V.ids = v`. -/
def entry (u v : OrdList (Bk n nt R)) (k : Fin S) : List (Bk n nt R) × Bool :=
  tbl cf u v S k.val

/-- `l` is committed at slot `k`. The `isLeaderE` test comes first, so a block that is not a leader
block of `k` is answered without building the table (every committed block is one:
`decidedCommitE_eq`). -/
def decidedCommitE (u v : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) : Bool :=
  isLeaderE cf u k l && decide (l ∈ (entry cf u v k).1)

def decidedSkipE (u v : OrdList (Bk n nt R)) (k : Fin S) : Bool :=
  (entry cf u v k).2

/-! #### The table satisfies the one-unfolding laws -/

theorem tbl_succ (u v : OrdList (Bk n nt R)) (c i : Nat) (hc : c + 1 ≤ S) (hi : S - (c+1) ≤ i) :
    tbl cf u v (c+1) i = if i = S - (c+1) then
      stepE cf u v ⟨S - (c+1), by omega⟩ (fun j => tbl cf u v c j.val) else tbl cf u v c i := by
  unfold tbl
  by_cases h : i = S - (c+1)
  · subst h
    rw [if_pos rfl, Nat.sub_self]
    simp only [tblL, dif_pos (show S - (c+1) < S by omega), List.getD_cons_zero]
  · rw [if_neg h, show i - (S - (c+1)) = (i - (S - c)) + 1 by omega]
    simp only [tblL, List.getD_cons_succ]

theorem tbl_stable (u v : OrdList (Bk n nt R)) (c i : Nat) (hi : S - c ≤ i) :
    ∀ d, c + d ≤ S → tbl cf u v (c + d) i = tbl cf u v c i
  | 0, _ => rfl
  | d+1, h => by
    show tbl cf u v (c + d + 1) i = _
    rw [tbl_succ cf u v (c + d) i (by omega) (by omega), if_neg (by omega)]
    exact tbl_stable u v c i hi d (by omega)

theorem tbl_new (u v : OrdList (Bk n nt R)) (c : Nat) (hc : c + 1 ≤ S) (h : S - (c+1) < S) :
    tbl cf u v (c+1) (S - (c+1)) =
      stepE cf u v ⟨S - (c+1), h⟩ (fun j => tbl cf u v c j.val) := by
  rw [tbl_succ cf u v c (S - (c+1)) hc (Nat.le_refl _), if_pos rfl]

theorem anchorOk_congr (hi hi' : Fin S → List (Bk n nt R) × Bool) (k j : Fin S)
    (h : ∀ m : Fin S, k.val < m.val → hi m = hi' m) :
    anchorOk cf hi k j = anchorOk cf hi' k j := by
  unfold anchorOk
  congr 1
  apply List.all_congr rfl
  intro m
  by_cases hm : k.val < m.val
  · rw [h m hm]
  · simp [hm]

theorem anchorsE_congr (hi hi' : Fin S → List (Bk n nt R) × Bool) (k : Fin S)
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

theorem stepE_congr (u v : OrdList (Bk n nt R)) (k : Fin S) (hi hi' : Fin S → List (Bk n nt R) × Bool)
    (h : ∀ m : Fin S, k.val < m.val → hi m = hi' m) :
    stepE cf u v k hi = stepE cf u v k hi' := by
  unfold stepE
  rw [anchorsE_congr cf hi hi' k h]

/-- Every slot's entry is one step from the entries above it. -/
theorem entry_eq (u v : OrdList (Bk n nt R)) (k : Fin S) :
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

/-- The leader test of `decidedCommitE` drops: an entry holds only leader blocks of its slot. -/
theorem decidedCommitE_eq (u v : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) :
    decidedCommitE cf u v k l = decide (l ∈ (entry cf u v k).1) := by
  unfold decidedCommitE
  by_cases h : l ∈ (entry cf u v k).1
  · have hl : isLeaderE cf u k l = true := by
      have h' := h
      rw [entry_eq] at h'
      simp only [stepE, List.mem_filter, Bool.and_eq_true] at h'
      exact h'.2.1
    simp [hl, h]
  · simp [h]

end Rule

end HydroExec


open HydroExec

/-! ### Quantifiers and choices over sets of blocks -/

section Members
variable {α κ : Type} [TSet α κ] [DecidableEq α]

theorem mem_iff_toList (a : α) (k : κ) : a ∈ k ↔ a ∈ TSet.toList k := TSet.toList_contains_iff a k

/-- `∀ a, a ∈ k → P a`, on the stored members. -/
instance (priority := high + 300) tsetBall (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a : α, a ∈ k → P a) :=
  decidable_of_iff ((TSet.toList k).all fun a => decide (P a)) (by
    simp only [List.all_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `∃ a, a ∈ k ∧ P a`, on the stored members. -/
instance (priority := high + 300) tsetBex (k : κ) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a : α, a ∈ k ∧ P a) :=
  decidable_of_iff ((TSet.toList k).any fun a => decide (P a)) (by
    simp only [List.any_eq_true, decide_eq_true_eq, mem_iff_toList])

/-- `∃ a, a ∈ k` (cert_unique), on the stored members. -/
instance (priority := high + 300) tsetNonempty (k : κ) : Decidable (∃ a : α, a ∈ k) :=
  decidable_of_iff ((TSet.toList k).any fun _ => true) (by
    simp only [List.any_eq_true, and_true, mem_iff_toList])

/-- `let a :| a ∈ k ∧ P a` (AddToView): the stored members with `P`. -/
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

/-- `let ps :| (∀ x ∈ ps, x ∈ u) ∧ (∀ x ∈ ps, g x + 1 = t) ∧ Q ps` (the parent choice of the
creation actions): the subsets of the members `x` of `u` with `g x + 1 = t` that satisfy `Q`.
Complete: a solution's members are such members of `u`, so it is one of their subsets
(`TSet.subsets_iff`). -/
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

abbrev ConfiguredTheory (n nv nt R S : Nat) : Type :=
  Theory (Fin n) (OrdList (Fin n)) (Fin nv) (Fin (R+1)) (Fin S) (Fin nt) (Bk n nt R) (OrdList (Bk n nt R))

instance {n nt k : Nat} [NeZero n] [NeZero nt] : Inhabited (V n nt k) :=
  ⟨mk k 0 0 0 OrdList.empty⟩

/-- The thresholds of `n` replicas at `f`, `c`, `k` (Model/Faults.lean). -/
abbrev cfgOf (n R S f c k : Nat) (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n) :
    Cfg n R S :=
  ⟨(n : Int) - f - c, (n : Int) - ((c + k) / 2 : Nat), (((n + f) / 2 + 1 : Nat) : Int),
    ((2 * f + c + 1 : Nat) : Int), ((f + (c + k) / 2 + 1 : Nat) : Int), slotRound, leader⟩

/-- `n` replicas (`allNodes` all of them), `nv` views, `nt` tags, rounds `0..R`, slots `0..S-1`, the fault
bounds `f`, `c`, the slack `k`, the Byzantine and crashed sets, and the schedule. -/
abbrev theoryOf (n nv nt R S f c k : Nat) (allNodes byz crashed : OrdList (Fin n))
    (slotRound : Fin S → Fin (R+1)) (leader : Fin S → Fin n) : ConfiguredTheory n nv nt R S :=
  let cf : Cfg n R S := cfgOf n R S f c k slotRound leader
  { N := n, AllNodes := allNodes, nodeUnion := TSet.union, f := f, c := c, slack := k, byz := byz, crashed := crashed,
    pAllow := (((c + k) / 2 : Nat) : Int), qDag := cf.qDag, qFast := cf.qFast,
    qCert := cf.qCert, qSlow := cf.qSlow, qWeak := cf.qWeak,
    MaxRound := R, MaxSlot := (S : Int) - 1,
    rv := fun r => (r.val : Int), sv := fun k => (k.val : Int), slotRound := slotRound,
    leader := leader, blt := bltE, mkB := fun r v s t => mk R r.val v t s,
    bRound := fun b => ⟨rnd R b, by have := rnd_le R b; omega⟩,
    bAuthor := auth R, bParents := refs R, bTag := tg R,
    authorsOf := authorsE, voteBlocks := voteBlocksE, votesAt := votesAtE,
    certificates := certificatesE cf, blamers := blamersE cf, Reaches := reachesE,
    weakVotes := weakVotesE, decidedCommit := decidedCommitE cf, decidedSkip := decidedSkipE cf }

/-- The pipelined schedule: slot `k` at round `k` (`S = R + 1`). -/
abbrev pipelined (R : Nat) : Fin (R+1) → Fin (R+1) := fun k => k

/-- `n` replicas `0..n-1`. -/
def allOf (n : Nat) : OrdList (Fin n) := ofL (List.finRange n)

abbrev configuredSorts (n nv nt R S : Nat) : Instantiation :=
  { node := Fin n, nset := OrdList (Fin n), viewer := Fin nv, rnd := Fin (R+1), slot := Fin S,
    tag := Fin nt, block := Bk n nt R, bset := OrdList (Bk n nt R) }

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

section Order
variable {n nt R : Nat}

theorem blt_irrefl (x : Bk n nt R) : ¬ bltE x x = true := by
  simp [bltE, Std.ReflCmp.compare_self]

theorem blt_trans (x y z : Bk n nt R) : bltE x y = true → bltE y z = true → bltE x z = true := by
  simp only [bltE, beq_iff_eq]
  exact fun h1 h2 => Std.TransCmp.lt_trans h1 h2

theorem blt_total (x y : Bk n nt R) : bltE x y = true ∨ x = y ∨ bltE y x = true := by
  simp only [bltE, beq_iff_eq]
  cases h : compare x y with
  | lt => exact Or.inl rfl
  | eq => exact Or.inr (Or.inl (Std.LawfulEqCmp.compare_eq_iff_eq.mp h))
  | gt => exact Or.inr (Or.inr (Std.OrientedCmp.gt_iff_lt.mp h))

end Order

section Rule
variable {n nt R S : Nat} (cf : Cfg n R S)

theorem authorsOf_def (s : OrdList (Bk n nt R)) (v : Fin n) :
    FinSet.mem v (authorsE s) = true ↔ ∃ b : Bk n nt R, b ∈ s ∧ auth R b = v := by
  show TSet.contains v (authorsE s) = true ↔ _
  rw [authorsE, contains_ofL, List.mem_map]
  simp only [mem_val]

theorem voteBlocks_def (cb l x : Bk n nt R) :
    x ∈ voteBlocksE cb l ↔ x ∈ refs R cb ∧ l ∈ refs R x := by
  rw [mem_val, voteBlocksE, ← tmem_iff, contains_ofL, List.mem_filter, ← tmem_iff]
  rfl

theorem votesAt_def (u : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) (x : Bk n nt R) :
    x ∈ votesAtE u l r ↔ x ∈ u ∧ ((rnd R x : Nat) : Int) = (r.val : Int) + 1 ∧ l ∈ refs R x := by
  rw [mem_val, votesAtE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩

theorem certificates_def (u : OrdList (Bk n nt R)) (l : Bk n nt R) (r : Fin (R+1)) (cb : Bk n nt R) :
    cb ∈ certificatesE cf u l r ↔ cb ∈ u ∧ ((rnd R cb : Nat) : Int) = (r.val : Int) + 2 ∧
      cf.qCert ≤ FinSet.card (authorsE (voteBlocksE cb l)) := by
  rw [mem_val, certificatesE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [isCertE, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩

/-- `IsLeaderBlock U k L` on the ladder. -/
abbrev IsLeader (u : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) : Prop :=
  l ∈ u ∧ (⟨rnd R l, by have := rnd_le R l; omega⟩ : Fin (R+1)) = cf.slotRound k ∧
    auth R l = cf.leader k

theorem isLeaderE_iff (u : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) :
    isLeaderE cf u k l = true ↔ IsLeader cf u k l := by
  unfold IsLeader
  simp only [isLeaderE, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem blamers_def (u : OrdList (Bk n nt R)) (k : Fin S) (q : Bk n nt R) :
    q ∈ blamersE cf u k ↔ q ∈ u ∧ ((rnd R q : Nat) : Int) = ((cf.slotRound k).val : Int) + 1 ∧
      ∀ j : Bk n nt R, j ∈ refs R q → ¬ IsLeader cf u k j := by
  rw [mem_val, blamersE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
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

theorem mem_lvl_zero (a t : Bk n nt R) : t ∈ (lvl a 0).val ↔ t = a := by
  rw [lvl, ← tmem_iff, contains_ofL]; simp

theorem mem_lvl_step (a t : Bk n nt R) (i : Nat) :
    t ∈ (lvl a (i+1)).val ↔ ∃ y ∈ (lvl a i).val, t ∈ (refs R y).val := by
  rw [lvl, ← tmem_iff, contains_ofL, List.mem_flatMap]

/-- One level down from `a` is one level down from a parent of `a`. -/
theorem mem_lvl_succ (a t : Bk n nt R) : ∀ i : Nat,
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

theorem rnd_of_mem_lvl (a : Bk n nt R) : ∀ (i : Nat) (t : Bk n nt R),
    t ∈ (lvl a i).val → rnd R t + i ≤ rnd R a
  | 0, t, h => by rw [mem_lvl_zero] at h; subst h; omega
  | i+1, t, h => by
    obtain ⟨y, hy, ht⟩ := (mem_lvl_step a t i).mp h
    have := rnd_of_mem_lvl a i y hy
    have := refs_lower R y t ht
    omega

theorem Reaches_def (a t : Bk n nt R) :
    reachesE a t = true ↔ a = t ∨ ∃ x : Bk n nt R, x ∈ refs R a ∧ reachesE x t = true := by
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

theorem weakVotes_def (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) (x : Bk n nt R) :
    x ∈ weakVotesE u a l r ↔ x ∈ u ∧ ((rnd R x : Nat) : Int) = (r.val : Int) + 1 ∧
      l ∈ refs R x ∧ reachesE a x = true := by
  rw [mem_val, weakVotesE, ← tmem_iff, contains_ofL, List.mem_filter, ← mem_val]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, ⟨by omega, h3⟩, h4⟩

/-- `CertifiedIn U A L r` on the ladder. -/
abbrev CertIn (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) : Prop :=
  ∃ cb : Bk n nt R, cb ∈ certificatesE cf u l r ∧ reachesE a cb = true

/-- `WeakLinked U A L r` on the ladder. -/
abbrev Weak (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) : Prop :=
  cf.qWeak ≤ FinSet.card (authorsE (weakVotesE u a l r))

theorem certifiedIn_iff (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) :
    certifiedInE cf u a l r = true ↔ CertIn cf u a l r := by
  simp only [certifiedInE, List.any_eq_true, CertIn, mem_val]

theorem weakE_iff (u : OrdList (Bk n nt R)) (a l : Bk n nt R) (r : Fin (R+1)) :
    weakE cf u a l r = true ↔ Weak cf u a l r := by
  simp only [weakE, decide_eq_true_eq]

theorem noCertE_iff (u : OrdList (Bk n nt R)) (k : Fin S) (a : Bk n nt R) :
    noCertE cf u k a = true ↔ ∀ l : Bk n nt R, IsLeader cf u k l → ¬ CertIn cf u a l (cf.slotRound k) := by
  simp only [noCertE, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h l hL hc
    have := h l ((mem_val l u).mp hL.1)
    rw [(isLeaderE_iff cf u k l).mpr hL, (certifiedIn_iff cf u a l _).mpr hc] at this
    simp at this
  · intro h l hl
    by_cases hL : isLeaderE cf u k l = true
    · right
      have := h l ((isLeaderE_iff cf u k l).mp hL)
      rw [← certifiedIn_iff] at this
      simpa using this
    · left; simpa using hL

theorem noWeakE_iff (u : OrdList (Bk n nt R)) (k : Fin S) (a : Bk n nt R) :
    noWeakE cf u k a = true ↔ ∀ l : Bk n nt R, IsLeader cf u k l → ¬ Weak cf u a l (cf.slotRound k) := by
  simp only [noWeakE, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h l hL hc
    have := h l ((mem_val l u).mp hL.1)
    rw [(isLeaderE_iff cf u k l).mpr hL, (weakE_iff cf u a l _).mpr hc] at this
    simp at this
  · intro h l hl
    by_cases hL : isLeaderE cf u k l = true
    · right
      have := h l ((isLeaderE_iff cf u k l).mp hL)
      rw [← weakE_iff] at this
      simpa using this
    · left; simpa using hL

theorem leastWeakE_iff (u : OrdList (Bk n nt R)) (k : Fin S) (a l : Bk n nt R) :
    leastWeakE cf u k a l = true ↔ ∀ l' : Bk n nt R, IsLeader cf u k l' →
      Weak cf u a l' (cf.slotRound k) → ¬ bltE l' l = true := by
  simp only [leastWeakE, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h l' hL hw hb
    have := h l' ((mem_val l' u).mp hL.1)
    rw [(isLeaderE_iff cf u k l').mpr hL, (weakE_iff cf u a l' _).mpr hw, hb] at this
    simp at this
  · intro h l' hl
    by_cases hL : isLeaderE cf u k l' = true
    · by_cases hw : weakE cf u a l' (cf.slotRound k) = true
      · right
        have := h l' ((isLeaderE_iff cf u k l').mp hL) ((weakE_iff cf u a l' _).mp hw)
        simpa using this
      · left; right; simpa using hw
    · left; left; simpa using hL

theorem mem_anchors (hi : Fin S → List (Bk n nt R) × Bool) (k j : Fin S) (a : Bk n nt R) :
    (j, a) ∈ anchorsE cf hi k ↔ (k.val : Int) < (j.val : Int) ∧
      ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧ a ∈ (hi j).1 ∧
      (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) → (hi m).2 = true) := by
  simp only [anchorsE, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    List.mem_map, Prod.mk.injEq, anchorOk, eligibleE, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨j', ⟨⟨h1, h2⟩, h3⟩, a', ha', rfl, rfl⟩
    refine ⟨by omega, by omega, ha', fun m hm1 hm2 hm3 => ?_⟩
    rcases h3 m trivial with h | h
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      omega
    · exact h
  · rintro ⟨h1, h2, h4, h3⟩
    refine ⟨j, ⟨⟨by omega, by omega⟩, fun m _ => ?_⟩, a, h4, rfl, rfl⟩
    by_cases hm : k.val < m.val ∧ m.val < j.val ∧ (cf.slotRound k).val + 2 < (cf.slotRound m).val
    · exact Or.inr (h3 m (by omega) (by omega) (by omega))
    · left
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

theorem any_anchors (hi : Fin S → List (Bk n nt R) × Bool) (k : Fin S)
    (P : Fin S × Bk n nt R → Bool) :
    (anchorsE cf hi k).any P = true ↔ ∃ j a, (j, a) ∈ anchorsE cf hi k ∧ P (j, a) = true := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨j, a⟩, h1, h2⟩; exact ⟨j, a, h1, h2⟩
  · rintro ⟨j, a, h1, h2⟩; exact ⟨(j, a), h1, h2⟩

theorem decidedCommit_def (u v : OrdList (Bk n nt R)) (k : Fin S) (l : Bk n nt R) :
    decidedCommitE cf u v k l = true ↔
      (IsLeader cf u k l ∧
        cf.qFast ≤ FinSet.card (authorsE (TSet.intersection (votesAtE u l (cf.slotRound k)) v))) ∨
      (IsLeader cf u k l ∧
        cf.qSlow ≤ FinSet.card (authorsE (TSet.intersection (certificatesE cf u l (cf.slotRound k)) v))) ∨
      (∃ (j : Fin S) (a : Bk n nt R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        IsLeader cf u k l ∧ CertIn cf u a l (cf.slotRound k)) ∨
      (∃ (j : Fin S) (a : Bk n nt R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        (∀ l' : Bk n nt R, IsLeader cf u k l' → ¬ CertIn cf u a l' (cf.slotRound k)) ∧
        IsLeader cf u k l ∧ Weak cf u a l (cf.slotRound k) ∧
        ∀ l' : Bk n nt R, IsLeader cf u k l' → Weak cf u a l' (cf.slotRound k) → ¬ bltE l' l = true) := by
  have e : decidedCommitE cf u v k l = true ↔ l ∈ (stepE cf u v k (fun j => entry cf u v j)).1 := by
    simp only [decidedCommitE_eq, decide_eq_true_eq]; rw [entry_eq]
  rw [e]
  simp only [stepE, List.mem_filter, ← mem_val, Bool.and_eq_true, Bool.or_eq_true, any_anchors,
    mem_anchors, isLeaderE_iff, fastE, slowE, decide_eq_true_eq, certifiedIn_iff, noCertE_iff,
    weakE_iff, leastWeakE_iff]
  simp only [decidedCommitE_eq, decidedSkipE, decide_eq_true_eq]
  constructor
  · rintro ⟨-, hL, ((hf | hs) | ⟨j, a, ⟨h1, h2, h3, h4⟩, hc⟩) | ⟨j, a, ⟨h1, h2, h3, h4⟩, ⟨hnc, hw⟩, ht⟩⟩
    · exact Or.inl ⟨hL, hf⟩
    · exact Or.inr (Or.inl ⟨hL, hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, a, h1, h2, h3, h4, hL, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, a, h1, h2, h3, h4, hnc, hL, hw, ht⟩))
  · rintro (⟨hL, hf⟩ | ⟨hL, hs⟩ | ⟨j, a, h1, h2, h3, h4, hL, hc⟩ |
        ⟨j, a, h1, h2, h3, h4, hnc, hL, hw, ht⟩)
    · exact ⟨hL.1, hL, Or.inl (Or.inl (Or.inl hf))⟩
    · exact ⟨hL.1, hL, Or.inl (Or.inl (Or.inr hs))⟩
    · exact ⟨hL.1, hL, Or.inl (Or.inr ⟨j, a, ⟨h1, h2, h3, h4⟩, hc⟩)⟩
    · exact ⟨hL.1, hL, Or.inr ⟨j, a, ⟨h1, h2, h3, h4⟩, ⟨hnc, hw⟩, ht⟩⟩

theorem decidedSkip_def (u v : OrdList (Bk n nt R)) (k : Fin S) :
    decidedSkipE cf u v k = true ↔
      cf.qFast ≤ FinSet.card (authorsE (TSet.intersection (blamersE cf u k) v)) ∨
      (∃ (j : Fin S) (a : Bk n nt R), (k.val : Int) < (j.val : Int) ∧
        ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound j).val : Int) ∧
        decidedCommitE cf u v j a = true ∧
        (∀ m : Fin S, (k.val : Int) < (m.val : Int) → (m.val : Int) < (j.val : Int) →
          ((cf.slotRound k).val : Int) + 2 < ((cf.slotRound m).val : Int) →
            decidedSkipE cf u v m = true) ∧
        (∀ l : Bk n nt R, IsLeader cf u k l → ¬ CertIn cf u a l (cf.slotRound k)) ∧
        ∀ l : Bk n nt R, IsLeader cf u k l → ¬ Weak cf u a l (cf.slotRound k)) := by
  have e : decidedSkipE cf u v k = true ↔ (stepE cf u v k (fun j => entry cf u v j)).2 = true := by
    simp only [decidedSkipE]; rw [entry_eq]
  rw [e]
  simp only [stepE, Bool.or_eq_true, Bool.and_eq_true, any_anchors, mem_anchors, skipE,
    decide_eq_true_eq, noCertE_iff, noWeakE_iff]
  simp only [decidedCommitE_eq, decidedSkipE, decide_eq_true_eq]
  constructor
  · rintro (hd | ⟨j, a, ⟨h1, h2, h3, h4⟩, hnc, hnw⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨j, a, h1, h2, h3, h4, hnc, hnw⟩
  · rintro (hd | ⟨j, a, h1, h2, h3, h4, hnc, hnw⟩)
    · exact Or.inl hd
    · exact Or.inr ⟨j, a, ⟨h1, h2, h3, h4⟩, hnc, hnw⟩

end Rule
end Witness

abbrev ConfiguredAssumptions (n nv nt R S : Nat) [NeZero n] [NeZero nv] [NeZero nt] [NeZero S]
    (th : ConfiguredTheory n nv nt R S) : Prop :=
  Assumptions (ρ := ConfiguredTheory n nv nt R S) (Fin n) (OrdList (Fin n)) (Fin nv) (Fin (R+1)) (Fin S)
    (Fin nt) (Bk n nt R) (OrdList (Bk n nt R)) th

/-- The model's assumptions hold for `theoryOf`, for every size, given the instance's own facts:
the replica set, the fault model and the schedule's `mono`, `keyed` and `unbounded` (on rounds
`0..R`). -/
theorem assumptionsOf (n nv nt R S f c k : Nat) [NeZero n] [NeZero nv] [NeZero nt] [NeZero S]
    (allNodes byz crashed : OrdList (Fin n)) (slotRound : Fin S → Fin (R+1))
    (leader : Fin S → Fin n)
    (hall : ∀ v : Fin n, TLA.FinSet.mem v allNodes = true)
    (hcard : TLA.FinSet.card allNodes = (n : Int)) (hrep : 3 * f + 2 * c + k + 1 ≤ n)
    (hbyz : TLA.FinSet.card byz ≤ (f : Int)) (hcr : TLA.FinSet.card crashed ≤ (c : Int))
    (hdisj : ∀ v : Fin n, ¬ (TLA.FinSet.mem v byz = true ∧ TLA.FinSet.mem v crashed = true))
    (hmono : ∀ k j : Fin S, k.val ≤ j.val → (slotRound k).val ≤ (slotRound j).val)
    (hkeyed : ∀ k j : Fin S, slotRound k = slotRound j ∧ leader k = leader j → k = j)
    (hunb : ∀ x : Nat, x ≤ R → ∃ k : Fin S, x ≤ (slotRound k).val) :
    ConfiguredAssumptions n nv nt R S
      (theoryOf n nv nt R S f c k allNodes byz crashed slotRound leader) := by
  have hS : 0 < S := Nat.pos_of_neZero S
  have L := Witness.lawfulSets (α := Fin n)
  refine ⟨hall, hcard, Int.natCast_nonneg f, Int.natCast_nonneg c, Int.natCast_nonneg k, hdisj,
    ?_, hbyz, hcr, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkeyed, ?_,
    Witness.blt_irrefl, Witness.blt_trans, Witness.blt_total,
    L.ext, L.mem_empty, L.mem_insert, L.mem_remove, L.mem_inter, L.card_nonneg, L.card_empty,
    L.card_insert, L.card_remove,
    Witness.nset_mem_union, Witness.nset_card_zero, Witness.nset_card_subset,
    Witness.nset_card_union_inter,
    Witness.bset_ext, Witness.bset_mem_empty, Witness.bset_mem_insert,
    Witness.bset_mem_intersection,
    ?_, fun b => eta R b, ?_,
    Witness.authorsOf_def, Witness.voteBlocks_def, ?_, ?_, ?_, Witness.Reaches_def, ?_, ?_, ?_⟩
  · show 3 * (f : Int) + 2 * c + k + 1 ≤ (n : Int); omega
  · show 2 * (((c + k) / 2 : Nat) : Int) ≤ (c : Int) + k ∧ (c : Int) + k ≤ 2 * (((c + k) / 2 : Nat) : Int) + 1
    omega
  · rfl
  · rfl
  · show 2 * (((n + f) / 2 + 1 : Nat) : Int) ≤ (n : Int) + f + 2 ∧
      (n : Int) + f + 1 ≤ 2 * (((n + f) / 2 + 1 : Nat) : Int)
    omega
  · show (((2 * f + c + 1 : Nat)) : Int) = 2 * (f : Int) + c + 1; omega
  · show (((f + (c + k) / 2 + 1 : Nat)) : Int) = (f : Int) + (((c + k) / 2 : Nat) : Int) + 1; omega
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
  · intro x h1 h2
    have h2' : x ≤ (R : Int) := h2
    obtain ⟨k, hk⟩ := hunb x.toNat (by omega)
    exact ⟨k, show x ≤ ((slotRound k).val : Int) by omega⟩
  · intro r v s t h
    have h' : ∀ x, x ∈ s.val → rnd R x < r.val := fun x hx => by
      have := h x ((Witness.mem_val x s).mpr hx); simpa using this
    obtain ⟨h1, h2, h3, h4⟩ := fields R r.val v t s (by have := r.isLt; omega) h'
    exact ⟨Fin.ext h1, h2, h4, h3⟩
  · intro b x h
    have := refs_lower R b x ((Witness.mem_val x _).mp h)
    simpa using this
  · intro u l r x
    exact Witness.votesAt_def u l r x
  · intro u l r cb
    exact Witness.certificates_def _ u l r cb
  · intro u k q
    exact Witness.blamers_def _ u k q
  · intro u a l r x
    exact Witness.weakVotes_def u a l r x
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

theorem pipelined_unbounded (R : Nat) : ∀ x : Nat, x ≤ R → ∃ k : Fin (R+1), x ≤ (pipelined R k).val :=
  fun x h => ⟨⟨x, by omega⟩, Nat.le_refl x⟩

/-! ### Instances -/

/-- The validation instance: `n = 2`, `f = c = k = 0` (no faulty replica), two views, one tag,
rounds `0..4`, slot `k` at round `k` led by `k mod 2`. The search closes, and slots are committed
directly (fast and slow) and indirectly. -/
abbrev n2r4Theory : ConfiguredTheory 2 2 1 4 5 :=
  theoryOf 2 2 1 4 5 0 0 0 (allOf 2) (ofL []) (ofL []) (pipelined 4) (fun k => ⟨k.val % 2, by omega⟩)
abbrev n2r4Sorts : Instantiation := configuredSorts 2 2 1 4 5
abbrev BkN2R4 := Bk 2 1 4

theorem n2r4Assumptions : ConfiguredAssumptions 2 2 1 4 5 n2r4Theory :=
  assumptionsOf 2 2 1 4 5 0 0 0 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (pipelined_mono 4) (pipelined_keyed 4 2 _) (pipelined_unbounded 4)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 2 1 4 5 n2r4Theory) :=
  ⟨n2r4Assumptions⟩

/-- `n = 4`, `f = 1`, replica 3 Byzantine, two views, two tags, round 0 only (one slot, led by
replica 0). Every action fires (the Byzantine replica equivocates) and the search closes; nothing
is decided. -/
abbrev n4r0Theory : ConfiguredTheory 4 2 2 0 1 :=
  theoryOf 4 2 2 0 1 1 0 0 (allOf 4) (ofL [3]) (ofL []) (pipelined 0) (fun _ => 0)
abbrev n4r0Sorts : Instantiation := configuredSorts 4 2 2 0 1
abbrev BkN4R0 := Bk 4 2 0

theorem n4r0Assumptions : ConfiguredAssumptions 4 2 2 0 1 n4r0Theory :=
  assumptionsOf 4 2 2 0 1 1 0 0 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (pipelined_mono 0) (pipelined_keyed 0 4 _) (pipelined_unbounded 0)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 4 2 2 0 1 n4r0Theory) :=
  ⟨n4r0Assumptions⟩

/-- `n = 2`, `f = c = k = 0`, two views, one tag, rounds `0..3` (slots `0..3`). -/
abbrev n2r3Theory : ConfiguredTheory 2 2 1 3 4 :=
  theoryOf 2 2 1 3 4 0 0 0 (allOf 2) (ofL []) (ofL []) (pipelined 3) (fun k => ⟨k.val % 2, by omega⟩)
abbrev n2r3Sorts : Instantiation := configuredSorts 2 2 1 3 4
abbrev BkN2R3 := Bk 2 1 3

theorem n2r3Assumptions : ConfiguredAssumptions 2 2 1 3 4 n2r3Theory :=
  assumptionsOf 2 2 1 3 4 0 0 0 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (pipelined_mono 3) (pipelined_keyed 3 2 _) (pipelined_unbounded 3)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 2 2 1 3 4 n2r3Theory) :=
  ⟨n2r3Assumptions⟩

/-- `n = 3`, `c = 1`, replica 2 crashed (never equivocates), two views, one tag, rounds `0..2`,
slot `k` at round `k` led by `k mod 3`. Skips are possible; the search does not close (bounded
runs only). -/
abbrev n3c1r2Theory : ConfiguredTheory 3 2 1 2 3 :=
  theoryOf 3 2 1 2 3 0 1 0 (allOf 3) (ofL []) (ofL [2]) (pipelined 2) (fun k => ⟨k.val % 3, by omega⟩)
abbrev n3c1r2Sorts : Instantiation := configuredSorts 3 2 1 2 3
abbrev BkN3R2 := Bk 3 1 2

theorem n3c1r2Assumptions : ConfiguredAssumptions 3 2 1 2 3 n3c1r2Theory :=
  assumptionsOf 3 2 1 2 3 0 1 0 _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (pipelined_mono 2) (pipelined_keyed 2 3 _) (pipelined_unbounded 2)

instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions (ConfiguredAssumptions 3 2 1 2 3 n3c1r2Theory) :=
  ⟨n3c1r2Assumptions⟩
