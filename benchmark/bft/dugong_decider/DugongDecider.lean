import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! The parameterized Decider of Dugong (Algorithm 1 of *Dugong: Composing Uncertified DAG
Consensus*) as formalized in lean-dag (gdanezis/lean-dag `48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa`,
MIT): the parameters `Params` of `Scheme/Model/Params.lean`, the vote-selection rule `VoteSel` and
the anchored rule `schemeAnchored` of `Scheme/Model/Rule.lean`, read as the decision relation
`Decided` of `Common/Anchored.lean`, over the block records and views of `Common/BlockRecord.lean`
and the slot schedule of `Common/Slots.lean`. The goal is lean-dag's `Properties.Agree` for that
rule, under the hypotheses of `Scheme.Sufficiency.CoveredAgree` (`Params.Tolerates`, the validity
facts `Mechanised.pred` and `Quorate q`). lean-dag's model is not a transition system; this one
builds its configurations one block at a time (PORTING_NOTES.md, "Correspondence argument").

* Validators are the sort `node`; `nset` holds finite sets of validators (`TLA.FinSet`), `AllNodes`
  all of them. `byz` is the complement of lean-dag's honest set; `f` bounds it.
* The six parameters are `W` (`waveLength`), `voteIsCert`, `commitT`, `skipT`, `certT` and
  `linkT` (`commitThreshold`, `skipThreshold`, `certThreshold`, `linkSize`); `q` is the parent
  quorum. lean-dag's parameters are naturals; here they are integers assumed nonnegative.
* Rounds (`ℕ`) are the sort `rnd`, through the injective `rv` onto `0..MaxRound`; slots are the
  sort `slot`, through the injective `sv` onto `0..MaxSlot`, with `Slots.slotRound` and
  `Slots.leader` (several slots may share a round).
* A block id is its content: the record sort `block` with the constructor `mkB` and the reads
  `bRound`, `bCreator`, `bRefs`, `bPayload` (`Block`, `U.block` the identity). `bset` holds finite
  sets of blocks (Veil's `TSet`). `bLt` is the linear order of `BlockId`.
* `created` is `U.ids`. lean-dag's `Agree` reads two views of `U`; `view o` is the `ids` of the view
  held by observer `o`.
* `selects u b a r x` is `σ.sel U b a r = some x` for the vote-selection rule `σ`, with the fields
  of `VoteSel` as its laws.
* The rule's derived sets and relations are constants under lean-dag's names, each with its
  definition as a law. `Reaches`, `decidedCommit` and `decidedSkip` are least fixed points in
  lean-dag; their one-unfolding laws determine them because rounds and slots are bounded and
  references go down a round (PORTING_NOTES.md, "The laws determine the relations"). -/
veil module DugongDeciderConcrete

type node
type nset
type rnd
type slot
type payload
type block
type bset
type obs
instantiate ns : TLA.FinSet node nset
instantiate bs : TSet block bset
open TLA

-- Validator: `AllNodes` holds every node, N = Fintype.card Validator.
immutable individual N : Int
immutable individual AllNodes : nset
immutable function nodeUnion : nset → nset → nset
-- The validators outside the honest set, and their bound f (Params.Tolerates).
immutable individual f : Int
immutable individual byz : nset
-- The parent quorum q (Validity.Quorate q).
immutable individual q : Int
-- Params: waveLength, voteIsCert, commitThreshold, skipThreshold, certThreshold, linkSize.
immutable individual W : Int
immutable individual voteIsCert : Bool
immutable individual commitT : Int
immutable individual skipT : Int
immutable individual certT : Int
immutable individual linkT : Int
-- Params.voteOffset.
immutable individual voteOff : Int
-- Rounds 0..MaxRound through `rv`; slots 0..MaxSlot through `sv`.
immutable individual MaxRound : Int
immutable individual MaxSlot : Int
immutable function rv : rnd → Int
immutable function sv : slot → Int
-- Slots: slotRound and leader (kind, which schemeAnchored never reads, is left out).
immutable function slotRound : slot → rnd
immutable function leader : slot → node

-- Block records {round, creator, refs, payload}.
immutable function mkB : rnd → node → bset → payload → block
immutable function bRound : block → rnd
immutable function bCreator : block → node
immutable function bRefs : block → bset
immutable function bPayload : block → payload
-- LinearOrder BlockId: bLt x y is x < y.
immutable relation bLt : block → block → Bool

-- creatorsOf blk s = s.image (fun i => (blk i).creator)
immutable function creatorsOf : bset → nset
-- Reaches U = ReflTransGen (fun i j => j ∈ (U.block i).refs); x ∈ history U b is Reaches b x.
immutable relation Reaches : block → block → Bool
-- The vote-selection rule σ (VoteSel): selects U b a r x is σ.sel U b a r = some x.
immutable relation selects : bset → block → node → rnd → block → Bool
-- carriedVotes U (σ.Votes U) C L = (U.block C).refs.filter (fun b => σ.Votes U b L)
immutable function carried : bset → block → block → bset
-- certsAt p σ U L r = (blocksAt U (r + (p.waveLength - 1))).filter (fun C => IsCert p σ U C L)
immutable function certsAt : bset → block → rnd → bset
-- linkCerts p σ U A L r = (certsAt p σ U L r).filter (fun C => C ∈ history U A)
immutable function linkCerts : bset → block → block → rnd → bset
-- blamersAt p σ U k = (blocksAt U (S.slotRound k + p.voteOffset)).filter
--                       (fun b => σ.sel U b (S.leader k) (S.slotRound k) = none)
immutable function blamersAt : bset → slot → bset
-- Decided U V k (some L) and Decided U V k none, at schemeAnchored p σ.
immutable relation decidedCommit : bset → bset → slot → block → Bool
immutable relation decidedSkip : bset → bset → slot → Bool

-- U.ids
individual created : bset
-- The ids of the view observer o holds.
function view : obs → bset

#gen_state

-- σ.Votes U b L = (σ.sel U b (U.block L).creator (U.block L).round = some L)
theory ghost relation Votes (u : bset) (b l : block) := selects u b (bCreator l) (bRound l) l

-- IsCert p σ U C L = if p.voteIsCert then σ.Votes U C L
--                    else CarriesVotes U (σ.Votes U) p.certThreshold C L
--   (CarriesVotes U Vote t C L = t ≤ (creatorsOf U.block (carriedVotes U Vote C L)).card)
theory ghost relation IsCert (u : bset) (c l : block) :=
  (voteIsCert → Votes u c l) ∧
    (¬ voteIsCert → certT ≤ FinSet.card (creatorsOf (carried u c l)))

-- IsLeaderBlock U k L = L ∈ U.ids ∧ (U.block L).round = S.slotRound k ∧ (U.block L).creator = S.leader k
theory ghost relation IsLeaderBlock (u : bset) (k : slot) (l : block) :=
  l ∈ u ∧ bRound l = slotRound k ∧ bCreator l = leader k

-- schemeAnchored.Commit U V L r _ = HoldsAtLeast U V p.commitThreshold (certsAt p σ U L r)
--   = p.commitThreshold ≤ (creatorsOf U.block (certsAt p σ U L r ∩ V.ids)).card
theory ghost relation Commit (u v : bset) (l : block) (r : rnd) :=
  commitT ≤ FinSet.card (creatorsOf (TSet.intersection (certsAt u l r) v))

-- schemeAnchored.Skip U V _ k = HoldsAtLeast U V p.skipThreshold (blamersAt p σ U k)
theory ghost relation Skip (u v : bset) (k : slot) :=
  skipT ≤ FinSet.card (creatorsOf (TSet.intersection (blamersAt u k) v))

-- schemeAnchored.Link _ U A L S k
--   = p.linkSize ≤ (creatorsOf U.block (linkCerts p σ U A L (S.slotRound k))).card
theory ghost relation Link (u : bset) (a l : block) (k : slot) :=
  linkT ≤ FinSet.card (creatorsOf (linkCerts u a l (slotRound k)))

-- Least U A 0 k L = ∀ L', IsLeaderBlock U k L' → Link 0 U A L' S k → ¬ tie 0 L' L,
-- with schemeAnchored.tie _ L L' = L < L'.
theory ghost relation Least (u : bset) (a : block) (k : slot) (l : block) :=
  ∀ l2 : block, IsLeaderBlock u k l2 → Link u a l2 k → ¬ bLt l2 l

-- Eligible k j = EligibleAt (schemeAnchored.waveAt (S.kind k)) k j
--   = S.slotRound k + (p.waveLength - 1) < S.slotRound j
theory ghost relation Eligible (k j : slot) := rv (slotRound k) + (W - 1) < rv (slotRound j)

-- The validators: AllNodes is every node.
assumption [AllNodes_all] ∀ v : node, FinSet.mem v AllNodes
assumption [AllNodes_card] FinSet.card AllNodes = N
-- The naturals of lean-dag (f, q and the parameters) are nonnegative.
assumption [nat_nonneg] 0 ≤ f ∧ 0 ≤ q ∧ 0 ≤ W ∧ 0 ≤ commitT ∧ 0 ≤ skipT ∧ 0 ≤ certT ∧ 0 ≤ linkT

-- Params.Tolerates honest f q: honestᶜ.card ≤ f, q ≤ Fintype.card Validator, and
-- p.Covered (Fintype.card Validator) f q, where (Scheme/Model/Params.lean)
--   TwoRound p n f q        = n + f + 1 ≤ skip + link ∧ n + f + 1 ≤ commit + link ∧
--                             link + n + f ≤ commit + q
--   ThreeRound p n f q      = n + f + 1 ≤ 2 * cert ∧ n + f + 1 ≤ skip + cert ∧ n + f + 1 ≤ commit + q
--   TwoRoundCrash p n q     = n + 1 ≤ skip + link ∧ link + n ≤ commit + q
--   ThreeRoundCrash p n q   = n + 1 ≤ skip + cert ∧ n + 1 ≤ commit + q
--   Covered p n f q =
--       (voteIsCert ∧ 2 ≤ waveLength ∧ 1 ≤ link ∧ TwoRound p n f q)
--     ∨ (¬ voteIsCert ∧ 3 ≤ waveLength ∧ link = 1 ∧ ThreeRound p n f q)
--     ∨ (voteIsCert ∧ 2 ≤ waveLength ∧ 1 ≤ link ∧ f = 0 ∧ TwoRoundCrash p n q)
--     ∨ (¬ voteIsCert ∧ 3 ≤ waveLength ∧ link = 1 ∧ 1 ≤ cert ∧ f = 0 ∧ ThreeRoundCrash p n q)
assumption [tolerates_byz] FinSet.card byz ≤ f
assumption [tolerates_q] q ≤ N
assumption [tolerates_covered]
  (voteIsCert ∧ 2 ≤ W ∧ 1 ≤ linkT ∧
    N + f + 1 ≤ skipT + linkT ∧ N + f + 1 ≤ commitT + linkT ∧ linkT + N + f ≤ commitT + q) ∨
  (¬ voteIsCert ∧ 3 ≤ W ∧ linkT = 1 ∧
    N + f + 1 ≤ 2 * certT ∧ N + f + 1 ≤ skipT + certT ∧ N + f + 1 ≤ commitT + q) ∨
  (voteIsCert ∧ 2 ≤ W ∧ 1 ≤ linkT ∧ f = 0 ∧
    N + 1 ≤ skipT + linkT ∧ linkT + N ≤ commitT + q) ∨
  (¬ voteIsCert ∧ 3 ≤ W ∧ linkT = 1 ∧ 1 ≤ certT ∧ f = 0 ∧
    N + 1 ≤ skipT + certT ∧ N + 1 ≤ commitT + q)
-- Validity.Quorate q: 0 < q (its quorum field is the creation guard).
assumption [quorate_pos] 0 < q
-- Params.voteOffset p = if p.voteIsCert then p.waveLength - 1 else max 1 (p.waveLength - 2),
-- in ℕ; the cases below are its values at waveLength ≥ 2.
assumption [voteOff_def]
  (voteIsCert → voteOff = W - 1) ∧
    (¬ voteIsCert → (3 ≤ W → voteOff = W - 2) ∧ (W < 3 → voteOff = 1))

-- Rounds and slots: `rv` and `sv` index 0..MaxRound and 0..MaxSlot one to one.
assumption [rv_range] ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ MaxRound
assumption [rv_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxRound → ∃ r : rnd, rv r = x
assumption [rv_injective] ∀ r s : rnd, rv r = rv s → r = s
assumption [sv_range] ∀ k : slot, 0 ≤ sv k ∧ sv k ≤ MaxSlot
assumption [sv_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxSlot → ∃ k : slot, sv k = x
assumption [sv_injective] ∀ k j : slot, sv k = sv j → k = j
-- Slots.mono: Monotone slotRound; Slots.keyed: Injective (fun k => (slotRound k, leader k)).
assumption [slots_mono] ∀ k j : slot, sv k ≤ sv j → rv (slotRound k) ≤ rv (slotRound j)
assumption [slots_keyed] ∀ k j : slot, slotRound k = slotRound j ∧ leader k = leader j → k = j

-- Validator sets use lean-dag's Finset cardinality laws for quorum arguments.
assumption [nset_ext] ∀ (a b : nset), (∀ x : node, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [nset_mem_empty] ∀ x : node, ¬ FinSet.mem x (FinSet.empty : nset)
assumption [nset_mem_insert] ∀ (x y : node) (s : nset),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [nset_mem_inter] ∀ (x : node) (a b : nset),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [nset_mem_union] ∀ (x : node) (a b : nset),
  FinSet.mem x (nodeUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [nset_card_nonneg] ∀ s : nset, 0 ≤ FinSet.card s
assumption [nset_card_zero] ∀ s : nset, FinSet.card s = 0 ↔ ∀ x : node, ¬ FinSet.mem x s
assumption [nset_card_insert] ∀ (x : node) (s : nset),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [nset_card_subset] ∀ (a b : nset),
  (∀ x : node, FinSet.mem x a → FinSet.mem x b) → FinSet.card a ≤ FinSet.card b
assumption [nset_card_union_inter] ∀ (a b : nset),
  FinSet.card (nodeUnion a b) + FinSet.card (FinSet.inter a b) = FinSet.card a + FinSet.card b
-- Finite sets of blocks: extensionality, {}, insert, intersection.
assumption [bset_ext] ∀ (a b : bset), (∀ x : block, x ∈ a ↔ x ∈ b) → a = b
assumption [bset_mem_empty] ∀ x : block, ¬ x ∈ (TSet.empty : bset)
assumption [bset_mem_insert] ∀ (x y : block) (s : bset), x ∈ TSet.insert y s ↔ x = y ∨ x ∈ s
assumption [bset_mem_intersection] ∀ (x : block) (s t : bset),
  x ∈ TSet.intersection s t ↔ x ∈ s ∧ x ∈ t

-- Block records. The sort holds the records whose references are at lower rounds
-- (`block_refs_lower`); for such fields the reads recover the constructor's arguments, and a
-- block is its fields.
assumption [block_fields] ∀ (r : rnd) (v : node) (s : bset) (p : payload),
  (∀ x : block, x ∈ s → rv (bRound x) < rv r) →
    bRound (mkB r v s p) = r ∧ bCreator (mkB r v s p) = v ∧ bRefs (mkB r v s p) = s ∧
      bPayload (mkB r v s p) = p
assumption [block_eta] ∀ b : block, mkB (bRound b) (bCreator b) (bRefs b) (bPayload b) = b
assumption [block_refs_lower] ∀ (b x : block), x ∈ bRefs b → rv (bRound x) < rv (bRound b)
-- LinearOrder BlockId, strict: irreflexive, transitive, total.
assumption [bLt_irrefl] ∀ x : block, ¬ bLt x x
assumption [bLt_trans] ∀ x y z : block, bLt x y → bLt y z → bLt x z
assumption [bLt_total] ∀ x y : block, x ≠ y → bLt x y ∨ bLt y x

-- The rule's sets and relations, by their definitions.
assumption [creatorsOf_def] ∀ (s : bset) (v : node),
  FinSet.mem v (creatorsOf s) ↔ ∃ b : block, b ∈ s ∧ bCreator b = v
-- Reaches: Relation.ReflTransGen of `j ∈ refs i`, one unfolding.
assumption [Reaches_def] ∀ (a b : block),
  Reaches a b ↔ a = b ∨ ∃ x : block, x ∈ bRefs a ∧ Reaches x b
-- VoteSel: sel is a function (Option), and its fields below, sound and complete.
assumption [selects_fun] ∀ (u : bset) (b : block) (a : node) (r : rnd) (x y : block),
  selects u b a r x → selects u b a r y → x = y
assumption [selects_below] ∀ (u : bset) (b : block) (a : node) (r : rnd) (x : block),
  rv (bRound b) ≤ rv r → ¬ selects u b a r x
assumption [selects_sound] ∀ (u : bset) (b : block) (a : node) (r : rnd) (x : block),
  selects u b a r x → Reaches b x ∧ bCreator x = a ∧ bRound x = r
assumption [selects_complete] ∀ (u : bset) (b : block) (a : node) (r : rnd),
  b ∈ u → rv r < rv (bRound b) → (∀ y : block, ¬ selects u b a r y) →
    ∀ x : block, Reaches b x → bCreator x = a → bRound x ≠ r
assumption [carried_def] ∀ (u : bset) (c l x : block),
  x ∈ carried u c l ↔ x ∈ bRefs c ∧ Votes u x l
assumption [certsAt_def] ∀ (u : bset) (l : block) (r : rnd) (c : block),
  c ∈ certsAt u l r ↔ c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧ IsCert u c l
assumption [linkCerts_def] ∀ (u : bset) (a l : block) (r : rnd) (c : block),
  c ∈ linkCerts u a l r ↔ c ∈ certsAt u l r ∧ Reaches a c
assumption [blamersAt_def] ∀ (u : bset) (k : slot) (b : block),
  b ∈ blamersAt u k ↔ b ∈ u ∧ rv (bRound b) = rv (slotRound k) + voteOff ∧
    ∀ x : block, ¬ selects u b (leader k) (slotRound k) x

-- Decided (Common/Anchored.lean) at schemeAnchored p σ: waveAt = waveLength - 1, rungs = 1,
-- Commit, Skip, Link as above, tie _ L L' = L < L'. Its four constructors:
--   directCommit   : IsLeaderBlock U k L → Commit U V L (slotRound k) (kind k) → Decided U V k (some L)
--   directSkip     : Skip U V S k → Decided U V k none
--   indirectCommit : k < j → Eligible k j → Decided U V j (some A) →
--                    (∀ m, k < m → m < j → Eligible k m → Decided U V m none) →
--                    i < rungs → (∀ i' < i, RungEmpty U A i' k) →
--                    IsLeaderBlock U k L → Link i U A L S k → Least U A i k L → Decided U V k (some L)
--   indirectSkip   : k < j → Eligible k j → Decided U V j (some A) →
--                    (∀ m, k < m → m < j → Eligible k m → Decided U V m none) →
--                    (∀ i < rungs, RungEmpty U A i k) → Decided U V k none
-- At one rung, i = 0: `∀ i' < 0` is vacuous, and
-- RungEmpty U A 0 k = ∀ L, IsLeaderBlock U k L → ¬ Link 0 U A L S k. One unfolding each:
assumption [decidedCommit_def] ∀ (u v : bset) (k : slot) (l : block),
  decidedCommit u v k l ↔
    (IsLeaderBlock u k l ∧ Commit u v l (slotRound k)) ∨
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      IsLeaderBlock u k l ∧ Link u a l k ∧ Least u a k l)
assumption [decidedSkip_def] ∀ (u v : bset) (k : slot),
  decidedSkip u v k ↔
    Skip u v k ∨
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      ∀ l : block, IsLeaderBlock u k l → ¬ Link u a l k)

-- The empty universe, with every view empty.
after_init {
  created := TSet.empty
  view O := TSet.empty
}

-- A correct validator `v` creates its block of round `r`: valid against the universe, and, since
-- `v` is correct, the only block of `v` at `r` (BlockRecord.no_equivocation). The choice of `refs`
-- is BlockRecord.complete for the new block, then ValidAt q Clause.none of mkB r v refs _
-- (Common/BlockRecord.lean):
--   predecessor : ∀ i ∈ b.refs, (blk i).round + 1 = b.round
--   quorum      : 0 < b.round → q ≤ (creators blk b).card
--   clause      : Clause.none blk b = True
action CreateCorrect (v : node) (r : rnd) (pl : payload) {
  require ¬ FinSet.mem v byz
  let refs : bset :| (∀ x : block, x ∈ refs → x ∈ created) ∧
    (∀ x : block, x ∈ refs → rv (bRound x) + 1 = rv r) ∧
    (0 < rv r → q ≤ FinSet.card (creatorsOf refs))
  require ∀ b : block, b ∈ created → bCreator b = v → bRound b ≠ r
  created := TSet.insert (mkB r v refs pl) created
}

-- A validator `v` outside the honest set creates any valid block of round `r` (the same choice of
-- `refs`), possibly one of several at `r`.
action CreateByzantine (v : node) (r : rnd) (pl : payload) {
  require FinSet.mem v byz
  let refs : bset :| (∀ x : block, x ∈ refs → x ∈ created) ∧
    (∀ x : block, x ∈ refs → rv (bRound x) + 1 = rv r) ∧
    (0 < rv r → q ≤ FinSet.card (creatorsOf refs))
  require ¬ (mkB r v refs pl ∈ created)
  created := TSet.insert (mkB r v refs pl) created
}

-- Observer `o` adds a block of the universe to its view once its view holds all the block's
-- references (BlockRecord.View: subset_ids and complete).
action AddToView (o : obs) {
  let b : block :| b ∈ created ∧ ¬ (b ∈ view o) ∧ ∀ x : block, x ∈ bRefs b → x ∈ view o
  view o := TSet.insert b (view o)
}

-- Properties.Agree ((schemeAnchored p σ).toDagRule): Decided S V₁ k v₁ → Decided S V₂ k v₂ → v₁ = v₂,
-- for the views of any two observers, split by the shape of v₁ and v₂ (none = none holds). A
-- committed block is a leader block, so a member of U (IsLeaderBlock U k L includes L ∈ U.ids,
-- decidedCommit_def): the bounds `∈ created` on the committed blocks only bound the quantifiers.
safety [agree_commit] ∀ (o1 o2 : obs) (k : slot) (l1 : block), l1 ∈ created →
  decidedCommit created (view o1) k l1 →
    ∀ l2 : block, l2 ∈ created → decidedCommit created (view o2) k l2 → l1 = l2
safety [agree_commit_skip] ∀ (o1 o2 : obs) (k : slot) (l : block), l ∈ created →
  decidedCommit created (view o1) k l → ¬ decidedSkip created (view o2) k

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DugongDeciderConcrete
