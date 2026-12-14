import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet
import VeilChain
import ShrinkVCPremises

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

veil module DugongDecider

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- lemma module DgCount
section
theorem dg_card_pos_mem {node nset : Type} [TLA.FinSet node nset]
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (X : nset) (h : 1 ≤ TLA.FinSet.card X) :
    ∃ c : node, TLA.FinSet.mem c X = true := by
  by_contra hne
  push_neg at hne
  have h0 : TLA.FinSet.card X = 0 := by
    rw [h_card_zero]
    intro x
    have := hne x
    simpa using this
  omega

theorem dg_card_inter_ge {node nset : Type} [TLA.FinSet node nset]
    (AllNodes : nset) (nodeUnion : nset → nset → nset) (N : ℤ)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (X Y : nset) :
    TLA.FinSet.card X + TLA.FinSet.card Y ≤ TLA.FinSet.card (TLA.FinSet.inter X Y) + N := by
  have h1 := h_subset (nodeUnion X Y) AllNodes (fun x _ => h_all x)
  have h2 := h_union_inter X Y
  omega

-- Every honest member of X is in Y  ⇒  |X| ≤ |Y| + f  (X ⊆ Y ∪ byz, |byz| ≤ f).
theorem dg_card_le_add_byz {node nset : Type} [TLA.FinSet node nset]
    (byz : nset) (nodeUnion : nset → nset → nset) (f : ℤ)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_union : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (nodeUnion a b) = true ↔ TLA.FinSet.mem x a = true ∨ TLA.FinSet.mem x b = true)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (X Y : nset)
    (h : ∀ c : node, TLA.FinSet.mem c X = true → TLA.FinSet.mem c byz = false →
      TLA.FinSet.mem c Y = true) :
    TLA.FinSet.card X ≤ TLA.FinSet.card Y + f := by
  have h1 := h_subset X (nodeUnion Y byz) (by
    intro x hx
    rw [h_union]
    by_cases hb : TLA.FinSet.mem x byz = true
    · exact Or.inr hb
    · exact Or.inl (h x hx (by simpa using hb)))
  have h2 := h_union_inter Y byz
  have h3 := h_card_nonneg (TLA.FinSet.inter Y byz)
  omega

-- Two node sets whose sizes add up to more than N + f share an honest node.
theorem dg_honest_inter {node nset : Type} [TLA.FinSet node nset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f : ℤ)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (X Y : nset) (h : N + f + 1 ≤ TLA.FinSet.card X + TLA.FinSet.card Y) :
    ∃ c : node, TLA.FinSet.mem c X = true ∧ TLA.FinSet.mem c Y = true ∧ TLA.FinSet.mem c byz = false := by
  by_contra hne
  push_neg at hne
  have h1 := dg_card_inter_ge AllNodes nodeUnion N h_all h_allcard h_subset h_union_inter X Y
  have h2 := h_subset (TLA.FinSet.inter X Y) byz (by
    intro x hx
    rw [h_inter] at hx
    have := hne x hx.1 hx.2
    simpa using this)
  omega
end

-- lemma module DgLink
section
theorem dg_descent {node nset rnd block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (q : ℤ) (rv : rnd → ℤ) (bRound : block → rnd) (bCreator : block → node) (bRefs : block → bset)
    (creatorsOf : bset → nset) (Reaches : block → block → Bool) (U : bset)
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_Reaches : ∀ (a b : block), Reaches a b = true ↔ a = b ∨ ∃ x ∈ bRefs a, Reaches x b = true)
    (h_closed : ∀ (B X : block), B ∈ U → X ∈ bRefs B → X ∈ U)
    (h_pred : ∀ (B X : block), B ∈ U → X ∈ bRefs B → rv (bRound X) + 1 = rv (bRound B))
    (h_quorum : ∀ B ∈ U, 0 < rv (bRound B) → q ≤ TLA.FinSet.card (creatorsOf (bRefs B)))
    (h_qpos : 0 < q)
    (t : ℤ) (A : block) (hA : A ∈ U) (ht : 0 ≤ t) (hle : t ≤ rv (bRound A)) :
    ∃ A' : block, A' ∈ U ∧ rv (bRound A') = t ∧ ∀ Y : block, Reaches A' Y = true → Reaches A Y = true := by
  have key : ∀ n : ℕ, ∀ A : block, A ∈ U → t ≤ rv (bRound A) → (rv (bRound A) - t).toNat = n →
      ∃ A' : block, A' ∈ U ∧ rv (bRound A') = t ∧ ∀ Y : block, Reaches A' Y = true → Reaches A Y = true := by
    intro n
    induction n with
    | zero =>
      intro A hA hle hn
      refine ⟨A, hA, by omega, fun Y h => h⟩
    | succ n ih =>
      intro A hA hle hn
      have hpos : 0 < rv (bRound A) := by omega
      have hq := h_quorum A hA hpos
      have hne : ¬ (TLA.FinSet.card (creatorsOf (bRefs A)) = 0) := by omega
      rw [h_card_zero] at hne
      push_neg at hne
      obtain ⟨v, hv⟩ := hne
      have hv' : TLA.FinSet.mem v (creatorsOf (bRefs A)) = true := by simpa using hv
      obtain ⟨b, hb, _⟩ := (h_creatorsOf _ _).1 hv'
      have hbU := h_closed A b hA hb
      have hp := h_pred A b hA hb
      obtain ⟨A', hA'U, hA'r, hA'Y⟩ := ih b hbU (by omega) (by omega)
      refine ⟨A', hA'U, hA'r, fun Y hY => ?_⟩
      exact (h_Reaches A Y).2 (Or.inr ⟨b, hb, hA'Y Y hY⟩)
  exact key _ A hA hle rfl

theorem dg_commit_link {node nset rnd block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f W q linkT certT : ℤ) (voteIsCert : Bool)
    (rv : rnd → ℤ) (bRound : block → rnd) (bCreator : block → node) (bRefs : block → bset)
    (creatorsOf : bset → nset) (Reaches : block → block → Bool)
    (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset)
    (linkCerts : bset → block → block → rnd → bset) (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_union : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (nodeUnion a b) = true ↔ TLA.FinSet.mem x a = true ∨ TLA.FinSet.mem x b = true)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_rv_nonneg : ∀ r : rnd, 0 ≤ rv r)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_Reaches : ∀ (a b : block), Reaches a b = true ↔ a = b ∨ ∃ x ∈ bRefs a, Reaches x b = true)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_linkCerts : ∀ (u : bset) (a l : block) (r : rnd) (c : block),
      c ∈ linkCerts u a l r ↔ c ∈ certsAt u l r ∧ Reaches a c = true)
    (h_closed : ∀ (B X : block), B ∈ U → X ∈ bRefs B → X ∈ U)
    (h_pred : ∀ (B X : block), B ∈ U → X ∈ bRefs B → rv (bRound X) + 1 = rv (bRound B))
    (h_quorum : ∀ B ∈ U, 0 < rv (bRound B) → q ≤ TLA.FinSet.card (creatorsOf (bRefs B)))
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2)
    (h_qpos : 0 < q) (hW : 1 ≤ W)
    (R : rnd) (L A : block) (hA : A ∈ U) (hAr : rv R + W ≤ rv (bRound A))
    (S : bset) (hS : ∀ c, c ∈ S → c ∈ certsAt U L R)
    (hcount : linkT + N + f ≤ TLA.FinSet.card (creatorsOf S) + q) :
    linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L R)) := by
  have hR0 := h_rv_nonneg R
  obtain ⟨A', hA'U, hA'r, hA'Y⟩ :=
    dg_descent q rv bRound bCreator bRefs creatorsOf Reaches U h_card_zero h_card_nonneg
      h_creatorsOf h_Reaches h_closed h_pred h_quorum h_qpos (rv R + W) A hA (by omega) hAr
  have hq := h_quorum A' hA'U (by omega)
  have hX := dg_card_inter_ge AllNodes nodeUnion N h_all h_allcard h_subset h_union_inter
    (creatorsOf S) (creatorsOf (bRefs A'))
  have hbyz := dg_card_le_add_byz byz nodeUnion f h_byz h_union h_card_nonneg h_subset h_union_inter
    (TLA.FinSet.inter (creatorsOf S) (creatorsOf (bRefs A'))) (creatorsOf (linkCerts U A L R)) (by
      intro c hc hhon
      rw [h_inter] at hc
      obtain ⟨hc1, hc2⟩ := hc
      obtain ⟨C, hCS, hCc⟩ := (h_creatorsOf _ _).1 hc1
      obtain ⟨D, hDR, hDc⟩ := (h_creatorsOf _ _).1 hc2
      have hC := (h_certsAt U L R C).1 (hS C hCS)
      obtain ⟨hCU, hCr, _, _⟩ := hC
      have hDU := h_closed A' D hA'U hDR
      have hDp := h_pred A' D hA'U hDR
      have hrr : rv (bRound C) = rv (bRound D) := by omega
      have hCD : C = D := h_noeq C D hCU hDU (by rw [hCc, hDc]) (by rw [hCc]; exact hhon)
        (h_rv_inj _ _ hrr)
      subst hCD
      have hRD : Reaches C C = true := (h_Reaches C C).2 (Or.inl rfl)
      have hRA' : Reaches A' C = true := (h_Reaches A' C).2 (Or.inr ⟨C, hDR, hRD⟩)
      have hRA : Reaches A C = true := hA'Y C hRA'
      rw [h_creatorsOf]
      exact ⟨C, (h_linkCerts U A L R C).2 ⟨hS C hCS, hRA⟩, hCc⟩)
  omega
end

-- lemma module DgCert
section
theorem dg_cert_inter_vic {node nset rnd block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f W certT : ℤ) (voteIsCert : Bool)
    (rv : rnd → ℤ) (bRound : block → rnd) (bCreator : block → node)
    (creatorsOf : bset → nset) (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset) (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_selects_fun : ∀ (u : bset) (b : block) (a : node) (r : rnd) (x y : block),
      selects u b a r x = true → selects u b a r y = true → x = y)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2)
    (hvic : voteIsCert = true)
    (R : rnd) (L1 L2 : block) (hcr : bCreator L1 = bCreator L2) (hrd : bRound L1 = bRound L2)
    (S1 S2 : bset) (hS1 : ∀ c, c ∈ S1 → c ∈ certsAt U L1 R) (hS2 : ∀ c, c ∈ S2 → c ∈ certsAt U L2 R)
    (hcount : N + f + 1 ≤ TLA.FinSet.card (creatorsOf S1) + TLA.FinSet.card (creatorsOf S2)) :
    L1 = L2 := by
  obtain ⟨c, hc1, hc2, hcb⟩ := dg_honest_inter AllNodes byz nodeUnion N f h_all h_allcard h_byz h_inter h_subset h_union_inter (creatorsOf S1) (creatorsOf S2) hcount
  obtain ⟨b1, hb1S, hb1c⟩ := (h_creatorsOf S1 c).1 hc1
  obtain ⟨b2, hb2S, hb2c⟩ := (h_creatorsOf S2 c).1 hc2
  obtain ⟨hu1, hr1, hv1, -⟩ := (h_certsAt U L1 R b1).1 (hS1 b1 hb1S)
  obtain ⟨hu2, hr2, hv2, -⟩ := (h_certsAt U L2 R b2).1 (hS2 b2 hb2S)
  have hrr : bRound b1 = bRound b2 := h_rv_inj _ _ (by omega)
  have heq : b1 = b2 := h_noeq b1 b2 hu1 hu2 (by rw [hb1c, hb2c]) (by rw [hb1c]; exact hcb) hrr
  subst heq
  have s1 := hv1 hvic
  have s2 := hv2 hvic
  rw [← hcr, ← hrd] at s2
  exact h_selects_fun _ _ _ _ _ _ s1 s2

theorem dg_cert_inter_novic {node nset rnd block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f W certT : ℤ) (voteIsCert : Bool)
    (rv : rnd → ℤ) (bRound : block → rnd) (bCreator : block → node) (bRefs : block → bset)
    (creatorsOf : bset → nset) (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset) (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_selects_fun : ∀ (u : bset) (b : block) (a : node) (r : rnd) (x y : block),
      selects u b a r x = true → selects u b a r y = true → x = y)
    (h_carried : ∀ (u : bset) (c l x : block),
      x ∈ carried u c l ↔ x ∈ bRefs c ∧ selects u x (bCreator l) (bRound l) l = true)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_closed : ∀ (B X : block), B ∈ U → X ∈ bRefs B → X ∈ U)
    (h_pred : ∀ (B X : block), B ∈ U → X ∈ bRefs B → rv (bRound X) + 1 = rv (bRound B))
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2)
    (hnovic : voteIsCert = false) (hcert : N + f + 1 ≤ 2 * certT)
    (R : rnd) (L1 L2 : block) (hcr : bCreator L1 = bCreator L2) (hrd : bRound L1 = bRound L2)
    (S1 S2 : bset) (hS1 : ∀ c, c ∈ S1 → c ∈ certsAt U L1 R) (hS2 : ∀ c, c ∈ S2 → c ∈ certsAt U L2 R)
    (hS1ne : 1 ≤ TLA.FinSet.card (creatorsOf S1)) (hS2ne : 1 ≤ TLA.FinSet.card (creatorsOf S2)) :
    L1 = L2 := by
  obtain ⟨c1, hc1⟩ := dg_card_pos_mem h_card_zero h_card_nonneg (creatorsOf S1) hS1ne
  obtain ⟨b1, hb1S, hb1c⟩ := (h_creatorsOf S1 c1).1 hc1
  obtain ⟨c2, hc2⟩ := dg_card_pos_mem h_card_zero h_card_nonneg (creatorsOf S2) hS2ne
  obtain ⟨b2, hb2S, hb2c⟩ := (h_creatorsOf S2 c2).1 hc2
  obtain ⟨hu1, hr1, -, hk1⟩ := (h_certsAt U L1 R b1).1 (hS1 b1 hb1S)
  obtain ⟨hu2, hr2, -, hk2⟩ := (h_certsAt U L2 R b2).1 (hS2 b2 hb2S)
  have hk1' := hk1 hnovic
  have hk2' := hk2 hnovic
  obtain ⟨c, hcA, hcB, hcb⟩ := dg_honest_inter AllNodes byz nodeUnion N f h_all h_allcard h_byz h_inter h_subset h_union_inter (creatorsOf (carried U b1 L1)) (creatorsOf (carried U b2 L2)) (by omega)
  obtain ⟨x1, hx1S, hx1c⟩ := (h_creatorsOf _ c).1 hcA
  obtain ⟨x2, hx2S, hx2c⟩ := (h_creatorsOf _ c).1 hcB
  obtain ⟨hx1r, hx1s⟩ := (h_carried U b1 L1 x1).1 hx1S
  obtain ⟨hx2r, hx2s⟩ := (h_carried U b2 L2 x2).1 hx2S
  have hu1' := h_closed b1 x1 hu1 hx1r
  have hu2' := h_closed b2 x2 hu2 hx2r
  have p1 := h_pred b1 x1 hu1 hx1r
  have p2 := h_pred b2 x2 hu2 hx2r
  have hrr : bRound x1 = bRound x2 := h_rv_inj _ _ (by omega)
  have heq : x1 = x2 := h_noeq x1 x2 hu1' hu2' (by rw [hx1c, hx2c]) (by rw [hx1c]; exact hcb) hrr
  subst heq
  rw [← hcr, ← hrd] at hx2s
  exact h_selects_fun _ _ _ _ _ _ hx1s hx2s

theorem dg_cert_blame_vic {node nset rnd slot block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f W certT voteOff : ℤ) (voteIsCert : Bool)
    (rv : rnd → ℤ) (slotRound : slot → rnd) (leader : slot → node)
    (bRound : block → rnd) (bCreator : block → node)
    (creatorsOf : bset → nset) (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset)
    (blamersAt : bset → slot → bset) (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_blamersAt : ∀ (u : bset) (k : slot) (b : block),
      b ∈ blamersAt u k ↔
        b ∈ u ∧ rv (bRound b) = rv (slotRound k) + voteOff ∧
          ∀ (x : block), selects u b (leader k) (slotRound k) x = false)
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2)
    (hvic : voteIsCert = true) (hvo : voteOff = W - 1)
    (k : slot) (L : block) (hLr : bRound L = slotRound k) (hLc : bCreator L = leader k)
    (S T : bset) (hS : ∀ c, c ∈ S → c ∈ certsAt U L (slotRound k))
    (hT : ∀ b, b ∈ T → b ∈ blamersAt U k)
    (hcount : N + f + 1 ≤ TLA.FinSet.card (creatorsOf S) + TLA.FinSet.card (creatorsOf T)) :
    False := by
  obtain ⟨c, hc1, hc2, hcb⟩ := dg_honest_inter AllNodes byz nodeUnion N f h_all h_allcard h_byz h_inter h_subset h_union_inter (creatorsOf S) (creatorsOf T) hcount
  obtain ⟨b1, hb1S, hb1c⟩ := (h_creatorsOf S c).1 hc1
  obtain ⟨b2, hb2S, hb2c⟩ := (h_creatorsOf T c).1 hc2
  obtain ⟨hu1, hr1, hv1, -⟩ := (h_certsAt U L (slotRound k) b1).1 (hS b1 hb1S)
  obtain ⟨hu2, hr2, hsel⟩ := (h_blamersAt U k b2).1 (hT b2 hb2S)
  have hrr : bRound b1 = bRound b2 := h_rv_inj _ _ (by omega)
  have heq : b1 = b2 := h_noeq b1 b2 hu1 hu2 (by rw [hb1c, hb2c]) (by rw [hb1c]; exact hcb) hrr
  subst heq
  have s1 := hv1 hvic
  rw [hLc, hLr] at s1
  have := hsel L
  rw [s1] at this
  exact Bool.noConfusion this

theorem dg_cert_blame_novic {node nset rnd slot block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (AllNodes byz : nset) (nodeUnion : nset → nset → nset) (N f W certT voteOff : ℤ) (voteIsCert : Bool)
    (rv : rnd → ℤ) (slotRound : slot → rnd) (leader : slot → node)
    (bRound : block → rnd) (bCreator : block → node) (bRefs : block → bset)
    (creatorsOf : bset → nset) (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset)
    (blamersAt : bset → slot → bset) (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_carried : ∀ (u : bset) (c l x : block),
      x ∈ carried u c l ↔ x ∈ bRefs c ∧ selects u x (bCreator l) (bRound l) l = true)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_blamersAt : ∀ (u : bset) (k : slot) (b : block),
      b ∈ blamersAt u k ↔
        b ∈ u ∧ rv (bRound b) = rv (slotRound k) + voteOff ∧
          ∀ (x : block), selects u b (leader k) (slotRound k) x = false)
    (h_closed : ∀ (B X : block), B ∈ U → X ∈ bRefs B → X ∈ U)
    (h_pred : ∀ (B X : block), B ∈ U → X ∈ bRefs B → rv (bRound X) + 1 = rv (bRound B))
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2)
    (hnovic : voteIsCert = false) (hvo : voteOff = W - 2)
    (k : slot) (L : block) (hLr : bRound L = slotRound k) (hLc : bCreator L = leader k)
    (S T : bset) (hS : ∀ c, c ∈ S → c ∈ certsAt U L (slotRound k))
    (hT : ∀ b, b ∈ T → b ∈ blamersAt U k)
    (hSne : 1 ≤ TLA.FinSet.card (creatorsOf S))
    (hcount : N + f + 1 ≤ certT + TLA.FinSet.card (creatorsOf T)) :
    False := by
  obtain ⟨c1, hc1⟩ := dg_card_pos_mem h_card_zero h_card_nonneg (creatorsOf S) hSne
  obtain ⟨b1, hb1S, hb1c⟩ := (h_creatorsOf S c1).1 hc1
  obtain ⟨hu1, hr1, -, hk1⟩ := (h_certsAt U L (slotRound k) b1).1 (hS b1 hb1S)
  have hk1' := hk1 hnovic
  obtain ⟨c, hcA, hcB, hcb⟩ := dg_honest_inter AllNodes byz nodeUnion N f h_all h_allcard h_byz h_inter h_subset h_union_inter (creatorsOf (carried U b1 L)) (creatorsOf T) (by omega)
  obtain ⟨x1, hx1S, hx1c⟩ := (h_creatorsOf _ c).1 hcA
  obtain ⟨b2, hb2S, hb2c⟩ := (h_creatorsOf T c).1 hcB
  obtain ⟨hx1r, hx1s⟩ := (h_carried U b1 L x1).1 hx1S
  obtain ⟨hu2, hr2, hsel⟩ := (h_blamersAt U k b2).1 (hT b2 hb2S)
  have hu1' := h_closed b1 x1 hu1 hx1r
  have p1 := h_pred b1 x1 hu1 hx1r
  have hrr : bRound x1 = bRound b2 := h_rv_inj _ _ (by omega)
  have heq : x1 = b2 := h_noeq x1 b2 hu1' hu2 (by rw [hx1c, hb2c]) (by rw [hx1c]; exact hcb) hrr
  subst heq
  rw [hLc, hLr] at hx1s
  have := hsel L
  rw [hx1s] at this
  exact Bool.noConfusion this
end

-- lemma module DgFinal
section
theorem dg_agree_induction_lb {slot block bset : Type}
    (sv : slot → ℤ) (MaxSlot : ℤ)
    (DC : bset → slot → block → Bool) (DS : bset → slot → Bool)
    (Elig : slot → slot → Prop) (LB : slot → block → Prop)
    (Commit : bset → block → slot → Prop) (Skip : bset → slot → Prop)
    (Link : block → block → slot → Prop) (Least : block → slot → block → Prop)
    (RungEmpty : block → slot → Prop)
    (h_sv_le : ∀ k, sv k ≤ MaxSlot)
    (h_sv_inj : ∀ k j, sv k = sv j → k = j)
    (h_dc : ∀ V k l, DC V k l = true ↔ (LB k l ∧ Commit V l k) ∨
        ∃ j, sv k < sv j ∧ Elig k j ∧ ∃ x, DC V j x = true ∧
          (∀ m, sv k < sv m → sv m < sv j → Elig k m → DS V m = true) ∧
          LB k l ∧ Link x l k ∧ Least x k l)
    (h_ds : ∀ V k, DS V k = true ↔ Skip V k ∨
        ∃ j, sv k < sv j ∧ Elig k j ∧ ∃ x, DC V j x = true ∧
          (∀ m, sv k < sv m → sv m < sv j → Elig k m → DS V m = true) ∧
          RungEmpty x k)
    (B1 : ∀ V1 V2 k L1 L2, LB k L1 → LB k L2 → Commit V1 L1 k → Commit V2 L2 k → L1 = L2)
    (B2 : ∀ V k L1 L2 A, LB k L1 → LB k L2 → Commit V L1 k → Link A L2 k → L1 = L2)
    (B3 : ∀ V1 V2 k L, LB k L → Commit V1 L k → Skip V2 k → False)
    (B4 : ∀ V k L A, LB k L → Link A L k → Skip V k → False)
    (B5 : ∀ V k L j A, LB k L → Commit V L k → LB j A → Elig k j → RungEmpty A k → False)
    (B6 : ∀ k A L1 L2, LB k L1 → LB k L2 → Link A L1 k → Link A L2 k →
      Least A k L1 → Least A k L2 → L1 = L2)
    (B7 : ∀ k L A, LB k L → Link A L k → RungEmpty A k → False) :
    ∀ V1 V2 k L1, DC V1 k L1 = true →
      (∀ L2, DC V2 k L2 = true → L1 = L2) ∧ DS V2 k = false := by
  have hLB : ∀ V j x, DC V j x = true → LB j x := by
    intro V j x h
    rcases (h_dc V j x).1 h with h | ⟨j', _, _, x', _, _, h, _⟩
    · exact h.1
    · exact h
  have main : ∀ n : Nat, ∀ k, (MaxSlot - sv k).toNat = n → ∀ V1 V2 L1, DC V1 k L1 = true →
      (∀ L2, DC V2 k L2 = true → L1 = L2) ∧ DS V2 k = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      have IH : ∀ j, sv k < sv j → ∀ V1 V2 L1, DC V1 j L1 = true →
          (∀ L2, DC V2 j L2 = true → L1 = L2) ∧ DS V2 j = false := by
        intro j hj
        have := h_sv_le j
        have := h_sv_le k
        exact ih _ (by omega) j rfl
      have anchors : ∀ V1 V2 j1 x1 j2 x2, sv k < sv j1 → Elig k j1 → DC V1 j1 x1 = true →
          (∀ m, sv k < sv m → sv m < sv j1 → Elig k m → DS V1 m = true) →
          sv k < sv j2 → Elig k j2 → DC V2 j2 x2 = true →
          (∀ m, sv k < sv m → sv m < sv j2 → Elig k m → DS V2 m = true) →
          x1 = x2 := by
        intro V1 V2 j1 x1 j2 x2 s1 e1 d1 c1 s2 e2 d2 c2
        rcases lt_trichotomy (sv j1) (sv j2) with h | h | h
        · have a := c2 j1 s1 h e1
          have b := (IH j1 s1 V1 V2 x1 d1).2
          rw [a] at b
          exact absurd b (by decide)
        · have := h_sv_inj _ _ h
          subst this
          exact (IH j1 s1 V1 V2 x1 d1).1 x2 d2
        · have a := c1 j2 s2 h e2
          have b := (IH j2 s2 V2 V1 x2 d2).2
          rw [a] at b
          exact absurd b (by decide)
      intro V1 V2 L1 d1
      constructor
      · intro L2 d2
        rcases (h_dc V1 k L1).1 d1 with ⟨lb1, cm1⟩ | ⟨j1, s1, e1, x1, dj1, c1, lb1, lk1, ls1⟩
        · rcases (h_dc V2 k L2).1 d2 with ⟨lb2, cm2⟩ | ⟨j2, s2, e2, x2, dj2, c2, lb2, lk2, ls2⟩
          · exact B1 V1 V2 k L1 L2 lb1 lb2 cm1 cm2
          · exact B2 V1 k L1 L2 x2 lb1 lb2 cm1 lk2
        · rcases (h_dc V2 k L2).1 d2 with ⟨lb2, cm2⟩ | ⟨j2, s2, e2, x2, dj2, c2, lb2, lk2, ls2⟩
          · exact (B2 V2 k L2 L1 x1 lb2 lb1 cm2 lk1).symm
          · have := anchors V1 V2 j1 x1 j2 x2 s1 e1 dj1 c1 s2 e2 dj2 c2
            subst this
            exact B6 k x1 L1 L2 lb1 lb2 lk1 lk2 ls1 ls2
      · by_contra hne
        have hds : DS V2 k = true := by simpa using hne
        rcases (h_dc V1 k L1).1 d1 with ⟨lb1, cm1⟩ | ⟨j1, s1, e1, x1, dj1, c1, lb1, lk1, ls1⟩
        · rcases (h_ds V2 k).1 hds with sk | ⟨j2, s2, e2, x2, dj2, c2, re2⟩
          · exact B3 V1 V2 k L1 lb1 cm1 sk
          · exact B5 V1 k L1 j2 x2 lb1 cm1 (hLB V2 j2 x2 dj2) e2 re2
        · rcases (h_ds V2 k).1 hds with sk | ⟨j2, s2, e2, x2, dj2, c2, re2⟩
          · exact B4 V2 k L1 x1 lb1 lk1 sk
          · have := anchors V1 V2 j1 x1 j2 x2 s1 e1 dj1 c1 s2 e2 dj2 c2
            subst this
            exact B7 k L1 x1 lb1 lk1 re2
  intro V1 V2 k L1 d1
  exact main _ k rfl V1 V2 L1 d1

theorem dg_agree_static {node nset rnd slot block bset : Type} [TLA.FinSet node nset] [TSet block bset]
    (N : ℤ) (AllNodes : nset) (nodeUnion : nset → nset → nset) (f : ℤ) (byz : nset)
    (q W : ℤ) (voteIsCert : Bool) (commitT skipT certT linkT voteOff MaxRound MaxSlot : ℤ)
    (rv : rnd → ℤ) (sv : slot → ℤ) (slotRound : slot → rnd) (leader : slot → node)
    (bRound : block → rnd) (bCreator : block → node) (bRefs : block → bset)
    (bLt : block → block → Bool) (creatorsOf : bset → nset) (Reaches : block → block → Bool)
    (selects : bset → block → node → rnd → block → Bool)
    (carried : bset → block → block → bset) (certsAt : bset → block → rnd → bset)
    (linkCerts : bset → block → block → rnd → bset) (blamersAt : bset → slot → bset)
    (decidedCommit : bset → bset → slot → block → Bool) (decidedSkip : bset → bset → slot → Bool)
    (U : bset)
    (h_all : ∀ v : node, TLA.FinSet.mem v AllNodes = true)
    (h_allcard : TLA.FinSet.card AllNodes = N)
    (h_nat_nonneg : 0 ≤ f ∧ 0 ≤ q ∧ 0 ≤ W ∧ 0 ≤ commitT ∧ 0 ≤ skipT ∧ 0 ≤ certT ∧ 0 ≤ linkT)
    (h_byz : TLA.FinSet.card byz ≤ f)
    (h_tq : q ≤ N)
    (h_covered :
      voteIsCert = true ∧ 2 ≤ W ∧ 1 ≤ linkT ∧ N + f + 1 ≤ skipT + linkT ∧
          N + f + 1 ≤ commitT + linkT ∧ linkT + N + f ≤ commitT + q ∨
        voteIsCert = false ∧ 3 ≤ W ∧ linkT = 1 ∧ N + f + 1 ≤ 2 * certT ∧
            N + f + 1 ≤ skipT + certT ∧ N + f + 1 ≤ commitT + q ∨
          voteIsCert = true ∧ 2 ≤ W ∧ 1 ≤ linkT ∧ f = 0 ∧ N + 1 ≤ skipT + linkT ∧
              linkT + N ≤ commitT + q ∨
            voteIsCert = false ∧ 3 ≤ W ∧ linkT = 1 ∧ 1 ≤ certT ∧ f = 0 ∧
              N + 1 ≤ skipT + certT ∧ N + 1 ≤ commitT + q)
    (h_qpos : 0 < q)
    (h_voteOff : (voteIsCert = true → voteOff = W - 1) ∧
      (voteIsCert = false → (3 ≤ W → voteOff = W - 2) ∧ (W < 3 → voteOff = 1)))
    (h_rv_range : ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ MaxRound)
    (h_rv_inj : ∀ r s : rnd, rv r = rv s → r = s)
    (h_sv_range : ∀ k : slot, 0 ≤ sv k ∧ sv k ≤ MaxSlot)
    (h_sv_inj : ∀ k j : slot, sv k = sv j → k = j)
    (h_inter : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (TLA.FinSet.inter a b) = true ↔ TLA.FinSet.mem x a = true ∧ TLA.FinSet.mem x b = true)
    (h_union : ∀ (x : node) (a b : nset),
      TLA.FinSet.mem x (nodeUnion a b) = true ↔ TLA.FinSet.mem x a = true ∨ TLA.FinSet.mem x b = true)
    (h_card_nonneg : ∀ s : nset, 0 ≤ TLA.FinSet.card s)
    (h_card_zero : ∀ s : nset, TLA.FinSet.card s = 0 ↔ ∀ x : node, TLA.FinSet.mem x s = false)
    (h_subset : ∀ a b : nset, (∀ x : node, TLA.FinSet.mem x a = true → TLA.FinSet.mem x b = true) →
      TLA.FinSet.card a ≤ TLA.FinSet.card b)
    (h_union_inter : ∀ a b : nset,
      TLA.FinSet.card (nodeUnion a b) + TLA.FinSet.card (TLA.FinSet.inter a b) =
        TLA.FinSet.card a + TLA.FinSet.card b)
    (h_bset_inter : ∀ (x : block) (s t : bset), x ∈ TSet.intersection s t ↔ x ∈ s ∧ x ∈ t)
    (h_bLt_total : ∀ x y : block, ¬x = y → bLt x y = true ∨ bLt y x = true)
    (h_creatorsOf : ∀ (s : bset) (v : node),
      TLA.FinSet.mem v (creatorsOf s) = true ↔ ∃ b ∈ s, bCreator b = v)
    (h_Reaches : ∀ (a b : block), Reaches a b = true ↔ a = b ∨ ∃ x ∈ bRefs a, Reaches x b = true)
    (h_selects_fun : ∀ (u : bset) (b : block) (a : node) (r : rnd) (x y : block),
      selects u b a r x = true → selects u b a r y = true → x = y)
    (h_carried : ∀ (u : bset) (c l x : block),
      x ∈ carried u c l ↔ x ∈ bRefs c ∧ selects u x (bCreator l) (bRound l) l = true)
    (h_certsAt : ∀ (u : bset) (l : block) (r : rnd) (c : block),
      c ∈ certsAt u l r ↔
        c ∈ u ∧ rv (bRound c) = rv r + (W - 1) ∧
          (voteIsCert = true → selects u c (bCreator l) (bRound l) l = true) ∧
            (voteIsCert = false → certT ≤ TLA.FinSet.card (creatorsOf (carried u c l))))
    (h_linkCerts : ∀ (u : bset) (a l : block) (r : rnd) (c : block),
      c ∈ linkCerts u a l r ↔ c ∈ certsAt u l r ∧ Reaches a c = true)
    (h_blamersAt : ∀ (u : bset) (k : slot) (b : block),
      b ∈ blamersAt u k ↔
        b ∈ u ∧ rv (bRound b) = rv (slotRound k) + voteOff ∧
          ∀ (x : block), selects u b (leader k) (slotRound k) x = false)
    (h_decidedCommit : ∀ (u v : bset) (k : slot) (l : block),
      decidedCommit u v k l = true ↔
        (l ∈ u ∧ bRound l = slotRound k ∧ bCreator l = leader k) ∧
            commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt u l (slotRound k)) v)) ∨
          ∃ j, sv k < sv j ∧ rv (slotRound k) + (W - 1) < rv (slotRound j) ∧
            ∃ x, decidedCommit u v j x = true ∧
              (∀ (m : slot), sv k < sv m → sv m < sv j →
                rv (slotRound k) + (W - 1) < rv (slotRound m) → decidedSkip u v m = true) ∧
              (l ∈ u ∧ bRound l = slotRound k ∧ bCreator l = leader k) ∧
              linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts u x l (slotRound k))) ∧
              ∀ l2 ∈ u, bRound l2 = slotRound k → bCreator l2 = leader k →
                linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts u x l2 (slotRound k))) →
                  bLt l2 l = false)
    (h_decidedSkip : ∀ (u v : bset) (k : slot),
      decidedSkip u v k = true ↔
        skipT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (blamersAt u k) v)) ∨
          ∃ j, sv k < sv j ∧ rv (slotRound k) + (W - 1) < rv (slotRound j) ∧
            ∃ x, decidedCommit u v j x = true ∧
              (∀ (m : slot), sv k < sv m → sv m < sv j →
                rv (slotRound k) + (W - 1) < rv (slotRound m) → decidedSkip u v m = true) ∧
              ∀ l ∈ u, bRound l = slotRound k → bCreator l = leader k →
                TLA.FinSet.card (creatorsOf (linkCerts u x l (slotRound k))) < linkT)
    (h_closed : ∀ (B X : block), B ∈ U → X ∈ bRefs B → X ∈ U)
    (h_pred : ∀ (B X : block), B ∈ U → X ∈ bRefs B → rv (bRound X) + 1 = rv (bRound B))
    (h_quorum : ∀ B ∈ U, 0 < rv (bRound B) → q ≤ TLA.FinSet.card (creatorsOf (bRefs B)))
    (h_noeq : ∀ (B1 B2 : block), B1 ∈ U → B2 ∈ U → bCreator B1 = bCreator B2 →
      TLA.FinSet.mem (bCreator B1) byz = false → bRound B1 = bRound B2 → B1 = B2) :
    ∀ (V1 V2 : bset) (k : slot) (L1 : block), decidedCommit U V1 k L1 = true →
      (∀ L2 : block, decidedCommit U V2 k L2 = true → L1 = L2) ∧ decidedSkip U V2 k = false := by
  obtain ⟨hf0, hq0, hW0, hc0, hs0, hce0, hl0⟩ := h_nat_nonneg
  have hW : 1 ≤ W := by
    rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
      ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩ <;> omega
  have hlc : linkT + N + f ≤ commitT + q := by
    rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
      ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩ <;> omega
  have hbyz1 : ∀ v : node, TLA.FinSet.mem v byz = true → 1 ≤ f := by
    intro v hv
    have h1 : TLA.FinSet.card byz ≠ 0 := by
      intro h0
      have := (h_card_zero byz).1 h0 v
      rw [hv] at this
      exact absurd this (by decide)
    have := h_card_nonneg byz
    omega
  have hrv_nonneg : ∀ r : rnd, 0 ≤ rv r := fun r => (h_rv_range r).1
  have B1 : ∀ (V1 V2 : bset) (k : slot) (L1 L2 : block),
      (L1 ∈ U ∧ bRound L1 = slotRound k ∧ bCreator L1 = leader k) →
      (L2 ∈ U ∧ bRound L2 = slotRound k ∧ bCreator L2 = leader k) →
      commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U L1 (slotRound k)) V1)) →
      commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U L2 (slotRound k)) V2)) →
      L1 = L2 := by
    intro V1 V2 k L1 L2 ⟨u1, hr1, hc1⟩ ⟨u2, hr2, hc2⟩ cm1 cm2
    by_cases hb : TLA.FinSet.mem (leader k) byz = true
    · have hf1 := hbyz1 _ hb
      have hcr : bCreator L1 = bCreator L2 := by rw [hc1, hc2]
      have hrd : bRound L1 = bRound L2 := by rw [hr1, hr2]
      rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
        ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩
      · exact dg_cert_inter_vic AllNodes byz nodeUnion N f W certT voteIsCert rv bRound bCreator
          creatorsOf selects carried certsAt U h_all h_allcard h_byz h_inter h_subset h_union_inter
          h_rv_inj h_creatorsOf h_selects_fun h_certsAt h_noeq hv (slotRound k) L1 L2 hcr hrd
          (TSet.intersection (certsAt U L1 (slotRound k)) V1)
          (TSet.intersection (certsAt U L2 (slotRound k)) V2)
          (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
          (by omega)
      · exact dg_cert_inter_novic AllNodes byz nodeUnion N f W certT voteIsCert rv bRound bCreator
          bRefs creatorsOf selects carried certsAt U h_all h_allcard h_byz h_inter h_card_nonneg
          h_card_zero h_subset h_union_inter h_rv_inj h_creatorsOf h_selects_fun h_carried
          h_certsAt h_closed h_pred h_noeq hv (by omega) (slotRound k) L1 L2 hcr hrd
          (TSet.intersection (certsAt U L1 (slotRound k)) V1)
          (TSet.intersection (certsAt U L2 (slotRound k)) V2)
          (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
          (by omega) (by omega)
      · omega
      · omega
    · have hh : TLA.FinSet.mem (bCreator L1) byz = false := by
        rw [hc1]; simpa using hb
      exact h_noeq L1 L2 u1 u2 (by rw [hc1, hc2]) hh (by rw [hr1, hr2])
  have B2 : ∀ (V : bset) (k : slot) (L1 L2 A : block),
      (L1 ∈ U ∧ bRound L1 = slotRound k ∧ bCreator L1 = leader k) →
      (L2 ∈ U ∧ bRound L2 = slotRound k ∧ bCreator L2 = leader k) →
      commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U L1 (slotRound k)) V)) →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L2 (slotRound k))) →
      L1 = L2 := by
    intro V k L1 L2 A ⟨u1, hr1, hc1⟩ ⟨u2, hr2, hc2⟩ cm1 lk2
    by_cases hb : TLA.FinSet.mem (leader k) byz = true
    · have hf1 := hbyz1 _ hb
      have hcr : bCreator L1 = bCreator L2 := by rw [hc1, hc2]
      have hrd : bRound L1 = bRound L2 := by rw [hr1, hr2]
      rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
        ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩
      · exact dg_cert_inter_vic AllNodes byz nodeUnion N f W certT voteIsCert rv bRound bCreator
          creatorsOf selects carried certsAt U h_all h_allcard h_byz h_inter h_subset h_union_inter
          h_rv_inj h_creatorsOf h_selects_fun h_certsAt h_noeq hv (slotRound k) L1 L2 hcr hrd
          (TSet.intersection (certsAt U L1 (slotRound k)) V)
          (linkCerts U A L2 (slotRound k))
          (fun x hx => ((h_bset_inter x _ _).1 hx).1)
          (fun x hx => ((h_linkCerts U A L2 (slotRound k) x).1 hx).1)
          (by omega)
      · exact dg_cert_inter_novic AllNodes byz nodeUnion N f W certT voteIsCert rv bRound bCreator
          bRefs creatorsOf selects carried certsAt U h_all h_allcard h_byz h_inter h_card_nonneg
          h_card_zero h_subset h_union_inter h_rv_inj h_creatorsOf h_selects_fun h_carried
          h_certsAt h_closed h_pred h_noeq hv (by omega) (slotRound k) L1 L2 hcr hrd
          (TSet.intersection (certsAt U L1 (slotRound k)) V)
          (linkCerts U A L2 (slotRound k))
          (fun x hx => ((h_bset_inter x _ _).1 hx).1)
          (fun x hx => ((h_linkCerts U A L2 (slotRound k) x).1 hx).1)
          (by omega) (by omega)
      · omega
      · omega
    · have hh : TLA.FinSet.mem (bCreator L1) byz = false := by
        rw [hc1]; simpa using hb
      exact h_noeq L1 L2 u1 u2 (by rw [hc1, hc2]) hh (by rw [hr1, hr2])
  have B3 : ∀ (V1 V2 : bset) (k : slot) (L : block),
      (L ∈ U ∧ bRound L = slotRound k ∧ bCreator L = leader k) →
      commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U L (slotRound k)) V1)) →
      skipT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (blamersAt U k) V2)) → False := by
    intro V1 V2 k L ⟨u, hr, hcr⟩ cm sk
    rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
      ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩
    · exact dg_cert_blame_vic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator creatorsOf selects carried certsAt blamersAt U h_all h_allcard
        h_byz h_inter h_subset h_union_inter h_rv_inj h_creatorsOf h_certsAt h_blamersAt h_noeq
        hv (h_voteOff.1 hv) k L hr hcr
        (TSet.intersection (certsAt U L (slotRound k)) V1)
        (TSet.intersection (blamersAt U k) V2)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega)
    · exact dg_cert_blame_novic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator bRefs creatorsOf selects carried certsAt blamersAt U h_all
        h_allcard h_byz h_inter h_card_nonneg h_card_zero h_subset h_union_inter h_rv_inj
        h_creatorsOf h_carried h_certsAt h_blamersAt h_closed h_pred h_noeq hv
        ((h_voteOff.2 hv).1 h3) k L hr hcr
        (TSet.intersection (certsAt U L (slotRound k)) V1)
        (TSet.intersection (blamersAt U k) V2)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega) (by omega)
    · exact dg_cert_blame_vic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator creatorsOf selects carried certsAt blamersAt U h_all h_allcard
        h_byz h_inter h_subset h_union_inter h_rv_inj h_creatorsOf h_certsAt h_blamersAt h_noeq
        hv (h_voteOff.1 hv) k L hr hcr
        (TSet.intersection (certsAt U L (slotRound k)) V1)
        (TSet.intersection (blamersAt U k) V2)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega)
    · exact dg_cert_blame_novic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator bRefs creatorsOf selects carried certsAt blamersAt U h_all
        h_allcard h_byz h_inter h_card_nonneg h_card_zero h_subset h_union_inter h_rv_inj
        h_creatorsOf h_carried h_certsAt h_blamersAt h_closed h_pred h_noeq hv
        ((h_voteOff.2 hv).1 h3) k L hr hcr
        (TSet.intersection (certsAt U L (slotRound k)) V1)
        (TSet.intersection (blamersAt U k) V2)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1) (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega) (by omega)
  have B4 : ∀ (V : bset) (k : slot) (L A : block),
      (L ∈ U ∧ bRound L = slotRound k ∧ bCreator L = leader k) →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L (slotRound k))) →
      skipT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (blamersAt U k) V)) → False := by
    intro V k L A ⟨u, hr, hcr⟩ lk sk
    rcases h_covered with ⟨hv, h2, hl, hs, hc, hlq⟩ | ⟨hv, h3, hl, hcert, hs, hc⟩ |
      ⟨hv, h2, hl, hf, hs, hlq⟩ | ⟨hv, h3, hl, hcert1, hf, hs, hc⟩
    · exact dg_cert_blame_vic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator creatorsOf selects carried certsAt blamersAt U h_all h_allcard
        h_byz h_inter h_subset h_union_inter h_rv_inj h_creatorsOf h_certsAt h_blamersAt h_noeq
        hv (h_voteOff.1 hv) k L hr hcr
        (linkCerts U A L (slotRound k))
        (TSet.intersection (blamersAt U k) V)
        (fun x hx => ((h_linkCerts U A L (slotRound k) x).1 hx).1)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega)
    · exact dg_cert_blame_novic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator bRefs creatorsOf selects carried certsAt blamersAt U h_all
        h_allcard h_byz h_inter h_card_nonneg h_card_zero h_subset h_union_inter h_rv_inj
        h_creatorsOf h_carried h_certsAt h_blamersAt h_closed h_pred h_noeq hv
        ((h_voteOff.2 hv).1 h3) k L hr hcr
        (linkCerts U A L (slotRound k))
        (TSet.intersection (blamersAt U k) V)
        (fun x hx => ((h_linkCerts U A L (slotRound k) x).1 hx).1)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega) (by omega)
    · exact dg_cert_blame_vic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator creatorsOf selects carried certsAt blamersAt U h_all h_allcard
        h_byz h_inter h_subset h_union_inter h_rv_inj h_creatorsOf h_certsAt h_blamersAt h_noeq
        hv (h_voteOff.1 hv) k L hr hcr
        (linkCerts U A L (slotRound k))
        (TSet.intersection (blamersAt U k) V)
        (fun x hx => ((h_linkCerts U A L (slotRound k) x).1 hx).1)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega)
    · exact dg_cert_blame_novic AllNodes byz nodeUnion N f W certT voteOff voteIsCert rv slotRound
        leader bRound bCreator bRefs creatorsOf selects carried certsAt blamersAt U h_all
        h_allcard h_byz h_inter h_card_nonneg h_card_zero h_subset h_union_inter h_rv_inj
        h_creatorsOf h_carried h_certsAt h_blamersAt h_closed h_pred h_noeq hv
        ((h_voteOff.2 hv).1 h3) k L hr hcr
        (linkCerts U A L (slotRound k))
        (TSet.intersection (blamersAt U k) V)
        (fun x hx => ((h_linkCerts U A L (slotRound k) x).1 hx).1)
        (fun x hx => ((h_bset_inter x _ _).1 hx).1)
        (by omega) (by omega)
  have B5 : ∀ (V : bset) (k : slot) (L : block) (j : slot) (A : block),
      (L ∈ U ∧ bRound L = slotRound k ∧ bCreator L = leader k) →
      commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U L (slotRound k)) V)) →
      (A ∈ U ∧ bRound A = slotRound j ∧ bCreator A = leader j) →
      rv (slotRound k) + (W - 1) < rv (slotRound j) →
      (∀ l ∈ U, bRound l = slotRound k → bCreator l = leader k →
        TLA.FinSet.card (creatorsOf (linkCerts U A l (slotRound k))) < linkT) → False := by
    intro V k L j A ⟨u, hr, hcr⟩ cm ⟨uA, hrA, hcA⟩ el re
    have hlk := dg_commit_link AllNodes byz nodeUnion N f W q linkT certT voteIsCert rv bRound
      bCreator bRefs creatorsOf Reaches selects carried certsAt linkCerts U h_all h_allcard h_byz
      h_inter h_union h_card_nonneg h_card_zero h_subset h_union_inter hrv_nonneg h_rv_inj
      h_creatorsOf h_Reaches h_certsAt h_linkCerts h_closed h_pred h_quorum h_noeq h_qpos hW
      (slotRound k) L A uA (by rw [hrA]; omega)
      (TSet.intersection (certsAt U L (slotRound k)) V)
      (fun x hx => ((h_bset_inter x _ _).1 hx).1) (by omega)
    have := re L u hr hcr
    omega
  have B6 : ∀ (k : slot) (A L1 L2 : block),
      (L1 ∈ U ∧ bRound L1 = slotRound k ∧ bCreator L1 = leader k) →
      (L2 ∈ U ∧ bRound L2 = slotRound k ∧ bCreator L2 = leader k) →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L1 (slotRound k))) →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L2 (slotRound k))) →
      (∀ l2 ∈ U, bRound l2 = slotRound k → bCreator l2 = leader k →
        linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A l2 (slotRound k))) →
          bLt l2 L1 = false) →
      (∀ l2 ∈ U, bRound l2 = slotRound k → bCreator l2 = leader k →
        linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A l2 (slotRound k))) →
          bLt l2 L2 = false) → L1 = L2 := by
    intro k A L1 L2 ⟨u1, hr1, hc1⟩ ⟨u2, hr2, hc2⟩ lk1 lk2 ls1 ls2
    by_contra hne
    have h1 := ls1 L2 u2 hr2 hc2 lk2
    have h2 := ls2 L1 u1 hr1 hc1 lk1
    rcases h_bLt_total L1 L2 hne with h | h
    · simp [h] at h2
    · simp [h] at h1
  have B7 : ∀ (k : slot) (L A : block),
      (L ∈ U ∧ bRound L = slotRound k ∧ bCreator L = leader k) →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U A L (slotRound k))) →
      (∀ l ∈ U, bRound l = slotRound k → bCreator l = leader k →
        TLA.FinSet.card (creatorsOf (linkCerts U A l (slotRound k))) < linkT) → False := by
    intro k L A ⟨u, hr, hcr⟩ lk re
    have := re L u hr hcr
    omega
  intro V1 V2 k L1 h
  exact dg_agree_induction_lb sv MaxSlot (decidedCommit U) (decidedSkip U)
    (fun k j => rv (slotRound k) + (W - 1) < rv (slotRound j))
    (fun k l => l ∈ U ∧ bRound l = slotRound k ∧ bCreator l = leader k)
    (fun V l k => commitT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (certsAt U l (slotRound k)) V)))
    (fun V k => skipT ≤ TLA.FinSet.card (creatorsOf (TSet.intersection (blamersAt U k) V)))
    (fun x l k => linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U x l (slotRound k))))
    (fun x k l => ∀ l2 ∈ U, bRound l2 = slotRound k → bCreator l2 = leader k →
      linkT ≤ TLA.FinSet.card (creatorsOf (linkCerts U x l2 (slotRound k))) → bLt l2 l = false)
    (fun x k => ∀ l ∈ U, bRound l = slotRound k → bCreator l = leader k →
      TLA.FinSet.card (creatorsOf (linkCerts U x l (slotRound k))) < linkT)
    (fun k => (h_sv_range k).2) h_sv_inj
    (fun V k l => h_decidedCommit U V k l) (fun V k => h_decidedSkip U V k)
    B1 B2 B3 B4 B5 B6 B7 V1 V2 k L1 h
end

-- The build's draft invariant
-- Structural facts about the universe `created` (BlockRecord validity, kept by both create
-- actions through the `refs` pick and the guards).

-- The pick takes `refs` inside `created`: the universe is closed under references.
invariant [created_refs_closed] ∀ (B X : block), B ∈ created → X ∈ bRefs B → X ∈ created
-- The pick takes `refs` exactly one round below the new block (Validity.predecessor).
invariant [created_refs_pred] ∀ (B X : block), B ∈ created → X ∈ bRefs B →
  rv (bRound X) + (1 : Int) = rv (bRound B)
-- A block above round 0 references at least `q` creators (Validity.quorum).
invariant [created_quorum] ∀ (B : block), B ∈ created → (0 : Int) < rv (bRound B) →
  q ≤ FinSet.card (creatorsOf (bRefs B))
-- A correct validator creates at most one block per round (BlockRecord.no_equivocation).
invariant [created_no_equiv] ∀ (B1 B2 : block), B1 ∈ created → B2 ∈ created →
  bCreator B1 = bCreator B2 → ¬ FinSet.mem (bCreator B1) byz → bRound B1 = bRound B2 → B1 = B2

-- Agreement is a static fact about one configuration (lean-dag's CoveredAgree): it follows from
-- the structural facts about `created` alone, for any two sets of blocks used as views.
derive [agree_commit] from [created_refs_closed, created_refs_pred, created_quorum, created_no_equiv]
derive [agree_commit_skip] from [created_refs_closed, created_refs_pred, created_quorum, created_no_equiv]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem agree_commit_skip_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] (obs : Type) [obs_dec_eq : DecidableEq.{1} obs]
    [obs_inhabited : Inhabited.{1} obs] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset obs) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs ρ_sub th) →
        (@created_refs_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@created_refs_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful
              σ_sub ρ_sub th st) →
            (@created_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@created_no_equiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@agree_commit_skip ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [created_refs_closed, created_refs_pred, created_quorum, created_no_equiv] (assumptions := [AllNodes_all, AllNodes_card, nat_nonneg, tolerates_byz, tolerates_q, tolerates_covered, quorate_pos, voteOff_def, rv_range, rv_injective, sv_range, sv_injective, nset_mem_inter, nset_mem_union, nset_card_nonneg, nset_card_zero, nset_card_subset, nset_card_union_inter, bset_mem_intersection, bLt_total, creatorsOf_def, Reaches_def, selects_fun, carried_def, certsAt_def, linkCerts_def, blamersAt_def, decidedCommit_def, decidedSkip_def])
  intro hl hdc
  exact (dg_agree_static (h_all := h_AllNodes_all) (h_allcard := h_AllNodes_card) (h_nat_nonneg := h_nat_nonneg) (h_byz := h_tolerates_byz) (h_tq := h_tolerates_q) (h_covered := h_tolerates_covered) (h_qpos := h_quorate_pos) (h_voteOff := h_voteOff_def) (h_rv_range := h_rv_range) (h_rv_inj := h_rv_injective) (h_sv_range := h_sv_range) (h_sv_inj := h_sv_injective) (h_inter := h_nset_mem_inter) (h_union := h_nset_mem_union) (h_card_nonneg := h_nset_card_nonneg) (h_card_zero := h_nset_card_zero) (h_subset := h_nset_card_subset) (h_union_inter := h_nset_card_union_inter) (h_bset_inter := h_bset_mem_intersection) (h_bLt_total := h_bLt_total) (h_creatorsOf := h_creatorsOf_def) (h_Reaches := h_Reaches_def) (h_selects_fun := h_selects_fun) (h_carried := h_carried_def) (h_certsAt := h_certsAt_def) (h_linkCerts := h_linkCerts_def) (h_blamersAt := h_blamersAt_def) (h_decidedCommit := h_decidedCommit_def) (h_decidedSkip := h_decidedSkip_def) (h_closed := h_created_refs_closed) (h_pred := h_created_refs_pred) (h_quorum := h_created_quorum) (h_noeq := h_created_no_equiv) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (st.view o1) (st.view o2) k l hdc).2

@[veil]
theorem agree_commit_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] (obs : Type) [obs_dec_eq : DecidableEq.{1} obs]
    [obs_inhabited : Inhabited.{1} obs] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset obs) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs ρ_sub th) →
        (@created_refs_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@created_refs_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful
              σ_sub ρ_sub th st) →
            (@created_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@created_no_equiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@agree_commit ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ
                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [created_refs_closed, created_refs_pred, created_quorum, created_no_equiv] (assumptions := [AllNodes_all, AllNodes_card, nat_nonneg, tolerates_byz, tolerates_q, tolerates_covered, quorate_pos, voteOff_def, rv_range, rv_injective, sv_range, sv_injective, nset_mem_inter, nset_mem_union, nset_card_nonneg, nset_card_zero, nset_card_subset, nset_card_union_inter, bset_mem_intersection, bLt_total, creatorsOf_def, Reaches_def, selects_fun, carried_def, certsAt_def, linkCerts_def, blamersAt_def, decidedCommit_def, decidedSkip_def])
  intro hl1 hdc1 l2 hl2 hdc2
  exact (dg_agree_static (h_all := h_AllNodes_all) (h_allcard := h_AllNodes_card) (h_nat_nonneg := h_nat_nonneg) (h_byz := h_tolerates_byz) (h_tq := h_tolerates_q) (h_covered := h_tolerates_covered) (h_qpos := h_quorate_pos) (h_voteOff := h_voteOff_def) (h_rv_range := h_rv_range) (h_rv_inj := h_rv_injective) (h_sv_range := h_sv_range) (h_sv_inj := h_sv_injective) (h_inter := h_nset_mem_inter) (h_union := h_nset_mem_union) (h_card_nonneg := h_nset_card_nonneg) (h_card_zero := h_nset_card_zero) (h_subset := h_nset_card_subset) (h_union_inter := h_nset_card_union_inter) (h_bset_inter := h_bset_mem_intersection) (h_bLt_total := h_bLt_total) (h_creatorsOf := h_creatorsOf_def) (h_Reaches := h_Reaches_def) (h_selects_fun := h_selects_fun) (h_carried := h_carried_def) (h_certsAt := h_certsAt_def) (h_linkCerts := h_linkCerts_def) (h_blamersAt := h_blamersAt_def) (h_decidedCommit := h_decidedCommit_def) (h_decidedSkip := h_decidedSkip_def) (h_closed := h_created_refs_closed) (h_pred := h_created_refs_pred) (h_quorum := h_created_quorum) (h_noeq := h_created_no_equiv) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (st.view o1) (st.view o2) k l1 hdc1).1 l2 hdc2

@[veil]
theorem initializer_created_no_equiv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] (obs : Type) [obs_dec_eq : DecidableEq.{1} obs]
    [obs_inhabited : Inhabited.{1} obs] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset obs) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_no_equiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
        rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
        block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  first
    | (exfalso; exact h_bset_mem_empty _ ‹_›)
    | (rename_i hm; exact absurd hm (h_bset_mem_empty _))
    | simp_all

@[veil]
theorem initializer_created_quorum (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] (obs : Type) [obs_dec_eq : DecidableEq.{1} obs]
    [obs_inhabited : Inhabited.{1} obs] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset obs) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  first
    | (exfalso; exact h_bset_mem_empty _ ‹_›)
    | (rename_i hm; exact absurd hm (h_bset_mem_empty _))
    | simp_all

@[veil]
theorem initializer_created_refs_pred (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] (obs : Type) [obs_dec_eq : DecidableEq.{1} obs]
    [obs_inhabited : Inhabited.{1} obs] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset obs __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset obs __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset obs) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_refs_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
        rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
        block_inhabited bset bset_dec_eq bset_inhabited obs obs_dec_eq obs_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  first
    | (exfalso; exact h_bset_mem_empty _ ‹_›)
    | (rename_i hm; exact absurd hm (h_bset_mem_empty _))
    | simp_all
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/dugong-decider/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DugongDecider
