import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

/-! The core commit rule of Mysticeti as formalized in lean-dag (gdanezis/lean-dag
`48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa`, MIT): the block universe and validity of
`Common/Block.lean`, `Common/BlockRecord.lean` and `Common/BlockDag.lean`, the views of
`BlockRecord.View`, the slot schedule of `Common/Slots.lean`, and the decision relation
`Decided` of `Common/Anchored.lean` at the core's data `coreAnchored`
(`Mysticeti/Model/Rule.lean`). The goal is lean-dag's `Properties.Agree` for that rule. lean-dag's
model is not a transition system; this one builds its configurations one block at a time
(PORTING_NOTES.md, "Correspondence argument").

* Validators are the sort `node`; `nset` holds finite sets of validators (`TLA.FinSet`), `AllNodes`
  all of them. `f` and `byz` are `Faults.f` and `Faults.byzantine`; `N - f` is `quorumCard`.
* Rounds (`ℕ` in lean-dag) are the sort `rnd`, through the injective `rv` onto `0..MaxRound`.
  Slots are the sort `slot`, through the injective `sv` onto `0..MaxSlot`, with lean-dag's
  `Slots.slotRound` and `Slots.leader`.
* A block id is its content: the record sort `block` with the constructor `mkB` and the reads
  `bRound`, `bCreator`, `bRefs`, `bPayload` (`Block` of `Common/Block.lean`, `U.block` the
  identity). `bset` holds finite sets of blocks (Veil's `TSet`). The sort holds the records whose
  references are at lower rounds (`block_refs_lower`); for those the reads recover the
  constructor's arguments, and a block is its fields.
* `created` is `U.ids`; `view p` is the `ids` of the view validator `p` holds.
* The rule's derived sets and relations are constants under lean-dag's names, each with its
  definition as a law. Both id sets are arguments wherever lean-dag reads them. `Reaches`,
  `decidedCommit` and `decidedSkip` are least fixed points in lean-dag; their one-unfolding laws
  determine them because rounds and slots are bounded and references go down a round
  (PORTING_NOTES.md, "The laws determine the relations"). -/
veil module MysticetiConcrete

type node
type nset
type rnd
type slot
type payload
type block
type bset
instantiate ns : TLA.FinSet node nset
instantiate bs : TSet block bset
open TLA

-- Validator: `AllNodes` holds every node, N = Fintype.card Validator.
immutable individual N : Int
immutable individual AllNodes : nset
immutable function nodeUnion : nset → nset → nset
-- Faults: f and byzantine.
immutable individual f : Int
immutable individual byz : nset
-- Rounds 0..MaxRound through `rv`; slots 0..MaxSlot through `sv`.
immutable individual MaxRound : Int
immutable individual MaxSlot : Int
immutable function rv : rnd → Int
immutable function sv : slot → Int
-- Slots: slotRound and leader (kind is the default 0, which the core's waveAt ignores).
immutable function slotRound : slot → rnd
immutable function leader : slot → node

-- Block records {round, creator, refs, payload}.
immutable function mkB : rnd → node → bset → payload → block
immutable function bRound : block → rnd
immutable function bCreator : block → node
immutable function bRefs : block → bset
immutable function bPayload : block → payload

-- creatorsOf blk s = s.image (fun i => (blk i).creator)
immutable function creatorsOf : bset → nset
-- votesIn U C L = carriedVotes U (IsVote U) C L = (U.block C).refs.filter (fun b => L ∈ (U.block b).refs)
immutable function votesIn : block → block → bset
-- certificates U L r = certificatesAt U (IsVote U) quorumCard L (r + 2)
--                    = (blocksAt U (r + 2)).filter (fun C => CarriesVotes U (IsVote U) quorumCard C L)
immutable function certificates : bset → block → rnd → bset
-- slotBlamers U k = (blocksAt U (S.slotRound k + 1)).filter
--                     (fun q => ∀ j ∈ (U.block q).refs, ¬ IsLeaderBlock U k j)
immutable function slotBlamers : bset → slot → bset
-- Reaches U = ReflTransGen (fun i j => j ∈ (U.block i).refs)
immutable relation Reaches : block → block → Bool
-- Decided U V k (some L) and Decided U V k none, at coreAnchored.
immutable relation decidedCommit : bset → bset → slot → block → Bool
immutable relation decidedSkip : bset → bset → slot → Bool

-- U.ids
individual created : bset
-- The ids of the view validator p holds.
function view : node → bset

#gen_state

-- IsVote U b L = L ∈ (U.block b).refs; Certifies U C L = CarriesVotes U (IsVote U) quorumCard C L
--   = quorumCard ≤ (creatorsOf U.block (carriedVotes U (IsVote U) C L)).card
theory ghost relation Certifies (c l : block) := N - f ≤ FinSet.card (creatorsOf (votesIn c l))

-- IsLeaderBlock U k L = L ∈ U.ids ∧ (U.block L).round = S.slotRound k ∧ (U.block L).creator = S.leader k
theory ghost relation IsLeaderBlock (u : bset) (k : slot) (l : block) :=
  l ∈ u ∧ bRound l = slotRound k ∧ bCreator l = leader k

-- DirectCommitIn U V L r = certCommit IsVote quorumCard quorumCard 2 U V L r
--   = HoldsAtLeast U V quorumCard (certificates U L r)
--   = quorumCard ≤ (creatorsOf U.block (certificates U L r ∩ V.ids)).card
theory ghost relation DirectCommitIn (u v : bset) (l : block) (r : rnd) :=
  N - f ≤ FinSet.card (creatorsOf (TSet.intersection (certificates u l r) v))

-- DirectSkipSlotIn U V k = blameSkip quorumCard U V k = HoldsAtLeast U V quorumCard (slotBlamers U k)
theory ghost relation DirectSkipSlotIn (u v : bset) (k : slot) :=
  N - f ≤ FinSet.card (creatorsOf (TSet.intersection (slotBlamers u k) v))

-- CertifiedIn U A L r = certifiedLink IsVote quorumCard 2 U A L r
--   = LinkedVia U A (certificates U L r) = ∃ C ∈ certificates U L r, Reaches U A C
theory ghost relation CertifiedIn (u : bset) (a l : block) (r : rnd) :=
  ∃ c : block, c ∈ certificates u l r ∧ Reaches a c

-- Eligible k j = EligibleAt (coreAnchored.waveAt (S.kind k)) k j = S.slotRound k + 2 < S.slotRound j
theory ghost relation Eligible (k j : slot) := rv (slotRound k) + 2 < rv (slotRound j)

-- Faults: card_validators (3f+1 ≤ n) and card_byzantine (|byzantine| ≤ f); AllNodes is every node.
assumption [AllNodes_all] ∀ v : node, FinSet.mem v AllNodes
assumption [AllNodes_card] FinSet.card AllNodes = N
assumption [f_nonneg] 0 ≤ f
assumption [card_validators] 3 * f + 1 ≤ N
assumption [card_byzantine] FinSet.card byz ≤ f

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

-- The rule's sets, by their definitions.
assumption [creatorsOf_def] ∀ (s : bset) (v : node),
  FinSet.mem v (creatorsOf s) ↔ ∃ b : block, b ∈ s ∧ bCreator b = v
assumption [votesIn_def] ∀ (c l x : block), x ∈ votesIn c l ↔ x ∈ bRefs c ∧ l ∈ bRefs x
assumption [certificates_def] ∀ (u : bset) (l : block) (r : rnd) (c : block),
  c ∈ certificates u l r ↔ c ∈ u ∧ rv (bRound c) = rv r + 2 ∧ Certifies c l
assumption [slotBlamers_def] ∀ (u : bset) (k : slot) (q : block),
  q ∈ slotBlamers u k ↔ q ∈ u ∧ rv (bRound q) = rv (slotRound k) + 1 ∧
    ∀ j : block, j ∈ bRefs q → ¬ IsLeaderBlock u k j
-- Reaches: Relation.ReflTransGen of `j ∈ refs i`, one unfolding.
assumption [Reaches_def] ∀ (a b : block),
  Reaches a b ↔ a = b ∨ ∃ x : block, x ∈ bRefs a ∧ Reaches x b

-- Decided (Common/Anchored.lean) at coreAnchored: rungs = 1, tie = False,
-- Commit U V L r _ = DirectCommitIn U V L r, Skip U V S k = DirectSkipSlotIn U V k,
-- Link _ U A L S k = CertifiedIn U A L (S.slotRound k), waveAt = 2. Its four constructors:
--   directCommit   : IsLeaderBlock U k L → Commit U V L (slotRound k) (kind k) → Decided U V k (some L)
--   directSkip     : Skip U V S k → Decided U V k none
--   indirectCommit : k < j → Eligible k j → Decided U V j (some A) →
--                    (∀ m, k < m → m < j → Eligible k m → Decided U V m none) →
--                    i < rungs → (∀ i' < i, RungEmpty U A i' k) →
--                    IsLeaderBlock U k L → Link i U A L S k → Least U A i k L → Decided U V k (some L)
--   indirectSkip   : k < j → Eligible k j → Decided U V j (some A) →
--                    (∀ m, k < m → m < j → Eligible k m → Decided U V m none) →
--                    (∀ i < rungs, RungEmpty U A i k) → Decided U V k none
-- At one rung, i = 0: `∀ i' < 0` is vacuous, Least (∀ L', … → ¬ tie 0 L' L) holds, and
-- RungEmpty U A 0 k = ∀ L, IsLeaderBlock U k L → ¬ Link 0 U A L S k. One unfolding each:
assumption [decidedCommit_def] ∀ (u v : bset) (k : slot) (l : block),
  decidedCommit u v k l ↔
    (IsLeaderBlock u k l ∧ DirectCommitIn u v l (slotRound k)) ∨
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      IsLeaderBlock u k l ∧ CertifiedIn u a l (slotRound k))
assumption [decidedSkip_def] ∀ (u v : bset) (k : slot),
  decidedSkip u v k ↔
    DirectSkipSlotIn u v k ∨
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      ∀ l : block, IsLeaderBlock u k l → ¬ CertifiedIn u a l (slotRound k))

-- The empty universe, with every view empty.
after_init {
  created := TSet.empty
  view P := TSet.empty
}

-- A correct validator `v` creates its block of round `r`: valid against the universe, and, since
-- `v` is correct, the only block of `v` at `r` (BlockRecord.no_equivocation). The choice of `refs`
-- is BlockRecord.complete for the new block, then ValidWrt of mkB r v refs _ (Common/Block.lean):
--   predecessor       : ∀ i ∈ b.refs, (blk i).round + 1 = b.round
--   distinct_creators : ∀ i ∈ b.refs, ∀ j ∈ b.refs, (blk i).creator = (blk j).creator → i = j
--   quorum            : 0 < b.round → quorumCard ≤ (creators blk b).card
--   self_parent       : 0 < b.round → ∃ i ∈ b.refs, (blk i).creator = b.creator
action CreateCorrect (v : node) (r : rnd) (pl : payload) {
  require ¬ FinSet.mem v byz
  let refs : bset :| (∀ x : block, x ∈ refs → x ∈ created) ∧
    (∀ x : block, x ∈ refs → rv (bRound x) + 1 = rv r) ∧
    (∀ x : block, x ∈ refs → ∀ y : block, y ∈ refs → bCreator x = bCreator y → x = y) ∧
    (0 < rv r → N - f ≤ FinSet.card (creatorsOf refs)) ∧
    (0 < rv r → ∃ x : block, x ∈ refs ∧ bCreator x = v)
  require ∀ b : block, b ∈ created → bCreator b = v → bRound b ≠ r
  created := TSet.insert (mkB r v refs pl) created
}

-- A Byzantine validator `v` creates any valid block of round `r` (the same choice of `refs`),
-- possibly one of several at `r`.
action CreateByzantine (v : node) (r : rnd) (pl : payload) {
  require FinSet.mem v byz
  let refs : bset :| (∀ x : block, x ∈ refs → x ∈ created) ∧
    (∀ x : block, x ∈ refs → rv (bRound x) + 1 = rv r) ∧
    (∀ x : block, x ∈ refs → ∀ y : block, y ∈ refs → bCreator x = bCreator y → x = y) ∧
    (0 < rv r → N - f ≤ FinSet.card (creatorsOf refs)) ∧
    (0 < rv r → ∃ x : block, x ∈ refs ∧ bCreator x = v)
  require ¬ (mkB r v refs pl ∈ created)
  created := TSet.insert (mkB r v refs pl) created
}

-- Validator `p` adds a block of the universe to its view once its view holds all the block's
-- references (BlockRecord.View: subset_ids and complete).
action AddToView (p : node) {
  let b : block :| b ∈ created ∧ ¬ (b ∈ view p) ∧ ∀ x : block, x ∈ bRefs b → x ∈ view p
  view p := TSet.insert b (view p)
}

-- Properties.Agree (mysticetiRule): Decided S V₁ k v₁ → Decided S V₂ k v₂ → v₁ = v₂, for the views
-- of any two validators, split by the shape of v₁ and v₂ (none = none holds). A committed block is a
-- leader block, so a member of U (IsLeaderBlock U k L includes L ∈ U.ids, decidedCommit_def): the
-- bounds `∈ created` on the committed blocks hold in every state and only bound the quantifiers.
safety [agree_commit] ∀ (p q : node) (k : slot) (l1 : block), l1 ∈ created → ∀ l2 : block, l2 ∈ created →
  decidedCommit created (view p) k l1 ∧ decidedCommit created (view q) k l2 → l1 = l2
safety [agree_commit_skip] ∀ (p q : node) (k : slot) (l : block), l ∈ created →
  ¬ (decidedCommit created (view p) k l ∧ decidedSkip created (view q) k)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end MysticetiConcrete
