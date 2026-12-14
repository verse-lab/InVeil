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

veil module Mysticeti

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

-- ===== Structural facts about the block universe `created` (validity of created blocks) =====
-- Every block of `created` was valid against `created` when it was made, and refs never change.
invariant [created_closed] ∀ (B X : block), B ∈ created → X ∈ bRefs B → X ∈ created
invariant [created_pred] ∀ (B X : block), B ∈ created → X ∈ bRefs B →
  rv (bRound X) + 1 = rv (bRound B)
invariant [created_distinct] ∀ (B X Y : block), B ∈ created → X ∈ bRefs B → Y ∈ bRefs B →
  bCreator X = bCreator Y → X = Y
invariant [created_quorum] ∀ (B : block), B ∈ created → 0 < rv (bRound B) →
  N - f ≤ FinSet.card (creatorsOf (bRefs B))
-- A correct validator creates at most one block per round.
invariant [created_noequiv] ∀ (B1 B2 : block), B1 ∈ created → B2 ∈ created →
  bCreator B1 = bCreator B2 → bRound B1 = bRound B2 → ¬ FinSet.mem (bCreator B1) byz → B1 = B2

-- ===== Quorum intersection (model assumptions only) =====
invariant [quorum_inter] ∀ (A B : nset), N - f ≤ FinSet.card A → N - f ≤ FinSet.card B →
  ∃ n : node, FinSet.mem n A ∧ FinSet.mem n B ∧ ¬ FinSet.mem n byz

-- ===== Single-state consequences, over arbitrary views V =====
-- Two certified blocks of the same round and creator are equal (quorum intersection on voters:
-- a correct common voter, one block per round, refs with distinct creators).
invariant [cert_unique] ∀ (C1 C2 L1 L2 : block), C1 ∈ created → C2 ∈ created →
  Certifies C1 L1 → Certifies C2 L2 → bRound L1 = bRound L2 → bCreator L1 = bCreator L2 → L1 = L2
-- A certified leader block of slot K excludes a direct skip of K (a correct voter is a blamer).
invariant [cert_no_skip] ∀ (C L : block) (K : slot) (V : bset), C ∈ created → Certifies C L →
  IsLeaderBlock created K L → ¬ DirectSkipSlotIn created V K
-- One step of the induction on rounds: a block of round R + 3 references a certificate
-- (quorum intersection with the certificate creators); a higher block references a lower one.
invariant [reach_step] ∀ (L : block) (R : rnd) (V : bset) (B : block),
  DirectCommitIn created V L R → B ∈ created → rv R + 3 ≤ rv (bRound B) →
  (∀ Y : block, Y ∈ created → rv R + 3 ≤ rv (bRound Y) → rv (bRound Y) < rv (bRound B) →
    CertifiedIn created Y L R) →
  CertifiedIn created B L R
-- A direct commit at round R is reached from every block of round ≥ R + 3 (induction on rounds).
invariant [commit_reach] ∀ (L : block) (R : rnd) (V : bset) (B : block),
  DirectCommitIn created V L R → B ∈ created → rv R + 3 ≤ rv (bRound B) → CertifiedIn created B L R
-- A committed block is a leader block with a certificate.
invariant [commit_cert] ∀ (V : bset) (K : slot) (L : block), decidedCommit created V K L →
  IsLeaderBlock created K L ∧ ∃ C : block, C ∈ created ∧ Certifies C L
-- Agreement of commits for any two views.
invariant [commit_agree_all] ∀ (V1 V2 : bset) (K : slot) (L1 L2 : block),
  decidedCommit created V1 K L1 → decidedCommit created V2 K L2 → L1 = L2
-- One step of the downward induction on slots: commit/skip agreement at K from agreement at
-- every later slot.
invariant [skip_agree_step] ∀ (K : slot) (V1 V2 : bset) (L : block),
  (∀ (J : slot) (W1 W2 : bset) (A : block), sv K < sv J →
    decidedCommit created W1 J A → ¬ decidedSkip created W2 J) →
  decidedCommit created V1 K L → ¬ decidedSkip created V2 K
-- Commit/skip agreement for any two views (downward induction on slots).
invariant [skip_agree_all] ∀ (V1 V2 : bset) (K : slot) (L : block),
  decidedCommit created V1 K L → ¬ decidedSkip created V2 K

derive [quorum_inter] from []
derive [cert_unique] from [quorum_inter, created_closed, created_pred, created_distinct, created_noequiv]
derive [cert_no_skip] from [quorum_inter, created_closed, created_pred, created_noequiv]
derive [reach_step] from [quorum_inter, created_closed, created_pred, created_quorum, created_noequiv]
derive [commit_reach] from [reach_step]
derive [commit_cert] from []
derive [commit_agree_all] from [cert_unique, commit_cert]
derive [skip_agree_step] from [commit_agree_all, commit_cert, cert_no_skip, commit_reach]
derive [skip_agree_all] from [skip_agree_step]
derive [agree_commit] from [commit_agree_all]
derive [agree_commit_skip] from [skip_agree_all]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem commit_reach_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@reach_step ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
            slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited
            bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@commit_reach ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [reach_step] (assumptions := [rv_range])
  intro hd
  have key : ∀ n : Nat, ∀ B : block, B ∈ st.created → th.rv R + 3 ≤ th.rv (th.bRound B) → (th.rv (th.bRound B)).toNat = n → ∃ c ∈ th.certificates st.created L R, th.Reaches B c = true := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro B hB hr hn
      refine h_reach_step L R V B hd hB hr ?_
      intro Y hY hrY hlt
      exact ih (th.rv (th.bRound Y)).toNat (by have := (h_rv_range (th.bRound Y)).1; omega) Y hY hrY rfl
  intro hB hr
  exact key _ B hB hr rfl

@[veil]
theorem skip_agree_all_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@skip_agree_step ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@skip_agree_all ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [skip_agree_step]
  have hsv := has.2.2.2.2.2.2.2.2.1
  have key : ∀ n : Nat, ∀ K : slot, (th.MaxSlot - th.sv K).toNat = n → ∀ V1 V2 L, th.decidedCommit st.created V1 K L = true → th.decidedSkip st.created V2 K = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro K hn V1 V2 L
      apply h_skip_agree_step K V1 V2 L
      intro J W1 W2 A hlt
      have h1 := hsv J
      have h2 := hsv K
      exact ih (th.MaxSlot - th.sv J).toNat (by omega) J rfl W1 W2 A
  exact key _ K rfl V1 V2 L

@[veil]
theorem cert_unique_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@quorum_inter ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
            slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited
            bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@created_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@created_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) →
                (@created_noequiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                    rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                    block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
                    th st) →
                  (@cert_unique ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                    rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                    block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
                    th st) := by
  unveil_named [quorum_inter, created_closed, created_pred, created_distinct, created_noequiv]
  obtain ⟨_, _, _, _, _, _, _, hrvinj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcre, hvot, _⟩ := has
  intro h1 h2 c1 c2 hr hc
  obtain ⟨n, hn1, hn2, hnb⟩ := h_quorum_inter _ _ c1 c2
  obtain ⟨x1, hx1, hcx1⟩ := (hcre _ _).1 hn1
  obtain ⟨x2, hx2, hcx2⟩ := (hcre _ _).1 hn2
  have v1 := (hvot _ _ _).1 hx1
  have v2 := (hvot _ _ _).1 hx2
  have e1 := h_created_closed C1 x1 h1 v1.1
  have e2 := h_created_closed C2 x2 h2 v2.1
  have p1 := h_created_pred x1 L1 e1 v1.2
  have p2 := h_created_pred x2 L2 e2 v2.2
  have hrr : th.bRound x1 = th.bRound x2 := hrvinj _ _ (by rw [hr] at p1; omega)
  have hx : x1 = x2 := h_created_noequiv x1 x2 e1 e2 (by rw [hcx1, hcx2]) hrr (by rw [hcx1]; exact hnb)
  subst hx
  exact h_created_distinct x1 L1 L2 e1 v1.2 v2.2 hc

@[veil]
theorem reach_step_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@quorum_inter ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
            slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited
            bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@created_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@created_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) →
                (@created_noequiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                    rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                    block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
                    th st) →
                  (@reach_step ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                    rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                    block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
                    th st) := by
  unveil_named [quorum_inter, created_closed, created_pred, created_quorum, created_noequiv] (assumptions := [rv_range, rv_injective, bset_mem_intersection, creatorsOf_def, certificates_def, Reaches_def])
  intro hd hB hr ih
  have hpos : 0 < th.rv (th.bRound B) := by
    have := (h_rv_range R).1
    omega
  have hq := h_created_quorum B hB hpos
  by_cases heq : th.rv (th.bRound B) = th.rv R + 3
  · obtain ⟨n, hn1, hn2, hn3⟩ := h_quorum_inter _ _ hq hd
    obtain ⟨y, hy, hyc⟩ := (h_creatorsOf_def _ _).1 hn1
    obtain ⟨c, hc, hcc⟩ := (h_creatorsOf_def _ _).1 hn2
    have hc' := (h_bset_mem_intersection _ _ _).1 hc
    have hcert := (h_certificates_def _ _ _ _).1 hc'.1
    have hyc' := h_created_closed B y hB hy
    have hp := h_created_pred B y hB hy
    have hrr : th.rv (th.bRound y) = th.rv (th.bRound c) := by omega
    have hrr' := h_rv_injective _ _ hrr
    have hyc2 : y = c := by
      apply h_created_noequiv y c hyc' hcert.1 (by rw [hyc, hcc]) hrr'
      rw [hyc]; exact hn3
    subst hyc2
    refine ⟨y, hc'.1, ?_⟩
    exact (h_Reaches_def B y).2 (Or.inr ⟨y, hy, (h_Reaches_def y y).2 (Or.inl rfl)⟩)
  · obtain ⟨n, hn1, _, _⟩ := h_quorum_inter _ _ hq hq
    obtain ⟨y, hy, hyc⟩ := (h_creatorsOf_def _ _).1 hn1
    have hyc' := h_created_closed B y hB hy
    have hp := h_created_pred B y hB hy
    obtain ⟨c, hc, hrc⟩ := ih y hyc' (by omega) (by omega)
    exact ⟨c, hc, (h_Reaches_def B c).2 (Or.inr ⟨y, hy, hrc⟩)⟩

@[veil]
theorem cert_no_skip_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@quorum_inter ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
            slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited
            bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@created_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@created_noequiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) →
                (@cert_no_skip ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) := by
  unveil_named [quorum_inter, created_closed, created_pred, created_noequiv]
  obtain ⟨_, _, _, _, _, _, _, hrvinj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinter, _, _, _, hcre, hvot, _, hbl, _⟩ := has
  intro hC hcert hLc hLr hLl
  by_contra hskip'
  have hskip := Int.not_lt.mp hskip'
  obtain ⟨n, hn1, hn2, hnb⟩ := h_quorum_inter _ _ hcert hskip
  obtain ⟨x, hx, hcx⟩ := (hcre _ _).1 hn1
  obtain ⟨q, hq, hcq⟩ := (hcre _ _).1 hn2
  have v1 := (hvot _ _ _).1 hx
  have hqq := (hinter _ _ _).1 hq
  obtain ⟨hqs, hqV⟩ := hqq
  obtain ⟨hqc, hqr, hqrefs⟩ := (hbl _ _ _).1 hqs
  have e1 := h_created_closed _ x hC v1.1
  have p1 := h_created_pred x _ e1 v1.2
  have hrr : th.bRound x = th.bRound q := hrvinj _ _ (by rw [hLr] at p1; omega)
  have hxq : x = q := h_created_noequiv x q e1 hqc (by rw [hcx, hcq]) hrr (by rw [hcx]; exact hnb)
  subst hxq
  exact hqrefs _ v1.2 hLc hLr hLl

@[veil]
theorem skip_agree_step_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@commit_agree_all ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
            rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
            block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@commit_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
              slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@cert_no_skip ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                st) →
              (@commit_reach ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) →
                (@skip_agree_step ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
                  rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block
                  block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                  st) := by
  unveil_named [commit_agree_all, commit_cert, cert_no_skip, commit_reach]
  have hinj := has.2.2.2.2.2.2.2.2.2.2.1
  have hdc := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hds := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro IH hc0
  have hc := (hdc _ _ _ _).1 hc0
  cases hsb : th.decidedSkip st.created V2 K
  · rfl
  exfalso
  have hs := (hds _ _ _).1 hsb
  rcases hs with hs | ⟨j2, hk2, he2, a2, hd2, hm2, hsk⟩
  · obtain ⟨hL, C, hC, hcert⟩ := h_commit_cert V1 K L hc0
    have := h_cert_no_skip C L K V2 hC hcert hL.1 hL.2.1 hL.2.2
    omega
  · rcases hc with ⟨hl, hdir⟩ | ⟨j1, hk1, he1, a1, hd1, hm1, hl, c1, hc1, hr1⟩
    · obtain ⟨⟨ha2, hr2, _⟩, _⟩ := h_commit_cert V2 j2 a2 hd2
      obtain ⟨c, hc, hr⟩ := h_commit_reach L (th.slotRound K) V1 a2 hdir ha2 (by rw [hr2]; omega)
      have := hsk L hl.1 hl.2.1 hl.2.2 c hc
      rw [this] at hr
      exact absurd hr (by simp)
    · rcases lt_trichotomy (th.sv j1) (th.sv j2) with h | h | h
      · have := hm2 j1 hk1 h he1
        have h3 := IH j1 V1 V2 a1 hk1 hd1
        rw [h3] at this
        exact absurd this (by simp)
      · have := hinj j1 j2 h
        subst this
        have := h_commit_agree_all V1 V2 j1 a1 a2 hd1 hd2
        subst this
        have := hsk L hl.1 hl.2.1 hl.2.2 c1 hc1
        rw [this] at hr1
        exact absurd hr1 (by simp)
      · have := hm1 j2 hk2 h he2
        have h3 := IH j2 V2 V1 a2 hk2 hd2
        rw [h3] at this
        exact absurd this (by simp)

@[veil]
theorem commit_agree_all_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
          slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
          bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@cert_unique ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
            slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited
            bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@commit_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
              slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@commit_agree_all ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
              rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
              block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [cert_unique, commit_cert]
  intro h1 h2
  obtain ⟨⟨_, r1, c1⟩, C1, hC1, q1⟩ := h_commit_cert V1 K L1 h1
  obtain ⟨⟨_, r2, c2⟩, C2, hC2, q2⟩ := h_commit_cert V2 K L2 h2
  exact h_cert_unique C1 C2 L1 L2 hC1 hC2 q1 q2 (r1.trans r2.symm) (c1.trans c2.symm)

prove_veil_invariant_goals CreateCorrect [created_pred, created_quorum] using wp by
  unveil_named [created_pred, created_quorum] (assumptions := [block_fields, bset_mem_insert, rv_range])
  case created_pred =>
    intro hbyz refs hr1 hr2 hr3 hq hex hne B X hB hX
    have hlt : ∀ x ∈ refs, th.rv (th.bRound x) < th.rv r := fun x hx => by
      have := hr2 x hx; omega
    obtain ⟨e1, e2, e3, e4⟩ := h_block_fields r v refs pl hlt
    rcases (h_bset_mem_insert _ _ _).1 hB with h | h
    · subst h
      rw [e3] at hX
      rw [e1]
      exact hr2 X hX
    · exact h_created_pred B X h hX
  case created_quorum =>
    intro hbyz refs hr1 hr2 hr3 hq hex hne hpost B hB hpos
    have hlt : ∀ x ∈ refs, th.rv (th.bRound x) < th.rv r := fun x hx => by
      have := hr2 x hx; omega
    obtain ⟨e1, e2, e3, e4⟩ := h_block_fields r v refs pl hlt
    rcases (h_bset_mem_insert _ _ _).1 hB with h | h
    · subst h
      rw [e3]
      rw [e1] at hpos
      exact hq hpos
    · exact h_created_quorum B h hpos

@[veil]
theorem initializer_created_pred (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_pred ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h
  exfalso
  grind

prove_veil_invariant_goals CreateByzantine [created_pred, created_quorum, created_noequiv] using wp by
  unveil_named [created_pred, created_quorum, created_noequiv] (assumptions := [block_fields, bset_mem_insert, rv_range])
  case created_pred =>
    intro hbyz refs hr1 hr2 hr3 hq hex hnn B X hB hX
    have hlt : ∀ x ∈ refs, th.rv (th.bRound x) < th.rv r := fun x hx => by
      have := hr2 x hx; omega
    obtain ⟨e1, e2, e3, e4⟩ := h_block_fields r v refs pl hlt
    rcases (h_bset_mem_insert _ _ _).1 hB with h | h
    · subst h
      rw [e3] at hX
      rw [e1]
      exact hr2 X hX
    · exact h_created_pred B X h hX
  case created_quorum =>
    intro hbyz refs hr1 hr2 hr3 hq hex hnn hpost B hB hpos
    have hlt : ∀ x ∈ refs, th.rv (th.bRound x) < th.rv r := fun x hx => by
      have := hr2 x hx; omega
    obtain ⟨e1, e2, e3, e4⟩ := h_block_fields r v refs pl hlt
    rcases (h_bset_mem_insert _ _ _).1 hB with h | h
    · subst h
      rw [e3]
      rw [e1] at hpos
      exact hq hpos
    · exact h_created_quorum B h hpos
  case created_noequiv =>
    intro hbyz refs hr1 hr2 hr3 hq hex hnn hp1 hp2 B1 B2 hB1 hB2 hc hr hb
    have hlt : ∀ x ∈ refs, th.rv (th.bRound x) < th.rv r := fun x hx => by
      have := hr2 x hx; omega
    obtain ⟨e1, e2, e3, e4⟩ := h_block_fields r v refs pl hlt
    rcases (h_bset_mem_insert _ _ _).1 hB1 with h1 | h1 <;>
    rcases (h_bset_mem_insert _ _ _).1 hB2 with h2 | h2
    · rw [h1, h2]
    · subst h1; rw [e2, hbyz] at hb; exact absurd hb (by simp)
    · subst h2; rw [hc, e2, hbyz] at hb; exact absurd hb (by simp)
    · exact h_created_noequiv B1 B2 h1 h2 hc hr hb

@[veil]
theorem initializer_created_distinct (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq
        rnd_inhabited slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq
        block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h
  exfalso
  exact (by simp_all : B ∉ (TSet.empty : bset)) h

@[veil]
theorem initializer_created_noequiv (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_noequiv ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h
  exfalso
  exact (by simp_all : B1 ∉ (TSet.empty : bset)) h

@[veil]
theorem initializer_created_quorum (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (payload : Type) [payload_dec_eq : DecidableEq.{1} payload]
    [payload_inhabited : Inhabited.{1} payload] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset rnd slot payload block bset __veil_f)
          (State.Label.toCodomain node nset rnd slot payload block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset rnd slot payload block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited slot
        slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@created_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited rnd rnd_dec_eq rnd_inhabited
        slot slot_dec_eq slot_inhabited payload payload_dec_eq payload_inhabited block block_dec_eq block_inhabited bset
        bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro h
  exfalso
  exact (by simp_all : B ∉ (TSet.empty : bset)) h
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/mysticeti/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Mysticeti
