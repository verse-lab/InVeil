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

/-! The Hydrozoan decision rule, from its Lean 4 formalisation (asonnino/mysticeti, directory
`lean/`, commit `ff467f442d23d63f7b7fb0873cdbbdadf1d47b3f`, Apache-2.0): the hybrid fault model of
`Model/Faults.lean`, blocks and validity (`Model/Block.lean`), the block universe
(`Model/BlockUniverse.lean`), views (`Model/View.lean`), causal reachability
(`Model/CausalHistory.lean`), the slot schedule (`Model/Slots.lean`), the direct rules
(`Model/DirectRules.lean`), the rung tests (`Model/IndirectRules.lean`) and the decision relation
`Decided` (`Model/Decided.lean`). The goal is `DecidedUnique` of `SlotAgreement/Statement.lean`.
The source is not a transition system; this model builds its configurations one block at a time
(PORTING_NOTES.md, "Correspondence").

* Replicas are the sort `node`; `nset` holds finite sets of replicas (`TLA.FinSet`), `AllNodes`
  all of them. `f`, `c`, `slack`, `byz`, `crashed` are the fields `f`, `c`, `k`, `byzantine`,
  `crashed` of `Faults`; the six thresholds are constants fixed by their definitions.
* Rounds are the sort `rnd`, through the injective `rv` onto `0..MaxRound`; slots are the sort
  `slot`, through the injective `sv` onto `0..MaxSlot`, with the schedule's `slotRound` and
  `leader`.
* A block id is a record of the block's round, author and parents together with a tag (sort
  `tag`) that tells apart ids with equal blocks; `bset` holds finite sets of blocks (Veil's
  `TSet`). The lookup `U.block` is the record reads. The sort holds the records whose parents
  are at lower rounds (`block_parents_lower`).
* `created` is `U.ids`; `view w` is the `ids` of a view, for views indexed by the sort `viewer`
  (the source's views are not tied to replicas; PORTING_NOTES.md, "Views").
* The order `blt` is the `LinearOrder` on ids that the weak rung's tie-break reads.
* The rule's derived sets and relations are constants named after the source's definitions,
  each with its definition as a law. `U.ids` and `V.ids` are arguments wherever the source reads
  them. `Reaches`, `decidedCommit` and `decidedSkip` are least fixed points in the source; their
  one-unfolding laws determine them because rounds and slots are bounded and parents sit one
  round lower (PORTING_NOTES.md, "The laws determine the relations"). -/

veil module Hydrozoan

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type node
type nset
type viewer
type rnd
type slot
type tag
type block
type bset
instantiate ns : TLA.FinSet node nset
instantiate bs : TSet block bset
open TLA

-- The replicas: `AllNodes` holds every node, N is their number.
immutable individual N : Int
immutable individual AllNodes : nset
-- The union of two sets of replicas (the laws below).
immutable function nodeUnion : nset → nset → nset
-- Faults: the bounds f and c, the slack k, the Byzantine and the crashed replicas.
immutable individual f : Int
immutable individual c : Int
immutable individual slack : Int
immutable individual byz : nset
immutable individual crashed : nset
-- The thresholds p (`pAllow`), q (`qDag`), q_fast, q_cert, q_slow, q_weak.
immutable individual pAllow : Int
immutable individual qDag : Int
immutable individual qFast : Int
immutable individual qCert : Int
immutable individual qSlow : Int
immutable individual qWeak : Int
-- Rounds 0..MaxRound through `rv`; slots 0..MaxSlot through `sv`.
immutable individual MaxRound : Int
immutable individual MaxSlot : Int
immutable function rv : rnd → Int
immutable function sv : slot → Int
-- The schedule: the round and the leader of each slot.
immutable function slotRound : slot → rnd
immutable function leader : slot → node
-- The linear order on block ids (`<`).
immutable relation blt : block → block → Bool

-- Block ids: the block {round, author, parents} with a tag.
immutable function mkB : rnd → node → bset → tag → block
immutable function bRound : block → rnd
immutable function bAuthor : block → node
immutable function bParents : block → bset
immutable function bTag : block → tag

-- authorsOf: the authors of a set of ids.
immutable function authorsOf : bset → nset
-- voteBlocks C L: the parents of C that vote for L.
immutable function voteBlocks : block → block → bset
-- The blocks of U at round r + 1 that vote for L (the set whose authors `supporters` and
-- `supportersInView` count, at the voting round of a slot proposed at r).
immutable function votesAt : bset → block → rnd → bset
-- certificates U L r: the blocks of U at round r + 2 that certify L.
immutable function certificates : bset → block → rnd → bset
-- The blocks of U at the voting round of slot k that blame k (the set `blames` and
-- `blamesInView` count).
immutable function blamers : bset → slot → bset
-- Reaches: zero or more parent steps down.
immutable relation Reaches : block → block → Bool
-- The blocks of U at round r + 1 that vote for L and lie in the causal history of A (the
-- largest witness set of the weak rung, see `WeakLinked` below).
immutable function weakVotes : bset → block → block → rnd → bset
-- Decided U V k (some L) and Decided U V k none.
immutable relation decidedCommit : bset → bset → slot → block → Bool
immutable relation decidedSkip : bset → bset → slot → Bool

-- U.ids
individual created : bset
-- The ids of view `w`.
function view : viewer → bset

#gen_state

-- IsCertificate: C's votes for L come from q_cert distinct authors.
theory ghost relation IsCertificate (cb l : block) := qCert ≤ FinSet.card (authorsOf (voteBlocks cb l))

-- IsLeaderBlock: L is in U at the slot's round, by the slot's leader.
theory ghost relation IsLeaderBlock (u : bset) (k : slot) (l : block) :=
  l ∈ u ∧ bRound l = slotRound k ∧ bAuthor l = leader k

-- FastCommitInView U V L r: q_fast authors of the held votes for L at round r + 1.
theory ghost relation FastCommitInView (u v : bset) (l : block) (r : rnd) :=
  qFast ≤ FinSet.card (authorsOf (TSet.intersection (votesAt u l r) v))

-- SlowCommitInView U V L r: q_slow authors of the held certificates for L.
theory ghost relation SlowCommitInView (u v : bset) (l : block) (r : rnd) :=
  qSlow ≤ FinSet.card (authorsOf (TSet.intersection (certificates u l r) v))

-- SkippedLeaderInView U V k: q_fast authors of the held blames of slot k.
theory ghost relation SkippedLeaderInView (u v : bset) (k : slot) :=
  qFast ≤ FinSet.card (authorsOf (TSet.intersection (blamers u k) v))

-- CertifiedIn U A L r: a certificate for L lies in A's causal history.
theory ghost relation CertifiedIn (u : bset) (a l : block) (r : rnd) :=
  ∃ cb : block, cb ∈ certificates u l r ∧ Reaches a cb

-- WeakLinked U A L r: some set of votes for L at round r + 1 in A's causal history has q_weak
-- distinct authors. Stated through the largest such set, `weakVotes U A L r`: a subset has no more
-- authors, so the two forms agree (PORTING_NOTES.md, "WeakLinked").
theory ghost relation WeakLinked (u : bset) (a l : block) (r : rnd) :=
  qWeak ≤ FinSet.card (authorsOf (weakVotes u a l r))

-- EligibleAsAnchor k j: j's round lies past k's decision round (round + 2).
theory ghost relation Eligible (k j : slot) := rv (slotRound k) + 2 < rv (slotRound j)

-- Faults (Model/Faults.lean): f, c and k are natural numbers, byzantine and crashed are disjoint,
-- 3f + 2c + k + 1 replicas at least, at most f Byzantine and at most c crashed.
assumption [AllNodes_all] ∀ v : node, FinSet.mem v AllNodes
assumption [AllNodes_card] FinSet.card AllNodes = N
assumption [f_nonneg] 0 ≤ f
assumption [c_nonneg] 0 ≤ c
assumption [slack_nonneg] 0 ≤ slack
assumption [byzantine_disjoint_crashed] ∀ v : node, ¬ (FinSet.mem v byz ∧ FinSet.mem v crashed)
assumption [card_replicas] 3 * f + 2 * c + slack + 1 ≤ N
assumption [card_byzantine] FinSet.card byz ≤ f
assumption [card_crashed] FinSet.card crashed ≤ c
-- The thresholds (Model/Faults.lean), with floor divisions by 2 given by their bounds:
-- p = (c + k) / 2, q = n - f - c, q_fast = n - p, q_cert = (n + f) / 2 + 1, q_slow = 2f + c + 1,
-- q_weak = f + p + 1. The natural-number subtractions do not truncate under card_replicas.
assumption [p_def] 2 * pAllow ≤ c + slack ∧ c + slack ≤ 2 * pAllow + 1
assumption [qDag_def] qDag = N - f - c
assumption [qFast_def] qFast = N - pAllow
assumption [qCert_def] 2 * qCert ≤ N + f + 2 ∧ N + f + 1 ≤ 2 * qCert
assumption [qSlow_def] qSlow = 2 * f + c + 1
assumption [qWeak_def] qWeak = f + pAllow + 1

-- Rounds and slots: `rv` and `sv` index 0..MaxRound and 0..MaxSlot one to one.
assumption [rv_range] ∀ r : rnd, 0 ≤ rv r ∧ rv r ≤ MaxRound
assumption [rv_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxRound → ∃ r : rnd, rv r = x
assumption [rv_injective] ∀ r s : rnd, rv r = rv s → r = s
assumption [sv_range] ∀ k : slot, 0 ≤ sv k ∧ sv k ≤ MaxSlot
assumption [sv_onto] ∀ x : Int, 0 ≤ x → x ≤ MaxSlot → ∃ k : slot, sv k = x
assumption [sv_injective] ∀ k j : slot, sv k = sv j → k = j
-- Slots (Model/Slots.lean): mono, keyed, and unbounded on the rounds the model holds.
assumption [slots_mono] ∀ k j : slot, sv k ≤ sv j → rv (slotRound k) ≤ rv (slotRound j)
assumption [slots_keyed] ∀ k j : slot, slotRound k = slotRound j ∧ leader k = leader j → k = j
assumption [slots_unbounded] ∀ x : Int, 0 ≤ x → x ≤ MaxRound → ∃ k : slot, x ≤ rv (slotRound k)

-- LinearOrder BlockId: `blt` is a strict total order.
assumption [blt_irrefl] ∀ x : block, ¬ blt x x
assumption [blt_trans] ∀ x y z : block, blt x y → blt y z → blt x z
assumption [blt_total] ∀ x y : block, blt x y ∨ x = y ∨ blt y x

-- Finite sets of replicas: the standard laws of Mathlib's `Finset` (membership,
-- cardinality, monotonicity, inclusion–exclusion).
assumption [nset_ext] ∀ (a b : nset), (∀ x : node, FinSet.mem x a = FinSet.mem x b) → a = b
assumption [nset_mem_empty] ∀ x : node, ¬ FinSet.mem x (FinSet.empty : nset)
assumption [nset_mem_insert] ∀ (x y : node) (s : nset),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [nset_mem_remove] ∀ (x y : node) (s : nset),
  FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s
assumption [nset_mem_inter] ∀ (x : node) (a b : nset),
  FinSet.mem x (FinSet.inter a b) ↔ FinSet.mem x a ∧ FinSet.mem x b
assumption [nset_card_nonneg] ∀ s : nset, 0 ≤ FinSet.card s
assumption [nset_card_empty] FinSet.card (FinSet.empty : nset) = 0
assumption [nset_card_insert] ∀ (x : node) (s : nset),
  FinSet.card (FinSet.insert x s) = FinSet.card s + if FinSet.mem x s then 0 else 1
assumption [nset_card_remove] ∀ (x : node) (s : nset),
  FinSet.card (FinSet.remove x s) = FinSet.card s - if FinSet.mem x s then 1 else 0
assumption [nset_mem_union] ∀ (x : node) (a b : nset),
  FinSet.mem x (nodeUnion a b) ↔ FinSet.mem x a ∨ FinSet.mem x b
assumption [nset_card_zero] ∀ s : nset, FinSet.card s = 0 ↔ ∀ x : node, ¬ FinSet.mem x s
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

-- Block ids. The sort holds the records whose parents are at lower rounds
-- (`block_parents_lower`); for such fields the reads recover the constructor's arguments, and an
-- id is its fields.
assumption [block_fields] ∀ (r : rnd) (v : node) (s : bset) (t : tag),
  (∀ x : block, x ∈ s → rv (bRound x) < rv r) →
    bRound (mkB r v s t) = r ∧ bAuthor (mkB r v s t) = v ∧ bParents (mkB r v s t) = s ∧
      bTag (mkB r v s t) = t
assumption [block_eta] ∀ b : block, mkB (bRound b) (bAuthor b) (bParents b) (bTag b) = b
assumption [block_parents_lower] ∀ (b x : block), x ∈ bParents b → rv (bRound x) < rv (bRound b)

-- The rule's sets, by their definitions (Model/Block.lean, Model/DirectRules.lean,
-- Model/IndirectRules.lean).
assumption [authorsOf_def] ∀ (s : bset) (v : node),
  FinSet.mem v (authorsOf s) ↔ ∃ b : block, b ∈ s ∧ bAuthor b = v
assumption [voteBlocks_def] ∀ (cb l x : block), x ∈ voteBlocks cb l ↔ x ∈ bParents cb ∧ l ∈ bParents x
assumption [votesAt_def] ∀ (u : bset) (l : block) (r : rnd) (x : block),
  x ∈ votesAt u l r ↔ x ∈ u ∧ rv (bRound x) = rv r + 1 ∧ l ∈ bParents x
assumption [certificates_def] ∀ (u : bset) (l : block) (r : rnd) (cb : block),
  cb ∈ certificates u l r ↔ cb ∈ u ∧ rv (bRound cb) = rv r + 2 ∧ IsCertificate cb l
assumption [blamers_def] ∀ (u : bset) (k : slot) (x : block),
  x ∈ blamers u k ↔ x ∈ u ∧ rv (bRound x) = rv (slotRound k) + 1 ∧
    ∀ j : block, j ∈ bParents x → ¬ IsLeaderBlock u k j
-- Reaches (Model/CausalHistory.lean): the reflexive-transitive closure of the parent step, one
-- unfolding.
assumption [Reaches_def] ∀ (a b : block),
  Reaches a b ↔ a = b ∨ ∃ x : block, x ∈ bParents a ∧ Reaches x b
assumption [weakVotes_def] ∀ (u : bset) (a l : block) (r : rnd) (x : block),
  x ∈ weakVotes u a l r ↔ x ∈ u ∧ rv (bRound x) = rv r + 1 ∧ l ∈ bParents x ∧ Reaches a x

-- Decided (Model/Decided.lean), its six constructors as one unfolding. The four anchored
-- constructors share their first four premises: the anchor slot j lies after k, is eligible,
-- commits A, and every eligible slot strictly between is skipped.
assumption [decidedCommit_def] ∀ (u v : bset) (k : slot) (l : block),
  decidedCommit u v k l ↔
    -- directFast
    (IsLeaderBlock u k l ∧ FastCommitInView u v l (slotRound k)) ∨
    -- directSlow
    (IsLeaderBlock u k l ∧ SlowCommitInView u v l (slotRound k)) ∨
    -- indirectCert
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      IsLeaderBlock u k l ∧ CertifiedIn u a l (slotRound k)) ∨
    -- indirectWeak
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      (∀ l' : block, IsLeaderBlock u k l' → ¬ CertifiedIn u a l' (slotRound k)) ∧
      IsLeaderBlock u k l ∧ WeakLinked u a l (slotRound k) ∧
      ∀ l' : block, IsLeaderBlock u k l' → WeakLinked u a l' (slotRound k) → ¬ blt l' l)
assumption [decidedSkip_def] ∀ (u v : bset) (k : slot),
  decidedSkip u v k ↔
    -- directSkip
    SkippedLeaderInView u v k ∨
    -- indirectSkip
    (∃ (j : slot) (a : block), sv k < sv j ∧ Eligible k j ∧ decidedCommit u v j a ∧
      (∀ m : slot, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip u v m) ∧
      (∀ l : block, IsLeaderBlock u k l → ¬ CertifiedIn u a l (slotRound k)) ∧
      ∀ l : block, IsLeaderBlock u k l → ¬ WeakLinked u a l (slotRound k))

-- The empty universe, with every view empty.
after_init {
  created := TSet.empty
  view P := TSet.empty
}

-- A non-Byzantine (correct or crashed) replica `v` creates a block of round `r` with tag `t`. The
-- choice of `ps` is the universe's `complete` for the new block, then `ValidWrt` (Model/Block.lean):
-- every parent one round lower, no author twice among the parents, and q distinct authors unless
-- the block is a genesis block. The second guard is `no_equivocation`
-- (Model/BlockUniverse.lean): the universe holds no other block of `v` at round `r`.
action CreateNonByzantine (v : node) (r : rnd) (t : tag) {
  require ¬ FinSet.mem v byz
  let ps : bset :| (∀ x : block, x ∈ ps → x ∈ created) ∧
    (∀ x : block, x ∈ ps → rv (bRound x) + 1 = rv r) ∧
    (∀ x : block, x ∈ ps → ∀ y : block, y ∈ ps → bAuthor x = bAuthor y → x = y) ∧
    (0 < rv r → qDag ≤ FinSet.card (authorsOf ps))
  require ∀ b : block, b ∈ created → bAuthor b = v → bRound b ≠ r
  created := TSet.insert (mkB r v ps t) created
}

-- A Byzantine replica `v` creates any valid block of round `r` with tag `t` (the same choice of
-- `ps`), possibly one of several at `r` (equivocation); `no_equivocation` asks nothing of it.
action CreateByzantine (v : node) (r : rnd) (t : tag) {
  require FinSet.mem v byz
  let ps : bset :| (∀ x : block, x ∈ ps → x ∈ created) ∧
    (∀ x : block, x ∈ ps → rv (bRound x) + 1 = rv r) ∧
    (∀ x : block, x ∈ ps → ∀ y : block, y ∈ ps → bAuthor x = bAuthor y → x = y) ∧
    (0 < rv r → qDag ≤ FinSet.card (authorsOf ps))
  require ¬ (mkB r v ps t ∈ created)
  created := TSet.insert (mkB r v ps t) created
}

-- View `w` takes a block of the universe once it holds all the block's parents (View: subset_ids
-- and complete, Model/View.lean).
action AddToView (w : viewer) {
  let b : block :| b ∈ created ∧ ¬ (b ∈ view w) ∧ ∀ x : block, x ∈ bParents b → x ∈ view w
  view w := TSet.insert b (view w)
}

-- DecidedUnique (SlotAgreement/Statement.lean): two verdicts on one slot agree, across views and
-- routes, here for any two views, split by the shape of the two verdicts
-- (none = none holds). A committed block is a leader block, so a member of U (decidedCommit_def):
-- the bounds `∈ created` hold in every state and only bound the quantifiers.
safety [decided_unique_commit] ∀ (p q : viewer) (k : slot) (l1 : block), l1 ∈ created →
  decidedCommit created (view p) k l1 → ∀ l2 : block, l2 ∈ created →
    decidedCommit created (view q) k l2 → l1 = l2
safety [decided_unique_commit_skip] ∀ (p q : viewer) (k : slot) (l : block), l ∈ created →
  decidedCommit created (view p) k l → ¬ decidedSkip created (view q) k
-- CertUniqueness (DirectSafety/Statement.lean): two leader blocks of one slot that both have a
-- certificate in the universe are the same block. It reads the universe only, and DecidedUnique
-- does not imply it (PORTING_NOTES.md, "Goals"). A leader block is a member of U, so the bounds
-- `∈ created` only bound the quantifiers.
safety [cert_unique] ∀ (k : slot) (l1 : block), l1 ∈ created → IsLeaderBlock created k l1 →
  (∃ c1 : block, c1 ∈ certificates created l1 (slotRound k)) → ∀ l2 : block, l2 ∈ created →
    IsLeaderBlock created k l2 → (∃ c2 : block, c2 ∈ certificates created l2 (slotRound k)) →
      l1 = l2

-- The build's draft invariant
-- ===== Structural facts about the universe `created` (inductive, one goal per action) =====
-- Each create-action goal is proven by SMT from its own clause (plus created_closed for
-- reach_trans) and the assumptions block_fields, bset_mem_insert (Reaches_def for reach_*;
-- for history_depth also rv_range, rv_injective, authorsOf_def, nset_card_zero, qDag_def,
-- card_replicas, f/c/slack_nonneg). With every clause as premise the VC preprocessing (simp)
-- runs out of heartbeats: keep the premises narrow.
-- Every parent of a created block is created (U is closed under parents).
invariant [created_closed] ∀ (b x : block), b ∈ created → x ∈ bParents b → x ∈ created
-- A created block's parents sit exactly one round lower (ValidWrt).
invariant [parent_round] ∀ (b x : block), b ∈ created → x ∈ bParents b →
  rv (bRound x) + 1 = rv (bRound b)
-- No author twice among a created block's parents (ValidWrt).
invariant [parent_authors_distinct] ∀ (b x y : block), b ∈ created → x ∈ bParents b →
  y ∈ bParents b → bAuthor x = bAuthor y → x = y
-- A non-genesis created block has parents from q distinct authors (ValidWrt).
invariant [parent_quorum] ∀ (b : block), b ∈ created → (0 : Int) < rv (bRound b) →
  qDag ≤ FinSet.card (authorsOf (bParents b))
-- A non-Byzantine replica has at most one created block per round (no_equivocation).
invariant [no_equivocation] ∀ (b1 b2 : block), b1 ∈ created → b2 ∈ created →
  ¬ FinSet.mem (bAuthor b1) byz → bAuthor b1 = bAuthor b2 → bRound b1 = bRound b2 → b1 = b2
-- Causal histories of created blocks stay inside U.
invariant [reach_closed] ∀ (a b : block), a ∈ created → Reaches a b → b ∈ created
-- Reaches is transitive from a created block (the induction over rounds, done by the run).
invariant [reach_trans] ∀ (a b d : block), a ∈ created → Reaches a b → Reaches b d → Reaches a d
-- Every created block has an ancestor in U at each lower round.
invariant [history_depth] ∀ (b : block) (x : rnd), b ∈ created → rv x ≤ rv (bRound b) →
  ∃ y : block, y ∈ created ∧ bRound y = x ∧ Reaches b y

-- ===== Quorum arithmetic (single state, derived) =====
-- If every honest replica of A ∩ B is in W, then |A| + |B| ≤ N + f + |W|.
invariant [quorum_weak] ∀ (A B W : nset),
  (∀ v : node, FinSet.mem v A → FinSet.mem v B → ¬ FinSet.mem v byz → FinSet.mem v W) →
    FinSet.card A + FinSet.card B ≤ N + f + FinSet.card W
-- Two sets of created blocks of one round: the blocks they share have, with N + f, at least
-- as many authors as the two sets together (an honest common author is one shared block).
invariant [shared_count] ∀ (S1 S2 S3 : bset) (z : Int),
  (∀ x : block, x ∈ S1 → x ∈ created ∧ rv (bRound x) = z) →
  (∀ x : block, x ∈ S2 → x ∈ created ∧ rv (bRound x) = z) →
  (∀ x : block, x ∈ S1 → x ∈ S2 → x ∈ S3) →
    FinSet.card (authorsOf S1) + FinSet.card (authorsOf S2) ≤ N + f + FinSet.card (authorsOf S3)
-- Two such sets whose author counts add to more than N + f share a block.
invariant [shared_block] ∀ (S1 S2 : bset) (z : Int),
  N + f + 1 ≤ FinSet.card (authorsOf S1) + FinSet.card (authorsOf S2) →
  (∀ x : block, x ∈ S1 → x ∈ created ∧ rv (bRound x) = z) →
  (∀ x : block, x ∈ S2 → x ∈ created ∧ rv (bRound x) = z) →
    ∃ x : block, x ∈ S1 ∧ x ∈ S2

-- ===== Single-state facts on one slot (derived) =====
-- A committed block is a leader block (every constructor of decidedCommit says so).
invariant [commit_leader] ∀ (V : bset) (k : slot) (l : block), decidedCommit created V k l →
  IsLeaderBlock created k l
-- Two fast commits of one slot agree (q_fast + q_fast > N + f).
invariant [fast_fast] ∀ (V1 V2 : bset) (k : slot) (l1 l2 : block), IsLeaderBlock created k l1 →
  IsLeaderBlock created k l2 → FastCommitInView created V1 l1 (slotRound k) →
    FastCommitInView created V2 l2 (slotRound k) → l1 = l2
-- A fast commit and a certificate of one slot agree (q_fast + q_cert > N + f).
invariant [fast_cert] ∀ (V : bset) (k : slot) (l1 l2 cb : block), IsLeaderBlock created k l1 →
  IsLeaderBlock created k l2 → FastCommitInView created V l1 (slotRound k) →
    cb ∈ certificates created l2 (slotRound k) → l1 = l2
-- A fast commit and a weak link of one slot agree (q_fast + q_weak > N + f).
invariant [fast_weak] ∀ (V : bset) (k : slot) (l1 l2 a : block), IsLeaderBlock created k l1 →
  IsLeaderBlock created k l2 → FastCommitInView created V l1 (slotRound k) →
    WeakLinked created a l2 (slotRound k) → l1 = l2
-- A direct skip excludes a fast commit, a certificate and a weak link of the slot.
invariant [skip_fast] ∀ (V1 V2 : bset) (k : slot) (l : block), IsLeaderBlock created k l →
  FastCommitInView created V1 l (slotRound k) → ¬ SkippedLeaderInView created V2 k
invariant [skip_cert] ∀ (V : bset) (k : slot) (l cb : block), IsLeaderBlock created k l →
  cb ∈ certificates created l (slotRound k) → ¬ SkippedLeaderInView created V k
invariant [skip_weak] ∀ (V : bset) (k : slot) (l a : block), IsLeaderBlock created k l →
  WeakLinked created a l (slotRound k) → ¬ SkippedLeaderInView created V k
-- A slow commit has a certificate in U (q_slow ≥ 1).
invariant [slow_cert] ∀ (V : bset) (k : slot) (l : block),
  SlowCommitInView created V l (slotRound k) → ∃ cb : block, cb ∈ certificates created l (slotRound k)
-- A slow commit is certified in the history of every block of U at least three rounds up
-- (history_depth to round r+3, shared_block with q + q_slow = N + f + 1, reach_trans).
invariant [slow_anchor] ∀ (V : bset) (k : slot) (l a : block),
  SlowCommitInView created V l (slotRound k) → a ∈ created → rv (slotRound k) + 3 ≤ rv (bRound a) →
    CertifiedIn created a l (slotRound k)
-- A fast commit is weakly linked from every block of U at least two rounds up
-- (history_depth to round r+2, shared_count: q + q_fast - N - f ≥ q_weak, reach_trans).
invariant [fast_anchor] ∀ (V : bset) (k : slot) (l a : block),
  FastCommitInView created V l (slotRound k) → a ∈ created → rv (slotRound k) + 2 ≤ rv (bRound a) →
    WeakLinked created a l (slotRound k)

-- ===== Decided agreement, by downward induction on slots =====
invariant [decided_agree] ∀ (V1 V2 : bset) (k : slot),
  (∀ l1 l2 : block, decidedCommit created V1 k l1 → decidedCommit created V2 k l2 → l1 = l2) ∧
  (∀ l : block, decidedCommit created V1 k l → ¬ decidedSkip created V2 k)

derive [quorum_weak] from []
derive [shared_count] from [quorum_weak, no_equivocation]
derive [shared_block] from [shared_count]
derive [commit_leader] from []
derive [slow_cert] from []
derive [fast_fast] from [shared_block, parent_authors_distinct]
derive [fast_cert] from [shared_block, parent_authors_distinct, created_closed, parent_round]
derive [fast_weak] from [shared_block, parent_authors_distinct]
derive [skip_fast] from [shared_block]
derive [skip_cert] from [shared_block, created_closed, parent_round]
derive [skip_weak] from [shared_block]
derive [cert_unique] from [shared_block, parent_authors_distinct, created_closed, parent_round]
derive [slow_anchor] from [shared_block, created_closed, parent_round, parent_quorum, reach_trans, history_depth]
derive [fast_anchor] from [shared_count, created_closed, parent_round, parent_quorum, reach_trans, history_depth]
derive [decided_agree] from [commit_leader, fast_fast, fast_cert, fast_weak, skip_fast, skip_cert, skip_weak, slow_cert, slow_anchor, fast_anchor, cert_unique]
derive [decided_unique_commit] from [decided_agree]
derive [decided_unique_commit_skip] from [decided_agree]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem quorum_weak_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@quorum_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
          st) := by
  unveil_named [] (assumptions := [AllNodes_all, AllNodes_card, card_byzantine, nset_mem_inter, nset_mem_union, nset_card_nonneg, nset_card_subset, nset_card_union_inter])
  intro hW
  have h1 := h_nset_card_union_inter A B
  have h2 : FinSet.card (th.nodeUnion A B) ≤ FinSet.card th.AllNodes :=
    h_nset_card_subset _ _ (fun x _ => h_AllNodes_all x)
  have h3 : FinSet.card (FinSet.inter A B) ≤ FinSet.card (th.nodeUnion W th.byz) := by
    apply h_nset_card_subset
    intro x hx
    rw [h_nset_mem_inter] at hx
    rw [h_nset_mem_union]
    by_cases hb : FinSet.mem x th.byz = true
    · exact Or.inr hb
    · exact Or.inl (hW x hx.1 hx.2 (by simpa using hb))
  have h4 := h_nset_card_union_inter W th.byz
  have h5 := h_nset_card_nonneg (FinSet.inter W th.byz)
  omega

@[veil]
theorem fast_fast_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
              viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
              tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@fast_fast ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) := by
  unveil_named [shared_block, parent_authors_distinct] (assumptions := [qFast_def, qCert_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, votesAt_def])
  intro _ _ ha1 _ _ ha2 hf1 hf2
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.votesAt st.created l1 (th.slotRound k)) V1) (TSet.intersection (th.votesAt st.created l2 (th.slotRound k)) V2) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_votesAt_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_bset_mem_intersection, h_votesAt_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
  rw [h_bset_mem_intersection, h_votesAt_def] at hx1 hx2
  exact h_parent_authors_distinct x l1 l2 hx1.1.1 hx1.1.2.2 hx2.1.2.2 (ha1.trans ha2.symm)

@[veil]
theorem fast_weak_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
              viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
              tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@fast_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) := by
  unveil_named [shared_block, parent_authors_distinct] (assumptions := [qFast_def, qCert_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, votesAt_def, weakVotes_def])
  intro _ _ ha1 _ _ ha2 hf1 hf2
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.votesAt st.created l1 (th.slotRound k)) V) (th.weakVotes st.created a l2 (th.slotRound k)) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_votesAt_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_weakVotes_def] at hx; exact ⟨hx.1, hx.2.1⟩)
  rw [h_bset_mem_intersection, h_votesAt_def] at hx1
  rw [h_weakVotes_def] at hx2
  exact h_parent_authors_distinct x l1 l2 hx1.1.1 hx1.1.2.2 hx2.2.2.1 (ha1.trans ha2.symm)

@[veil]
theorem shared_count_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@quorum_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@no_equivocation ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) →
            (@shared_count ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) := by
  unveil_named [quorum_weak, no_equivocation] (assumptions := [authorsOf_def, rv_injective])
  intro hS1 hS2 hS3
  apply h_quorum_weak
  intro v hv1 hv2 hbyz
  rw [h_authorsOf_def] at hv1 hv2 ⊢
  obtain ⟨x1, hx1, ha1⟩ := hv1
  obtain ⟨x2, hx2, ha2⟩ := hv2
  have e : x1 = x2 := by
    apply h_no_equivocation x1 x2 (hS1 x1 hx1).1 (hS2 x2 hx2).1
    · rw [ha1]; exact hbyz
    · rw [ha1, ha2]
    · apply h_rv_injective
      rw [(hS1 x1 hx1).2, (hS2 x2 hx2).2]
  subst e
  exact ⟨x1, hS3 x1 hx1 hx2, ha1⟩

@[veil]
theorem shared_block_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_count ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [shared_count] (assumptions := [authorsOf_def, nset_card_zero, bset_mem_empty])
  intro hN h1 h2
  by_contra hne
  have hc : FinSet.card (th.authorsOf (TSet.empty : bset)) = 0 := by
    rw [h_nset_card_zero]
    intro x
    by_contra hx
    have hx' : FinSet.mem x (th.authorsOf (TSet.empty : bset)) = true := by simpa using hx
    rw [h_authorsOf_def] at hx'
    obtain ⟨b, hb, _⟩ := hx'
    exact h_bset_mem_empty b hb
  have := h_shared_count S1 S2 TSet.empty z h1 h2 (by
    intro x hx hx2
    exact absurd ⟨x, hx, hx2⟩ hne)
  omega

@[veil]
theorem skip_fast_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@skip_fast ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [shared_block] (assumptions := [qFast_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, votesAt_def, blamers_def])
  intro hl1 hl2 hl3 hf
  by_contra hs
  rw [Int.not_lt] at hs
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.blamers st.created k) V2) (TSet.intersection (th.votesAt st.created l (th.slotRound k)) V1) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_blamers_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_bset_mem_intersection, h_votesAt_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
  rw [h_bset_mem_intersection, h_blamers_def] at hx1
  rw [h_bset_mem_intersection, h_votesAt_def] at hx2
  exact hx1.1.2.2 l hx2.1.2.2 hl1 hl2 hl3

@[veil]
theorem skip_weak_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@skip_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) := by
  unveil_named [shared_block] (assumptions := [qFast_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, weakVotes_def, blamers_def])
  intro hl1 hl2 hl3 hw
  by_contra hs
  rw [Int.not_lt] at hs
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.blamers st.created k) V) (th.weakVotes st.created a l (th.slotRound k)) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_blamers_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_weakVotes_def] at hx; exact ⟨hx.1, hx.2.1⟩)
  rw [h_bset_mem_intersection, h_blamers_def] at hx1
  rw [h_weakVotes_def] at hx2
  exact hx1.1.2.2 l hx2.2.2.1 hl1 hl2 hl3

@[veil]
theorem fast_cert_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
              viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
              tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@fast_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [shared_block, parent_authors_distinct, created_closed, parent_round] (assumptions := [qFast_def, qCert_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, votesAt_def, voteBlocks_def, certificates_def])
  intro hl1 hl2 hl3 hl4 hl5 hl6 hf hcb
  obtain ⟨hcbc, hcbr, hcq⟩ := (h_certificates_def _ _ _ _).1 hcb
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.votesAt st.created l1 (th.slotRound k)) V) (th.voteBlocks cb l2) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_votesAt_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_voteBlocks_def] at hx; exact ⟨h_created_closed cb x hcbc hx.1, by have := h_parent_round cb x hcbc hx.1; omega⟩)
  rw [h_bset_mem_intersection, h_votesAt_def] at hx1
  rw [h_voteBlocks_def] at hx2
  exact h_parent_authors_distinct x l1 l2 hx1.1.1 hx1.1.2.2 hx2.2 (hl3.trans hl6.symm)

@[veil]
theorem skip_cert_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) →
            (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@skip_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [shared_block, created_closed, parent_round] (assumptions := [qFast_def, qCert_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, bset_mem_intersection, blamers_def, voteBlocks_def, certificates_def])
  intro hl1 hl2 hl3 hcb
  by_contra hs
  rw [Int.not_lt] at hs
  obtain ⟨hcbc, hcbr, hcq⟩ := (h_certificates_def _ _ _ _).1 hcb
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (TSet.intersection (th.blamers st.created k) V) (th.voteBlocks cb l) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_bset_mem_intersection, h_blamers_def] at hx; exact ⟨hx.1.1, hx.1.2.1⟩)
    (by intro x hx; rw [h_voteBlocks_def] at hx; exact ⟨h_created_closed cb x hcbc hx.1, by have := h_parent_round cb x hcbc hx.1; omega⟩)
  rw [h_bset_mem_intersection, h_blamers_def] at hx1
  rw [h_voteBlocks_def] at hx2
  exact hx1.1.2.2 l hx2.2 hl1 hl2 hl3

@[veil]
theorem slow_anchor_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) →
            (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@parent_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@reach_trans ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                    viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                    tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@history_depth ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                      viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag
                      tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs
                      χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@slow_anchor ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                      viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag
                      tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs
                      χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [shared_block, created_closed, parent_round, parent_quorum, reach_trans, history_depth] (assumptions := [rv_range, rv_onto, rv_injective, bset_mem_intersection, certificates_def, Reaches_def, qDag_def, qSlow_def, card_replicas, f_nonneg, c_nonneg])
  intro hq ha hr
  obtain ⟨r3, hr3⟩ := h_rv_onto (th.rv (th.slotRound k) + 3) (by have := h_rv_range (th.slotRound k); omega) (by have := h_rv_range (th.bRound a); omega)
  obtain ⟨b3, hb3, hbr, hreach⟩ := h_history_depth a r3 ha (by omega)
  have hrb3 : th.rv (th.bRound b3) = th.rv (th.slotRound k) + 3 := by rw [hbr]; exact hr3
  have hq3 := h_parent_quorum b3 hb3 (by have := h_rv_range (th.slotRound k); omega)
  have c1 : ∀ y ∈ th.bParents b3, y ∈ st.created ∧ th.rv (th.bRound y) = th.rv (th.slotRound k) + 2 := by
    intro y hy
    refine ⟨h_created_closed b3 y hb3 hy, ?_⟩
    have := h_parent_round b3 y hb3 hy
    omega
  have c2 : ∀ y ∈ TSet.intersection (th.certificates st.created l (th.slotRound k)) V, y ∈ st.created ∧ th.rv (th.bRound y) = th.rv (th.slotRound k) + 2 := by
    intro y hy
    rw [h_bset_mem_intersection, h_certificates_def] at hy
    exact ⟨hy.1.1, by have := hy.1.2.1; omega⟩
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (th.bParents b3) (TSet.intersection (th.certificates st.created l (th.slotRound k)) V) (th.rv (th.slotRound k) + 2) (by omega) c1 c2
  rw [h_bset_mem_intersection] at hx2
  have hxc : th.Reaches b3 x = true := (h_Reaches_def b3 x).2 (Or.inr ⟨x, hx1, (h_Reaches_def x x).2 (Or.inl rfl)⟩)
  exact ⟨x, hx2.1, h_reach_trans a b3 x ha hreach hxc⟩

@[veil]
theorem cert_unique_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_block ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
              viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
              tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@cert_unique ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [shared_block, parent_authors_distinct, created_closed, parent_round] (assumptions := [qFast_def, qCert_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg, voteBlocks_def, certificates_def])
  intro _ hl2 hl3 c1 hc1 l2 _ hl5 hl6 c2 hc2
  obtain ⟨hc1c, hc1r, hc1q⟩ := (h_certificates_def _ _ _ _).1 hc1
  obtain ⟨hc2c, hc2r, hc2q⟩ := (h_certificates_def _ _ _ _).1 hc2
  obtain ⟨x, hx1, hx2⟩ := h_shared_block (th.voteBlocks c1 l1) (th.voteBlocks c2 l2) (th.rv (th.slotRound k) + 1) (by omega)
    (by intro x hx; rw [h_voteBlocks_def] at hx; exact ⟨h_created_closed c1 x hc1c hx.1, by have := h_parent_round c1 x hc1c hx.1; omega⟩)
    (by intro x hx; rw [h_voteBlocks_def] at hx; exact ⟨h_created_closed c2 x hc2c hx.1, by have := h_parent_round c2 x hc2c hx.1; omega⟩)
  rw [h_voteBlocks_def] at hx1 hx2
  exact h_parent_authors_distinct x l1 l2 (h_created_closed c1 x hc1c hx1.1) hx1.2 hx2.2 (hl3.trans hl6.symm)

@[veil]
theorem fast_anchor_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@shared_count ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@created_closed ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) →
            (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@parent_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@reach_trans ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                    viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                    tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@history_depth ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                      viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag
                      tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs
                      χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@fast_anchor ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                      viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag
                      tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs
                      χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [shared_count, created_closed, parent_round, parent_quorum, reach_trans, history_depth] (assumptions := [rv_range, rv_onto, bset_mem_intersection, votesAt_def, weakVotes_def, Reaches_def, qDag_def, qFast_def, qWeak_def, p_def, card_replicas, f_nonneg, c_nonneg, slack_nonneg])
  intro hq ha hr
  obtain ⟨r2, hr2⟩ := h_rv_onto (th.rv (th.slotRound k) + 2) (by have := h_rv_range (th.slotRound k); omega) (by have := h_rv_range (th.bRound a); omega)
  obtain ⟨b2, hb2, hbr, hreach⟩ := h_history_depth a r2 ha (by omega)
  have hrb2 : th.rv (th.bRound b2) = th.rv (th.slotRound k) + 2 := by rw [hbr]; exact hr2
  have hq2 := h_parent_quorum b2 hb2 (by have := h_rv_range (th.slotRound k); omega)
  have c1 : ∀ y ∈ th.bParents b2, y ∈ st.created ∧ th.rv (th.bRound y) = th.rv (th.slotRound k) + 1 := by
    intro y hy
    refine ⟨h_created_closed b2 y hb2 hy, ?_⟩
    have := h_parent_round b2 y hb2 hy
    omega
  have c2 : ∀ y ∈ TSet.intersection (th.votesAt st.created l (th.slotRound k)) V, y ∈ st.created ∧ th.rv (th.bRound y) = th.rv (th.slotRound k) + 1 := by
    intro y hy
    rw [h_bset_mem_intersection, h_votesAt_def] at hy
    exact ⟨hy.1.1, hy.1.2.1⟩
  have c3 : ∀ y ∈ th.bParents b2, y ∈ TSet.intersection (th.votesAt st.created l (th.slotRound k)) V → y ∈ th.weakVotes st.created a l (th.slotRound k) := by
    intro y hy1 hy2
    rw [h_bset_mem_intersection, h_votesAt_def] at hy2
    rw [h_weakVotes_def]
    have hxc : th.Reaches b2 y = true := (h_Reaches_def b2 y).2 (Or.inr ⟨y, hy1, (h_Reaches_def y y).2 (Or.inl rfl)⟩)
    exact ⟨hy2.1.1, hy2.1.2.1, hy2.1.2.2, h_reach_trans a b2 y ha hreach hxc⟩
  have := h_shared_count (th.bParents b2) (TSet.intersection (th.votesAt st.created l (th.slotRound k)) V) (th.weakVotes st.created a l (th.slotRound k)) (th.rv (th.slotRound k) + 1) c1 c2 c3
  omega

@[veil]
theorem decided_agree_derived (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub th) →
        (@commit_leader ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
            viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
            block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th
            st) →
          (@fast_fast ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
              viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
              block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
              th st) →
            (@fast_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@fast_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                  viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                  tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@skip_fast ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                    viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                    tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@skip_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                      viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                      tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@skip_weak ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
                        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
                        tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@slow_cert ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited
                          tag tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq
                          bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@slow_anchor ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                            viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited
                            tag tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq
                            bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@fast_anchor ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                              viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq
                              slot_inhabited tag tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset
                              bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@cert_unique ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                                viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq
                                slot_inhabited tag tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset
                                bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@decided_agree ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
                                viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq
                                slot_inhabited tag tag_dec_eq tag_inhabited block block_dec_eq block_inhabited bset
                                bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [commit_leader, fast_fast, fast_cert, fast_weak, skip_fast, skip_cert, skip_weak, slow_cert, slow_anchor, fast_anchor, cert_unique] (assumptions := [decidedCommit_def, decidedSkip_def, sv_range, sv_injective, blt_total])
  revert V1 V2 k
  suffices H : ∀ n : Nat, ∀ k : slot, (th.MaxSlot - th.sv k).toNat = n → ∀ V1 V2 : bset,
      (∀ (l1 l2 : block), th.decidedCommit st.created V1 k l1 = true → th.decidedCommit st.created V2 k l2 = true → l1 = l2) ∧
      ∀ (l : block), th.decidedCommit st.created V1 k l = true → th.decidedSkip st.created V2 k = false by
    intro V1 V2 k; exact H _ k rfl V1 V2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hn
  have IH : ∀ j, th.sv k < th.sv j → ∀ W1 W2 : bset,
      (∀ (l1 l2 : block), th.decidedCommit st.created W1 j l1 = true → th.decidedCommit st.created W2 j l2 = true → l1 = l2) ∧
      ∀ (l : block), th.decidedCommit st.created W1 j l = true → th.decidedSkip st.created W2 j = false := by
    intro j hj
    exact ih _ (by have := h_sv_range j; have := h_sv_range k; omega) j rfl
  have anchor : ∀ (W1 W2 : bset) (j1 : slot) (a1 : block) (j2 : slot) (a2 : block),
      th.sv k < th.sv j1 → th.rv (th.slotRound k) + 2 < th.rv (th.slotRound j1) →
      th.decidedCommit st.created W1 j1 a1 = true →
      (∀ (m : slot), th.sv k < th.sv m → th.sv m < th.sv j1 → th.rv (th.slotRound k) + 2 < th.rv (th.slotRound m) → th.decidedSkip st.created W1 m = true) →
      th.sv k < th.sv j2 → th.rv (th.slotRound k) + 2 < th.rv (th.slotRound j2) →
      th.decidedCommit st.created W2 j2 a2 = true →
      (∀ (m : slot), th.sv k < th.sv m → th.sv m < th.sv j2 → th.rv (th.slotRound k) + 2 < th.rv (th.slotRound m) → th.decidedSkip st.created W2 m = true) →
      a1 = a2 := by
    intro W1 W2 j1 a1 j2 a2 hk1 he1 hc1 hs1 hk2 he2 hc2 hs2
    rcases lt_trichotomy (th.sv j1) (th.sv j2) with h | h | h
    · exfalso
      have h1 := (IH j1 hk1 W1 W2).2 a1 hc1
      rw [hs2 j1 hk1 h he1] at h1; exact absurd h1 (by decide)
    · have := h_sv_injective _ _ h; subst this
      exact (IH j1 hk1 W1 W2).1 a1 a2 hc1 hc2
    · exfalso
      have h1 := (IH j2 hk2 W2 W1).2 a2 hc2
      rw [hs1 j2 hk2 h he2] at h1; exact absurd h1 (by decide)
  have ancR : ∀ (W : bset) (j : slot) (a : block), th.rv (th.slotRound k) + 2 < th.rv (th.slotRound j) →
      th.decidedCommit st.created W j a = true → a ∈ st.created ∧ th.rv (th.slotRound k) + 3 ≤ th.rv (th.bRound a) := by
    intro W j a he hc
    obtain ⟨h1, h2, -⟩ := h_commit_leader W j a hc
    exact ⟨h1, by rw [h2]; omega⟩
  -- fast commit vs any commit
  have P1 : ∀ (W1 W2 : bset) (l1 l2 : block), l1 ∈ st.created → th.bRound l1 = th.slotRound k → th.bAuthor l1 = th.leader k →
      th.qFast ≤ FinSet.card (th.authorsOf (TSet.intersection (th.votesAt st.created l1 (th.slotRound k)) W1)) →
      th.decidedCommit st.created W2 k l2 = true → l1 = l2 := by
    intro W1 W2 l1 l2 hl1 hb1 ha1 hF1 hc2
    rcases (h_decidedCommit_def _ _ _ _).1 hc2 with ⟨⟨hl2, hb2, ha2⟩, hF2⟩ | ⟨⟨hl2, hb2, ha2⟩, hS2⟩ | ⟨j, hj, he, a, hca, hs, ⟨hl2, hb2, ha2⟩, cb, hcb, hr⟩ | ⟨j, hj, he, a, hca, hs, hnc, ⟨hl2, hb2, ha2⟩, hw, hmin⟩
    · exact h_fast_fast W1 W2 k l1 l2 hl1 hb1 ha1 hl2 hb2 ha2 hF1 hF2
    · obtain ⟨cb, hcb⟩ := h_slow_cert W2 k l2 hS2
      exact h_fast_cert W1 k l1 l2 cb hl1 hb1 ha1 hl2 hb2 ha2 hF1 hcb
    · exact h_fast_cert W1 k l1 l2 cb hl1 hb1 ha1 hl2 hb2 ha2 hF1 hcb
    · exact h_fast_weak W1 k l1 l2 a hl1 hb1 ha1 hl2 hb2 ha2 hF1 hw
  -- slow commit vs any commit
  have P2 : ∀ (W1 W2 : bset) (l1 l2 : block), l1 ∈ st.created → th.bRound l1 = th.slotRound k → th.bAuthor l1 = th.leader k →
      th.qSlow ≤ FinSet.card (th.authorsOf (TSet.intersection (th.certificates st.created l1 (th.slotRound k)) W1)) →
      th.decidedCommit st.created W2 k l2 = true → l1 = l2 := by
    intro W1 W2 l1 l2 hl1 hb1 ha1 hS1 hc2
    obtain ⟨cb1, hcb1⟩ := h_slow_cert W1 k l1 hS1
    rcases (h_decidedCommit_def _ _ _ _).1 hc2 with ⟨⟨hl2, hb2, ha2⟩, hF2⟩ | ⟨⟨hl2, hb2, ha2⟩, hS2⟩ | ⟨j, hj, he, a, hca, hs, ⟨hl2, hb2, ha2⟩, cb, hcb, hr⟩ | ⟨j, hj, he, a, hca, hs, hnc, ⟨hl2, hb2, ha2⟩, hw, hmin⟩
    · exact (h_fast_cert W2 k l2 l1 cb1 hl2 hb2 ha2 hl1 hb1 ha1 hF2 hcb1).symm
    · obtain ⟨cb, hcb⟩ := h_slow_cert W2 k l2 hS2
      exact h_cert_unique k l1 hl1 hb1 ha1 cb1 hcb1 l2 hl2 hb2 ha2 cb hcb
    · exact h_cert_unique k l1 hl1 hb1 ha1 cb1 hcb1 l2 hl2 hb2 ha2 cb hcb
    · exfalso
      obtain ⟨haU, haR⟩ := ancR W2 j a he hca
      obtain ⟨cb, hcb, hr⟩ := h_slow_anchor W1 k l1 a hS1 haU haR
      have := hnc l1 hl1 hb1 ha1 cb hcb
      rw [this] at hr; exact absurd hr (by decide)
  refine fun V1 V2 => ⟨?_, ?_⟩
  · intro l1 l2 hc1 hc2
    rcases (h_decidedCommit_def _ _ _ _).1 hc1 with ⟨⟨hl1, hb1, ha1⟩, hF1⟩ | ⟨⟨hl1, hb1, ha1⟩, hS1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, ⟨hl1, hb1, ha1⟩, cb1, hcb1, hr1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, hnc1, ⟨hl1, hb1, ha1⟩, hw1, hmin1⟩
    · exact P1 V1 V2 l1 l2 hl1 hb1 ha1 hF1 hc2
    · exact P2 V1 V2 l1 l2 hl1 hb1 ha1 hS1 hc2
    all_goals rcases (h_decidedCommit_def _ _ _ _).1 hc2 with ⟨⟨hl2, hb2, ha2⟩, hF2⟩ | ⟨⟨hl2, hb2, ha2⟩, hS2⟩ | ⟨j2, hj2, he2, a2, hca2, hs2, ⟨hl2, hb2, ha2⟩, cb2, hcb2, hr2⟩ | ⟨j2, hj2, he2, a2, hca2, hs2, hnc2, ⟨hl2, hb2, ha2⟩, hw2, hmin2⟩
    all_goals first
      | exact (P1 V2 V1 l2 l1 hl2 hb2 ha2 hF2 hc1).symm
      | exact (P2 V2 V1 l2 l1 hl2 hb2 ha2 hS2 hc1).symm
      | skip
    all_goals have hA := anchor V1 V2 j1 a1 j2 a2 hj1 he1 hca1 hs1 hj2 he2 hca2 hs2
    all_goals subst hA
    · exact h_cert_unique k l1 hl1 hb1 ha1 cb1 hcb1 l2 hl2 hb2 ha2 cb2 hcb2
    · exfalso
      have := hnc2 l1 hl1 hb1 ha1 cb1 hcb1
      rw [this] at hr1; exact absurd hr1 (by decide)
    · exfalso
      have := hnc1 l2 hl2 hb2 ha2 cb2 hcb2
      rw [this] at hr2; exact absurd hr2 (by decide)
    · have h1 := hmin1 l2 hl2 hb2 ha2 hw2
      have h2 := hmin2 l1 hl1 hb1 ha1 hw1
      rcases h_blt_total l1 l2 with h | h | h
      · rw [h] at h2; exact absurd h2 (by decide)
      · exact h
      · rw [h] at h1; exact absurd h1 (by decide)
  · intro l hc1
    rw [Bool.eq_false_iff]
    intro hsk
    rcases (h_decidedSkip_def _ _ _).1 hsk with hB | ⟨j2, hj2, he2, a2, hca2, hs2, hnc2, hnw2⟩
    · rcases (h_decidedCommit_def _ _ _ _).1 hc1 with ⟨⟨hl1, hb1, ha1⟩, hF1⟩ | ⟨⟨hl1, hb1, ha1⟩, hS1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, ⟨hl1, hb1, ha1⟩, cb1, hcb1, hr1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, hnc1, ⟨hl1, hb1, ha1⟩, hw1, hmin1⟩
      · have := h_skip_fast V1 V2 k l hl1 hb1 ha1 hF1; omega
      · obtain ⟨cb, hcb⟩ := h_slow_cert V1 k l hS1
        have := h_skip_cert V2 k l cb hl1 hb1 ha1 hcb; omega
      · have := h_skip_cert V2 k l cb1 hl1 hb1 ha1 hcb1; omega
      · have := h_skip_weak V2 k l a1 hl1 hb1 ha1 hw1; omega
    · obtain ⟨haU, haR⟩ := ancR V2 j2 a2 he2 hca2
      rcases (h_decidedCommit_def _ _ _ _).1 hc1 with ⟨⟨hl1, hb1, ha1⟩, hF1⟩ | ⟨⟨hl1, hb1, ha1⟩, hS1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, ⟨hl1, hb1, ha1⟩, cb1, hcb1, hr1⟩ | ⟨j1, hj1, he1, a1, hca1, hs1, hnc1, ⟨hl1, hb1, ha1⟩, hw1, hmin1⟩
      · have h1 := h_fast_anchor V1 k l a2 hF1 haU (by omega)
        have h2 := hnw2 l hl1 hb1 ha1; omega
      · obtain ⟨cb, hcb, hr⟩ := h_slow_anchor V1 k l a2 hS1 haU haR
        have := hnc2 l hl1 hb1 ha1 cb hcb
        rw [this] at hr; exact absurd hr (by decide)
      · have hA := anchor V1 V2 j1 a1 j2 a2 hj1 he1 hca1 hs1 hj2 he2 hca2 hs2
        subst hA
        have := hnc2 l hl1 hb1 ha1 cb1 hcb1
        rw [this] at hr1; exact absurd hr1 (by decide)
      · have hA := anchor V1 V2 j1 a1 j2 a2 hj1 he1 hca1 hs1 hj2 he2 hca2 hs2
        subst hA
        have h2 := hnw2 l hl1 hb1 ha1; omega

@[veil]
theorem CreateByzantine_parent_quorum (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
          CreateNonByzantine_dec_0 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [parent_quorum] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hps_created hps_round _ hq _ b hb hpos
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP]; rw [hR] at hpos; exact hq hpos
  · exact h_parent_quorum b hb' hpos

@[veil]
theorem CreateByzantine_parent_round (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
          CreateNonByzantine_dec_0 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [parent_round] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hps_created hps_round _ _ _ b x hb hx
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP] at hx; rw [hR]; exact hps_round x hx
  · exact h_parent_round b x hb' hx

@[veil]
theorem CreateByzantine_parent_authors_distinct (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
          CreateNonByzantine_dec_0 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [parent_authors_distinct] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hps_created hps_round hps_dist _ _ b x y hb hx hy hxy
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP] at hx hy; exact hps_dist x hx y hy hxy
  · exact h_parent_authors_distinct b x y hb' hx hy hxy

@[veil]
theorem CreateByzantine_reach_trans (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
          CreateNonByzantine_dec_0 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@reach_trans ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [reach_trans] (assumptions := [block_fields, bset_mem_insert, Reaches_def])
  intro _ ps hps_created hps_round _ _ _ a b d ha hab hbd
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert a _ _).mp ha with rfl | ha'
  · rcases (h_Reaches_def _ _).mp hab with h | ⟨x, hx, hxb⟩
    · subst h; exact hbd
    · rw [hP] at hx
      have hxd := h_reach_trans x b d (hps_created x hx) hxb hbd
      exact (h_Reaches_def _ _).mpr (Or.inr ⟨x, by rw [hP]; exact hx, hxd⟩)
  · exact h_reach_trans a b d ha' hab hbd

@[veil]
theorem initializer_parent_quorum (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@parent_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  exfalso
  apply h_bset_mem_empty
  assumption

@[veil]
theorem initializer_parent_round (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  exfalso
  apply h_bset_mem_empty
  assumption

@[veil]
theorem initializer_parent_authors_distinct (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  exfalso
  apply h_bset_mem_empty
  assumption

@[veil]
theorem initializer_no_equivocation (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@no_equivocation ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  exfalso
  apply h_bset_mem_empty
  assumption

@[veil]
theorem initializer_reach_trans (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
      (fun _ _ => True)
      (@reach_trans ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
        viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited block
        block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named (assumptions := [bset_mem_empty])
  intros
  exfalso
  apply h_bset_mem_empty
  assumption

@[veil]
theorem CreateNonByzantine_parent_round (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns]
    [CreateNonByzantine_dec_1 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_1 node rnd nset viewer slot tag block bset χ bs χ_rep] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateNonByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub CreateNonByzantine_dec_0 CreateNonByzantine_dec_1 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_round ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [parent_round] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hps_created hps_round _ _ _ b x hb hx
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP] at hx; rw [hR]; exact hps_round x hx
  · exact h_parent_round b x hb' hx

@[veil]
theorem CreateNonByzantine_parent_authors_distinct (ρ : Type) (σ : Type) (node : Type)
    [node_dec_eq : DecidableEq.{1} node] [node_inhabited : Inhabited.{1} node] (nset : Type)
    [nset_dec_eq : DecidableEq.{1} nset] [nset_inhabited : Inhabited.{1} nset] (viewer : Type)
    [viewer_dec_eq : DecidableEq.{1} viewer] [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type)
    [rnd_dec_eq : DecidableEq.{1} rnd] [rnd_inhabited : Inhabited.{1} rnd] (slot : Type)
    [slot_dec_eq : DecidableEq.{1} slot] [slot_inhabited : Inhabited.{1} slot] (tag : Type)
    [tag_dec_eq : DecidableEq.{1} tag] [tag_inhabited : Inhabited.{1} tag] (block : Type)
    [block_dec_eq : DecidableEq.{1} block] [block_inhabited : Inhabited.{1} block] (bset : Type)
    [bset_dec_eq : DecidableEq.{1} bset] [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset]
    [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns]
    [CreateNonByzantine_dec_1 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_1 node rnd nset viewer slot tag block bset χ bs χ_rep] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateNonByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub CreateNonByzantine_dec_0 CreateNonByzantine_dec_1 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_authors_distinct ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [parent_authors_distinct] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hc hr hd _ _ b x y hb hx hy hxy
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hr y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP] at hx hy; exact hd x hx y hy hxy
  · exact h_parent_authors_distinct b x y hb' hx hy hxy

@[veil]
theorem CreateNonByzantine_parent_quorum (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns]
    [CreateNonByzantine_dec_1 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_1 node rnd nset viewer slot tag block bset χ bs χ_rep] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateNonByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub CreateNonByzantine_dec_0 CreateNonByzantine_dec_1 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@parent_quorum ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [parent_quorum] (assumptions := [block_fields, bset_mem_insert])
  intro _ ps hc hr hd hq _ b hb hbr
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hr y hy; omega)
  rcases (h_bset_mem_insert b _ _).mp hb with rfl | hb'
  · rw [hP]; rw [hR] at hbr; exact hq hbr
  · exact h_parent_quorum b hb' hbr

@[veil]
theorem CreateNonByzantine_no_equivocation (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns]
    [CreateNonByzantine_dec_1 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_1 node rnd nset viewer slot tag block bset χ bs χ_rep] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateNonByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub CreateNonByzantine_dec_0 CreateNonByzantine_dec_1 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@no_equivocation ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [no_equivocation] (assumptions := [block_fields, bset_mem_insert])
  intro hv ps hc hr hd hq hg b1 b2 h1 h2 hbz ha hrd
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hr y hy; omega)
  rcases (h_bset_mem_insert b1 _ _).mp h1 with rfl | h1'
  · rcases (h_bset_mem_insert b2 _ _).mp h2 with rfl | h2'
    · rfl
    · rw [hA] at ha; rw [hR] at hrd; exact absurd hrd.symm (hg b2 h2' ha.symm)
  · rcases (h_bset_mem_insert b2 _ _).mp h2 with rfl | h2'
    · rw [hA] at ha; rw [hR] at hrd; exact absurd hrd (hg b1 h1' ha)
    · exact h_no_equivocation b1 b2 h1' h2' hbz ha hrd

@[veil]
theorem CreateNonByzantine_reach_trans (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns]
    [CreateNonByzantine_dec_1 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_1 node rnd nset viewer slot tag block bset χ bs χ_rep] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateNonByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer
          viewer_dec_eq viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq
          tag_inhabited block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful
          σ_sub ρ_sub CreateNonByzantine_dec_0 CreateNonByzantine_dec_1 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@reach_trans ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [reach_trans] (assumptions := [block_fields, bset_mem_insert, Reaches_def])
  intro hv ps hc hr hd hq hg a b d ha hab hbd
  obtain ⟨hR, hA, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hr y hy; omega)
  rcases (h_bset_mem_insert a _ _).mp ha with rfl | ha'
  · rcases (h_Reaches_def _ _).mp hab with rfl | ⟨x, hx, hxb⟩
    · exact hbd
    · rw [hP] at hx
      exact (h_Reaches_def _ _).mpr (Or.inr ⟨x, by rw [hP]; exact hx, h_reach_trans x b d (hc x hx) hxb hbd⟩)
  · exact h_reach_trans a b d ha' hab hbd

@[veil]
theorem CreateByzantine_no_equivocation (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (nset : Type) [nset_dec_eq : DecidableEq.{1} nset]
    [nset_inhabited : Inhabited.{1} nset] (viewer : Type) [viewer_dec_eq : DecidableEq.{1} viewer]
    [viewer_inhabited : Inhabited.{1} viewer] (rnd : Type) [rnd_dec_eq : DecidableEq.{1} rnd]
    [rnd_inhabited : Inhabited.{1} rnd] (slot : Type) [slot_dec_eq : DecidableEq.{1} slot]
    [slot_inhabited : Inhabited.{1} slot] (tag : Type) [tag_dec_eq : DecidableEq.{1} tag]
    [tag_inhabited : Inhabited.{1} tag] (block : Type) [block_dec_eq : DecidableEq.{1} block]
    [block_inhabited : Inhabited.{1} block] (bset : Type) [bset_dec_eq : DecidableEq.{1} bset]
    [bset_inhabited : Inhabited.{1} bset] [ns : TLA.FinSet node nset] [bs : TSet block bset] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node nset viewer rnd slot tag block bset __veil_f)
          (State.Label.toCodomain node nset viewer rnd slot tag block bset __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node nset viewer rnd slot tag block bset) ρ]
    [CreateNonByzantine_dec_0 :
      veil_delta%
        @Hydrozoan.CreateNonByzantine._veil_dec_type_0 rnd node nset viewer slot tag block bset χ bs χ_rep
          ns] :
    ∀ (v : node) (r : rnd) (t : tag),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@CreateByzantine.ext ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub
          CreateNonByzantine_dec_0 v r t)
        (@Assumptions ρ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs ρ_sub)
        (@Invariants ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@no_equivocation ρ σ node node_dec_eq node_inhabited nset nset_dec_eq nset_inhabited viewer viewer_dec_eq
          viewer_inhabited rnd rnd_dec_eq rnd_inhabited slot slot_dec_eq slot_inhabited tag tag_dec_eq tag_inhabited
          block block_dec_eq block_inhabited bset bset_dec_eq bset_inhabited ns bs χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [no_equivocation] (assumptions := [block_fields, bset_mem_insert])
  intro hbyz ps hps_created hps_round _ _ _ b1 b2 hb1 hb2 hh hA hR
  obtain ⟨hR0, hA0, hP, hT⟩ := h_block_fields r v ps t (fun y hy => by have := hps_round y hy; omega)
  rcases (h_bset_mem_insert b1 _ _).mp hb1 with rfl | hb1'
  · rw [hA0, hbyz] at hh; exact absurd hh (by simp)
  · rcases (h_bset_mem_insert b2 _ _).mp hb2 with rfl | hb2'
    · rw [hA0] at hA; rw [hA, hbyz] at hh; exact absurd hh (by simp)
    · exact h_no_equivocation b1 b2 hb1' hb2' hh hA hR
end InVeilProofs

#shrink_vc_premises "results/bft/proofs/hydrozoan/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Hydrozoan
