import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
import VeilRefinement.TLA.FinSetOfTSet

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
veil module HydrozoanConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end HydrozoanConcrete
