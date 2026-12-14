# Hydrozoan (Lean formalisation of the decision rule) → Veil

## Status

`Hydrozoan.lean` has three actions (`CreateNonByzantine`, `CreateByzantine`, `AddToView`), three
goals (`decided_unique_commit` and `decided_unique_commit_skip`, the source's `DecidedUnique`, and
`cert_unique`, `CertUniqueness` of its `DirectSafety`), 56 assumptions (index sorts, the fault
model and its thresholds, the schedule, the order on ids, set and record laws, and the definitions
of the rule's sets and relations), and no invariant, lemma or hint. Every derived relation is an
immutable constant whose law is its definition in the source; Support proves every law for every
instance size. The differential test against the source's own `Decided` found no difference on
102 configurations (the largest did not finish), and a mutant of the weak rung's threshold
violates a goal ("Validation"). The shipped finite instance (`n2r4`) closes and commits slots; it
has no Byzantine replica, so `CreateByzantine` never fires there ("Finite instances").

## Source

- Formalisation: <https://github.com/asonnino/mysticeti>, directory `lean/`, at
  `ff467f442d23d63f7b7fb0873cdbbdadf1d47b3f` (Apache-2.0), Lean `v4.33.0`, Mathlib `v4.33.0`. The
  files read are listed in [reference/SOURCE.md](reference/SOURCE.md). Only definitions and theorem
  statements were read; the proofs (`*/Proof.lean`), the generated helpers (`Hydrozoan/Helpers/`)
  and the paper were not. An older copy of the formalisation in gdanezis/lean-dag was not used.
- The port follows the method of the Mysticeti package (lean-dag's Mysticeti core rule):
  content-determined block records on a "ladder", derived relations as immutable constants with
  one-unfolding laws, and a slot table for the decision relation.

The source's model is not a transition system. It has

- a fault model `Faults` (`Model/Faults.lean`): numbers `f`, `c`, `k`, disjoint sets `byzantine`
  (at most `f`) and `crashed` (at most `c`) of replicas, and at least `3f + 2c + k + 1` replicas;
  thresholds `p = (c + k)/2`, `q = n − f − c`, `q_fast = n − p`, `q_cert = (n + f)/2 + 1`,
  `q_slow = 2f + c + 1`, `q_weak = f + p + 1`;
- a **block universe** `U : BlockUniverse Replica BlockId` (`Model/BlockUniverse.lean`): a finite
  set `U.ids`, a lookup `U.block` to blocks `{round, author, parents}` (`Model/Block.lean`), and
  three fields: `complete` (parents of members are members), `valid` (every member is `ValidWrt`:
  parents one round lower, from distinct authors, at least `q` authors unless round 0) and
  `no_equivocation` (a non-Byzantine author has at most one member per round);
- **views** `V : View U` (`Model/View.lean`): subsets of `U.ids` closed under parents;
- a schedule `Slots` (`Model/Slots.lean`): `slotRound`, `leader`, monotone, unbounded and keyed;
- the **decision relation** `Decided U V k v` (`Model/Decided.lean`), an inductive predicate with
  six constructors: `directFast`, `directSlow`, `directSkip` (`Model/DirectRules.lean`) and
  `indirectCert`, `indirectWeak`, `indirectSkip`, which read an anchor slot and the rung tests
  `CertifiedIn` and `WeakLinked` (`Model/IndirectRules.lean`); the weak rung's tie-break is the
  least block under a `LinearOrder BlockId`.

### Scope

The decision rule of Hydrozoan, safety only, over every fault configuration the source admits
(Byzantine, crashed, slack), every schedule given as data, and every block universe and view.
Out of scope: the liveness model and statements (`Model/Liveness.lean`, `DirectLiveness`,
`IndirectLiveness`, `EventualDecision`), `ThresholdArithmetic`, and `Grounding` ("Goals").

## Design

### State, sorts and constants

| Source | Veil (`Hydrozoan.lean`) |
| --- | --- |
| `Replica`, `Fintype`, `DecidableEq` | sort `node`; `AllNodes : nset` holds every node, `N = card AllNodes` |
| `Faults.f`, `c`, `k`, `byzantine`, `crashed` and their bounds | `f`, `c`, `slack : Int`, `byz`, `crashed : nset`; assumptions `f_nonneg` … `card_crashed` |
| `p`, `q`, `qFast`, `qCert`, `qSlow`, `qWeak` | constants `pAllow`, `qDag`, `qFast`, `qCert`, `qSlow`, `qWeak` with their definitions as assumptions (`p_def` … `qWeak_def`) |
| `NonByzantine = byzantineᶜ` | `¬ FinSet.mem v byz` |
| `ℕ` rounds | sort `rnd`, injective `rv : rnd → Int` onto `0..MaxRound` |
| `Slots`: `slotRound`, `leader`, `mono`, `unbounded`, `keyed` | sort `slot`, injective `sv : slot → Int` onto `0..MaxSlot`; `slotRound : slot → rnd`, `leader : slot → node`; `slots_mono`, `slots_keyed`, `slots_unbounded` (on `0..MaxRound`) |
| `LinearOrder BlockId` (the weak rung's tie-break) | `blt : block → block → Bool`, a strict total order (`blt_irrefl`, `blt_trans`, `blt_total`) |
| `BlockId`, `U.block`, `Block = {round, author, parents}` | sort `block` of records: `mkB : rnd → node → bset → tag → block`, reads `bRound`, `bAuthor`, `bParents`, `bTag`; `bset` is Veil's `TSet block` |
| `U.ids` | state `created : bset` |
| `V.ids` of a view | state `view : viewer → bset` |

**Block ids are records with a tag.** A block id is its block (round, author, parents) together
with a tag from the sort `tag`; `U.block` is the record reads and is never stale. The source allows
distinct ids with equal blocks (an equivocating Byzantine replica may produce two equal blocks
under two ids, and they count once among the authors); the tag keeps up to `|tag|` such ids apart.
The rule reads ids only through `U.block` and through the order on ids, so the relabelling
`i ↦ (U.block i, t i)`, with `t` telling apart the ids of equal blocks and the order carried over,
maps any universe of the source to one of the model without changing any derivation. The model
leaves `blt` free up to the laws of a strict total order, as the source quantifies over every
`LinearOrder`; a finite instance fixes one order (Support's, the ladder's `Ord`).

**Views have their own sort.** The source's views are not tied to replicas: `DecidedUnique`
quantifies over any two views of a universe. The state holds one view per member of the sort
`viewer`; two viewers suffice for the goals, which compare two views.

**Rounds and slots are bounded** (`0..MaxRound`, `0..MaxSlot`), so that the finite instances exist
and so that the one-unfolding laws below have a unique solution in every model of the assumptions.
A universe whose blocks lie in rounds `0..MaxRound` is the same object in the source. `Slots.unbounded`
(every round is reached by some slot) cannot hold for every integer in a bounded sort; the model
keeps it for the rounds it holds (`slots_unbounded`, `x ≤ MaxRound`), which is the part a universe
of these rounds can observe. Support's instances extend to the source's schedules: each instance's
`slotRound` is the restriction of a source schedule (`Slots.uniformSingle`).

### Initial state and actions

Initially `created = ∅` and every view is empty (the empty universe). Three actions, each adding
one block to `U.ids` or to one view:

- `CreateNonByzantine (v : node) (r : rnd) (t : tag)`: `v ∉ byz`; choose parents `ps : bset` that
  are members of `created`, all of round `r − 1`, from distinct authors, and from at least `qDag`
  authors when `r > 0` (`ValidWrt`, with `complete` for the new block); require that `created` holds
  no block of `v` at round `r` (`no_equivocation`, which binds correct and crashed replicas alike);
  add `mkB r v ps t`.
- `CreateByzantine (v : node) (r : rnd) (t : tag)`: `v ∈ byz`; the same choice of parents; require
  the block is new; add it. No equivocation guard.
- `AddToView (w : viewer)`: choose `b ∈ created` not in `view w` with all its parents in `view w`
  (`View.subset_ids`, `View.complete`); add it.

**Correspondence.** Each action's guard is the condition the source places on the object it
adds: the choice of parents is `complete` ∧ `ValidWrt` for the new block, `CreateNonByzantine`'s
second guard is `no_equivocation` (which asks nothing of Byzantine replicas, and
`CreateByzantine` runs only for them), and `AddToView` is `View.subset_ids` ∧ `View.complete` for the
new member. Conversely, every configuration of the source (a universe in rounds `0..MaxRound`, with
at most `|tag|` ids per block, and views of it) is reached by adding the universe's blocks in
nondecreasing round order and then each view's blocks in nondecreasing round order. The goals are
predicates on one configuration. The finite instances check the correspondence count for count
("Configuration counts").

### The decision relation, first-order

The source's derived sets and relations are immutable constants with their definitions as laws:

| Source | Veil constant | Law |
| --- | --- | --- |
| `authorsOf U.block s` | `authorsOf : bset → nset` | `authorsOf_def` |
| `voteBlocks U C L` (the parents of `C` voting for `L`) | `voteBlocks : block → block → bset` | `voteBlocks_def` |
| `IsCertificate U C L` | ghost `IsCertificate` | its definition |
| the votes for `L` at round `r + 1` (read by `supporters`, `supportersInView`) | `votesAt : bset → block → rnd → bset` | `votesAt_def` |
| `certificates U L r` | `certificates : bset → block → rnd → bset` | `certificates_def` |
| the blamers of slot `k` (read by `blames`, `blamesInView`) | `blamers : bset → slot → bset` | `blamers_def` |
| `IsLeaderBlock U k L` | ghost `IsLeaderBlock` | its definition |
| `FastCommitInView`, `SlowCommitInView`, `SkippedLeaderInView` | ghosts of the same names | their definitions |
| `Reaches U A B` (`ReflTransGen` of the parent step) | `Reaches : block → block → Bool` | `Reaches_def` (one unfolding) |
| `CertifiedIn U A L r` | ghost `CertifiedIn` | its definition |
| `WeakLinked U A L r` | ghost `WeakLinked`, through `weakVotes : bset → block → block → rnd → bset` | `weakVotes_def` |
| `EligibleAsAnchor k j` (`decisionRound k < slotRound j`, `decisionRound k = slotRound k + 2`) | ghost `Eligible` | its definition |
| `Decided U V k (some L)`, `Decided U V k none` | `decidedCommit : bset → bset → slot → block → Bool`, `decidedSkip : bset → bset → slot → Bool` | `decidedCommit_def`, `decidedSkip_def` (the six constructors, one unfolding) |

`U.ids` and `V.ids` are arguments of every constant that reads them, so the constants are
functions of the state and never need updating.

**`WeakLinked`.** The source asks for some set `s` of blocks at round `r + 1` that vote for `L`
and that `A` reaches, with `q_weak` distinct authors. The model states it through the largest such
set, `weakVotes U A L r`: every such `s` is a subset of it, and a subset has no more authors, so
the two forms are equivalent. (The equivalence was checked against the source's definition in
the differential test, field by field.)

**The laws determine the relations.** `Reaches`, `decidedCommit` and `decidedSkip` are least fixed
points in the source; the model gives their one-unfolding laws. Parents lie at strictly lower
rounds (`block_parents_lower`, which the sort satisfies) and rounds are bounded, so `Reaches_def` has
one solution. `Decided` at slot `k` reads only verdicts of slots `j > k`, and no slot whose round
is at or above every block's round has a verdict (no votes, certificates or blamers exist above
the top round, and no eligible anchor is committed there), so the unfolding laws, read from the
top slot down, have one solution too.

**Assumptions and their reasons.** Every assumption is a hypothesis of the source's statements
or an encoding law:

| Assumptions | Reason |
| --- | --- |
| `AllNodes_all`, `AllNodes_card` | `Fintype Replica`; `n = card` |
| `f_nonneg`, `c_nonneg`, `slack_nonneg` | `f`, `c`, `k` are natural numbers |
| `byzantine_disjoint_crashed`, `card_replicas`, `card_byzantine`, `card_crashed` | the fields of `Faults` |
| `p_def`, `qDag_def`, `qFast_def`, `qCert_def`, `qSlow_def`, `qWeak_def` | the thresholds' definitions; the floor divisions by 2 are stated by their bounds; the natural-number subtractions do not truncate under `card_replicas` |
| `rv_range`, `rv_onto`, `rv_injective`, `sv_range`, `sv_onto`, `sv_injective` | rounds and slots are the naturals `0..MaxRound`, `0..MaxSlot` (encoding) |
| `slots_mono`, `slots_keyed`, `slots_unbounded` | the fields of `Slots` (`unbounded` restricted to the rounds the model holds, see above) |
| `blt_irrefl`, `blt_trans`, `blt_total` | `LinearOrder BlockId` |
| `nset_*`, `bset_*` | the laws of finite sets (encoding of `Finset`). For sets of replicas they include union (the constant `nodeUnion`), `card s = 0` exactly for the empty set, monotonicity under inclusion and inclusion–exclusion (`nset_card_union_inter`): standard `Finset` lemmas. They hold for every finite set; they are stated because an SMT solver cannot derive them from the others, which takes induction |
| `block_fields`, `block_eta`, `block_parents_lower` | block ids are records (encoding, see above) |
| `authorsOf_def` … `weakVotes_def`, `Reaches_def`, `decidedCommit_def`, `decidedSkip_def` | the source's definitions (see the table above) |

### Goals

`DecidedUnique` (`SlotAgreement/Statement.lean`) says that any two verdicts on one slot, from any
two views and by any routes, are equal. Split by the shape of the verdicts, with both orders of
the two views covered by quantifying over both:

- `decided_unique_commit`: two commits of one slot name the same block;
- `decided_unique_commit_skip`: no slot is committed in one view and skipped in another;
- two skips are equal verdicts, so nothing remains to state.

The other statements of the source were read to decide what to port (single-snapshot safety
properties that fit the model are ported):

- `DirectSafety/Statement.lean` has five claims. `CertUniqueness` (two leader blocks of a slot that
  both have certificates in the universe are equal) is a single-snapshot safety property of the
  universe alone, and `DecidedUnique` does not imply it (a certificate need not lead to any
  verdict); it is ported as the goal **`cert_unique`**. The four view-level claims (fast/fast,
  slow/slow, fast/slow agreement and commit/skip exclusion of the direct rules) each assume two
  direct-rule verdicts, each of which is a `Decided` constructor on its own (`directFast`,
  `directSlow`, `directSkip`), so they are instances of `DecidedUnique` and are not ported as
  separate goals.
- `PrefixAgreement/Statement.lean` speaks of committed sequences: functions `g : ℕ → Option BlockId`
  that record a verdict for every slot below a horizon, their lists of committed leaders, and
  ledgers under an arbitrary linearizer. Its claims follow from `DecidedUnique` (two such `g` agree
  below the common horizon) by list reasoning, and they quantify over functions and lists that the
  state does not hold; they are not ported.
- `Grounding/Statement.lean` concerns the liveness model (fair runs and that the liveness
  theorems' hypotheses are realisable) and is out of scope.

### Executable support (`Support.lean`)

As in the Mysticeti package: block ids are values of the "ladder" of the DAG-Rider and Bullshark
packages (level `k + 1` holds the records of round `k + 1`, whose parents are sorted lists of
level-`k` blocks), sets are `OrdList`s, the order `blt` is the ladder's `Ord`, `Reaches` is
computed level by level, and `decidedCommit`/`decidedSkip` read a table over the slots, filled
from the last slot down (`tblL`). `decidedCommitE` tests that the block is a leader block of the
slot before reading the table (`decidedCommitE_eq`: the table holds only leader blocks), which
keeps the goals' evaluation to one table per pair of views and slot. Every law is proved for
every instance size (`Witness`, `assumptionsOf`); the parent choice enumerates the subsets of the
previous round's blocks of `created` (`refsCandidates`), and no quantifier enumerates the block
sort.

A ladder record holds its parents' records, and records are compared structurally (`instDecEqV`
reads `compare`), so a comparison that finds two records equal walks the record's whole tree of
ancestors, which grows like `parents ^ round`. At the validation instances (two replicas, rounds up
to 4) this is negligible; on DAGs of seven or eight replicas and rounds 0 to 9 the executable relation
takes from half an hour to more than an hour per DAG ("Differential test").

## Validation

### Non-vacuity

Checked against the source's own `Decided` (Lean and Mathlib v4.35.0, by kernel `decide`
through a decider proved equal to `Decided`; axioms `propext`, `Classical.choice`, `Quot.sound`):

- on the source's `U5` (`HydrozoanTest/SlotAgreement.lean`, seven replicas, one Byzantine, one
  crashed, slack one), both views `Vfull5` and `V5b` commit slot 0 to block 2 and both skip
  slot 3, and these are their only verdicts on those slots;
- on `UW` (`n = 4`, `f = 1`, slot `k` at round `k` led by replica `k mod 4`; two votes for slot 0's
  leader block and no certificate), slot 0 is committed by the weak rung, anchored on slot 3's
  fast commit, and slots 1 to 3 are committed directly.

Both are inputs of the differential test, so the package's executable relation gives the same
verdicts on them. In the validation profile `n2r4`, slots are committed by every commit route
(fast, slow and through an anchor); no slot can be skipped there ("Finite instances").

### Differential test (the source's own definitions)

The harness and the inputs are described in
[reference/difftest/README.md](reference/difftest/README.md). For each configuration it builds the
source's `Faults`, `Slots`, `BlockUniverse` and `View`s and checks their fields with the source's
`Decidable` instances (every configuration passed). It builds the same configuration as Support's
ladder blocks. It then compares Support's `CertifiedIn` and `WeakLinked` with the source's, for
every (block, leader block) pair. Last, for every view and slot, it compares the full verdict set of
`decidedCommit`/`decidedSkip` with the full verdict set of `Decided`. The harness is compiled to
native code.

Inputs: `U5`, `UW`, the mutation witness `MW`, and 100 random valid configurations
(`gen_dags.py 7 100`). The random configurations use 14 fault settings `(n, f, c, k)`, from
`(1, 0, 0, 0)` to `(8, 1, 1, 2)`, with up to two Byzantine replicas and one crashed replica. Their top
round is 3 to 9; they have 156 Byzantine (round, author) pairs with several blocks, and two to five
views each: the full DAG and parent-closed sub-views.

**Result: 102 of the 103 configurations, 358 (universe, view) pairs, 1 551 slots: 0 verdict
mismatches, 0 of 125 787 field mismatches.** The source's verdicts by route (a verdict reached by
two routes counts in both): direct fast 351, direct slow 409, direct skip 83, indirect by
certificate 66, indirect by weak link 27, indirect skip 18. Per slot: 506 committed, 96 skipped,
949 undecided. The source itself never gave two verdicts to one slot.

The largest configuration (`g51`: `n = 8`, top round 9, 70 blocks, five views) was stopped
after an hour and a half without a result. The cost is the structural comparison of Support's records ("Executable support"):
`g96` (`n = 7`, top round 9, 67 blocks) took about half an hour, `g84` (`n = 5`, top round 9) a few.

### Mutation check

The mutant lowers the weak rung's threshold `q_weak` from `f + p + 1` to `f + p` (in the theory,
so that `WeakLinked` and the executable relation change together).

- **Differential test:** 11 slot verdicts in 5 of the 102 configurations differ from the source's.
- **Goal violation:** `MW` (`reference/difftest/fixed_dags.py`; `n = 4`, `f = 1`, replica 3
  Byzantine). At round 1, replicas 0 to 2 do not reference slot 0's leader block. Replica 3 has
  one block that does not reference it, and a second block that votes for it. The round-2 blocks
  reference replica 3's vote, so slot 3's leader block, committed fast, has that single vote in
  its history. On `MW` the mutant commits slot 0 in view 0 by the weak rung, while view 1 skips
  it directly. That violates `decided_unique_commit_skip`. The source and the package skip slot 0
  in both views (0 mismatches). `MW` is reachable (add its blocks round by round, then each
  view's); `n = 4` is too large for a BFS to reach it, and the mutant's
  executable relation shows the violation on it directly.
- A second mutant, `q_cert` lowered by one: 46 slot verdicts differ in 15 of the first 54
  configurations; no goal violation was found.

### Link to the source (not in the package)

The source's `Model/` files and the `SlotAgreement`, `PrefixAgreement` and `DirectSafety`
statements build unchanged on Lean and Mathlib v4.35.0, next to this model. In that environment the
maintainer's copy holds a formal link between the model and the source's definitions, for every
size (sorry-free; axioms `propext`, `Classical.choice`, `Quot.sound`; kernel-checked, no
`native_decide`). Its statements describe the model's reachable states, so it is kept outside the
package.

### Configuration counts

[reference/count_configs.py](reference/count_configs.py) enumerates the source's configurations
directly from its definitions: universes of `ValidWrt` blocks that are `complete` and satisfy
`no_equivocation`, with at most `|tag|` ids of one content, and for each viewer a parent-closed
subset of the universe. Its counts equal the closing searches' state counts:

| instance | `count_configs.py` arguments | configurations | BFS states (depth) |
| --- | --- | --- | --- |
| `n2r3` | `2 0 0 0 - 1 3 2` | 763 | 763 (24) |
| `n2r4` | `2 0 0 0 - 1 4 2` | 1 411 | 1 411 (30) |
| `n4r0` | `4 1 0 0 3 2 0 2` | 18 225 | 18 225 (15) |

`n4r0` without its Byzantine replica would have 6 561 configurations; the difference is the
Byzantine replica's second block at round 0, so `CreateByzantine` fires there.

### Finite instances

Every instance is in `Support.lean`, with its assumptions proved by `decide` (`assumptionsOf`).

| theory | replicas, faults | rounds, slots, tags | states | closes | notes |
| --- | --- | --- | --- | --- | --- |
| `n2r4Theory` (validation profile) | 2, `f = c = k = 0` | 0..4, 5, 1 | 1 411 | yes | commits (fast, slow and indirect); `CreateByzantine` dead |
| `n2r3Theory` | 2, `f = c = k = 0` | 0..3, 4, 1 | 763 | yes | commits; `CreateByzantine` dead |
| `n4r0Theory` | 4, `f = 1`, replica 3 Byzantine | 0, 1, 2 | 18 225 | yes | every action fires; nothing can be decided at round 0 |
| `n3c1r2Theory` | 3, `c = 1`, replica 2 crashed | 0..2, 3, 1 | 65 490 to depth 8 | no | 5 603 604 configurations; 10-minute BFS, no violation |

`n2r4` is the shipped profile: the largest `n = 2` instance whose search closes, and slots are
committed there. With two replicas no slot can be skipped: a skip needs `q_fast = n` blames, so
both replicas' blocks at the voting round would omit the leader block, and a non-Byzantine replica
references at least `q = n` blocks of the round below; skips are covered by the differential test
and by the source's own witness (`u5_two_views_skip` checks `Decided … none` on `U5`).
`n2r4` has no Byzantine replica (`f = 0` forces `byz = ∅`), so `CreateByzantine` never fires and
`validate-protocol` reports it as a dead action. A Byzantine replica needs `n ≥ 4`; the smallest
such instance with a round at which a slot can be decided (`n = 4`, `f = 1`, rounds 0..1, one tag,
one view) has 466 126 configurations, beyond a BFS of this model. `n4r0` is the closing instance in
which every action fires; equivocation and Byzantine votes are exercised by the differential test.

### Standard checks

- `inveil validate-protocol benchmark/bft/hydrozoan/inference.json` (`n2r4`): **the search closes
  (1 411 states, depth 30), no violation of the three goals, no Lean error**, 4 min 21 s; one dead
  action, `CreateByzantine` (above). `CreateNonByzantine` 1 490 and `AddToView` 3 360 transitions.
  Exit code 1, for the dead action.
- `inveil check-invariants benchmark/bft/hydrozoan/inference.json concrete` (counts only), 10 min
  49 s: 16 obligations, **8 proven, 8 unknown, 0 failed** (no counterexample), with no invariant
  file.
- Unit tests, mypy and ruff (`scripts/select-tests --unit --run`) pass.

### Open problems

- No closing instance has both a Byzantine replica and a decided slot (above).
- `PrefixAgreement` and `Grounding` are not ported ("Goals").
