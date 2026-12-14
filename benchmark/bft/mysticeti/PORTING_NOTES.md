# Mysticeti (lean-dag core commit rule) → Veil

## Status

The design ("Design") was written before the actions were ported. `Mysticeti.lean` has three
actions (`CreateCorrect`, `CreateByzantine`, `AddToView`), two goals (`agree_commit`,
`agree_commit_skip`, lean-dag's `Agree`), 29 assumptions (index sorts, faults, set and record laws,
and the definitions of the rule's sets and relations), and no invariant, lemma or hint. Every
derived relation is an immutable constant whose law is its lean-dag definition; Support proves every
law for every instance size. The validation ("Validation") found no difference from lean-dag's
definitions; the threshold mutant is distinguished by the differential test and its laws are no
longer proved to imply lean-dag's. The shipped finite instance (`n2r3`) closes and commits
slots; it has no Byzantine validator, so `CreateByzantine` never fires there ("Finite
instances").

## Source

- Paper: G. Danezis, E. Kokoris-Kogias, A. Sonnino, *Dugong: Composing Uncertified DAG Consensus*
  (arXiv:2611.27473).
- Formalization: <https://github.com/gdanezis/lean-dag> (MIT), at
  `48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa` (the commit the paper cites, `48aa36c`; it is also the
  repository's HEAD on 2026-12-05), Lean `v4.32.2`, Mathlib `v4.32.2`. The definition files this
  port reads are listed in [reference/SOURCE.md](reference/SOURCE.md). Only definitions and
  theorem statements were read for the port; no proof is used or restated here.

lean-dag's model is not a transition system. It has

- a **block universe** `U : BlockUniverse Validator BlockId Payload` (`Common/BlockDag.lean`, the
  `BlockRecord` of `Common/BlockRecord.lean` at the validity `ValidWrt` of `Common/Block.lean` and
  the honest set `Correct`): a finite set `U.ids` of block ids, a lookup `U.block` from ids to
  blocks `{round, creator, refs, payload}`, and three fields: `complete` (every reference of a
  member is a member), `valid` (every member is `ValidWrt` against the lookup) and
  `no_equivocation` (a correct creator has at most one member per round);
- **views** `V : U.View` (`BlockRecord.View`): a subset `V.ids ⊆ U.ids` closed under references;
- the **decision relation** `Decided U V k v` of the Mysticeti core
  (`Mysticeti/Model/Rule.lean`: `coreAnchored`, the `AnchoredRule.Decided` of
  `Common/Anchored.lean` at that data): slot `k` is committed to block `L` (`v = some L`) or
  skipped (`v = none`) by a validator holding `V`; undecided is the absence of a derivation.

The safety statement this port targets is `Properties.Agree mysticetiRule`
(`Properties/Agree.lean`, instantiated in `Mysticeti/Properties.lean` as `agree`):

```lean
∀ (S : Slots Validator) {U} (V₁ V₂ : View U) (k : ℕ) (v₁ v₂ : Option BlockId),
  Decided S V₁ k v₁ → Decided S V₂ k v₂ → v₁ = v₂
```

`Scheme/AtomicBroadcast/Statement.lean`'s `Agreement` is an eventual-delivery statement over
paced runs (liveness-flavoured) and is out of scope.

### Scope

Mysticeti's core commit rule, safety only: `n ≥ 3f + 1` validators (`Faults`), quorums `n − f`
(`quorumCard`), a fixed Byzantine set of at most `f` validators that may equivocate, the slot
schedule of `Common/Slots.lean`, the wave of two rounds (`coreAnchored.waveAt = 2`), one rung, no
tie-break. Out of scope: liveness, pacing and time, adaptive leaders, checkpoints, garbage
collection, DoS, and the other protocols of the repository.

## Design

### State, sorts and constants

Validator sets use abstract `TLA.FinSet` operations. The model states membership laws for the
empty set, insertion, union and intersection. Cardinality is zero exactly for sets with no
members, increases by one on insertion of a new member, is monotone under inclusion, and
satisfies inclusion–exclusion. `Support.lean` proves these laws for the executable `OrdList`
sets using Veil's finite-set lemmas.

| lean-dag | Veil (`Mysticeti.lean`) |
| --- | --- |
| `Validator`, `Fintype`, `DecidableEq` | sort `node`; `AllNodes : nset` holds every node, `N = card AllNodes` |
| `Faults.f`, `Faults.byzantine`, `card_validators`, `card_byzantine` | `f : Int`, `byz : nset`; assumptions `3 * f + 1 ≤ N`, `card byz ≤ f`, `0 ≤ f` |
| `Correct = byzantineᶜ` | `¬ FinSet.mem v byz` |
| `quorumCard Validator = n − f` | `N - f` (an `Int`; `N - f ≥ 1` follows from the assumptions) |
| `ℕ` rounds | sort `rnd`, injective `rv : rnd → Int` onto `0..MaxRound` (bounded, see below) |
| `Slots`: `slotRound`, `leader`, `mono`, `keyed`, `kind` | sort `slot`, injective `sv : slot → Int` onto `0..MaxSlot`; `slotRound : slot → rnd`, `leader : slot → node`; assumptions `mono` and `keyed`; `kind` is the default `0` and the core's `waveAt` ignores it |
| `Payload` | sort `payload` (opaque; the rule never reads it) |
| `BlockId`, `U.block : BlockId → Block`, `Block = {round, creator, refs, payload}` | sort `block` of **content-determined records**: constructor `mkB : rnd → node → bset → payload → block`, reads `bRound`, `bCreator`, `bRefs`, `bPayload`; `bset` is Veil's `TSet block` (finite sets of blocks, with `TLA.LawfulTSet`) |
| `U.ids : Finset BlockId` | state `created : bset` |
| `V.ids` of a view | state `view : node → bset`, one view per validator |

A block id *is* its content (round, creator, refs, payload), so `U.block` is the identity on
records and is never stale. lean-dag allows two distinct ids with equal content; a content-determined
encoding identifies them. The decision relation never reads `payload`, and an id-relabelling
`i ↦ (U.block i)` with the payload tagged by the id (`payload' = (payload, i)`) maps any universe
to one with an injective lookup without changing any derivation of `Decided`. The boundary is
therefore: universes are covered up to that relabelling, and a finite instance covers
payload-only equivocation up to `|payload|` copies (differential test, case "payload-only
equivocation").

**Why records, not ids with mutable fields.** Every derived relation of the rule (causal history,
certificates, the decision relation) is a function of block *contents* and of the two id sets
`U.ids`, `V.ids`. With content-determined records those relations are immutable constants over
`(bset, bset, slot, block)` values, each fixed by a first-order law, and the law is proved in
Support for every instance size. With mutable per-id fields they would be state that every action
must recompute.

**Rounds and slots are bounded** (`0..MaxRound`, `0..MaxSlot`) so that the finite instances exist
and so that every one-unfolding law below has a unique solution in every model of the
assumptions. A universe whose blocks lie in rounds `0..MaxRound` is the same object in lean-dag
(rounds are `ℕ`, and nothing above `MaxRound` exists). `Slots.unbounded` cannot hold in a bounded
sort; `Decided` does not read it, and slots whose rounds lie above every block are never decided
in either model.

**Schedule.** The Veil model keeps lean-dag's general `Slots` interface (`slotRound` monotone,
`(slotRound, leader)` injective). The instances use the simplest schedule the definitions allow:
`Slots.uniformSingle 1 elect`, slot `k` at round `k`, with a fixed leader table `leader : slot →
node` given as instance data (round robin, `k mod n`, in the main instance). The differential test
also runs lean-dag's own example schedule `uniformSingle 3 (fun _ => 0)` (`U7`).

### Initial state and actions

Initially `created = ∅` and every view is empty. Three actions, each adding one block to `U.ids`
or to one view:

- `CreateCorrect (v : node) (r : rnd) (pl : payload)`: `v` is correct; choose `refs : bset`
  satisfying the guard below; require that `created` holds no block of `v` at round `r`
  (`no_equivocation`); add `mkB r v refs pl` to `created`.
- `CreateByzantine (v : node) (r : rnd) (pl : payload)`: `v ∈ byz`; the same choice of `refs`;
  require the block is new; add it. No equivocation guard.
- `AddToView (p : node)`: choose `b ∈ created` with `b ∉ view p` and every reference of `b` in
  `view p`; add `b` to `view p`.

The choice of `refs` is `ValidWrt` of the new block read against the record lookup, conjoined
with `complete` for it:

| `ValidWrt` field (`Common/Block.lean`) | guard |
| --- | --- |
| `predecessor : ∀ i ∈ refs, (blk i).round + 1 = round` | `∀ x ∈ refs, rv (bRound x) + 1 = rv r` |
| `distinct_creators : ∀ i j ∈ refs, creator i = creator j → i = j` | same |
| `quorum : 0 < round → quorumCard ≤ (creators blk b).card` | `0 < rv r → N - f ≤ card (creatorsOf refs)` |
| `self_parent : 0 < round → ∃ i ∈ refs, creator i = creator b` | `0 < rv r → ∃ x ∈ refs, bCreator x = v` |
| `BlockRecord.complete` (for the new member) | `∀ x ∈ refs, x ∈ created` |

The block a correct validator creates is not tied to its own view: lean-dag's universe does not
relate a validator's blocks to any view, and tying them would make some configurations
unreachable (a view that misses the references of its holder's own block).

### The decision relation, first-order

Every derived relation is an immutable constant with its definition as a law, under lean-dag's
name. Both id sets are arguments wherever lean-dag reads them (`U.ids` in `blocksAt`,
`IsLeaderBlock`, `certificatesAt`, `slotBlamers`, `RungEmpty`; `V.ids` in `HoldsAtLeast`), so each
relation equals lean-dag's in **every** state, not only in reachable ones.

| lean-dag | Veil law (U, V : bset; k, j, m : slot; r : rnd) |
| --- | --- |
| `creatorsOf blk s = s.image creator` | `creatorsOf : bset → nset`; `mem v (creatorsOf s) ↔ ∃ b, b ∈ s ∧ bCreator b = v` |
| `s ∩ V.ids` | `bInter : bset → bset → bset`; `x ∈ bInter s t ↔ x ∈ s ∧ x ∈ t` |
| `heldAuthors U V s = creatorsOf (s ∩ V.ids)`; `HoldsAtLeast U V t s = t ≤ card (heldAuthors U V s)` | written out at each use |
| `IsVote U b L = L ∈ refs b`; `carriedVotes U IsVote C L = refs C filtered by IsVote` (`votesIn`) | `votesIn : block → block → bset`; `x ∈ votesIn C L ↔ x ∈ bRefs C ∧ L ∈ bRefs x` |
| `Certifies U C L = CarriesVotes U IsVote quorumCard C L = quorumCard ≤ card (creatorsOf (votesIn C L))` | ghost `Certifies C L` |
| `blocksAt U n = U.ids filtered by round = n`; `certificates U L r = certificatesAt U IsVote quorumCard L (r + 2)` | `certificates : bset → block → rnd → bset`; `C ∈ certificates U L r ↔ C ∈ U ∧ rv (bRound C) = rv r + 2 ∧ Certifies C L` |
| `DirectCommitIn U V L r = HoldsAtLeast U V quorumCard (certificates U L r)` | ghost: `N - f ≤ card (creatorsOf (bInter (certificates U L r) V))` |
| `IsLeaderBlock U k L = L ∈ U.ids ∧ round L = slotRound k ∧ creator L = leader k` | ghost, same |
| `slotBlamers U k = blocksAt U (slotRound k + 1) filtered by ∀ j ∈ refs q, ¬ IsLeaderBlock U k j` | `slotBlamers : bset → slot → bset`, same membership law |
| `DirectSkipSlotIn U V k = blameSkip quorumCard U V k = HoldsAtLeast U V quorumCard (slotBlamers U k)` | ghost: `N - f ≤ card (creatorsOf (bInter (slotBlamers U k) V))` |
| `Reaches U = ReflTransGen (fun i j => j ∈ refs i)` | `Reaches : block → block → Bool`; `Reaches a b ↔ a = b ∨ ∃ x, x ∈ bRefs a ∧ Reaches x b` |
| `CertifiedIn U A L r = LinkedVia U A (certificates U L r) = ∃ C ∈ certificates U L r, Reaches U A C` | ghost, same |
| `EligibleAt 2 k j = slotRound k + 2 < slotRound j` (`coreAnchored.waveAt = 2`) | ghost `Eligible k j`, same |
| `Decided U V k (some L)` | `decidedCommit : bset → bset → slot → block → Bool` |
| `Decided U V k none` | `decidedSkip : bset → bset → slot → Bool` |

`Decided` is the inductive relation of `Common/Anchored.lean` with four constructors; at
`coreAnchored` (`rungs = 1`, `tie = False`, `Link _ U A L S k = CertifiedIn U A L (slotRound k)`,
`Commit U V L r _ = DirectCommitIn U V L r`, `Skip U V S k = DirectSkipSlotIn U V k`) the rung
index of `indirectCommit` is `0`, its `RungEmpty` premise for `i' < 0` is vacuous and its `Least`
premise (`¬ tie`) is true. The laws are the four constructors as one unfolding:

```
decidedCommit U V k L ↔
    (IsLeaderBlock U k L ∧ DirectCommitIn U V L (slotRound k))                       -- directCommit
  ∨ (∃ j A, sv k < sv j ∧ Eligible k j ∧ decidedCommit U V j A ∧
       (∀ m, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip U V m) ∧
       IsLeaderBlock U k L ∧ CertifiedIn U A L (slotRound k))                       -- indirectCommit
decidedSkip U V k ↔
    DirectSkipSlotIn U V k                                                          -- directSkip
  ∨ (∃ j A, sv k < sv j ∧ Eligible k j ∧ decidedCommit U V j A ∧
       (∀ m, sv k < sv m → sv m < sv j → Eligible k m → decidedSkip U V m) ∧
       ∀ L, IsLeaderBlock U k L → ¬ CertifiedIn U A L (slotRound k))               -- indirectSkip
```

**The laws determine the relations.** lean-dag's `Decided` and `Reaches` are least fixed points.
A one-unfolding law has a unique solution, which is then the least fixed point, when the
recursion is well founded in every model:

- `Reaches`: the block sort holds only records whose references are at strictly lower rounds
  (`block_refs_lower`), and `rv` maps rounds injectively into the finite range `0..MaxRound`; so
  `Reaches a b` is fixed by induction on `rv (bRound a)`.
- `decidedCommit`/`decidedSkip` at slot `k` read the two relations only at slots `j`, `m` with
  `sv k < sv j`, `sv k < sv m`, and `sv` maps slots injectively into `0..MaxSlot`; so both are fixed
  by induction on `MaxSlot - sv k`, for every `U` and `V`.

Support computes each relation by exactly that recursion and proves the law for every instance
size. The executable relation is the full relation, not a function: a slot can carry several
verdicts in a mutant, and the checks see all of them.

### Safety goal

lean-dag's `Agree` for `Option BlockId`, split by the shape of the two verdicts (`none`/`none` is
trivially equal), over the views of any two validators:

```
safety [agree_commit]      ∀ p q k L₁ L₂, decidedCommit created (view p) k L₁ ∧
                                          decidedCommit created (view q) k L₂ → L₁ = L₂
safety [agree_commit_skip] ∀ p q k L, ¬ (decidedCommit created (view p) k L ∧
                                          decidedSkip created (view q) k)
```

`Agree` quantifies over all views of `U`; here every validator, correct or Byzantine, holds a view,
and (completeness, below) every pair of views is reachable as the views of two validators.

### Correspondence argument

Write `⟦s⟧ = (U, (V_p)_p)` with `U.ids = created`, `U.block = id`, `V_p.ids = view p`.

**Soundness, by the guards.** Each action's guard is the condition lean-dag places on the object
it adds:

- `CreateCorrect`, `CreateByzantine`: the choice of `refs` is `complete` ∧ `ValidWrt` for the new
  block (`BlockRecord.complete`, `valid`).
- `CreateCorrect` requires that its validator has no block at that round (`no_equivocation`, which
  asks nothing of Byzantine validators; `CreateByzantine` runs only for `v ∈ byz`).
- `AddToView` adds a member of `created` whose references are all in the view (`View.subset_ids`,
  `View.complete`).

`decidedCommit created (view p)` is then lean-dag's `Decided U V_p` (the laws above, and their
uniqueness).

**Completeness: every configuration is reachable** (with blocks in rounds `0..MaxRound`, slots
`0..MaxSlot`, and payloads distinguishing equal-content ids). Given `U` and views `V_p`, add the
members of `U` in nondecreasing round order: when `b` is added, its references (one round lower)
are present, so its `ValidWrt` and `complete` satisfy the choice of `refs`; if its creator is correct, no
other member of `U` has its creator and round (`no_equivocation`), so the guard of `CreateCorrect`
holds; else `CreateByzantine` applies. Then, for each `p`, add the members of `V_p` in
nondecreasing round order: each one's references are in `V_p` (`View.complete`) and in `U`.

### Executable support (`Support.lean`)

- Blocks are the ladder `Bk n np R` of the DAG-Rider and Bullshark packages with one reference
  list: level 0 holds the genesis records, level `k + 1` adds the round-`k + 1` records whose
  references are sorted lists of level-`k` blocks. `eta`, `fields` and `refs_lower` prove the three
  record laws.
- `Reaches` is `reachesE`: the reference levels of `a` (`lvl a i`, each a set) up to `rnd a`.
  `Reaches_def` is proved from `mem_lvl_succ` (a level below `a` is a level below one of `a`'s
  references) and `rnd_of_mem_lvl` (level `i` lies `i` rounds down).
- `decidedCommit`/`decidedSkip` read a verdict table `tblL`, filled from the last slot down; each
  entry is `stepE` of the entries above it (the four constructors, written out). `entry_eq` proves
  every entry is one step from the others (`stepE` reads its argument only above the slot,
  `stepE_congr`), and `decidedCommit_def`/`decidedSkip_def` turn that into the model's laws.
- Every assumption is proved for every size by `assumptionsOf`, given the instance's own facts
  (validator set, `3f + 1 ≤ n`, `|byz| ≤ f`, the schedule's `mono` and `keyed`), which `decide`
  checks per instance; `ConfiguredAssumptions` registers the witness for each instance.
- No choice or quantifier enumerates the block sort. The reference choice of the creation actions
  has a complete candidate list (`refsCandidates`: the subsets of the previous round's members of
  `created`, by `TSet.subsets_iff`); `AddToView` chooses among the members of `created`
  (`tsetMemberAndCandidates`); guards and goals quantify over members (`tsetBall`, `tsetBex`).
  The goals bound their committed blocks by `∈ created`, which `decidedCommit_def` implies in every
  state (a committed block is a leader block, a member of `U`).

### Validation plan

1. **Differential test** (lean-dag's own definitions, in its own clone with its toolchain):
   per slot, `decide` on lean-dag's `IsLeaderBlock`, `DirectCommitIn`, `DirectSkipSlotIn`,
   `CertifiedIn` instances, and lean-dag's computable decider `Scheme.decisionAt` at
   `Params.mysticeti n f` (whose `toDagRule` carrier `Scheme.Equiv.MysticetiRow` states equal to
   the core rule's, and which `Scheme.Loop.Sound`/`Complete` relate to `Decided`), at two scan
   horizons. The
   Veil side dumps its full verdict set per slot. Concrete DAGs: lean-dag's `U7`/`V7` and
   generated valid DAGs (several sizes, `n > 3f + 1`, `|byz| < f`, equivocating leaders,
   payload-only equivocation, strict sub-views, vote and certificate counts at exactly `n − f` and
   `n − f − 1`, at least six rounds). Slots are reported per route.
2. **Refinement inside InVeil** against a transcription of lean-dag's definitions. (Outcome, and
   why the transcription is not in the package: see "Validation".)
3. `inveil validate-protocol`, `inveil check-invariants … concrete` (counts only), a mutation
   check (`n − f` lowered to `n − f − 1` in `Certifies`), unit tests, mypy, ruff.

## Validation

### Differential test (lean-dag's own definitions)

lean-dag was built in a separate clone of gdanezis/lean-dag (its toolchain v4.32.2, Mathlib from
`lake exe cache get`). The inputs are in [reference/difftest/](reference/difftest/).

- **lean-dag side.** For each DAG and view, lean-dag's `BlockUniverse` and `View` are built from
  the data, their fields checked at run time by lean-dag's `Decidable` instances (every DAG passed:
  each is a block universe at `ValidWrt`, each view a view); then, per slot: the leader blocks
  (`IsLeaderBlock`), the direct commits (`DirectCommitIn`), the direct skip (`DirectSkipSlotIn`),
  `CertifiedIn` for every (anchor, leader block) pair (read through `history`,
  `mem_history_iff`), and the verdict of lean-dag's computable decider `Scheme.decisionAt` at
  `Params.mysticeti n f` with `leastSel`, at two scan horizons (`S - 1` and `S + 5`; equal in every
  case). `Scheme.Equiv.mysticetiRow` (the scheme's Mysticeti row has the core rule's `toDagRule`
  carrier) and
  `Scheme.Loop.sound`/`complete` (`decisionAt` outputs exactly the derivable verdicts) are proved
  theorems: `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
- **Veil side.** The same DAGs as ladder blocks; per slot the same layer predicates from Support
  and the **full verdict set** of `decidedCommit`/`decidedSkip` (a mutant can give a slot several
  verdicts; none was ever collapsed).
- **DAGs.** lean-dag's own `U7`/`V7` (schedule `uniformSingle 3`, an indirect commit), the
  mutation witness below, and 136 seeded random valid DAGs: `(n, f, |byz|)` in `(3,0,0)`, `(4,1,0)`,
  `(4,1,1)`, `(5,1,1)`, `(6,1,1)`, `(7,2,1)`, `(7,2,2)` (so `n > 3f + 1` and `|byz| < f` occur),
  rounds 0..7 at most, schedules `uniformSingle 1` (fixed and random leader tables) and
  `uniformSingle 3`, Byzantine equivocation (138 Byzantine (round, creator) pairs with several
  blocks), payload-only equivocation (17 blocks equal to another but for the payload, with two
  payloads), references at exactly `n − f` creators in 60% of blocks, and strict sub-views (up to
  five reference-closed sub-views per DAG besides the full one).

**Result: 138 DAGs, 627 (U, V) pairs, 4344 slots, 0 mismatches** in verdicts, leader blocks,
direct commits, direct skips and `CertifiedIn` pairs. Verdict routes: direct commit 555, direct
skip 157, indirect commit 45, indirect skip 41, undecided 3546. A first, smaller generation (97 DAGs,
2722 slots, 3 indirect commits) also had 0 mismatches.

### Mutation check

The mutant lowers the certificate threshold of `Certifies` from `n − f` to `n − f − 1` (in the
model and in Support's executable relation, so that the mutant is self-consistent).

- **Differential test:** 232 slot verdicts in 52 of the 138 DAGs differ from lean-dag's (978
  mismatching fields in all).
- **Goal violation:** on the mutation witness (`mutant_witness` in `reference/difftest/gen_dags.py`:
  `n = 4`, `f = 1`, validator 3 Byzantine; at round 1 validator 3 has one block that references
  the slot-0 leader block and one that does not, validators 1 and 2 omit it), the mutant decides
  slot 0 committed in view 0 and skipped in view 1, which violates `agree_commit_skip`; lean-dag
  (and the package) decide it undecided in view 0 and skipped in view 1. The configuration is
  valid, so it is reachable (completeness argument) in a run of 28 steps, too deep for a BFS of an
  `n = 4` instance; the executable decision relation of the mutant shows the violation on it
  directly.

### Mapping to lean-dag

| lean-dag (file) | `Mysticeti.lean` |
| --- | --- |
| `Faults` (`Validators.lean`): `card_validators`, `card_byzantine`; `quorumCard = card − f` | `N`, `f`, `byz`; same; `N - f` |
| `Slots` (`Slots.lean`): `slotRound`, `leader`, `mono`, `keyed` | same |
| `Block`, `U.block` (`Block.lean`) | record reads on `block` (`U.block` = id) |
| `ValidWrt` (4 fields) | `CreateCorrect`/`CreateByzantine` guard |
| `BlockRecord.complete`, `valid`, `no_equivocation`; `View.subset_ids`, `View.complete` | guards of the three actions ("Correspondence argument") |
| `creatorsOf` = `image creator` | `creatorsOf_def` |
| `blocksAt U n` | inlined in `certificates_def`, `slotBlamers_def` |
| `IsVote U b L` | inlined in `votesIn_def` |
| `carriedVotes U Vote C L` | `votesIn_def` |
| `CarriesVotes U Vote t C L` | ghost `Certifies` (at `t = N − f`) |
| `certificatesAt U Vote t L n`, `certificates U L r` | `certificates_def` |
| `heldAuthors`, `HoldsAtLeast` (`Support.lean`) | inlined |
| `IsLeaderBlock` (`Leader.lean`) | ghost `IsLeaderBlock` |
| `slotBlamers` | `slotBlamers_def` |
| `Reaches` = `ReflTransGen` | `Reaches_def` |
| `LinkedVia`, `certifiedLink`, `CertifiedIn` | ghost `CertifiedIn` |
| `certCommit`, `DirectCommitIn` | ghost `DirectCommitIn` |
| `blameSkip`, `DirectSkipSlotIn` | ghost `DirectSkipSlotIn` |
| `EligibleAt (waveAt _)`, `coreAnchored.waveAt = 2` | ghost `Eligible` (`+ 2`) |
| `coreAnchored.rungs = 1`, `tie = False`, `RungEmpty`, `Least` | eliminated (one rung, no tie) |
| `AnchoredRule.Decided` (4 constructors, rung index `i`) | `decidedCommit_def`, `decidedSkip_def` |
| `Properties.Agree` | `agree_commit`, `agree_commit_skip` |

### Refinement check (not in the package)

A refinement check against a transcription of lean-dag's definitions in lean-dag's vocabulary was
run with `symbolic_refinement` and `#check_refinement_bmc`. The transcription states lean-dag's
configuration structure on the state, so it and the refinement files are kept outside the package
(the maintainer's copy). Results: the package's laws imply the transcribed definitions for all
sizes (10 law groups covering all 24 laws, each `unsat` in 0.5–2.2 s; as one query it times out);
with the threshold mutant the certificate group is no longer proved (cvc5 `sat` with quantifiers
after 417 s). The step obligations were established at depth 1 only (one genesis creation; depth 2
timed out), and the finite `#check_refinement` cannot run (the transcription's block sort has no
finite enumeration). The transcription is the porter's own reading of lean-dag, so this check is
not independent of the model; the differential test, which runs lean-dag's own definitions, is.

### Configuration counts

`reference/count_configs.py` enumerates lean-dag's configurations directly from its definitions
(blocks that are `ValidWrt` and `complete`, `no_equivocation`, and per validator the
reference-closed subsets). Its counts equal the closing searches' state counts: **352** (`n2r2`),
**763** (`n2r3`) and **83 521** (`n4r0`).

### Finite instances

| Instance (Support) | n, f, byz | rounds, slots | states | closes | notes |
| --- | --- | --- | --- | --- | --- |
| `n4r0Theory` | 4, 1, {3} | 0, 1 | 83 521 | yes | every action fires, nothing is decided; = 17⁴ (each of the 4 possible genesis blocks present or not, and each of 4 views any subset of them) |
| `n2r2Theory` | 2, 0, ∅ | 0..2, 3 | 352 | yes | direct commits reachable; `CreateByzantine` dead (`f = 0` forces `byz = ∅`) |
| `n2r3Theory` (instance.toml, Validate.check.lean) | 2, 0, ∅ | 0..3, 4 | 763 | yes | as above |
| `n4r3Theory` | 4, 1, {3} | 0..3, 4 | 14 110 to depth 6 | no | bounded BFS; depth 9 did not finish in 15 min |

The views make the state space the product, over the four validators, of the reference-closed
subsets of the universe, so no `n = 4` instance with the three rounds a decision needs closes.
**The shipped instance is `n2r3`**: it closes and slots are committed, so both goals
are exercised. It has no Byzantine validator (`f = 0` forces `byz = ∅`), so `CreateByzantine` never
fires and `validate-protocol` reports it as a dead action. `n4r0` is the only closing instance where
every action fires, but nothing is decided there, so both goals hold trivially and the threshold
mutant would pass; it is kept as a separate run. Byzantine blocks and equivocation are covered by
`n4r3` (bounded) and the differential test. The decision relation's evidence is the
differential test and the `n = 2` instances. `inveil run-model --mode walk` does not elaborate for
this package (its walk entry point fails to synthesize an instance; it does not take the
registered assumption witness, which the model's `rv_onto`/`sv_onto` over `Int` need); it fails on
Bullshark too, for another reason (a field over an unenumerable type), so no random walk was run.

### Standard checks

- `inveil validate-protocol benchmark/bft/mysticeti/inference.json` on `n2r3`: **no violation,
  search closes (763 states, depth 24), no Lean error**, one dead action, `CreateByzantine`
  (`f = 0`); `CreateCorrect` 760 and `AddToView` 1 768 transitions. Exit code 1, for the dead action.
  On `n4r0` (the earlier profile): no violation, closes at 83 521 states (depth 20), no dead action
  (`CreateCorrect` 14 739, `CreateByzantine` 4 913, `AddToView` 628 864 transitions).
- `inveil check-invariants benchmark/bft/mysticeti/inference.json concrete`, with no invariant:
  12 obligations, 6 proven, 6 unknown, 0 failed; no hypothesis dropped by the SMT translation.
- `inveil run-model … --cfg instance.toml --mode bfs`: no violation, closes, 763 states (83 521 on `n4r0`).
- `scripts/select-tests --unit --run`: unit tests (1890 passed, with the model lint over this
  package), mypy and ruff pass.

### Open problems

- The refinement check (kept outside the package) is established for steps at depth 1 only, and
  it is not independent of the model; the differential test is the independent evidence.
- No closing finite instance has both a Byzantine validator and decisions.
- A Lean proof linking the package to lean-dag's actual definitions (validation step 3c) was not
  attempted.
- Content-determined block ids identify blocks lean-dag would keep apart when they agree on
  payload as well; a finite instance covers payload-only equivocation up to `|payload|` copies.
