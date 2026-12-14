# Dugong's parameterized Decider (lean-dag) → Veil

## Status

`DugongDecider.lean` has three actions (`CreateCorrect`, `CreateByzantine`, `AddToView`), two goals
(`agree_commit`, `agree_commit_skip`, lean-dag's `Agree`), 40 assumptions (index sorts, the
hypotheses of lean-dag's `CoveredAgree`, set and record laws, the laws of the vote-selection rule
and of the order of block ids, and the definitions of the rule's sets and relations), and no
invariant, lemma or hint. The model is generic in the six parameters, `n`, `f`, `q`, the schedule,
the vote-selection rule and the order of block ids; every derived relation is an immutable constant
whose law is its lean-dag definition, and Support proves every law for every instance size and
every parameter row the assumptions admit. The differential test against lean-dag's own
definitions (99 DAGs over every row of Table 1, 4 839 slot cases, two vote rules) found no
difference; every Veil-only mutant and both hypothesis mutants are caught ("Validation"). The
shipped instance (`nemoN3`, Nemo-Nemo with `c = 1`) closes and decides slots; it has no validator
outside the honest set, so `CreateByzantine` never fires there ("Finite instances").

Differences from the Mysticeti package's encoding: views belong to observers (sort `obs`), not to
validators; the creation guard is the weakest validity the statement admits (`ValidAt q
Clause.none`: no distinct-creators clause, no self-parent); the vote-selection rule and the order of
block ids are abstract.

## Source

- Paper: G. Danezis, E. Kokoris-Kogias, A. Sonnino, *Dugong: Composing Uncertified DAG Consensus*
  (arXiv:2611.27473), Sections 2–3: Algorithm 1, the six parameters, Table 1, the safety
  inequalities.
- Formalization: <https://github.com/gdanezis/lean-dag> (MIT), at
  `48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa`, Lean `v4.32.2`, Mathlib `v4.32.2`. The files and
  definitions read are listed in [reference/SOURCE.md](reference/SOURCE.md). Only definitions and
  theorem statements were read; no proof is used or restated here.

The target statement is `Scheme.Sufficiency.CoveredAgree` (`Scheme/Sufficiency/Statement.lean`):

```lean
∀ (Validator BlockId Payload : Type) [Fintype Validator] [DecidableEq Validator]
  [LinearOrder BlockId] (P : Validity Validator BlockId Payload) [P.Mechanised]
  (q : ℕ) [P.Quorate q] (honest : Finset Validator) (f : ℕ) (p : Params)
  (σ : VoteSel Validator BlockId Payload P honest),
  p.Tolerates honest f q → Agree (schemeAnchored p σ).toDagRule
```

where `Agree R = ∀ S U V₁ V₂ k v₁ v₂, R.Decided S V₁ k v₁ → R.Decided S V₂ k v₂ → v₁ = v₂`
(`Properties/Agree.lean`) and `(schemeAnchored p σ).toDagRule` reads `Decided` as the anchored
rule's `AnchoredRule.Decided` (`Common/Anchored.lean`, `Common/Anchored/Band.lean`).

### Scope

The Decider of Algorithm 1 as lean-dag's decision relation, safety only, for every parameter row,
committee, parent quorum, set of validators outside the honest set, schedule, vote-selection rule
and order of block ids that `CoveredAgree` quantifies over. Out of scope: liveness (`Live`,
`CertFits`), the commit loop and the ledger (`tryDecide`, `consumed`, `commitSeq`), pacing and time,
the atomic-broadcast statements, and the mechanisms of Section 4.

### Rows of Table 1

The model is one model for every row: a row is a choice of the constants `W`, `voteIsCert`,
`commitT`, `skipT`, `certT`, `linkT` and `q`, and the model's assumption `tolerates_covered` is
lean-dag's `Params.Covered`. Every row of Table 1 is a model of the assumptions exactly when it
satisfies `Covered n f q` at its committee; lean-dag's `Scheme.Table.RowsCovered` states that each
row does from its bound, at `q = n − f − c` (`n − c` for the Nemo-Nemo rows, at `f = 0`). The
differential test evaluates lean-dag's `Covered` and the model's `tolerates_covered` on every row
and committee it runs (they agree). Rows by assumption disjunct:

| Disjunct of `tolerates_covered` | Rows |
| --- | --- |
| `voteIsCert`, `TwoRound` | Blue Bottle (PS, Async), Orcaella, Orcaella Async |
| `¬ voteIsCert`, `link = 1`, `ThreeRound` | Mysticeti, Mahi-Mahi (`W` = 4, 5), Cordial Miners (PS, Async), Hybrid Mysticeti, Hybrid Mahi-Mahi |
| `voteIsCert`, `f = 0`, `TwoRoundCrash` | Nemo-Nemo, Nemo-Nemo Async |
| `¬ voteIsCert`, `f = 0`, `ThreeRoundCrash` | (no row of Table 1 is listed under it) |

- **Crash faults.** `c` does not occur in `CoveredAgree`: lean-dag reads a crash-prone validator as
  an honest one (it never equivocates), and crash faults enter only through `q` and the thresholds
  of the row. The model has no `c`: an honest validator may stop creating blocks at any point (the
  actions are never forced), which is all a crash is for safety. `c` appears only in Support's row
  constructors (`Params.orcaella n f c`, …) and in the instance data (`q = n − f − c`).
- **Asynchronous rows and the common coin.** For safety the coin's election is a schedule: the
  leader of each slot is a fixed function of the slot, the same for every view (lean-dag's `Agree`
  is stated for one `Slots` at a time, and the coin is common). The model's schedule is arbitrary
  (`slotRound` monotone, `(slotRound, leader)` injective), so every coin outcome is a schedule the
  model covers. The buffer rounds of the asynchronous rows are `W > 3` (or `W = 3` with
  `voteIsCert`).
- **Several leaders per round** are schedules with several slots at one round
  (`Slots.uniform per m`); the model allows any number.

## Design

### State, sorts and constants

Validator sets use abstract `TLA.FinSet` operations. The model states membership laws for the
empty set, insertion, union and intersection. Cardinality is zero exactly for sets with no
members, increases by one on insertion of a new member, is monotone under inclusion, and
satisfies inclusion–exclusion. `Support.lean` proves these laws for the executable `OrdList`
sets using Veil's finite-set lemmas.

| lean-dag | Veil (`DugongDecider.lean`) |
| --- | --- |
| `Validator`, `Fintype` | sort `node`; `AllNodes : nset` holds every node, `N = card AllNodes` |
| `honest : Finset Validator`, `honestᶜ.card ≤ f` (`Tolerates`) | `byz : nset` (the complement of `honest`), `f : Int`; `tolerates_byz` |
| `q`, `Validity.Quorate q` | `q : Int`; `quorate_pos` (`0 < q`), and the quorum clause of the creation guard |
| `Params.waveLength`, `voteIsCert`, `commitThreshold`, `skipThreshold`, `certThreshold`, `linkSize` | `W`, `voteIsCert : Bool`, `commitT`, `skipT`, `certT`, `linkT` (`Int`, `nat_nonneg`) |
| `Params.voteOffset` | `voteOff`, law `voteOff_def` |
| `Params.Tolerates honest f q` | `tolerates_byz`, `tolerates_q`, `tolerates_covered` |
| `ℕ` rounds | sort `rnd`, injective `rv : rnd → Int` onto `0..MaxRound` |
| `Slots`: `slotRound`, `leader`, `mono`, `keyed` (`kind` unread) | sort `slot`, injective `sv` onto `0..MaxSlot`; `slotRound`, `leader`; `slots_mono`, `slots_keyed` |
| `BlockId`, `U.block`, `Block = {round, creator, refs, payload}` | record sort `block`: `mkB`, `bRound`, `bCreator`, `bRefs`, `bPayload`; `bset = TSet block` |
| `[LinearOrder BlockId]` | `bLt`, strict total order (`bLt_irrefl`, `bLt_trans`, `bLt_total`) |
| `σ : VoteSel …`, `σ.sel U b a r = some x` | `selects u b a r x`; `selects_fun`, `selects_below`, `selects_sound`, `selects_complete` |
| `U.ids` | state `created : bset` |
| the two views `V₁`, `V₂` of `Agree` | state `view : obs → bset`, sort `obs` of observers |

**Blocks are their content**, as in the Mysticeti package: `U.block` is the identity on records.
The decision relation reads payloads only through block identity, and an id relabelling that tags
the payload with the id maps any record to one with an injective lookup without changing any
derivation; the order of ids is carried along (`bLt` is any strict total order on records).

**Validity: the weakest predicate the statement admits.** `CoveredAgree` quantifies over every
validity `P` with `P.Mechanised` and `P.Quorate q`. Of these, `Mechanised.pred` (references one
round down) and `Quorate.quorum` (above round 0, references of `q` distinct creators) constrain the
blocks of a record; the other fields of `Mechanised` (`reads`, `base`, `chops`) and `Quorate.pos`
constrain `P` or `q`, not a record. lean-dag's `ValidAt q Clause.none` (`Common/BlockRecord.lean`)
is exactly predecessor ∧ quorum, and it is `Mechanised` (`ValidAt.mechanised`, `Clause.none`'s
instance) and `Quorate q` for `q > 0`. Every record at any admitted `P` is a record at
`ValidAt q Clause.none`, with the same ids, lookup and views, and the decision relation does not
read `P`. So the model's creation guard is `ValidAt q Clause.none`: predecessor and quorum, no
distinct-creators clause, no self-parent. References may hold several blocks of one creator.

**Views are observers'.** `Agree` reads any two views of `U`; views are not tied to validators.
The model gives each observer of the sort `obs` a view; the goals range over all pairs of
observers (including an observer with itself), so with `|obs| ≥ 2` every pair of views is
reachable as the views of two observers. (The Mysticeti package gave each validator a view; with
two observers the finite instances are smaller.)

**The vote-selection rule is abstract.** `CoveredAgree` holds for every `σ : VoteSel`, a function
`sel U b a r : Option BlockId` with three fields. The model's `selects u b a r x` is
`σ.sel U b a r = some x` with `U.ids = u`; its laws are the fields: `selects_fun` (`sel` is a
function into `Option`), `selects_below` (`below`), `selects_sound` (`sound`, with `x ∈ history U b`
as `Reaches b x`), `selects_complete` (`complete`). Every `VoteSel` gives such a relation, and every
such relation is the `sel` of a `VoteSel` on the records with `U.block` the identity. Support's
`selects` is the scheme's own vote, the depth-first `votedBlock` over a block's references in their
stored order; the differential test also runs `leastSel`.

**Rounds and slots are bounded** (`0..MaxRound`, `0..MaxSlot`) so that the finite instances exist
and so that every one-unfolding law has a unique solution. A record whose blocks lie in rounds
`0..MaxRound` is the same object in lean-dag. A schedule's slots whose rounds lie in `0..MaxRound`
are an initial segment of its slots (`mono`); the model's slot sort is that segment, and an
instance must hold every such slot. A slot above it has no leader block, so it is never committed
and never anchors a slot of the segment, and the slots between a slot of the segment and an anchor
in the segment lie in the segment. (A slot above every block is not always undecided: with
`skipT = 0`, which `tolerates_covered` allows when `certT` or `linkT` is large, `Skip` holds
everywhere. This does not reach the segment.) `Slots.unbounded` cannot hold in a bounded sort;
`Decided` does not read it.

### Initial state and actions

Initially `created = ∅` and every view is empty.

- `CreateCorrect (v : node) (r : rnd) (pl : payload)`: `v ∉ byz`; choose `refs : bset` satisfying
  the guard below; require that `created` holds no block of `v` at round `r` (`no_equivocation`);
  add `mkB r v refs pl` to `created`.
- `CreateByzantine (v : node) (r : rnd) (pl : payload)`: `v ∈ byz`; the same choice of `refs`;
  require the block is new; add it.
- `AddToView (o : obs)`: choose `b ∈ created` with `b ∉ view o` and every reference of `b` in
  `view o`; add `b` to `view o`.

The choice of `refs` is `BlockRecord.complete` for the new block, then `ValidAt q Clause.none`:

| clause | guard |
| --- | --- |
| `BlockRecord.complete` (for the new member) | `∀ x ∈ refs, x ∈ created` |
| `ValidAt.predecessor : ∀ i ∈ refs, (blk i).round + 1 = round` | `∀ x ∈ refs, rv (bRound x) + 1 = rv r` |
| `ValidAt.quorum : 0 < round → q ≤ (creators blk b).card` | `0 < rv r → q ≤ card (creatorsOf refs)` |
| `ValidAt.clause : Clause.none blk b = True` | — |

### The decision relation, first-order

Every derived relation is an immutable constant (or a ghost relation) with its definition as a
law, under lean-dag's name. `U.ids` and `V.ids` are arguments wherever lean-dag reads them, so each
relation equals lean-dag's in every state.

| lean-dag (`Scheme/Model/Rule.lean`, `Common/`) | Veil |
| --- | --- |
| `creatorsOf blk s = s.image creator` | `creatorsOf_def` |
| `Reaches U = ReflTransGen (j ∈ refs i)`; `x ∈ history U b` | `Reaches_def`; `Reaches b x` |
| `σ.Votes U b L = (σ.sel U b (creator L) (round L) = some L)` | ghost `Votes` |
| `carriedVotes U (σ.Votes U) C L` | `carried_def` |
| `IsCert p σ U C L = if voteIsCert then σ.Votes U C L else CarriesVotes U (σ.Votes U) cert C L` | ghost `IsCert` (the `if` as two implications) |
| `certsAt p σ U L r = (blocksAt U (r + (W − 1))).filter (IsCert p σ U · L)` | `certsAt_def` |
| `linkCerts p σ U A L r = (certsAt p σ U L r).filter (· ∈ history U A)` | `linkCerts_def` |
| `blamersAt p σ U k = (blocksAt U (slotRound k + voteOffset)).filter (σ.sel U · (leader k) (slotRound k) = none)` | `blamersAt_def` |
| `IsLeaderBlock U k L` | ghost `IsLeaderBlock` |
| `schemeAnchored.Commit U V L r _ = HoldsAtLeast U V commit (certsAt p σ U L r)` | ghost `Commit` |
| `schemeAnchored.Skip U V _ k = HoldsAtLeast U V skip (blamersAt p σ U k)` | ghost `Skip` |
| `schemeAnchored.Link _ U A L S k = link ≤ card (creatorsOf (linkCerts p σ U A L (slotRound k)))` | ghost `Link` |
| `schemeAnchored.tie _ L L' = L < L'`; `Least U A 0 k L` | ghost `Least` (with `bLt`) |
| `schemeAnchored.waveAt _ = W − 1`; `EligibleAt (W − 1) k j` | ghost `Eligible` |
| `Decided U V k (some L)`, `Decided U V k none` | `decidedCommit_def`, `decidedSkip_def` |

`Decided` has four constructors; at `schemeAnchored` (`rungs = 1`) the rung index of
`indirectCommit` is `0` and its `RungEmpty` premise for `i' < 0` is vacuous; `indirectSkip`'s
premise is `RungEmpty U A 0 k`. The laws are the four constructors as one unfolding (in the model
file). `W − 1` and `voteOffset` are natural-number expressions in lean-dag; `tolerates_covered`
gives `W ≥ 2` in every disjunct, where the integer `W − 1` is the natural one, and `voteOff_def`
states `voteOffset`'s values at `W ≥ 2` (`max 1 (W − 2)` is `1` at `W = 2`).

The direct rule of the relation is `Commit` alone: the least-identifier choice among directly
committed candidates, the order "skip before commit", and taking candidates from `V` instead of
`U` belong to the commit loop (`tryDirect`, `tryIndirect`), not to `Decided`, and are not part of
the model. lean-dag's `Loop.Sound`/`Loop.Complete` relate the loop to the relation; the
differential test reads the loop's verdict.

**The laws determine the relations.** `Reaches` is fixed by induction on `rv (bRound a)` (the block
sort holds only records whose references are at lower rounds, `block_refs_lower`);
`decidedCommit`/`decidedSkip` at slot `k` read themselves only at slots `j`, `m` with
`sv k < sv j`, `sv k < sv m`, so they are fixed by induction on `MaxSlot − sv k`, for every `U` and
`V`. Support computes each by exactly that recursion and proves the law for every size.

### Safety goal

lean-dag's `Agree` for `Option BlockId`, split by the shape of the two verdicts (`none`/`none` is
trivially equal), over the views of any two observers:

```
safety [agree_commit]      ∀ o1 o2 k l1, decidedCommit created (view o1) k l1 →
                             ∀ l2, decidedCommit created (view o2) k l2 → l1 = l2
safety [agree_commit_skip] ∀ o1 o2 k l, decidedCommit created (view o1) k l →
                             ¬ decidedSkip created (view o2) k
```

(`l1`, `l2`, `l` range over `created`; `decidedCommit_def` puts every committed block in `U`, so
the bound only bounds the quantifier.)

### Correspondence argument

Write `⟦s⟧ = (U, (V_o)_o)` with `U.ids = created`, `U.block = id`, `V_o.ids = view o`, `P =
ValidAt q Clause.none`, `honest = byzᶜ`, and the constants as `p`, `q`, `f`, the schedule, `σ`
(from `selects`) and the order (from `bLt`).

**Soundness, by the guards.** Each action's guard is the condition lean-dag places on the object
it adds:

- `CreateCorrect`, `CreateByzantine`: the choice of `refs` is `complete` ∧ `ValidAt q Clause.none`
  for the new block (`BlockRecord.complete`, `valid`).
- `CreateCorrect` requires that its validator has no block at that round (`no_equivocation`, which
  asks nothing of validators outside `honest`; `CreateByzantine` runs only for `v ∈ byz`).
- `AddToView` adds a member of `created` whose references are all in the view (`View.subset_ids`,
  `View.complete`).

The constants satisfy `Tolerates`, `Quorate q` and the `VoteSel` fields by assumption, so every
model of the assumptions is an instance of `CoveredAgree`'s hypotheses; `decidedCommit created
(view o)` is lean-dag's `Decided U V_o` (the laws and their uniqueness).

**Completeness: every configuration is reachable** (blocks in rounds `0..MaxRound`, slots in the
segment, payloads distinguishing equal-content ids). Given `U` and views `V_o`, add the members of
`U` in nondecreasing round order: when `b` is added its references (one round lower) are present,
so `complete` and `ValidAt` satisfy the choice of `refs`; if its creator is honest no other member
of `U` has its creator and round (`no_equivocation`), so `CreateCorrect`'s guard holds; else
`CreateByzantine` applies. Then, for each observer, add the members of its view in nondecreasing
round order: each one's references are in the view (`View.complete`) and in `U`. Every parameter
row, `q`, `f`, schedule, vote-selection rule and order that `CoveredAgree` admits is a model of the
assumptions (with the bounded sorts above).

### Executable support (`Support.lean`)

- Blocks are the ladder `V n np R` of the Mysticeti, DAG-Rider and Bullshark packages.
- The rule's functions take a `Cfg`: the parameters, `voteOffset`, the schedule, the order of ids
  (`lt`) and the vote-selection rule (`sel`). The instances use `cfgStd`: `compare` and the
  depth-first `votedSel` over the stored order of the references. The differential test passes
  lean-dag's id order and also `leastSel`.
- `votedSel` is lean-dag's `votedBlock`, written over the ladder; `Witness.votedSel_below`,
  `votedSel_sound`, `votedSel_complete` prove the `VoteSel` fields for every order of the
  references that lists them.
- `decidedCommit`/`decidedSkip` read a verdict table filled from the last slot down (`tblL`,
  `stepE`), as in the Mysticeti package, with `Link` and `Least` in the indirect rule.
- `assumptionsOf` proves every assumption for every size and every parameter row, given the
  instance's own facts (validator set, `|byz| ≤ f`, `q ≤ n`, `Covered`, `0 < q`, the schedule's
  `mono` and `keyed`), which `decide` checks per instance.
- Choices and quantifiers over blocks range over members of `created` (`refsCandidates`,
  `tsetMemberAndCandidates`, `tsetBall`, `tsetBex`).
- `Params.*` are the rows of Table 1 as functions of `n`, `f`, `c` (the differential test checks
  each against lean-dag's `Params.*`).

## Validation

### Differential test (lean-dag's own definitions)

The inputs are in [reference/difftest/](reference/difftest/). lean-dag was built in its clone
(toolchain `v4.32.2`, Mathlib from `lake exe cache get`); the harness files live outside the clone.

- **lean-dag side.** For each DAG, lean-dag's `BlockRecord` at `ValidAt q Clause.none` (honest set the
  complement of `byz`, `q = n − f − c`) and its `View`s are built from the data, their fields
  checked at run time by lean-dag's `Decidable` instances (every DAG and view passed); the row's
  `Params` come from lean-dag's own `Params.<row> n f c`, and `Params.Covered n f q` is decided. The
  schedule is `Slots.uniform per m`. Per view and slot, at the vote-selection rules
  `votedBlockSel` (the scheme's depth-first vote, parents in id order) and `leastSel`: the leader
  blocks, `(schemeAnchored p σ).Commit` per leader block, `Skip`, `blamersAt`, `certsAt` per leader
  block, `Link 0` for every (anchor of a later slot, leader block) pair, the least linked leader
  block per anchor, `σ.sel` for every block above the slot's round up to its decision round, and
  the verdict of `Scheme.decisionAt` at two scan horizons (`N = S − 1` and `S + 5`; equal in every
  case). `Sufficiency.coveredAgree`, `Safety.votedBlockIsVote`, `Loop.sound` and `Loop.complete`
  are proved theorems (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`).
- **Veil side.** The same DAGs as ladder blocks, and Support's executable rule (`Cfg` with the id
  order of the DAG and the same two vote rules), printing the same fields and the **full verdict
  set** of `decidedCommit`/`decidedSkip` per slot. The rows' parameters come from Support's
  `Params.*` and are compared with lean-dag's; `Covered` is compared with the model's assumption.
- **DAGs.** 99 DAGs, 3 209 blocks, 449 (record, view) pairs: seeded random DAGs for every row of
  Table 1 (Cordial Miners PS/Async, Mysticeti, Mahi-Mahi `W` = 4 and 5, Blue Bottle PS/Async,
  Orcaella and its async row, Nemo-Nemo and its async row, Hybrid Mysticeti, Hybrid Mahi-Mahi
  `W` = 4 and 5) at committees from each row's bound (`n` up to 9, `f` up to 2, `c` up to 2;
  13 DAGs with fewer validators outside the honest set than `f`, 26 with `c > 0`, whose crashed
  validators stop at a random round), 117 equivocating (round, creator) pairs, 93 blocks
  referencing two blocks of one creator, 2 479 blocks with references from exactly `q` creators,
  562 blocks without a self-parent, 10 DAGs with two leaders per round, 15 unpipelined schedules
  (`per = W`), 332 strict sub-views (random reference-closed sets and histories of one or two top
  blocks); and twelve hand-built DAGs: Blue Bottle `n = 6`, `f = 1` with an equivocating leader (an
  indirect commit that a lowered `link` breaks, a direct skip that a lowered `skip` creates, a tie
  between two linked leader blocks, and a direct and an indirect skip), Mahi-Mahi `W = 4` and `5`
  and Cordial Miners PS (`W = 3`) with one certificate of the slot-0 leader block, which the
  anchor's history holds (indirect commit) or not (indirect skip), an Orcaella indirect skip and a
  Nemo-Nemo direct skip (`witnesses()`, `buffer_witness()`, `gap_witnesses()`).
- Rounds: r2 (45 DAGs, all rows, both vote rules; four chunks of the deep rows with the
  depth-first vote only, because lean-dag's `leastSel` recomputes a history per vote), r3 and r3b
  (45 DAGs of the buffer-round rows, depth-first vote), bw and gaps (nine hand-built DAGs). The
  gaps round, and a rerun of bw (byte-identical output), used the package's `Support.lean`; the
  others used the same rule in a scratch copy of Support's executable part.

**Result: 99 DAGs, 449 (U, V) pairs, 4 839 (DAG, vote rule, view, slot) cases, 0 mismatches** in
verdicts, leader blocks, direct commits, direct skips, blamers, certificates, links, least choices
and votes; 99 of 99 parameter rows and `Covered` values equal. Cases per vote rule: depth-first
3 765, `leastSel` 1 074. Verdict routes: direct commit 1 316, direct skip 267, indirect commit 39
(2 of them with two linked leader blocks, decided by the least id), indirect skip 25, undecided
3 192; 342 cases at slots with several leader blocks. Per row (all rounds, hand-built DAGs
included):

| Row | DAGs | direct commit | direct skip | indirect commit | indirect skip | undecided |
| --- | --- | --- | --- | --- | --- | --- |
| Mysticeti | 4 | 52 | 8 | 8 | 2 | 146 |
| Cordial Miners PS | 6 | 36 | 14 | 2 | 2 | 274 |
| Cordial Miners Async | 7 | 161 | 21 | 0 | 0 | 296 |
| Mahi-Mahi 4 | 14 | 207 | 72 | 2 | 2 | 345 |
| Mahi-Mahi 5 | 9 | 165 | 26 | 2 | 2 | 331 |
| Blue Bottle PS | 7 | 35 | 2 | 8 (2 ties) | 2 | 143 |
| Blue Bottle Async | 8 | 116 | 13 | 0 | 0 | 179 |
| Orcaella | 4 | 7 | 3 | 8 | 2 | 110 |
| Orcaella Async | 8 | 103 | 14 | 5 | 0 | 175 |
| Nemo-Nemo | 4 | 18 | 4 | 2 | 4 | 144 |
| Nemo-Nemo Async | 8 | 131 | 11 | 0 | 2 | 222 |
| Hybrid Mysticeti | 7 | 36 | 38 | 2 | 6 | 390 |
| Hybrid Mahi-Mahi 4 | 7 | 108 | 22 | 0 | 1 | 243 |
| Hybrid Mahi-Mahi 5 | 6 | 141 | 19 | 0 | 0 | 194 |

Agreement across views: no slot of any DAG has two different verdicts among its views, on either
side (`agree_check.py`). The header of the lean-dag harness also checks, in Lean, that
`Sufficiency.coveredAgree` applies at `P = ValidAt q Clause.none` (`Mechanised` by instance,
`Quorate q` by `Validity.Quorate.of_validAt`).

**The `Covered` assumption, on a grid.** lean-dag's `Params.Covered n f q` and Support's
`coveredProp`, which the kernel checks to be the model's `tolerates_covered` (`assumptionsOf` uses
it as that assumption), agree at all 1 166 400 points of `W ∈ 0..5`, `voteIsCert`, `n ∈ 1..5`,
`f ∈ 0..2`, `q ∈ 0..5`, `commit, skip, cert ∈ 0..5`, `link ∈ 0..4` (88 374 covered).

### Mutation checks

**Veil-only mutants** (the Veil side mutated, compared with the unmutated lean-dag output):

| Mutant (Support) | DAGs | mismatching fields | verdict mismatches |
| --- | --- | --- | --- |
| `voteOffset` ignoring buffer rounds (`max 1 (W − 2)` → `1`) | r2 chunk 06 (Mahi-Mahi 4/5) | 45 (params 3, blamers 40, direct skip 2) | 2 |
| same | bw (4 buffer witnesses) | 52 (params 4, blamers 32, direct skip 16) | 12 |
| `voteIsCert` branch of `IsCert` swapped | r2 chunk 00 | 122 (certificates 52, direct commit 18, links 26, least 26) | 24 |
| `Least` dropped (every linked leader block committed) | tie witness | 4 (least) | 2 |
| `link` lowered by one | r2 chunk 00 | 140 (links 70, least 70) | 4 |

**Hypothesis mutants** (an inequality of `Covered` violated, the same parameters on both sides),
on the Blue Bottle witnesses (`n = 6`, `f = 1`, `q = 5`):

- `link` 3 → 2 (`commit + link = n + f`): one view commits the slot-0 leader block 1 directly, a
  second commits block 0 through the anchor (it is the least of the two linked blocks): both sides
  show two different verdicts for the slot (`agree_check.py`; the Veil side's full view is
  multi-valued, lean-dag's loop reports one of its verdicts).
- `skip` 5 → 4 (`skip + link = n + f`): one view skips slot 0 directly, another commits it through
  the anchor: both sides show the disagreement.
- Both mutated rows fail `Covered` on both sides, and `¬ coveredProp …` is proved by `decide`, so
  neither is an instance of the model. The unmutated rows on the same DAGs agree.

### Configuration counts

`reference/count_configs.py` enumerates lean-dag's configurations directly (records at
`ValidAt q Clause.none` with `complete` and `no_equivocation`, and per observer a reference-closed
subset). Its counts equal the closing searches' state counts:

| Instance | configurations = states |
| --- | --- |
| `n = 2`, `q = 2`, rounds 0..3, 2 observers (`mystN2`, `bbN2`, `mahiN2`) | 763 |
| `n = 3`, `q = 2`, rounds 0..1, 2 observers (`nemoN3`) | 30 599 |
| `n = 4`, `f = 1`, `byz = {3}`, `q = 3`, round 0, 2 observers (`mystN4R0`) | 625 |

### Finite instances

| Instance (Support) | row, n, f, c, q | rounds, slots | states | closes | decisions (scratch witness property) |
| --- | --- | --- | --- | --- | --- |
| `nemoN3Theory` (instance.toml, Validate.check.lean) | Nemo-Nemo, 3, 0, 1, 2 | 0..1, 2 leaders/round, 4 slots | 30 599 | yes | a commit and a skip in one state (depth 10) |
| `mystN2Theory` | Mysticeti, 2, 0, 0, 2 | 0..3, 2 leaders/round, 8 slots | 763 | yes | commits |
| `bbN2Theory` | Blue Bottle, 2, 0, 0, 2 | as above | 763 | yes | commits |
| `mahiN2Theory` | Mahi-Mahi `W = 4`, 2, 0, 0, 2 | as above | 763 | yes | commits |
| `mystN4R0Theory` | Mysticeti, 4, 1 (`byz = {3}`), 0, 3 | 0, 1 slot | 625 | yes | none (every action fires) |
| `hybN3Theory` | Hybrid Mysticeti, 3, 0, 1, 2 | 0..2, 3 slots | 170 946 to depth 9 | no (12 min) | — |
| `mystN4R2Theory` | Mysticeti, 4, 1 (`byz = {3}`), 0, 3; 2 payloads | 0..2, 3 slots | 349 335 to depth 6 | no (12 min) | — |
| `byzN2Theory` | Mysticeti's thresholds at `n = 2` (commit, skip, cert 2), 2, 1 (`byz = {1}`), 0, 2; 2 payloads | 0..2, 3 slots | 324 329 to depth 8 | no (12 min) | — |

All searches above ran on the final model; Support differed at most by instances added later (`byzN2`), and `nemoN3`, `mystN2` and `bbN2` were rerun on the final files. The witness properties ("some view commits", "a commit and a skip are reachable") were run on
scratch copies of the model outside the package; each search found a state violating them. The
shipped instance is `nemoN3`: it closes, it has `c > 0`, a vote that is its certificate, two leaders
per round and references from exactly `q < n` creators, and slots are committed and skipped. It
has no validator outside the honest set (`f = 0`), so `CreateByzantine` never fires there.
Equivocation and Byzantine blocks are covered by `mystN4R0` (closing, nothing decided),
`mystN4R2` and `byzN2` (bounded) and the differential test. No closing instance has buffer rounds and an
indirect decision; the differential test covers them.

### Standard checks

- `inveil validate-protocol benchmark/bft/dugong_decider/inference.json` on `nemoN3`: **no
  violation, search closes (30 599 states, depth 18), no Lean error**, one dead action,
  `CreateByzantine` (`f = 0`); `CreateCorrect` 43 095 and `AddToView` 100 320 transitions. Exit
  code 1, for the dead action.
- `inveil check-invariants benchmark/bft/dugong_decider/inference.json concrete`, with no invariant:
  12 obligations, 6 proven, 6 unknown, 0 failed; no hypothesis dropped by the SMT translation.
- `inveil run-model … --cfg instance.toml --mode bfs`: no violation, closes, 30 599 states.
- `scripts/select-tests --unit --run`: unit tests, mypy and ruff pass.

### Open problems

- No closing finite instance has a validator outside the honest set together with decisions.
  `Covered` admits small committees (`n = 2`, `f = 1`, `q = 2` at commit, skip and certificate
  thresholds 2), but at `q = n` with one payload a validator outside the honest set cannot create
  two distinct blocks of a round (its references must hold every creator's block), and with two
  payloads the search does not close (`byzN2`). The differential test is the evidence there.
- No closing instance has buffer rounds and an indirect decision; the differential test covers
  them (hand-built DAGs).
- Routes the differential test did not reach: indirect commits and skips for Cordial Miners Async,
  Blue Bottle Async and Hybrid Mahi-Mahi 5, indirect commits for Hybrid Mahi-Mahi 4 and Nemo-Nemo
  Async, indirect skips for Orcaella Async. The required rows (Mysticeti, Cordial Miners PS, Blue
  Bottle PS, Orcaella, Nemo-Nemo, Hybrid Mysticeti, Mahi-Mahi 4 and 5) reach all four routes.
- lean-dag's `leastSel` was run on 1 074 cases only (it recomputes a history per vote, which made
  the deep rows too slow); the depth-first vote, Support's instance rule, ran on all cases.
- A Lean proof linking the package to lean-dag's definitions was not attempted.
- Content-determined block ids identify blocks lean-dag would keep apart when they agree on payload
  as well; a finite instance covers payload-only equivocation up to `|payload|` copies.
