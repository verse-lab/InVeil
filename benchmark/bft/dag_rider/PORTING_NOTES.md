# DAG-Rider → Veil

## Status

`DagRider.lean` ports every disjunct of `DAGRiderSpecification.tla`'s `Next`: `ProposeTn`,
`NextRoundTn`, `ReceiveVertexTn`, `AddVertexTn`, `ProcessFailureTn` and `FaultyBcastTn`, with the
source's parameters (`p`, `q`, `r`, `b`; `v` is chosen, see "Actions"). The leader-consensus steps
the spec calls through `LeaderConsensus!` (`UpdateWaveTn`, `UpdateDecidedWaveTn`, its
`ProcessFailureTn`, `Init`) are inlined in the three actions that call them. The goals are the
conjuncts of the source's `Safety`: `DagConsistency`, `LeaderConsistency` and
`LeaderMonotonicity`. The package holds no invariant, lemma or hint.

The model follows a repaired copy of the source, with three repairs ("Repairs of the source").
Without the third, no correct process can ever commit a wave leader, so the two leader goals
would hold only vacuously.

**Gap: Veil never takes `FaultyBcastTn`.** Its choice of any `v \in VertexSet` has no finite
candidate source that Veil's compiled search can use ("Veil execution"), so Support gives it none.
Faulty processes still fail, receive and add in Veil's searches. Faulty broadcasts are covered by
TLC only: they fire there, the full faulty instance is checked to depth 2, and the mutation check
runs on TLC.

## Source

`reference/DAGRiderSpecification.tla`, `reference/GPCOrderingSpecification.tla` and
`reference/LICENSE`, verbatim from pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
at `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d` (BSD-3-Clause), and `reference/SequenceOps.tla`,
verbatim from tlaplus/tlapm (`IsPrefix`). See [reference/SOURCE.md](reference/SOURCE.md). Upstream
has no TLC model.

Invariant-like helpers of the source that the port leaves out: `StateType` and the per-variable
type operators (`BlocksToProposeType`, `BroadcastNetworkType`, `BroadcastRecordType`, `BufferType`,
`DagType`, `RoundType`, `FaultyType`, and the leader-consensus module's `CommitWithRefType`,
`DecidedWaveType`, `LeaderReachabilityType`, `LeaderSeqType`, `FaultyType`, `StateType`), and the
leader-consensus module's `Monotonicity` and `Consistency`. Their content is not in the package; the
Veil sorts give the variables their types.

## Repairs of the source

The literal source cannot be run, and as written its leader goals are vacuous. The model and every
TLC run except the evidence for the third repair use `reference/tlc/DAGRiderSpecification.tla`, the
source with exactly these edits:

```diff
247c247
<    INSTANCE GPCOrderingProofs 
---
>    INSTANCE GPCOrderingSpecification 
378c378
<    /\ p \notin faulty => Cardinality(v.edges) > 2*f
---
>    /\ p \notin faulty => Cardinality(v.strongedges) > 2*f
401c401
<    /\ p \notin faulty => v.edges \in InAddedVertex(p, v.round -1)
---
>    /\ p \notin faulty => v.strongedges \subseteq InAddedVertex(p, v.round -1)
449c449
<       \E q \in ProcessorSet\{p}: 
---
>       \E q \in ProcessorSet: 
```

1. **The leader-consensus module (l. 247).** `LeaderConsensus == INSTANCE GPCOrderingProofs WITH …`.
   `GPCOrderingProofs` is not in `reference/`, and the port does not read it. The maintainer's
   decision reads the instance as `INSTANCE GPCOrderingSpecification`, the leader-consensus module
   in `reference/`, which defines what DAG-Rider uses through `LeaderConsensus!`: `Init`, `vars`,
   `ProcessFailureTn`, `UpdateWaveTn`, `UpdateDecidedWaveTn`, and `IsPrefix` through `SequenceOps`.
2. **`v.edges` (l. 378, 401).** A vertex has no `edges` field: it is a record `[round, source,
   block, strongedges, weakedges]`. Line 401 also tests a set for membership in a set of vertices
   (`\in`). Read as `v.strongedges`, and l. 401's `\in` as `\subseteq`:
   - The protocol's rule is 2f+1 strong edges, to the previous round.
   - `CreateVertex` (l. 336-337) sets `strongedges |-> InAddedVertex(p, r-1)` and `weakedges |->
     NoPathVertices(p, r-1)`, which by its definition holds no round-(r-1) vertex (each one is in
     `InAddedVertex(p, r-1)` and has a path to itself), while `InAddedVertex(p, v.round - 1)`
     holds only round-(r-1) vertices. Reading `v.edges` as `strongedges \cup weakedges` would make
     l. 401 reject a vertex `CreateVertex` builds with weak edges.

   This is a repair, not a free choice. The literal text cannot be executed: TLC stops with an
   error on the first `ReceiveVertexTn` by a correct process (a record has no field `edges`). So
   the upstream spec was never model-checked as written. TLAPS reads `v.edges` as an unspecified
   value, so upstream's proof does not depend on these two guards.
3. **The receive quantifier (l. 449).** `Next` quantifies `\E q \in ProcessorSet\{p}`, and `q` is
   used only by `ReceiveVertexTn(p, q, r, v)`: a process never receives, so never adds, its own
   vertex. DAG-Rider's reliable broadcast delivers a vertex to every process, the sender included,
   and a correct process's next vertex references its own previous one through the strong edges
   of others. As written, **no correct process can commit a wave leader on any instance TLC can
   check**, so `LeaderConsistency` and `LeaderMonotonicity` hold only vacuously:
   - **The mechanism.** A correct vertex of `s` at round r has strong edges `InAddedVertex(s,
     r-1)`, none of source `s` (`s` never added its own). A correct `p` adds `v` only if
     `v.strongedges \subseteq InAddedVertex(p, v.round - 1)`, so only if `v` cites no vertex of `p`.
   - **f = 0 (N ≤ 3): no strong path of length 2 or more inside a correct process's DAG.** On a
     strong path x → y → z in c's DAG, z's source differs from y's (y's edges), from x's (x's
     source added y, so it holds y's edges) and from c (c added y). With N = 3 no source is left.
     A commit needs a strong path of length 3, from a round-4 vertex to the round-1 leader.
     - N = 2, NumWaves = 2, at most one pending proposal per process: TLC's search closes at 120
       distinct states (depth 17), and no process decides (`MC_defect_n2w2b1`).
     - N = 3, NumWaves = 2: `MC_defect_trace` follows the best schedule without own delivery (p2
       and p3 add each other's vertices, p1 adds both; p1 would decide at step 58). It has no
       successor after step 20, `A(p2, p3, 2)`: p3's round-2 vertex cites p2's round-1 vertex,
       which p2 never received. A 30-minute random simulation of `MC_defect_n3w2b1` (3.9 M states)
       found no commit.
   - **f ≥ 1: no correct process reaches round 4, so `ReadyWave` never runs** (a counting
     argument, not run on TLC). Write T_q for the sources of q's round-(r-1) vertices when q moves
     on: at least 2f+1 of the N-1 others. A correct p adds q's round-r vertex only if p ∉ T_q, so
     at most N-1-(2f+1) processes can add each q's vertex. With A_r the processes that reach round
     r, |A_{r+1}| (2f+1) ≤ |A_r| (N-2f-2). For N = 4 the right side is 0, so no correct process
     passes round 2 (a faulty process adds at most one vertex per round to p's DAG, still fewer
     than 3). For N = 6 the bound goes 6 → 4 → 2 < 3, and every N from 3f+1 to 3f+3 stops before
     round 4 the same way. Faulty vertices, one per faulty source and round, could lift this only
     for N far beyond TLC.

   The repair drops `\{p}`. Whenever N ≥ 2 the other disjuncts are unchanged, since some q ≠ p
   exists. The source's ASSUMEs allow N = 1 (`NumProcessors \in Nat\{0}`): then the source's `Next`
   is empty (no q ≠ p), and the repaired one is not. With the repair a correct process commits:
   see "Commit witness". The evidence runs above use
   `reference/tlc/DAGRiderSpecification.receive-defect.tla`, the source with the first two repairs
   only (three of the four edits), and the harness with `MCOwnDelivery = FALSE`.

## Constants and assumptions

| Source | Veil |
| --- | --- |
| `CONSTANT NumProcessors`, `ProcessorSet == 1..NumProcessors` | `NumProcessors : Int`; the sort `proc` is `ProcessorSet`, `AllProcs : procSet` the set of all, with `AllProcs_all` and `AllProcs_card` (NumProcessors members). |
| `f == (NumProcessors-1) \div 3` | `f : Int` with `f_def`: `3f+1 ≤ N ≤ 3f+3` (the two bounds that define the floor division). |
| `CONSTANT NumWaves`, `WaveSet == 1..NumWaves`, `RoundSet == 0..(4*NumWaves)` | The sorts `wave` and `rnd` with injective `wv`, `rv` onto `1..NumWaves` and `0..4*NumWaves` (`*_range`, `*_onto`, `*_injective`). `leaderRound w` is the round `4*w-3` (`leaderRound_def`). |
| `CONSTANT BlockSet` | The relation `BlockSet` on the sort `block`. The strings `"Nil"` and `"Empty"` that the source stores in a vertex's block field are the blocks `NilBlock ≠ EmptyBlock`. |
| `CONSTANT ChooseLeader(_)` | The uninterpreted function `ChooseLeader : wave → proc`. |
| `ASSUME NumProcessorAsm == NumProcessors \in Nat\{0}` | `NumProcessorAsm`: `1 ≤ NumProcessors`. |
| `ASSUME ProcSetAsm == "History" \notin ProcessorSet` | Not an assumption: `broadcastNetwork["History"]` is its own state field `history`, so no process can be `"History"`. |
| `ASSUME NumWaveAsm == NumWaves \in Nat\{0}` | `NumWaveAsm`: `1 ≤ NumWaves`. |
| (none: added) | `Nil_notin_BlockSet`: `¬ BlockSet NilBlock`, i.e. `"Nil" \notin BlockSet`. Not in the source; see "Added assumption". |

The leader-consensus module's own constants are instantiated with DAG-Rider's (`NumProcessors`,
`NumWaves`, the same `ProcessorSet` and `WaveSet`), and its ASSUMEs are the same two.

The remaining assumptions are laws of the encoding: the finite-set laws of `procSet`
(`procSet_*`), the sequence laws of `bseq` and `wseq` (`bseq_*`, `wseq_*`), and the vertex laws
below. Sets of vertices are Veil's `TSet` with `TLA.LawfulTSet`, whose own fields state their laws.
Every encoding law is proved in `Support.lean` for every instance that `theoryOf` builds, for all
sizes (`Witness`), and checked for the three configured theories (`n4w1b1Assumptions`,
`n3w1b1Assumptions`, `n2w2b1Assumptions`). Beyond the source's ASSUMEs and these laws the model
adds one assumption, `Nil_notin_BlockSet` (next section), also checked for the three theories.

## Added assumption: `"Nil" \notin BlockSet`

The source does not state it: no ASSUME constrains `BlockSet`. The excluded value is the source's
own sentinel: `NilVertex(p, r)` (l. 123) stores the string `"Nil"` as its block to mark an empty
DAG slot, and `InitDag` fills every slot of round 1 and above with one.

Upstream's proof of `DagConsistency` relies on the unproved lemma `NilVertexNotInVertexSetPlt` of
`DAGRiderProofs.tla`, which is equivalent to this assumption.

Without it `DagConsistency` is false. If `"Nil" \in BlockSet`, every `NilVertex(o, r)` with `r ≥ 1`
is in `VertexSet` (it has a round, a source, a block in `BlockSet` and empty edge sets), so
`DagConsistency`'s `\in VertexSet` test no longer tells an empty slot from a vertex. With N = 2
(f = 0) and p1 not the wave-1 leader: `ProposeTn(p1, b1)`, `NextRoundTn(p1)`,
`ReceiveVertexTn(p1, p1, 1, v)`, `AddVertexTn(p1, v)`. Now `dag[p1][1][p1]` is p1's vertex and
`dag[p2][1][p1]` is `NilVertex(p1, 1)`: both in `VertexSet`, and different. (The same empty slots
also count in `InAddedVertex`.)

TLC confirms it on the repaired spec: `MC_nil_n2w1b1` (N = 2, one wave, `BlockSet = {b1, "Nil"}`,
`MCNilExcluded = FALSE`) violates `DagConsistency` with exactly this 5-state trace (120 distinct
states). On the copy without the receive repair (`MCOwnDelivery = FALSE`), p2 adds p1's vertex
instead, and `DagConsistency` is violated by a 7-state trace. In the harness the assumption is
`ASSUME NilNotInBlockSetAsm == MCNilExcluded => "Nil" \notin BlockSet`; every other cfg sets
`MCNilExcluded = TRUE`, and TLC rejects `MC_nil_n2w1b1` with `MCNilExcluded = TRUE` at the ASSUME.
On the SMT side it is the fact `Added` of `reference/smt/DagRiderSmt.tla` (`smt.toml`'s `facts`).
The executable instances already exclude `"Nil"` from `BlockSet` (it is the block `nb`, and
`BlockSet` is `0..nb-1`), so the assumption changes no state count.

## Data encoding

### Vertices

A vertex is a record `[round, source, block, strongedges, weakedges]` whose edges are sets of
vertices, so a vertex is its own causal history, and two vertices with the same fields are the same
vertex. The port keeps this:

- **The sort `vertex`** with a constructor `mkV : rnd → proc → block → vset → vset → vertex` and
  the field reads `vRound`, `vSource`, `vBlock`, `vStrong`, `vWeak`.
- **`vertex_eta`**: every vertex is `mkV` of its fields, so a vertex is determined by its content.
- **`vertex_fields`**: for edges at rounds below `r`, the reads of `mkV r p b s w` return its
  arguments. Every record the source builds has this shape (`ZeroRoundVertex`, `NilVertex`, and
  `CreateVertex`, whose edges are at rounds `r-1` and below); `UntilRoundVertex(r)` puts
  `UntilRoundVertex(r-1)` vertices in the edges of round-r records.
- **`vertex_edges_lower`**: an edge of `v` has a lower round than `v`.

The sort holds exactly these well-founded records. In Support it is the "ladder" `V n b k`: level 0
holds the round-0 records (source, block, no edges), and level `k+1` adds the records of round
`k+1`, whose edges are strictly sorted lists (`OrdList`) of level-`k` vertices. `Vx n nb nw` is
level `4*nw`. `eta`, `fields` and `edges_lower` are proved by induction on the level; sorted lists
make equal sets equal values.

`ZeroRoundVertex(p)` is `mkV r0 p EmptyBlock ∅ ∅` and `NilVertex(p, r)` is `mkV r p NilBlock ∅ ∅`,
used directly in `after_init` and `AddVertexTn`.

### The recursive operators

`UntilRoundVertex`/`VertexSet`, `Path` and `StrongPath` are `RECURSIVE`. They depend on vertex
values only, not on the state, so each is an immutable relation on `vertex` with its source
definition, unfolded once, as a law:

- **`VertexSet_def`**: `v` is in `VertexSet` iff it is a round-0 vertex with block `"Empty"` and no
  edges, or it has a round of at least 1, a block in `BlockSet` and all its edges in `VertexSet`.
  This is `UntilRoundVertex(4*NumWaves)` unfolded: an edge of a round-r vertex has a lower round,
  so it is in `UntilRoundVertex(r-1)` iff it is in `VertexSet`, and the round-0 records of
  `ZeroRoundVertexSet` have any process as source.
- **`Path_def`**, **`StrongPath_def`**: the source's definitions, with `IF … THEN … ELSE` as a
  disjunction.

Unfolded once, each law determines the relation on well-founded vertices, by induction on the
round. Support computes each relation by recursion on the round (`fix` over `vsStep`, `pathStep`,
`strongPathStep`) and proves the law (`fix_eq`, with each step local: it reads its argument only on
edges).

### State

| Source variable | Veil |
| --- | --- |
| `blocksToPropose[p] \in Seq(BlockSet)` | `blocksToPropose : proc → bseq` (`TLA.TSeq`). |
| `broadcastNetwork[p]`, a set of `[sender, inRound, vertex]` | `net p q r : vset`: the vertices `v` with `[sender \|-> q, inRound \|-> r, vertex \|-> v] \in broadcastNetwork[p]`. |
| `broadcastNetwork["History"]` | `history q r : vset`, in the same way. |
| `broadcastRecord[p][r]` | `broadcastRecord : proc → rnd → Bool`. |
| `buffer[p]` | `buffer : proc → vset`. |
| `dag[p][r][q]` | `dag : proc → rnd → proc → vertex`. |
| `round[p]` | `round : proc → rnd`. |
| `faulty` | `faulty : procSet`. |
| `commitWithRef[p][w] \in Seq(WaveSet)` | `commitWithRef : proc → wave → wseq`. |
| `decidedWave[p]` | `decidedWave : proc → Int`. |
| `leaderReachablity[p][w] = [exists, edges]` | `lrExists p w : Bool`, `lrEdges p w x : Bool` (x ∈ edges). |
| `leaderSeq[p] = [current, last]` | `lsCurrent p`, `lsLast p : wseq`. |
| the instance's `faulty` | `faultyLC : procSet`. |

A message record is its three fields, so the set of messages for `p` is the three-argument `net p`.

### Operators

- `InAddedVertex(p, r)`, `UntilAddedVertex(p, r)`, `NoPathVertices(p, r)` and
  `ReachableWaveLeaders(p, v)` are ghost relations with the source's comprehension as the body.
  Where the model needs the set as a value (`CreateVertex`'s edges, the `2f+1` counts), it chooses
  a `vset` whose members are exactly the comprehension (`let ia : vset :| ∀ x, x ∈ ia ↔ …`).
- `WaveLeader(p, w) == dag[p][4*w-3][ChooseLeader(w)]` is `dag p (leaderRound w) (ChooseLeader w)`.
- `max(E)`, in `UpdateWaveTn`, is a choice of the wave of `E` with the greatest value; it is called
  only with `E` nonempty.
- `IsPrefix(s, t) == \E u \in Seq(Range(t)) : t = s \o u` (`SequenceOps`) is `IsPrefix s t`:
  `Len(s) ≤ Len(t)` and `s[i] = t[i]` for `i` in `1..Len(s)`. Equivalent: given such a `u`, `t`
  starts with `s`; conversely `u = SubSeq(t, Len(s)+1, Len(t))` has its range in `Range(t)`.
- `Cardinality(S) > 2*f` is `TSet.count S > 2 * f` on the chosen `vset`.
- `\E Q \in SUBSET(InAddedVertex(p, 4*w)) : …` (`ReadyWave`) is `∃ Q : vset, (∀ u ∈ Q, u ∈ ia) ∧ …`.

## Actions

`Next == \E p, r, v, b : \E q : \/ ProposeTn(p, b) \/ …` (with the repair, `q` ranges over
`ProcessorSet`). Each disjunct becomes one action with the parameters it reads; the quantifiers it
does not read are guards that some value exists:

- `\E b \in BlockSet` guards every disjunct: `NextDomain p` is `∃ b, BlockSet b` in every action.
- `\E q \in ProcessorSet` is satisfied by `p` itself (in the source, `ProcessorSet\{p}`, it guarded
  every disjunct with N ≥ 2).
- `RoundSet` and `VertexSet` are never empty (round 0, and the zero-round vertex of `p`).

`v` is not an action parameter: it is chosen with `let v :| …` from where the action's first
conjunct requires it to be (`net p q r` in `ReceiveVertexTn`, `buffer p` in `AddVertexTn`), and
`require VertexSet v` restores `v \in VertexSet` from `Next`. `FaultyBcastTn` chooses any
`v` with `VertexSet v`. The leader-consensus steps read the old state: `CreateVertex` and
`ReadyWave` read `dag`, which `NextRoundTn` does not change; `ReachableWaveLeaders(p, v)` reads the
old `dag`, which `AddVertexTn` writes last.

- **`ProposeTn(p, b)`**: appends `b`.
- **`NextRoundTn(p)`**: `InAddedVertex(p, r-1)` for `r = round[p]+1` and `InAddedVertex(p, 4*w)`
  for `4*w = round[p]` are both `InAddedVertex(p, round[p])`, the chosen `ia`. `Broadcast` is the
  `if ¬ broadcastRecord p r1` branch, adding the vertex to every `net Q p r1` and to `history p r1`.
  `ReadyWave`'s `THEN` branch inlines `UpdateDecidedWaveTn(p, w)`, whose `p \notin faulty =>` guard
  reads the instance's `faulty` (`faultyLC`).
- **`ReceiveVertexTn(p, q, r)`**: moves `v` from `net p q r` to `buffer p`, with the repaired 2f+1
  guard.
- **`AddVertexTn(p)`**: the repaired `\subseteq` guard is `∀ x ∈ vStrong v, ∃ k, rv k =
  rv (vRound v) - 1 ∧ InAddedVertex p k x` (for `v.round = 0`, `InAddedVertex(p, -1)` is empty, and
  no `rnd` is -1). `UpdateWaveTn(p, w, E)` is inlined with `E = ReachableWaveLeaders p v`;
  `<<w>>` is `Append(<<>>, w)`.
- **`ProcessFailureTn(p)`**: DAG-Rider's and the instance's guards and updates together (both
  sets grow by `p`).
- **`FaultyBcastTn(p, r)`**: `Broadcast(p, r, v)` for the chosen `v`.

For the executable model, the choices over sets of vertices carry implied conjuncts that bound
their members: a member of `InAddedVertex(p, r)` is `dag[p][r][q]` for some `q`, and a member of
`UntilAddedVertex(p, r)` is `dag[p][k][q]` for some `k`, `q`. These follow from the comprehension
(`dag p r (vSource v) = v`), so the chosen sets are the same.

## Properties

The three conjuncts of `Safety`, as written, with `LeaderConsensus!IsPrefix` as `IsPrefix`:

- `DagConsistency`: for correct `p`, `q`, a round `r ≠ 0` and any `o`, if `dag[p][r][o]` and
  `dag[q][r][o]` are both in `VertexSet` then they are equal.
- `LeaderConsistency`: for `p`, `q` not in `faultyLC` with `decidedWave[p] ≤ decidedWave[q]`,
  `leaderSeq[p].current` is a prefix of `leaderSeq[q].current`.
- `LeaderMonotonicity`: for `p` not in `faultyLC`, `leaderSeq[p].last` is a prefix of
  `leaderSeq[p].current`.

## Veil execution

Veil extracts executable choices over the abstract sorts, so every executable instance in Support
is generic over the set type (`[TSet α κ]`); only the index sorts `proc`, `rnd` and `wave` are
enumerated. No choice or quantifier over vertices enumerates the vertex sort:

- members of a stored set are visited through `TSet.toList` (`tsetMemberCandidates`, `tsetBall`);
- the sets `ia` and `np` of `NextRoundTn` are built from the DAG's vertices, the images of the
  index sorts (`imageSetCandidates`, `image2SetCandidates`, with their `Decidable` instances);
- `ReadyWave`'s `\E Q \in SUBSET(…)` ranges over `TSet.subsets ia` (`subsetCardDec`);
- `IsPrefix`'s `\A i` over an integer range (`intRangeBall`).

`FaultyBcastTn`'s `let v :| VertexSet v` is the one choice over the whole sort. The only finite
source for it is the enumeration of every vertex, which Veil's compiled search builds as a closed
term at startup; it is far too large (level 1 alone has `2^(2N)` edge sets per source and block,
level 2 a power set of those). So Support gives that choice an empty candidate list
(`noByzantineVertex`, a sound `PartialCandidates`): **Veil's searches never take `FaultyBcastTn`**,
and `validate-protocol` reports it as a dead action. The TLC runs compared with Veil leave it out as
well (`MCByzVertices <- MCNoByzVertices`).

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --smt-timeout 3`, tlapm `922c3a2`, this server.

- **TLAPS side.** `reference/smt/DagRiderNoRec.tla`: the repaired copy with the three `RECURSIVE`
  operators as constants and their definitions as ASSUMEs (`UntilRoundVertexDef`, `PathDef`,
  `StrongPathDef`; tlapm stops on `RECURSIVE`). `reference/smt/DagRiderSmt.tla` names the source's
  ASSUMEs (`SourceAssumes`), and adds the facts that the source does not state:
  - `Added`: `"Nil" \notin BlockSet`, the model's added assumption ("Added assumption");
  - `ConstantSorts`: `\A w \in WaveSet : ChooseLeader(w) \in ProcessorSet` (the source says so
    only in a comment on the constant; in Veil it is the sort of `ChooseLeader : wave → proc`) and
    `IsFiniteSet(BlockSet)` (in Veil, `block` is a finite sort);
  - `StateSorts`, the context: the sorts of the Veil state variables.
- **Actions.** Each disjunct of the repaired `Next` with its quantifiers, e.g.
  `\E p \in ProcessorSet : \E q \in ProcessorSet, r \in RoundSet, v \in VertexSet :
  (\E b \in BlockSet : TRUE) /\ ReceiveVertexTn(p, q, r, v)`.

| Model | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| `DagRider.lean` (vertex sets as `TSet`) | 4 / 21 (19.0 %) | 14 / 21 (66.7 %) | 47.6 pp (TLAPS ahead) |
| diagnostic, before the added assumption: the same model with vertex sets as `TLA.FinSet` | 18 / 21 (85.7 %) | 14 / 21 (66.7 %) | 19.0 pp (Veil ahead) |

All 21 goals (init and 6 actions × 3 properties) were mapped and translated, with no translation
error and no dropped hypothesis, in both runs.

- **The package's model.** The Veil goals it does not prove end in `TIME_LIMIT`. Before the added
  assumption the same comparison gave Veil 3 / 21 and TLAPS 14 / 21.
  The time-outs are the cost of Veil's `TSet` instance in the SMT
  queries, as the pbft port measured (0/63 with every record set a `TSet`). The vertex sets must be
  `TSet`s: the executable model visits their members, and `TLA.FinSet` has no `toList`.
- **The diagnostic** is the same model with `vset` a `TLA.FinSet` (not in the package). It measures
  the translation itself.

## TLC harness

`reference/tlc/MC_dagrider.tla` EXTENDS the repaired spec. TLC 2.19, `-workers 1`. Its overrides:

- **`ProcessorSet` are model values** (`ProcessorSet <- MCProcs` and
  `ProcessorSet <- [GPCOrderingSpecification]MCProcs`). TLC cannot evaluate `ASSUME ProcSetAsm`:
  `"History" \notin 1..N` compares a string with integers. The spec uses processes only by
  equality, so the renaming changes no count.
- **`MCNext` instead of `Next`.**
  - Each quantifier is moved into the disjunct that uses it, and `ReceiveVertexTn`'s `(q, r, v)`
    and `AddVertexTn`'s `v` range over the messages and the buffer that their first conjunct
    requires them to be in. `MCDomain(p)` is the remaining guard.
  - Before each action it conjoins the `UNCHANGED` of the leader-consensus variables that the
    action leaves unchanged in the branch it takes (`MCKeepNextRound`, `MCKeepAdd`; `MCReady(p)`
    is `ReadyWave`'s condition). The action implies this conjunct, so the conjunction is the
    action. It is needed because TLC cannot assign a variable through an instance's
    `UNCHANGED LeaderConsensus!vars`, only check it once assigned, and most actions assign the five
    leader-consensus variables only that way. Verified on a three-line repro on TLC 2.19 and
    2026.12.
  - `q` ranges over `MCSenders(p)`: `ProcessorSet` (`MCOwnDelivery = TRUE`, the repaired spec)
    or `ProcessorSet \ {p}` (`FALSE`, for the receive defect, with `DAGRiderSpecification.receive-defect.tla`).
- **`InAddedVertex` and `UntilAddedVertex`** range over the vertices of `dag[p]` instead of
  `VertexSet`. A member `v` of either has `dag[p][r][v.source] = v`, so it is one of them: the same
  sets, without enumerating `VertexSet`.
- **`LeaderConsistency` and `LeaderMonotonicity`** are checked as `MCLeaderConsistency` and
  `MCLeaderMonotonicity`, with `IsPrefix` as `Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s`
  (`MCIsPrefix`). `SequenceOps`' `\E u \in Seq(Range(t))` is the same relation over an infinite
  set. Overriding `IsPrefix` with `[SequenceOps]` instead makes TLC 2.19 lose the instance's
  variables.
- **`ChooseLeader`** is `MCChooseLeader`: wave 1's leader is `MCLeader1`, every later wave's
  `MCLeader2`.
- **The one restriction: faulty broadcasts.** `FaultyBcastTn`'s `v` ranges over `MCByzVertices`
  instead of `VertexSet`: round-1 vertices of any source, block `MCByzBlock`, no weak edges, and
  `2f` or `2f+1` strong edges to round-0 vertices, tagged with any round. This is a sample of
  faulty behaviour, not all of it. It cannot include equivocation: `Broadcast(p, r, v)` fires
  once per sender and round (`broadcastRecord`) and puts the same `v` in every process's network,
  and a correct receiver checks `v.source = q` and `v.round = r`, so a faulty sender delivers at
  most one vertex per round to correct processes. The sample offers several candidates per source,
  vertices that a correct receiver accepts (`2f+1` strong edges) and vertices it must reject (`2f`
  strong edges, for the mutation check). It leaves out weak edges, other edge counts, and vertices
  of round 2 or more. For the mutation check, `MCByzRejected` keeps only the `2f`-edge ones.
  `VertexSet` cannot be enumerated (round-2 vertices
  alone have the power set of round-1 vertices as edge sets). The runs compared with Veil do not
  use this restriction: they have no faulty broadcast at all.
- **The added assumption** is `ASSUME NilNotInBlockSetAsm == MCNilExcluded => "Nil" \notin
  BlockSet` ("Added assumption"); `MC_nil_n2w1b1` alone sets `MCNilExcluded = FALSE`.

The instances (`NumProcessors`, `NumWaves`, `BlockSet = {b1}` unless stated):

| cfg | N (f) | waves | leaders | other | used for |
| --- | --- | --- | --- | --- | --- |
| `MC_n3w1b1` | 3 (0) | 1 | p2 | | parity |
| `MC_n4w1b1_nobcast` | 4 (1) | 1 | p2 | `MCByzVertices <- MCNoByzVertices` | parity, the package profile |
| `MC_n2w2b1_free` | 2 (0) | 2 | p2, p1 | | the two-wave counts (TLC only) |
| `MC_n4w1b1` | 4 (1) | 1 | p2 | | faulty broadcasts |
| `MC_n4w1b1_bcast` | 4 (1) | 1 | p2 | witness `NoFaultyBcast` | faulty broadcasts fire |
| `MC_n4w1b1_mut` | 4 (1) | 1 | p2 | `CONSTRAINT NoProposals`, `MCByzVertices <- MCByzRejected` | mutation check |
| `MC_n2w2b1_commit` | 2 (0) | 2 | p2, p1 | `CONSTRAINT ProposalBound`, witness `NoCommit` | commit witness |
| `MC_n2w2b1` | 2 (0) | 2 | p2, p1 | `CONSTRAINT ProposalBound` | the goals past commits |
| `MC_commit_trace` (`MC_commit_trace.tla`) | 3 (0) | 2 | p2, p3 | fixed schedule, witness `NoCommit` | commit witness |
| `MC_defect_n2w2b1` | 2 (0) | 2 | p2, p1 | `MCOwnDelivery = FALSE`, `ProposalBound`, `NoCommit` | receive defect |
| `MC_defect_n3w2b1` | 3 (0) | 2 | p2, p3 | `MCOwnDelivery = FALSE`, `ProposalBound`, `NoCommit`, simulation | receive defect |
| `MC_defect_trace` (`MC_defect_trace.tla`) | 3 (0) | 2 | p2, p3 | `MCOwnDelivery = FALSE`, fixed schedule | receive defect |
| `MC_nil_n2w1b1` | 2 (0) | 1 | p2 | `BlockSet = {b1, "Nil"}`, `MCNilExcluded = FALSE` | the added assumption violated |

All check `DagConsistency`, `MCLeaderConsistency` and `MCLeaderMonotonicity`, with
`CHECK_DEADLOCK FALSE`. `NumWaves = 1` cannot commit: deciding wave `w` happens on the move from
round `4w` to `4w+1`, which needs `4w+1 \in RoundSet`. `ProposalBound` (at most one pending
proposal per process) bounds `ProposeTn`, which is otherwise always enabled.

## TLC and Veil

TLC 2.19, `-workers 1`. TLC counts come from `reference/tlc/levels.sh` (it bounds
`TLCGet("level")`), Veil counts from `validate-protocol`'s per-depth distinct states, on the package
profile (`n4w1b1Theory`, `maxDepth := 5`, which Veil's search explores through depth 6; compared
here through depth 5) and on a scratch copy naming `n3w1b1Theory`. Cumulative distinct states by
depth:

| Instance | Depth 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| `MC_n3w1b1` (f = 0), TLC | 1 | 4 | 13 | 41 | 116 | 293 |
| `n3w1b1Theory`, Veil | 1 | 4 | 13 | 41 | 116 | 293 |
| `MC_n4w1b1_nobcast` (f = 1), TLC | 1 | 9 | 39 | 147 | 528 | 1,741 |
| `n4w1b1Theory` (the package), Veil | 1 | 9 | 39 | 147 | 528 | 1,741 |

Identical at every depth, with no violation on either side. `validate-protocol` on the package after the added
assumption (5 min 6 s, under a 5 GB cap, 3.6 GB peak) reports no Lean error and one dead action,
`FaultyBcastTn` ("Veil execution"); action coverage `ProposeTn` 6,964, `ReceiveVertexTn` 4,587,
`ProcessFailureTn` 3,008, `NextRoundTn` 1,788, `AddVertexTn` 397 generated states, the same counts
and coverage as before the assumption. The `n3w1b1Theory` row is
from before the added assumption, which holds there (`BlockSet = {b1}`) and changes no count, as
the package re-run shows. On `n3w1b1Theory` `ProcessFailureTn` is dead too (f = 0). Before the
receive repair the counts were 1, 4, 13, 38, 95, 212 and 1, 9, 39, 143, 476, 1,420, also identical
on both sides.

**Gap: the validation profile does not reach a commit.** With one wave no process decides
(deciding wave `w` happens on the move out of round `4w`, which needs `4w+1 \in RoundSet`), so
`validate-protocol` never takes `ReadyWave`'s deciding branch and the leader goals hold there with
empty leader sequences. The two-wave instance (`n2w2b1Theory`, `MC_n2w2b1_free`) reaches a commit
on TLC (`MC_n2w2b1_commit`, depth 19), but its profile (rounds `Fin 9`, ladder level 8,
`maxDepth := 19`) does not
elaborate: `validate-protocol` stopped at the heartbeat limit before the search, once at
`transform` with the limit of 500000 it ran with, and once at `whnf` with
`set_option maxHeartbeats 2000000` (8 min, 5.45 GB peak under a 5 GB cap). TLC covers commits
("Commit witness"); TLC's counts for that instance, for a future Veil comparison:

| Instance | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `MC_n2w2b1_free`, TLC | 1 | 3 | 8 | 20 | 44 | 86 | 158 | 282 | 489 | 821 | 1,350 | 2,200 | 3,552 | 5,634 | 8,752 | 13,382 | 20,275 | 30,505 | 45,548 | 67,562 | 99,940 |

Faulty broadcasts, TLC only (`MC_n4w1b1`, with `MCByzVertices`): 1, 9, 679 distinct states through
depth 2, no violation; depth 3 did not finish in 25 minutes. `MC_n4w1b1_bcast`: the witness
`NoFaultyBcast` is violated at depth 2 (a faulty process broadcasts).

## Commit witness

On the repaired spec a correct process decides a wave, so `LeaderConsistency` and
`LeaderMonotonicity` are checked on states with nonempty leader sequences:

- **`MC_n2w2b1_commit`** (N = 2, two waves, `ProposalBound`), breadth-first: the witness `NoCommit`
  is violated at depth 19 (13,750 distinct states), with the goals holding in every state before.
- **`MC_commit_trace`** (N = 3, two waves): a fixed schedule of 98 steps in which every process
  proposes and moves on each round, then receives and adds every vertex of the round, its own
  included. At the last step p1 decides wave 1: `decidedWave[p1] = 1`,
  `leaderSeq[p1].current = <<1>>`. The goals hold in all 99 states.
- **`MC_n2w2b1`** (the commit instance without the witness): no goal violated through depth 33,
  2,739,978 distinct states, including states after commits (the search was stopped at 40 minutes,
  not closed).

The same runs on the copy without the receive repair find no commit ("Repairs of the source").

## Mutation check

The repaired 2f+1 guard of `ReceiveVertexTn` (`p \notin faulty => Cardinality(v.strongedges) > 2*f`)
deleted, in a scratch copy of the repaired spec (`~/bft-scratch/dag_rider/mutant/`). Instance
`MC_n4w1b1_mut`: `MC_n4w1b1` without proposals (`CONSTRAINT NoProposals`), so only failures,
faulty broadcasts, receives and adds happen, with faulty vertices of `2f` strong edges only
(`MCByzVertices <- MCByzRejected`). Cumulative distinct states by depth (`levels.sh n4w1b1_mut 3`,
`SPEC=` for the mutant):

| Spec | Depth 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| repaired | 1 | 5 | 389 | 14,597 |
| mutant | 1 | 5 | 389 | 14,669 |

The counts differ from depth 3: on the mutant, correct processes also receive the faulty vertices
that the guard turns away on the repaired spec. No goal is violated on either. The mutant is told
apart on TLC only: Veil's searches take no faulty broadcast.

## check-invariants

`inveil check-invariants benchmark/bft/dag_rider/inference.json concrete`, with no invariant, after the
added assumption: 28 obligations (including the 7 `doesNotThrow` goals), 23 proven, 5 unknown.
8 min 47 s.

## Reproduction

From the InVeil checkout:

```bash
. ~/.elan/env
PATH=$HOME/tla-tools/tlapm/bin:$PATH PYTHONPATH="$PWD/src:$PWD" .venv/bin/python \
  scripts/benchmark/tlaps_smt_compare.py benchmark/bft/dag_rider/DagRider.lean \
  benchmark/bft/dag_rider/smt.toml --jobs 2 --smt-timeout 3 --out /tmp/dag-rider-smt
./inveil validate-protocol benchmark/bft/dag_rider/inference.json --allow-partial --output /tmp/dag-rider-validation.json
./inveil check-invariants benchmark/bft/dag_rider/inference.json concrete
# TLC (tla2tools.jar, and tlapm's library for Functions.tla):
export TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=$HOME/tla-tools/tlapm/lib/tlapm/stdlib
cd benchmark/bft/dag_rider/reference/tlc
./levels.sh n4w1b1_nobcast 5                        # per-depth counts
./levels.sh n2w2b1_free 20                          # two waves, reaches a commit (TLC only)
./run.sh n2w2b1_commit                              # commit witness
./run.sh commit_trace MC_commit_trace
SPEC=$PWD/DAGRiderSpecification.receive-defect.tla ./run.sh defect_n2w2b1
SPEC=$PWD/DAGRiderSpecification.receive-defect.tla ./run.sh defect_trace MC_defect_trace
SPEC=$PWD/DAGRiderSpecification.receive-defect.tla ./run.sh defect_n3w2b1 MC_dagrider -simulate -depth 400
./run.sh nil_n2w1b1                                 # the added assumption violated: DagConsistency fails
./levels.sh n4w1b1_mut 3                            # mutation check (receive guard); SPEC=<mutant> for the mutant
```
