# Bullshark → Veil

## Status

`Bullshark.lean` ports every disjunct of `EventuallySyncBullSharkSpecifcation.tla`'s `Next`:
`ProposeTn`, `NextRoundTn`, `ReceiveVertexTn`, `AddVertexTn`, `ProcessFailureTn` and
`FaultyBcastTn`, with the source's parameters (`p`, `q`, `r`, `b`; `v` is chosen, see "Actions").
The leader-consensus steps the spec calls through `LeaderConsensus!` (`UpdateWaveTn`,
`UpdateDecidedWaveTn`, its `ProcessFailureTn`, `Init`) are inlined in the three actions that call
them. The goals are the conjuncts of the source's `Safety`: `DagConsistency`, `LeaderConsistency`
and `LeaderMonotonicity`. The package holds no invariant, lemma or hint.

The port reuses the DAG-Rider port's encoding, Support and TLC harness
(`../dag_rider/PORTING_NOTES.md`). "Differences from DAG-Rider" lists what changed.

The model follows a repaired copy of the source, with four repairs ("Repairs of the source"). Without
the third or the fourth, no correct process can ever commit a wave leader, so the two leader goals
would hold only vacuously.

**Gap: Veil never takes `FaultyBcastTn`.** As in the DAG-Rider port, its choice of any
`v \in VertexSet` has no finite candidate source that Veil's compiled search can use, so Support
gives it none (`noByzantineVertex`). Faulty processes still fail, receive and add in Veil's
searches. Faulty broadcasts are covered by TLC only: they fire there, and the full faulty instance
is checked to depth 2.

## Differences from DAG-Rider

| | DAG-Rider | Bullshark (eventually synchronous) |
| --- | --- | --- |
| Rounds per wave | 4: `RoundSet == 0..(4*NumWaves)`, `VertexSet == UntilRoundVertex(4*NumWaves)` | 2: `0..(2*NumWaves)`, `UntilRoundVertex(2*NumWaves)` |
| Leader vertex of wave `w` | `dag[p][4*w-3][ChooseLeader(w)]` | `dag[p][2*w-1][ChooseLeader(w)]` |
| When a process tries to decide | on the move out of round `4w` (`round[p] % 4 = 0`) | on the move out of round `2w` (`round[p] % 2 = 0`) |
| Commit rule | `ReadyWave(p, w)`: the leader is in `VertexSet` and some `Q \subseteq InAddedVertex(p, 4*w)` with more than `2f` members all reach it by strong paths | `TryCommiting(p, Q, w)` with `Q = InAddedVertex(p, round[p])`: more than `f` members of `Q` have the leader among their strong edges (one hop, no `VertexSet` test) |
| Adding a leader vertex (`UpdateWaveTn`) | `v.round % 4 = 1`, wave `(v.round \div 4)+1` | `v.round % 2 = 1`, wave `(v.round \div 2)+1` |
| `NextRoundTn`'s frame | the `IF` alone fixes the leader-consensus variables | the source also conjoins `UNCHANGED LeaderConsensus!vars` (l. 272), deleted by the fourth repair |
| Source defects | three repairs | the same three (at l. 182, 260/285/303, 347; `TryCommiting` also reads `u.edges`), and l. 272 |

Everything else is the same text: the vertex records, `Path`, `StrongPath`, `InAddedVertex`,
`UntilAddedVertex`, `NoPathVertices`, `CreateVertex`, `Broadcast`, `ReceiveVertexTn`,
`AddVertexTn`'s guards, `ProcessFailureTn`, `FaultyBcastTn`, `Init`, `Next` and the three goals,
and the same `GPCOrderingSpecification` instance.

In the model this changes `rv_range`, `rv_onto` (`0..2*NumWaves`), `leaderRound_def`
(`2*w-1`), `NextRoundTn` and the two constants of `AddVertexTn`. In Support, `Vx n nb nw` is ladder
level `2*nw` and rounds are `Fin (2*nw+1)`; `ReadyWave`'s subset instance (`subsetCardDec`) is gone,
since `TryCommiting`'s vote set is built from the DAG like `ia` (`imageSetCandidates`). The module
namespace is `BullExec`.

## Source

`reference/EventuallySyncBullSharkSpecifcation.tla`, `reference/GPCOrderingSpecification.tla` and
`reference/LICENSE`, verbatim from pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
at `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d` (BSD-3-Clause), and `reference/SequenceOps.tla`,
verbatim from tlaplus/tlapm (`IsPrefix`). See [reference/SOURCE.md](reference/SOURCE.md). Upstream
has no TLC model.

Invariant-like helpers of the source that the port leaves out: `StateType` and the per-variable
type operators (`BlocksToProposeType`, `BroadcastNetworkType`, `BroadcastRecordType`, `BufferType`,
`DagType`, `RoundType`, `FaultyType`, and the leader-consensus module's `CommitWithRefType`,
`DecidedWaveType`, `LeaderReachabilityType`, `LeaderSeqType`, `FaultyType`, `StateType`), the
lemma `NonEmptyWaves`, and the leader-consensus module's `Monotonicity` and `Consistency`. Their
content is not in the package; the Veil sorts give the variables their types.

## Repairs of the source

The literal source cannot be run, and as written its leader goals are vacuous. The model and every
TLC run except the evidence runs use `reference/tlc/EventuallySyncBullSharkSpecifcation.tla`, the
source with exactly these edits:

```diff
182c182
<    INSTANCE GPCOrderingProofs
---
>    INSTANCE GPCOrderingSpecification
260c260
<    IF Cardinality({u \in Q: WaveLeader(p, w) \in u.edges})> f
---
>    IF Cardinality({u \in Q: WaveLeader(p, w) \in u.strongedges})> f
272d271
<    /\ UNCHANGED LeaderConsensus!vars
285c284
<    /\ p \notin faulty => Cardinality(v.edges) > 2*f
---
>    /\ p \notin faulty => Cardinality(v.strongedges) > 2*f
303c302
<    /\ p \notin faulty => v.edges \in InAddedVertex(p, v.round -1)
---
>    /\ p \notin faulty => v.strongedges \subseteq InAddedVertex(p, v.round -1)
347c346
<       \E q \in ProcessorSet\{p}: 
---
>       \E q \in ProcessorSet: 
```

1. **The leader-consensus module (l. 182).** As in DAG-Rider: `INSTANCE GPCOrderingProofs` is read
   as `INSTANCE GPCOrderingSpecification`, as the maintainer's decision reads it. `GPCOrderingProofs`
   is not in `reference/`, and the port does not read it; `GPCOrderingSpecification` defines what
   the spec uses through `LeaderConsensus!`.
2. **`edges` (l. 260, 285, 303).** A vertex has no `edges` field: it is a record `[round, source,
   block, strongedges, weakedges]`. As in DAG-Rider, l. 285 and l. 303 are read as
   `v.strongedges`, and l. 303's `\in` as `\subseteq` (`CreateVertex` sets `strongedges |->
   InAddedVertex(p, r-1)` and weak edges from `NoPathVertices(p, r-1)`, which holds no round-(r-1)
   vertex). Bullshark's commit rule (l. 260) reads `u.edges` too, read as `u.strongedges`: a vote
   for the wave leader is a strong edge to it. This reading is not a no-op. The voters `Q =
   InAddedVertex(p, 2w)` can include faulty vertices, and a faulty vertex may be any `VertexSet`
   member: its weak edges may contain round-`(2w-1)` vertices, the leader among them. Reading
   `u.edges` as `u.strongedges \cup u.weakedges` would count such a vertex as a vote; the strong
   reading does not. The literal text cannot be executed: TLC stops with an error on the first
   `ReceiveVertexTn` by a correct process (a record has no field `edges`).
3. **The receive quantifier (l. 347).** The same defect as DAG-Rider's l. 449: `Next` quantifies
   `\E q \in ProcessorSet\{p}`, and `q` is used only by `ReceiveVertexTn(p, q, r, v)`, so a process
   never receives, so never adds, its own vertex. Because of that defect, a correct vertex of `s`
   at round r cites no vertex of `s` (its strong edges are `InAddedVertex(s, r-1)`), and the add
   guard `v.strongedges \subseteq InAddedVertex(p, v.round - 1)` then lets a correct `p` add `v`
   only if `v` cites no vertex of `p`, since `p`'s own vertices are never in its DAG. The add guard
   alone does not have this effect: with own delivery, `p`'s vertices are in `InAddedVertex`.
   Evidence on Bullshark:
   - **N = 2, NumWaves = 2**, at most one pending proposal per process (`MC_receive_n2w2b1`: the
     repaired spec with the harness's sender set `ProcessorSet \ {p}`, `MCOwnDelivery = FALSE`):
     TLC's search closes at 120 distinct states (depth 17), and `NoCommit` holds. A process's
     round-2 vertex cites the other process's round-1 vertex, never its own, and the other process
     never adds its own round-1 vertex, so it cannot add that round-2 vertex either. Neither
     process ever holds a round-2 vertex, so neither leaves round 2, where wave 1 is decided.
   - **f ≥ 1:** DAG-Rider's counting argument applies unchanged, since it uses only the receive and
     add guards and `NextRoundTn`'s `2f+1` count, which are the same text: with A_r the processes
     that reach round r, |A_{r+1}| (2f+1) ≤ |A_r| (N-2f-2), so for N = 4 no correct process passes
     round 2 (the earliest decision is on the move out of round 2, which needs 2f+1 = 3 added
     round-2 vertices). Not run on TLC.

   The repair drops `\{p}`. Whenever N ≥ 2 the other disjuncts are unchanged, since some q ≠ p
   exists. The source's ASSUMEs allow N = 1 (`NumProcessors \in Nat\{0}`): then the source's `Next`
   is empty (no q ≠ p), and the repaired one is not.
4. **`NextRoundTn`'s frame (l. 272).** `NextRoundTn` conjoins `UNCHANGED LeaderConsensus!vars`
   and then, in the same action, `IF round[p]>0 /\ (round[p] % 2) = 0 THEN TryCommiting(…) ELSE
   UNCHANGED LeaderConsensus!vars`. `TryCommiting`'s `THEN` branch is
   `LeaderConsensus!UpdateDecidedWaveTn(p, w)`, which sets `decidedWave[p]` to `w ≥ 1` and
   `leaderSeq[p]` to `[current |-> commitWithRef[p][w], last |-> leaderSeq[p].current]`. With
   l. 272 the conjunction holds only if those writes change nothing, and `decidedWave` starts at 0.
   So whenever more than `f` round-2w vertices vote for the leader, `NextRoundTn` is disabled: the
   process can never leave round 2w, and no correct process ever decides. DAG-Rider's
   `NextRoundTn` has no such conjunct. The deletion changes nothing else: the `IF` already leaves
   the five leader-consensus variables unchanged on every path but the decision. Evidence, on
   `reference/tlc/EventuallySyncBullSharkSpecifcation.commit-defect.tla` (every edit but this one;
   N = 2, NumWaves = 2, at most one pending proposal per process):
   - `MC_defect_n2w2b1_due`: a correct process reaches a state where `NextRoundTn`'s guards and
     `TryCommiting`'s condition hold (witness `NoCommitDue` violated) at depth 10 (343 distinct
     states). There `NextRoundTn` is disabled.
   - `MC_defect_n2w2b1`: no commit up to depth 35, where the search was when stopped (1,902,423 distinct states,
     20-minute cap, not closed); the goals hold.
   - With the line deleted (the repaired copy), `MC_n2w2b1_commit` reaches a commit at depth 11
     (530 distinct states): see "Commit witness".

## Constants and assumptions

As in DAG-Rider, with `RoundSet == 0..(2*NumWaves)` and the leader round `2*w-1`:

| Source | Veil |
| --- | --- |
| `CONSTANT NumProcessors`, `ProcessorSet == 1..NumProcessors` | `NumProcessors : Int`; the sort `proc` is `ProcessorSet`, `AllProcs : procSet` the set of all, with `AllProcs_all` and `AllProcs_card` (NumProcessors members). |
| `f == (NumProcessors-1) \div 3` | `f : Int` with `f_def`: `3f+1 ≤ N ≤ 3f+3` (the two bounds that define the floor division). |
| `CONSTANT NumWaves`, `WaveSet == 1..NumWaves`, `RoundSet == 0..(2*NumWaves)` | The sorts `wave` and `rnd` with injective `wv`, `rv` onto `1..NumWaves` and `0..2*NumWaves` (`*_range`, `*_onto`, `*_injective`). `leaderRound w` is the round `2*w-1` (`leaderRound_def`). |
| `CONSTANT BlockSet` | The relation `BlockSet` on the sort `block`. The strings `"Nil"` and `"Empty"` that the source stores in a vertex's block field are the blocks `NilBlock ≠ EmptyBlock`. |
| `CONSTANT ChooseLeader(_)` | The uninterpreted function `ChooseLeader : wave → proc`. |
| `ASSUME NumProcessorAsm == NumProcessors \in Nat\{0}` | `NumProcessorAsm`: `1 ≤ NumProcessors`. |
| `ASSUME ProcSetAsm == "History" \notin ProcessorSet` | Not an assumption: `broadcastNetwork["History"]` is its own state field `history`, so no process can be `"History"`. |
| `ASSUME NumWaveAsm == NumWaves \in Nat\{0}` | `NumWaveAsm`: `1 ≤ NumWaves`. |
| (none: added) | `Nil_notin_BlockSet`: `¬ BlockSet NilBlock`, i.e. `"Nil" \notin BlockSet`. Not in the source; see "Added assumption". |

The remaining assumptions are the encoding laws of the DAG-Rider port (`procSet_*`, `bseq_*`,
`wseq_*`, `vertex_fields`, `vertex_eta`, `vertex_edges_lower`, `VertexSet_def`, `Path_def`,
`StrongPath_def`); sets of vertices are Veil's `TSet` with `TLA.LawfulTSet`. Every encoding law is
proved in `Support.lean` for every instance that `theoryOf` builds (`Witness`), and checked for the
three configured theories (`n4w1b1Assumptions`, `n3w1b1Assumptions`, `n2w2b1Assumptions`). Beyond
the source's ASSUMEs and these laws the model adds one assumption, `Nil_notin_BlockSet` (next
section), also checked for the three theories.

## Added assumption: `"Nil" \notin BlockSet`

The same as in the DAG-Rider port. The source does not state it: no ASSUME constrains `BlockSet`.
The excluded value is the source's own sentinel: `NilVertex(p, r)` (l. 83) stores the string
`"Nil"` as its block to mark an empty DAG slot, and `InitDag` fills every slot of round 1 and above
with one.

Upstream's proof of `DagConsistency` relies on the unproved lemma `NilVertexNotInVertexSetPlt` of
`EventuallySyncBullSharkProofs.tla`, which is equivalent to this assumption.

Without it `DagConsistency` is false. If `"Nil" \in BlockSet`, every `NilVertex(o, r)` with `r ≥ 1`
is in `VertexSet` (empty edge sets, a block in `BlockSet`), so `DagConsistency`'s `\in VertexSet`
test no longer tells an empty slot from a vertex. With N = 2 (f = 0) and p1 not the wave-1 leader:
`ProposeTn(p1, b1)`, `NextRoundTn(p1)`, `ReceiveVertexTn(p1, p1, 1, v)`, `AddVertexTn(p1, v)`. Now
`dag[p1][1][p1]` is p1's vertex and `dag[p2][1][p1]` is `NilVertex(p1, 1)`: both in `VertexSet`,
and different. (The same empty slots also count in `InAddedVertex`, and so in `NextRoundTn`'s
quorum and `TryCommiting`'s `Q`.)

TLC confirms it on the repaired spec: `MC_nil_n2w1b1` (N = 2, one wave, `BlockSet = {b1, "Nil"}`,
`MCNilExcluded = FALSE`) violates `DagConsistency` with exactly this 5-state trace (120 distinct
states). With the source's sender set (`MCOwnDelivery = FALSE`), p2 adds p1's vertex instead, and
`DagConsistency` is violated by a 7-state trace. In the harness the assumption is
`ASSUME NilNotInBlockSetAsm == MCNilExcluded => "Nil" \notin BlockSet`; every other cfg sets
`MCNilExcluded = TRUE`, and TLC rejects `MC_nil_n2w1b1` with `MCNilExcluded = TRUE` at the ASSUME.
On the SMT side it is the fact `Added` of `reference/smt/BullsharkSmt.tla` (`smt.toml`'s `facts`).
The executable instances already exclude `"Nil"` from `BlockSet` (it is the block `nb`, and
`BlockSet` is `0..nb-1`), so the assumption changes no state count.

## Data encoding

The same as the DAG-Rider port ("Data encoding" in `../dag_rider/PORTING_NOTES.md`): the vertex
sort with `mkV` and its field reads, the ladder `V n b k` in Support (`Vx n nb nw` is level
`2*nw`), the three recursive operators as constants with their one-step unfoldings as laws, `net`
and `history` for `broadcastNetwork`, and the leader-consensus variables as `commitWithRef`,
`decidedWave`, `lrExists`/`lrEdges`, `lsCurrent`/`lsLast` and `faultyLC`. `IsPrefix` is
`Len(s) ≤ Len(t)` with equal entries on `1..Len(s)`; `WaveLeader(p, w)` is
`dag p (leaderRound w) (ChooseLeader w)`.

`TryCommiting(p, Q, w)`'s `Cardinality({u \in Q : WaveLeader(p, w) \in u.strongedges}) > f` is
`TSet.count votes > f`, with `votes` the chosen `vset` whose members are exactly that comprehension.

## Actions

As in DAG-Rider ("Actions" there): one action per disjunct of the repaired `Next`, with the
parameters it reads; `\E b \in BlockSet` is the guard `NextDomain p` in every action, `q` can be
`p`, and `RoundSet`, `VertexSet` are never empty. `v` is chosen from where the action's first
conjunct requires it to be (`net p q r`, `buffer p`), with `require VertexSet v`;
`FaultyBcastTn` chooses any `v` with `VertexSet v`.

- **`NextRoundTn(p)`**, without l. 272: `InAddedVertex(p, r-1)` for `r = round[p]+1` and
  `TryCommiting`'s `Q = InAddedVertex(p, round[p])` are the same chosen `ia`. On the move out of an
  even round `2w > 0`, `votes` is the set of members of `ia` with `WaveLeader(p, w)` among their
  strong edges; if it has more than `f` members, the action inlines `UpdateDecidedWaveTn(p, w)`
  (its `p \notin faulty =>` guard reads the instance's `faulty`, `faultyLC`). Otherwise the
  leader-consensus variables are unchanged. `round[p] \div 2` is a wave: `round[p] + 1 \in RoundSet`
  gives `round[p] ≤ 2*NumWaves - 1`. `CreateVertex` and `TryCommiting` read `dag`, which the action
  does not change.
- **`AddVertexTn(p)`**: on a round `2w-1` vertex whose source is `ChooseLeader(w)`, a correct `p`
  inlines `UpdateWaveTn(p, w, ReachableWaveLeaders(p, v))`.
- **`ProposeTn`, `ReceiveVertexTn`, `ProcessFailureTn`, `FaultyBcastTn`**: as in DAG-Rider.

## Properties

The three conjuncts of `Safety`, as written, with `LeaderConsensus!IsPrefix` as `IsPrefix`:
`DagConsistency`, `LeaderConsistency` and `LeaderMonotonicity` (the same text as DAG-Rider's).

## Veil execution

As in DAG-Rider: every executable instance in Support is generic over the set type; members of a
stored set are visited through `TSet.toList`; `ia`, `votes` and `np` are built from the DAG's
vertices (`imageSetCandidates`, `image2SetCandidates`); `IsPrefix`'s `\A i` ranges over an integer
range. `FaultyBcastTn`'s `let v :| VertexSet v` has no candidate (`noByzantineVertex`), so
**Veil's searches never take `FaultyBcastTn`**, and `validate-protocol` reports it as a dead
action (on the package profile, where f = 0, `ProcessFailureTn` is dead too: no process
fails). The TLC runs compared with Veil leave it out as well (`MCByzVertices <- MCNoByzVertices`).

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --smt-timeout 3`, this server; the same setup as the DAG-Rider port.

- **TLAPS side.** `reference/smt/BullsharkNoRec.tla`: the repaired copy with the three `RECURSIVE`
  operators as constants and their definitions as ASSUMEs (`UntilRoundVertexDef`, `PathDef`,
  `StrongPathDef`; tlapm stops on `RECURSIVE`). `reference/smt/BullsharkSmt.tla` names the source's
  ASSUMEs (`SourceAssumes`), and adds the facts that the source does not state:
  - `Added`: `"Nil" \notin BlockSet`, the model's added assumption ("Added assumption");
  - `ConstantSorts`: `\A w \in WaveSet : ChooseLeader(w) \in ProcessorSet` (the source says so
    only in a comment on the constant; in Veil it is the sort of `ChooseLeader : wave → proc`) and
    `IsFiniteSet(BlockSet)` (in Veil, `block` is a finite sort);
  - `StateSorts`, the context: the sorts of the Veil state variables.
- **Actions.** Each disjunct of the repaired `Next` with its quantifiers, as in DAG-Rider;
  `TryCommiting` is expanded in `NextRoundTn`.

| Model | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| `Bullshark.lean` (vertex sets as `TSet`) | 5 / 21 (23.8 %) | 14 / 21 (66.7 %) | 42.9 pp (TLAPS ahead) |
| diagnostic, before the added assumption: the same model with vertex sets as `TLA.FinSet` | 18 / 21 (85.7 %) | 14 / 21 (66.7 %) | 19.0 pp (Veil ahead) |

All 21 goals (init and 6 actions × 3 properties) were mapped and translated, with no translation
error and no dropped hypothesis, in both runs.

- **The package's model.** The Veil goals it does not prove end in `TIME_LIMIT`. Before the added
  assumption the same comparison gave Veil 1 / 21 and TLAPS 14 / 21.
  The time-outs are the cost of Veil's `TSet` instance in the SMT
  queries, as the pbft port measured (0/63 with every record set a `TSet`). The vertex sets must be
  `TSet`s: the executable model visits their members, and `TLA.FinSet` has no `toList`.
- **The diagnostic** is the same model with `vset` a `TLA.FinSet` (not in the package). It measures
  the translation itself.

## TLC harness

`reference/tlc/MC_bullshark.tla` EXTENDS the repaired spec; it is the DAG-Rider harness
(`../dag_rider/PORTING_NOTES.md`, "TLC harness") with Bullshark's constants. TLC 2.19,
`-workers 1`. The overrides are the same: processes as model values, `MCNext` (each quantifier
moved into its disjunct, `ReceiveVertexTn`'s and `AddVertexTn`'s parameters over the messages and
buffer they must be in, the `MCKeep…` frame conjuncts), `InAddedVertex` and `UntilAddedVertex`
over `dag[p]`, `MCIsPrefix`, `MCChooseLeader`, the sender set `MCSenders(p)`, and the one
restriction, faulty broadcasts over `MCByzVertices` (a sample of faulty behaviour: round-1
vertices with `2f` or `2f+1` strong edges to round-0 vertices, tagged with any round). As in
DAG-Rider, a faulty sender cannot equivocate: `Broadcast` fires once per sender and round and a
correct receiver checks the vertex's source and round, so at most one vertex per faulty sender and
round reaches correct processes. The added assumption is the harness's `ASSUME NilNotInBlockSetAsm`
("Added assumption").

What differs:

- **`MCKeepNextRound(p)`** does not restate the commit condition. It conjoins the `UNCHANGED` of
  `commitWithRef`, `leaderReachablity` and `faultyLC`, which `NextRoundTn` never writes, and
  either `UNCHANGED <<decidedWave, leaderSeq>>` or the writes of `UpdateDecidedWaveTn(p, w)` for
  some wave `w`. Every branch of `NextRoundTn` implies it, so the conjunction is the action; the
  action then selects the branch. The same harness therefore runs the repaired copy, the
  commit-defect copy (where l. 272 rejects the second disjunct) and the mutant.
- **`MCKeepAdd`** uses `% 2` and `\div 2`.
- **Witnesses** (expected violated): `MCCommitDue`/`NoCommitDue` (a correct process at round `2w`
  with `NextRoundTn`'s guards and `TryCommiting`'s condition; `MCTry(p)` is that condition).
  `MCByzRejected`, for the receive-guard mutation, is `MCByzVertices` restricted to `2f` strong
  edges.

The instances (`NumProcessors`, `NumWaves`, `BlockSet = {b1}` unless stated):

| cfg | N (f) | waves | leaders | other | used for |
| --- | --- | --- | --- | --- | --- |
| `MC_n3w1b1` | 3 (0) | 1 | p2 | | parity |
| `MC_n4w1b1_nobcast` | 4 (1) | 1 | p2 | `MCByzVertices <- MCNoByzVertices` | parity |
| `MC_n2w2b1_free` | 2 (0) | 2 | p2, p1 | | parity past commits, the package profile |
| `MC_n4w1b1` | 4 (1) | 1 | p2 | | faulty broadcasts |
| `MC_n4w1b1_bcast` | 4 (1) | 1 | p2 | witness `NoFaultyBcast` | faulty broadcasts fire |
| `MC_n4w1b1_mut` | 4 (1) | 1 | p2 | `CONSTRAINT NoProposals`, `MCByzVertices <- MCByzRejected` | mutation of the receive guard (as in DAG-Rider) |
| `MC_n2w2b1_commit` | 2 (0) | 2 | p2, p1 | `CONSTRAINT ProposalBound`, witness `NoCommit` | commit witness |
| `MC_n2w2b1` | 2 (0) | 2 | p2, p1 | `CONSTRAINT ProposalBound` | the goals past commits |
| `MC_receive_n2w2b1` | 2 (0) | 2 | p2, p1 | `MCOwnDelivery = FALSE`, `ProposalBound`, `NoCommit` | receive defect |
| `MC_defect_n2w2b1_due` | 2 (0) | 2 | p2, p1 | `ProposalBound`, witness `NoCommitDue`; commit-defect copy | commit defect |
| `MC_defect_n2w2b1` | 2 (0) | 2 | p2, p1 | `ProposalBound`, `NoCommit`; commit-defect copy | commit defect |
| `MC_nil_n2w1b1` | 2 (0) | 1 | p2 | `BlockSet = {b1, "Nil"}`, `MCNilExcluded = FALSE` | the added assumption violated |

All check `DagConsistency`, `MCLeaderConsistency` and `MCLeaderMonotonicity`, with
`CHECK_DEADLOCK FALSE`. `NumWaves = 1` cannot commit: deciding wave `w` happens on the move from
round `2w` to `2w+1`, which needs `2w+1 \in RoundSet`. `ProposalBound` (at most one pending
proposal per process) bounds `ProposeTn`, which is otherwise always enabled.

## TLC and Veil

TLC 2.19, `-workers 1`. TLC counts come from `reference/tlc/levels.sh` (it bounds
`TLCGet("level")`), Veil counts from `validate-protocol`'s per-depth distinct states. Cumulative
distinct states by depth.

**The package profile** (`Validate.check.lean`, `instance.toml`): `n2w2b1Theory`, the TLC instance
`MC_n2w2b1_free` (N = 2, f = 0, two waves, no proposal bound), `maxDepth := 14`, which Veil's
search explores through depth 15. A correct process
decides wave 1 within the bound (TLC: `MC_n2w2b1_commit`, depth 11), so the search covers the commit
step and the leader goals after it.

| Instance | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `MC_n2w2b1_free`, TLC | 1 | 3 | 8 | 20 | 44 | 86 | 158 | 282 | 489 | 821 | 1,350 | 2,200 | 3,552 | 5,634 | 8,752 | 13,382 |
| `n2w2b1Theory` (the package), Veil | 1 | 3 | 8 | 20 | 44 | 86 | 158 | 282 | 489 | 821 | 1,350 | 2,200 | 3,552 | 5,634 | 8,752 | 13,382 |

Identical at every depth, with no violation on either side. `validate-protocol` on the package
(3 min 46 s) reports no Lean error and two dead actions, `FaultyBcastTn` ("Veil execution") and
`ProcessFailureTn` (f = 0: no process may fail); action coverage `ReceiveVertexTn` 19,130,
`ProposeTn` 17,504, `AddVertexTn` 9,050, `NextRoundTn` 4,352 generated states.

**One-wave instances**, run with scratch copies of the profile naming `n3w1b1Theory` and
`n4w1b1Theory` (`maxDepth := 5`, explored through depth 6, compared here through depth 5; `n4w1b1` was
the package profile before this one), before the
added assumption. The assumption holds on them (`BlockSet = {b1}`) and changes no count, as the
re-run of the two-wave instance shows:

| Instance | Depth 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| `MC_n3w1b1` (f = 0), TLC | 1 | 4 | 13 | 41 | 116 | 293 |
| `n3w1b1Theory`, Veil | 1 | 4 | 13 | 41 | 116 | 293 |
| `MC_n4w1b1_nobcast` (f = 1), TLC | 1 | 9 | 39 | 147 | 528 | 1,741 |
| `n4w1b1Theory`, Veil | 1 | 9 | 39 | 147 | 528 | 1,741 |

Identical at every depth, with no violation on either side. On `n4w1b1Theory` `validate-protocol`
reported one dead action, `FaultyBcastTn`, and `ProcessFailureTn` fired (f = 1).

Within 5 steps no process passes round 2, so the one-wave counts equal the DAG-Rider port's; so do
the two-wave counts through depth 14, since Bullshark's decision on the move out of round 2 is a
step DAG-Rider takes too, without deciding.

Faulty broadcasts, TLC only (`MC_n4w1b1`, with `MCByzVertices`): 1, 9, 359 distinct states through
depth 2, no violation. `MC_n4w1b1_bcast`: the witness `NoFaultyBcast` is violated (19 distinct
states; a faulty process broadcasts).
## Commit witness

On the repaired spec a correct process decides a wave, so `LeaderConsistency` and
`LeaderMonotonicity` are checked on states with nonempty leader sequences:

- **`MC_n2w2b1_commit`** (N = 2, two waves, `ProposalBound`), breadth-first: the witness `NoCommit`
  is violated at depth 11 (530 distinct states; an 11-state trace in which p2 decides wave 1), with
  the goals holding in every state before.
- **Veil, `n2w2b1Theory`** (a scratch copy of the model with the extra safety property
  `NoCommit`, `∀ p, decidedWave p = 0`, expected violated): `validate-protocol` reports the
  violation with an 11-state trace in which process 1 (p2) decides wave 1
  (`decidedWave = {0 ↦ 0, 1 ↦ 1}`, `lsCurrent 1 = [wave 1]`), the same depth as TLC.
- **`MC_n2w2b1`** (the commit instance without the witness): no goal violated up to depth 33, where the search
  was when stopped (1,801,258 distinct states, including states after commits; 20-minute cap, not
  closed).

The same search on the commit-defect copy, and on the receive defect, finds no commit ("Repairs of
the source").

## Mutation check

Bullshark's own rule: the commit threshold of `TryCommiting`, `> f` weakened to `>= f` (f votes
instead of f+1), in a scratch copy of the repaired spec (`~/bft-scratch/bullshark/mutant/`).
Instance `MC_n2w2b1` (N = 2, two waves, `ProposalBound`). Cumulative distinct states by depth
(`levels.sh n2w2b1 12`, `SPEC=` for the mutant):

| Spec | 0–9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- |
| repaired | 1, 3, 6, 14, 29, 49, 78, 130, 217, 343 | 530 | 840 | 1,341 |
| mutant | the same | 529 | 833 | 1,316 |

The counts differ from depth 10, the first depth at which a process can decide. At f = 0 the
mutant's threshold `>= 0` always holds, so a correct process at round `2w` decides on its move
out, with or without votes. The check was run on TLC only.

The DAG-Rider mutation, `ReceiveVertexTn`'s 2f+1 guard deleted (scratch
`~/bft-scratch/bullshark/mutant_recv/`), runs here too, on `MC_n4w1b1_mut` (no proposals, faulty
vertices of `2f` strong edges only, `MCByzVertices <- MCByzRejected`):

| Spec | Depth 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| repaired | 1 | 5 | 197 | 2,693 |
| mutant | 1 | 5 | 197 | 2,765 |

The counts differ from depth 3, and no goal is violated on either. Veil cannot see that mutant: it
takes no faulty broadcast.

## check-invariants

`inveil check-invariants benchmark/bft/bullshark/inference.json concrete`, with no invariant, after the
added assumption: 28 obligations (including the 7 `doesNotThrow` goals), 23 proven, 5 unknown.
8 min 40 s.

## Reproduction

From the InVeil checkout:

```bash
. ~/.elan/env
PATH=$HOME/tla-tools/tlapm/bin:$PATH PYTHONPATH="$PWD/src:$PWD" .venv/bin/python \
  scripts/benchmark/tlaps_smt_compare.py benchmark/bft/bullshark/Bullshark.lean \
  benchmark/bft/bullshark/smt.toml --jobs 2 --smt-timeout 3 --out /tmp/bullshark-smt
./inveil validate-protocol benchmark/bft/bullshark/inference.json --allow-partial --output /tmp/bullshark-validation.json
./inveil check-invariants benchmark/bft/bullshark/inference.json concrete
# TLC (tla2tools.jar, and tlapm's library for Functions.tla):
export TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=$HOME/tla-tools/tlapm/lib/tlapm/stdlib
cd benchmark/bft/bullshark/reference/tlc
./levels.sh n4w1b1_nobcast 5                        # per-depth counts
./levels.sh n2w2b1_free 14
./run.sh n2w2b1_commit                              # commit witness
SPEC=$PWD/EventuallySyncBullSharkSpecifcation.commit-defect.tla ./run.sh defect_n2w2b1_due
./run.sh receive_n2w2b1                             # receive defect (closes, no commit)
./run.sh nil_n2w1b1                                 # the added assumption violated: DagConsistency fails
./levels.sh n4w1b1_mut 3                            # mutation check (receive guard); SPEC=<mutant> for the mutant
./levels.sh n2w2b1 12                               # mutation check (commit threshold); SPEC=<mutant> for the mutant
```
