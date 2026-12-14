# Cordial Miners → Veil

## Status

`CordialMiners.lean` ports every disjunct of `CordialMinersSpecification.tla`'s `Next`:
`ProcessFailureTn`, `AddVertexTn` and `RatifyVertexTn`, with the source's parameter `p` (`v` is
chosen from `VertexSet`, and `A` is a guard, see "Actions"). The leader-consensus steps the spec
calls through `LeaderConsensus!` (`UpdateWaveTn`, `UpdateDecidedWaveTn`, its `ProcessFailureTn`,
`Init`) are inlined in the actions that call them. The goals are the conjuncts of the source's
`Safety`: `SafetyInv`, `LeaderConsistency` and `LeaderMonotonicity`. The assumptions are the
source's four ASSUMEs on the constants and two on `VertexSet`, plus the laws of the encoding. The
package holds no invariant, lemma or hint.

The model follows a repaired copy of the source, with three repairs approved by the maintainer
("Repairs of the source"). Without the second the source cannot be run; without the third nothing
is ever ratified or decided, so the three goals hold only vacuously.

The validation profile (`n = 2`, `f = 0`, one wave) closes with TLC's state counts at every depth,
and both correct processes decide wave 1 on it ("Decisions"). With `f = 0`, `ProcessFailureTn` is a
dead action, so `validate-protocol` exits 1 although the search closes ("TLC and Veil").

## Source

`reference/CordialMinersSpecification.tla`, `reference/GPCOrderingSpecification.tla` and
`reference/LICENSE`, verbatim from pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus
at `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d` (BSD-3-Clause), and `reference/SequenceOps.tla`,
verbatim from tlaplus/tlapm (`IsPrefix`). See [reference/SOURCE.md](reference/SOURCE.md). Upstream
has no TLC model.

Invariant-like helpers of the source that the port leaves out: `TypeOK`, the lemmas `ProcType`,
`RoundType` and `NonEmptyWaves`, and the leader-consensus module's type operators, `Monotonicity`
and `Consistency`. Their content is not in the package; the Veil sorts give the variables their
types.

## Repairs of the source

The model and every TLC run except the evidence for the second and third repairs use
`reference/tlc/CordialMinersSpecification.tla`, the source with exactly these edits:

```diff
45c45
< DummyVertex(p) == [block : "Empty", source : p, round : 0, parents : {}]
---
> DummyVertex(p) == [block |-> "Empty", source |-> p, round |-> 0, parents |-> {}]
73c73
<    INSTANCE GPCOrderingProofs 
---
>    INSTANCE GPCOrderingSpecification 
109c109
<   /\ \A x \in VertexSet: ( /\ x.round = u.round 
---
>   /\ \A x \in VertexSet: ( /\ x # u /\ x.round = u.round 
```

1. **R0, the leader-consensus module (l. 73).** `LeaderConsensus == INSTANCE GPCOrderingProofs
   WITH …`. `GPCOrderingProofs` is not in `reference/`, and the port does not read it. As decided
   for DAG-Rider, the instance is read as `INSTANCE GPCOrderingSpecification`, the leader-consensus
   module in `reference/`, which defines what Cordial Miners uses through `LeaderConsensus!`:
   `Init`, `vars`, `ProcessFailureTn`, `UpdateWaveTn`, `UpdateDecidedWaveTn`, and `IsPrefix` through
   `SequenceOps`.
2. **R1, `DummyVertex` (l. 45).** `[f : S, …]` with colons is the *set* of records whose field `f`
   ranges over `S`; `"Empty"`, `p` and `0` are not sets. Everywhere else the spec uses the round-0
   vertex as a record (`u.round`, `u.source`, a member of `parents`, `Init`'s `{DummyVertex(q)}`
   slots), and every other record is written with `|->`. `DVinVSAs` (l. 47) puts `DummyVertex(p)` in
   `VertexSet`, and `VertexSetTypeAs` (l. 49-53) makes `VertexSet` a set of records.

   TLC on the source with R0 only (`tlc/CordialMinersSpecification.dummy-defect.tla`, module
   `MC_verbatim`: `n = 1`, `f = 0`, `w = 1`, `VertexSet` the dummy vertices, the smallest set the
   ASSUMEs allow) stops before the first state:

   ```
   Error: Evaluating assumption line 47, col 20 to line 47, col 62 of module CordialMinersSpecification failed.
   Attempted to enumerate a set of the form [l1 : v1, ..., ln : vn],
   but can't enumerate the value of the `block' field:
   ```
3. **R2, `Approves` (l. 107-111).** The `\A x \in VertexSet` does not exclude `x = u`. Every call
   has `u \in VertexSet` (`RatifyVertexTn`'s `v`, `Ratifies`' `u` from `RatifiableVertices`,
   `ReadyWave`'s ratified vertex), so `x = u` meets the antecedent and requires `~Observes(v, u)`,
   against the first conjunct `Observes(v, u)`. So `Approves` is always false, and:
   - `Ratifies(v, u)` needs a set of approvers of `u` with exactly `n-f ≥ 1` sources: false.
   - `RatifyVertexTn(p, v, A)` needs `n-f` sources among an `A` whose members all approve `v`:
     **`RatifyVertexTn` never fires**, for correct and faulty processes alike.
   - So every `ratifiedVertex` stays `"Nil"`, `UpdateWaveTn` (called only from `RatifyVertexTn`)
     never runs, `ReadyWave`'s first conjunct (`ratifiedVertex \in VertexSet`) is false, and
     `UpdateDecidedWaveTn` never runs: `decidedWave` stays 0 and every leader sequence `<<>>`.
   - `SafetyInv` (antecedent: both `ratifiedVertex # "Nil"`), `LeaderConsistency` and
     `LeaderMonotonicity` (`IsPrefix(<<>>, <<>>)`) hold vacuously.

   The repair adds `x # u`: `v` approves `u` if it observes `u` and no *other* vertex of `u`'s
   source and round (no equivocation). TLC on the source with R0 and R1
   (`tlc/CordialMinersSpecification.approves-defect.tla`; instances as in "TLC harness"):

   | cfg | result |
| --- | --- |
| `MC_defect_n1v` (`VNext`, `n = 1`) | closes: 6 distinct states (321 generated), depth 6, no goal or witness violated |
| `MC_defect_n1` | closes: 6 distinct states, depth 6, no witness violated |
| `MC_defect_n2` | closes: 49 distinct states, depth 21, no witness violated (`NoRatified`, `NoDecision` hold) |
| `MC_defect_n3` | closes: 1,017 distinct states (17,200 generated), depth 46, no witness violated |
| `MC_defect_n2_end` | `NoWaveEnd` violated at depth 17 (41 distinct states) |
| `MC_defect_n3_end` | `NoWaveEnd` violated at depth 34 (762 distinct states) |
| `MC_defect_n4f1` | not closed: at least 30,191 distinct states by depth 9 in 4 min, no goal or witness violated; stopped |

   So the DAG grows through the whole wave, and a correct process reaches `ReadyWave` (`NoWaveEnd`
   violated: a correct process adds its own round-5 vertex), but nothing is ratified or decided. With
   R2 the same instances decide ("Decisions").

## Observation: `ReadyWave`'s `ChooseLeader(w)` (kept as written)

```tla
ReadyWave(p, x) ==
  IF (/\ dag[p][5*x-4][ChooseLeader(x)].ratifiedVertex \in VertexSet
      /\ \E Q \in SUBSET(VertexSet):
              /\ Cardinality({q \in Proc: (\E u \in Q: u.source = q)}) = n-f
              /\ \A u \in Q :
                 Ratifies(u, dag[p][5*x-4][ChooseLeader(w)].ratifiedVertex))
```

The first conjunct tests the leader slot of wave `x`, `ChooseLeader(x)`; the quorum is asked about
the slot of `ChooseLeader(w)`, where `w` is the constant, the number of waves. `ChooseLeader(x)`
seems meant. By the maintainer's decision the model keeps it as written (`ChooseLeader xw` with
`wv xw = w`, in `AddVertexTn`). It is an observation, not a repair:

- **Wave `w`, the last one:** `x = w`, so the two are the same.
- **Waves `x < w`** (only when `w ≥ 2`): the quorum is asked about `dag[p][5x-4][ChooseLeader(w)]`,
  the round-`(5x-4)` slot of the last wave's leader. If `p` has not ratified a vertex there, the
  slot holds `"Nil"`, `Ratifies(u, "Nil")` is false (`Observes(z, "Nil")` is false for every vertex
  `z`, as `"Nil"` is not a vertex), and `p` does not decide wave `x` on that step, whatever its
  leader. If `p` has ratified that process's round-`(5x-4)` vertex, the quorum is asked about it
  instead of wave `x`'s leader. When `ChooseLeader(x) = ChooseLeader(w)` the two coincide.

Every instance checked here has one wave (`w = 1`), where only wave 1 exists and the two coincide:
decisions happen and the goals are checked on them ("Decisions"), so the observation leaves no goal
vacuous on these instances.

## Constants and assumptions

| Source | Veil |
| --- | --- |
| `CONSTANT n`, `Proc == 1..n` | `n : Int`; the sort `proc` is `Proc`, `AllProcs : procSet` the set of all, with `AllProcs_all` and `AllProcs_card` (`n` members). |
| `CONSTANT f` | `f : Int`. |
| `CONSTANT w`, `Waves == 1..w`, `Rounds == 0..(5*w)` | The sorts `wave` and `rnd` with injective `wv`, `rv` onto `1..w` and `0..5*w` (`*_range`, `*_onto`, `*_injective`). `leaderRound x` is the round `5*x-4` (`leaderRound_def`). |
| `CONSTANT Blocks` | The relation `Blocks` on the sort `block`; the string `"Empty"` is the block `EmptyBlock`. |
| `CONSTANT VertexSet` | `VertexSet : vset`, with the field reads `vBlock`, `vSource`, `vRound`, `vParents` (see "Vertices"). |
| `DummyVertex(p)` | `DummyVertex : proc → vertex` with `DummyVertex_fields`. |
| `CONSTANT ChooseLeader(_)` | `ChooseLeader : wave → proc` (see below). |
| `ASSUME nAs == n \in Nat \ {0}` | `nAs`: `1 ≤ n`. |
| `ASSUME fAs == f \in Nat` | `fAs`: `0 ≤ f`. |
| `ASSUME FailureBoundAs == 3*f < n` | `FailureBoundAs`. |
| `ASSUME wAs == w \in Nat \ {0}` | `wAs`: `1 ≤ w`. |
| `ASSUME DVinVSAs` | `DVinVSAs`: every `DummyVertex p ∈ VertexSet`. |
| `ASSUME VertexSetTypeAs` | `VertexSetTypeAs`: a member of `VertexSet` has its block in `Blocks` and its parents in `VertexSet`; its source and round are in `Proc` and `Rounds` by their sorts. |

The leader-consensus module's constants are instantiated with Cordial Miners' (`NumWaves <- w`,
`NumProcessors <- n`, `f <- f`), and its two ASSUMEs (`NumProcessorAsm`, `NumWaveAsm`) are `nAs`
and `wAs`.

The remaining assumptions are laws of the encoding:

- the finite-set laws of `procSet` (`procSet_*`): membership in `{}`, `\cup {x}`, `\cap` and `\cup` (the union is the constant `procUnion`), and `Cardinality`: 0 exactly for the empty set, one more for a new member, monotone under `\subseteq`, and inclusion–exclusion (`procSet_card_union_inter`). These are standard laws of finite sets (TLAPS's `FiniteSetTheorems` has them). They hold for every finite set; they are stated because an SMT solver cannot derive them from the others, which takes induction;
- the sequence laws of `wseq` (`wseq_*`); sets
  of vertices are Veil's `TSet` with `TLA.LawfulTSet`, whose own fields state their laws;
- **`vertex_ext`**: two members of `VertexSet` with the same four fields are equal. TLA+ records are
  equal exactly when their fields are.
- **`Nil_notin_VertexSet`**: the string `"Nil"`, which `ratifiedVertex` holds for "none", is the
  vertex `Nil`, not in `VertexSet`. `VertexSetTypeAs` makes `VertexSet` a set of records, and a
  string is not a record. TLC confirms that an instance with `"Nil"` in `VertexSet` is outside the
  ASSUMEs: TLC refuses `MC_nil_vs` (`VertexSet <- MCVertexSetNil`, `MCVertexSet \cup {"Nil"}`) before the
first state: "The configuration file substitutes constant VertexSet with non-constant
MCVertexSetNil - specifically: Attempted to check equality of record". The set mixes a string with
records, which TLC cannot even compare, so it cannot form that instance. No goal can be evaluated on
it, so no run shows a goal failing without this assumption. It is not added to the source: it
follows from `VertexSetTypeAs`.
- **`Sources_def`**: `Sources A` is `{q \in Proc : \E z \in A : z.source = q}`.
- **`Observes_def`, `Approves_def`, `Ratifies_def`, `RatifiableWaveLeaders_def`**: the source's
  definitions (see "The state-independent operators").

The sort of `ChooseLeader` makes `ChooseLeader(x) \in Proc` for every wave `x`, which the source
states nowhere (it declares the constant operator without an ASSUME). It is a fact of the sorts,
needed because `dag[p][5*x-4][ChooseLeader(x)]` indexes the DAG by a process. On TLC, a leader
outside `Proc` makes the spec unevaluable rather than a goal false: `MC_leader_out` (`ChooseLeader(1) = 3`, `n = 2`) stops after 2 distinct states with "Attempted to
apply function … to argument 3, which is not in the domain of the function", raised while
evaluating `dag[p][5*x-4][ChooseLeader(x)]` in `MCReadyWave`. It is stated on
the SMT side as part of `ConstantSorts` (`reference/smt/CordialMinersSmt.tla`).

**No added assumption.** The DAG review's check, for each sentinel value of the source that no
ASSUME excludes:

- `"Empty"`, the block of `DummyVertex`. No ASSUME excludes it from `Blocks`, and none can:
  `DVinVSAs` and `VertexSetTypeAs` together put it in `Blocks`. No guard or goal tests a block, so a
  vertex of round 1 or more with block `"Empty"` is an ordinary vertex.
- `"Nil"`, the empty `ratifiedVertex`. `VertexSetTypeAs` excludes it from `VertexSet` (above), so
  `ReadyWave`'s `\in VertexSet` test and `SafetyInv`'s `# "Nil"` tests tell an empty slot from a
  vertex.
- `"Error"`, `max(E)` for an empty `E`: `UpdateWaveTn` takes `max(E)` only when `E # {}`.
- `decidedWave = 0` for "no wave decided": `Waves == 1..w` excludes 0.

Every encoding law is proved in `Support.lean`: `Observes_def` and `Sources_def` for every `n` and
`w` (`Witness.observes_def`, `Witness.sources_def`), the definitions of `Approves`, `Ratifies` and
`RatifiableWaveLeaders` by `decide_eq_true_iff`, the set and sequence laws from the lawful
instances. The source's ASSUMEs and the laws on the instance's `VertexSet` are checked for the
configured theories (`n2w1Assumptions`, `n4f1w1Assumptions`, by `decide` where they are about the constants). `#print
axioms n2w1Assumptions` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Data encoding

### Vertices

`VertexSet` is a constant of the source: any set of records `[block, source, round, parents]`
meeting `DVinVSAs` and `VertexSetTypeAs` is an instance. The port keeps it a constant:

- **The sort `vertex`** holds the members of `VertexSet` and the string `"Nil"` (`Nil`). The field
  reads `vBlock`, `vSource`, `vRound` and `vParents` give a member's fields; a record is its fields
  (`vertex_ext`).
- **`VertexSet : vset`**, a finite set of vertices. The source's ASSUMEs do not make `VertexSet`
  finite, but every TLC instance is, and `Next` quantifies over it and its powerset.

In Support, the instance's `VertexSet` is TLC's `MCVertexSet` with one block (`b1`): the dummy
vertices of round 0, and at each round `r` in `1..5w` the vertex of each source whose parents are
the `n` vertices of round `r-1`. A vertex is a pair `(r, q) : Fin (5w+2) × Fin n`; `(5w+1, 0)` is
`"Nil"`. With one block and one parent per process, TLC's `MCParents` has one choice per round, so
`MCVertexSet` has exactly these `n (5w+1)` vertices.

### The state-independent operators

`Observes` is `RECURSIVE`, and `Approves`, `Ratifies` and `RatifiableWaveLeaders` (through
`RatifiableVertices`) are defined from it. They depend on vertex values only, not on the state, so
each is an immutable relation with its source definition as a law (`Observes` unfolded once, with
`IF … THEN … ELSE` as a disjunction; `RatifiableVertices(v)` read through `Ratifies v`):

- `Approves_def` is `Approves(v, u)` with the repair.
- `Ratifies_def` keeps `\E A \in SUBSET(VertexSet)` as `∃ A : vset, (∀ z ∈ A, z ∈ VertexSet) ∧ …`,
  with the cardinality of `A`'s sources as `FinSet.card (Sources A) = n - f`.
- `RatifiableWaveLeaders_def` is the source's comprehension, `z` a wave.

Support computes `Observes` in closed form: `v` observes `u` iff `v = u`, or `v` is a member of
`VertexSet` and `u` has a lower round (every vertex of round `r ≥ 1` has all `n` vertices of round
`r-1` as parents). `Witness.observes_def` proves the unfolding law for every `n` and `w`.
`Approves`, `Ratifies` and `RatifiableWaveLeaders` are the source's formulas, decided by the
instances of "Veil execution".

### State

| Source variable | Veil |
| --- | --- |
| `dag[p][r][q].vertices` | `dagV : proc → rnd → proc → vset`. |
| `dag[p][r][q].ratifiedVertex` | `dagR : proc → rnd → proc → vertex` (`Nil` for `"Nil"`). |
| `faulty` | `faulty : procSet`. |
| `commitWithRef[p][w] \in Seq(Waves)` | `commitWithRef : proc → wave → wseq`. |
| `decidedWave[p]` | `decidedWave : proc → Int`. |
| `leaderReachablity[p][w] = [exists, edges]` | `lrExists p w : Bool`, `lrEdges p w x : Bool` (x ∈ edges). |
| `leaderSeq[p] = [current, last]` | `lsCurrent p`, `lsLast p : wseq`. |
| the instance's `faulty` | `faultyLC : procSet`. |

### Operators

- `ReadyWave(p, x)` is inlined in `AddVertexTn`, with `dag[p][5*x-4][…]` as `dagR p (leaderRound x)
  …` and `ChooseLeader(w)` as `ChooseLeader xw`, `wv xw = w`.
- `\E Q \in SUBSET(VertexSet) : Cardinality({q \in Proc : \E u \in Q : u.source = q}) = n-f /\ …`
  (`ReadyWave`) is `∃ Q : vset, (∀ u ∈ Q, u ∈ VertexSet) ∧ FinSet.card (Sources Q) = n - f ∧ …`.
- `\E Q \in SUBSET(Proc) : Cardinality(Q) = n-f /\ …` (`AddVertexTn`) is `∃ Q : procSet, …`.
- `max(E)`, in `UpdateWaveTn`, is a choice of the wave of `E` with the greatest value; it is called
  only with `E` nonempty.
- `IsPrefix(s, t) == \E u \in Seq(Range(t)) : t = s \o u` (`SequenceOps`) is `IsPrefix s t`:
  `Len(s) ≤ Len(t)` and `s[i] = t[i]` for `i` in `1..Len(s)`. Equivalent: given such a `u`, `t`
  starts with `s`; conversely `u = SubSeq(t, Len(s)+1, Len(t))` has its range in `Range(t)`.

## Actions

`Next == \E p \in Proc, v \in VertexSet, A \in SUBSET(VertexSet) : \/ ProcessFailureTn(p) \/
AddVertexTn(p, v) \/ RatifyVertexTn(p, v, A)`. Each disjunct is one action with the parameter `p`.
`VertexSet` and its powerset are never empty (`DVinVSAs`, `n ≥ 1`), so the quantifiers a disjunct
does not read are no guard. `v` is chosen with `let v :| v ∈ VertexSet`.

- **`ProcessFailureTn(p)`**: Cordial Miners' and the instance's guards and updates together (both
  sets grow by `p`).
- **`AddVertexTn(p)`**: the source's guards, then `dagV p (vRound v) (vSource v)` gains `v`; the
  `ratifiedVertex` field is unchanged. The guard `v.source # p /\ v.source \notin faulty => v \in
  dag[v.source][…]` is checked before the update: it reads another process's DAG, which the update
  does not change. `ReadyWave(p, v.round \div 5)` is inlined; its `THEN` branch inlines
  `UpdateDecidedWaveTn(p, x)`, whose `p \notin faulty =>` guard reads the instance's `faulty`
  (`faultyLC`). `ReadyWave` reads `ratifiedVertex`, which the action does not change.
- **`RatifyVertexTn(p)`**: `A` changes no variable, so `\E A \in SUBSET(VertexSet)` from `Next` is
  the guard `∃ A : vset, (∀ u ∈ A, u ∈ VertexSet) ∧ FinSet.card (Sources A) = n - f ∧ ∀ u ∈ A,
  u ∈ dagV p … ∧ Approves u v` (the two conjuncts on `A` in the order of `Ratifies`'). The guards are
  one conjunction; the model checks `v \in dag[p][v.round][v.source].vertices` second.
  `UpdateWaveTn(p, x, RatifiableWaveLeaders(v))` is inlined; it reads no `dag`; `<<x>>` is
  `Append(<<>>, x)`.

## Properties

The three conjuncts of `Safety`, as written, with `"Nil"` as `Nil` and `LeaderConsensus!IsPrefix` as
`IsPrefix`:

- `SafetyInv`: for correct `p`, `q`, any round `r` and process `o`, if `dag[p][r][o]` and
  `dag[q][r][o]` both have a ratified vertex then it is the same.
- `LeaderConsistency`: for `p`, `q` not in `faultyLC` with `decidedWave[p] ≤ decidedWave[q]`,
  `leaderSeq[p].current` is a prefix of `leaderSeq[q].current`.
- `LeaderMonotonicity`: for `p` not in `faultyLC`, `leaderSeq[p].last` is a prefix of
  `leaderSeq[p].current`.

## Veil execution

Every executable instance in Support is generic over the set type (`[TSet α κ]`); only the index
sorts `proc`, `rnd` and `wave` are enumerated. No choice or quantifier over vertices enumerates the
vertex sort:

- members of a stored set are visited through `TSet.toList` (`tsetMemberCandidates`, `tsetBall`,
  `tsetBex`);
- `\E A \in SUBSET(S) : R(A) /\ \A z \in A : P(z)` (`Ratifies`, `ReadyWave`'s `Q`,
  `RatifyVertexTn`'s `A`) ranges over the subsets of the members of `S` that satisfy `P`
  (`subsetsDec`), all of them by `TSet.subsets_iff`;
- `\E Q \in SUBSET(Proc)` over the subsets of the processes that satisfy its condition
  (`procSubsetsDec`);
- `IsPrefix`'s `\A i` over an integer range (`intRangeBall`).

`ProcessFailureTn` is never taken on the validation profile (`f = 0`); see "TLC and Veil".

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --smt-timeout 3`,
tlapm `922c3a2`.

- **TLAPS side.** `reference/smt/CordialMinersNoRec.tla`: the repaired copy with `RECURSIVE
  Observes` as a constant and its definition as an ASSUME (`ObservesDef`; tlapm stops on
  `RECURSIVE`). `reference/smt/CordialMinersSmt.tla` names the source's ASSUMEs (`SourceAssumes`)
  and the facts the Veil sorts give: `ConstantSorts` (`ChooseLeader` maps `Waves` to `Proc`,
  `VertexSet` and `Blocks` finite, `"Nil" \notin VertexSet`) and `StateSorts`, the context.
- **Actions.** Each disjunct of `Next` with its quantifiers, e.g. `\E p \in Proc, v \in VertexSet,
  A \in SUBSET(VertexSet) : RatifyVertexTn(p, v, A)`.

Result (counts only): 12 obligations mapped (3 goals × initializer and three actions), none
unmapped, no translation error and no dropped hypothesis. Veil (SMT, 3 s): 0 of 12 proved (12
`TIME_LIMIT`). TLAPS (SMT, 3 s): 6 of 12 proved, 6 time out. The 6 disagreements are all "TLAPS
proves, Veil times out" (initializer: 1; `ProcessFailureTn`: 3; `RatifyVertexTn`: 2). None is
"Veil proves, TLAPS does not". Veil's timeouts where TLAPS succeeds come from the encoding: the definition
laws of `Approves`, `Ratifies` and `RatifiableWaveLeaders`, quantifiers over `vset`, and the
`procSet` and `wseq` laws all sit in every Veil query. Rerun with the finite-set laws of `procSet` stated
(`procSet_mem_inter` … `procSet_card_union_inter`), `--jobs 1`: Veil 0 of 12; TLAPS, whose side is
unchanged, 4 of 12 on that run (its 3 s limit makes its count vary with the machine's load).

## TLC harness

`reference/tlc/MC_cm.tla` EXTENDS the repaired spec (or, through `run.sh`'s `SPEC`, a defect copy).
TLC 2.19. Each override is an equivalence, needed only for TLC:

- **`VertexSet <- MCVertexSet`**, **`ChooseLeader <- MCChooseLeader`** (constants): `MCVertexSet`
  is the dummy vertices and, at each round `r ≥ 1`, every vertex of any source and block in
  `MCBlocks = {"b1"}` whose parents are one round-`(r-1)` vertex of each process. Wave 1's leader is
  `MCLeader1`.
- **`Observes <- MCObserves`**: `u \in MCHist[v]`, with `MCHist` the causal history computed once.
  Inside an action TLC branches on the recursive `\E x \in v.parents` and generated each successor
  once per path (905,000 generated for 41 distinct states at `n = 2`).
- **`Ratifies <- MCRatifies`** and **`ReadyWave <- MCReadyWave`**: some `A` (`Q`) with exactly
  `n-f` sources whose members all satisfy `P` exists iff the members of `VertexSet` satisfying `P`
  have at least `n-f` sources (pick one member per source, for `n-f` of them).
- **`MCRatifyVertexTn(p, v)`**: `A` changes no variable, and must hold added vertices only (`\A u
  \in A : u \in dag[p][u.round][u.source].vertices`), so `\E A` is the guard "the approving added
  vertices have at least `n-f` sources"; cheap conjuncts first.
- **`"Nil"` comparisons** through `IsNil(x) == ToString(x) = ToString("Nil")` (in `MCReadyWave`,
  `MCRatifyVertexTn`, `MCSafetyInv`): TLC 2.19 stops on `"Nil" \in VertexSet` and on comparing a
  stored vertex with `"Nil"`. `ratifiedVertex` holds `"Nil"` or a vertex.
- **`MCNext`**: `Next` with each quantifier moved into the disjunct that reads it, and the
  `UNCHANGED` of the leader-consensus variables that the action leaves unchanged stated before each
  action (`MCKeepAdd`, `MCKeepRatify`), as in the DAG-Rider harness: TLC cannot assign variables
  through `UNCHANGED LeaderConsensus!vars`, only check them once assigned.
- **`LeaderConsistency` and `LeaderMonotonicity`** are checked as `MCLeaderConsistency` and
  `MCLeaderMonotonicity`, with `IsPrefix` as `Len(s) <= Len(t) /\ SubSeq(t, 1, Len(s)) = s`
  (`MCIsPrefix`), as in DAG-Rider.
- **`MC_vnext.tla`**: `VNext`, the spec's own `Next` (with the source's `Observes` and `Ratifies`,
  and `A \in SUBSET(VertexSet)`), with only the `UNCHANGED` of the leader-consensus variables added.
  Used at `n = 1` on the defect copy, where it agrees with `MCNext`.
- **Reachability witnesses**, each expected to be violated on the repaired spec: `NoDecision`
  (`decidedWave` all 0), `NoTwoDecide` (no two correct processes have decided), `NoRatified`,
  `NoLeaderAdded`, `NoWaveEnd` (no correct process has added its own round-5 vertex).

The instances (`w = 1`, `Blocks = {"Empty", "b1"}`, `f = 0` unless stated):

| cfg | spec | n (f) | leader | other | used for |
| --- | --- | --- | --- | --- | --- |
| `MC_n2` | repaired | 2 | 2 | | parity, the package profile |
| `MC_n2_decide` | repaired | 2 | 2 | witness `NoDecision` | a correct process decides |
| `MC_n2_two` | repaired | 2 | 2 | witness `NoTwoDecide` | both correct processes decide |
| `MC_n1` | repaired | 1 | 1 | witnesses | `n = 1` decides nothing |
| `MC_leader_out` | repaired | 2 | 3 | `ChooseLeader(1) \notin Proc` | the sort of `ChooseLeader` |
| `MC_nil_vs` | repaired | 2 | 2 | `VertexSet <- MCVertexSetNil` | `"Nil"` in `VertexSet` |
| `MC_verbatim` (`MC_verbatim.tla`) | dummy defect | 1 | 1 | `VertexSet` the dummy vertices, `Next` | R1 |
| `MC_defect_n1v` (`MC_vnext.tla`) | approves defect | 1 | 1 | `VNext`, witnesses | R2 |
| `MC_defect_n1`, `_n2`, `_n3` | approves defect | 1, 2, 3 | 1, 2, 2 | witnesses | R2 |
| `MC_defect_n2_end`, `_n3_end` | approves defect | 2, 3 | 2 | witness `NoWaveEnd` | R2: `ReadyWave` is reached |
| `MC_defect_n4f1`, `_end` | approves defect | 4 (1) | 2 | witnesses | R2, with a faulty process |
| `MC_n4f1` | repaired | 4 (1) | 2 | goals only | faulty steps, bounded (`./levels.sh n4f1 6`) |

All check `MCSafetyInv`, `MCLeaderConsistency` and `MCLeaderMonotonicity`, with
`CHECK_DEADLOCK FALSE`.

## Decisions

On the repaired spec, `n = 2`:

- `MC_n2_decide`: the witness `NoDecision` is violated at depth 19 (2,030 distinct states, 14,383
  generated): a correct process decides wave 1.
- `MC_n2_two`: the witness `NoTwoDecide` is violated at state 22 (4,017 distinct states): both
  correct processes have decided wave 1.
- `MC_n2` (goals only) closes with no violation: 13,848 distinct states, 162,403 generated, depth
  41 (40 steps), 8 min 50 s.

The three goals are thus checked on states with ratified vertices and decided waves.

With `n = 1` nothing is decided even with R2 (`MC_n1`: closes, 6 distinct states, depth 6, every witness holds): a vertex ratifies itself
(`Ratifies(v, v)` needs `n-f = 1` source), so `RatifyVertexTn(p, v, A)`'s guard `\A u \in
RatifiableVertices(v) : u = dag[p][u.round][u.source].ratifiedVertex` requires `v` to be ratified
already. For `n ≥ 2`, `Ratifies(v, v)` needs `n-f ≥ 2` sources in `v`'s own round, which `v` cannot
observe.

## TLC and Veil

The package profile `Validate.check.lean` is `n2w1Theory` (`n = 2`, `f = 0`, `w = 1`, leader 2),
which is TLC's `MC_n2`. `inveil validate-protocol` explores it exhaustively: no violation, no Lean
error, 13,848 states, completed depth 40, run 11.6 min. Per-depth new states, Veil's `levels` and
`./levels.sh n2` (one TLC run with one worker, the BFS level of each new state):

```
depth  0-13: 1 2 5 8 12 18 27 38 52 70 91 114 141 170
depth 14-27: 202 234 271 308 354 404 468 534 617 694 783 856 920 946
depth 28-40: 945 906 834 734 617 496 376 264 172 96 48 16 4
```

These are identical at every depth, totalling 13,848 on both sides.

Action coverage (Veil, generated successors): `AddVertexTn` 122,800, `RatifyVertexTn` 39,602,
`ProcessFailureTn` 0. **`ProcessFailureTn` is a dead action on this profile.** `FailureBoundAs`
(`3f < n`) forces `f = 0` at `n = 2`, and the guard `Cardinality(faulty) < f` never holds.
`validate-protocol` therefore reports `ProcessFailureTn` as dead and exits 1 although the search
closes, as for Bullshark's profile. The action is the source's; with `f = 0` it is disabled in TLC
too.

Faulty steps need `f ≥ 1`, so `n ≥ 4`. `MC_n4f1` (repaired spec, `n = 4`, `f = 1`, goals only) has
1, 8, 62, 308, 1,235, 4,416 and 14,736 new states at depths 0-6 (20,766 to depth 6, 806,477
generated), with no violation. It is far from closing: the DAG has 6 rounds of 4 slots per process,
and the count still grows about threefold per step at depth 6. So no closing profile with `f = 1`
fits the validation budget.

Bounded Veil runs on Support's `n4f1w1Theory` (with `n4f1w1Assumptions`) use a scratch copy of
`Validate.check.lean` with the sorts `Fin 4`, `OrdList (Fin 4)`, `Fin 6`, `Fin 1`, `Fin 2`,
`VxN4W1`, `OrdList VxN4W1`, `List (Fin 1)`. The package profile is unchanged.
`validate-protocol --allow-partial` gives:

| maxDepth | levels (depths 0-…) | states | `ProcessFailureTn` | `AddVertexTn` | `RatifyVertexTn` | time |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 1, 8, 62, 308, 1,235 | 1,614 | 300 | 5,240 | 48 | 1.9 min |
| 4 | 1, 8, 62, 308, 1,235, 4,416 | 6,030 | 920 | 23,936 | 792 | 3.9 min |

The table gives generated successors per action. No run found a violation or an error. Every depth
equals `MC_n4f1`'s, and Veil takes faulty steps: `ProcessFailureTn` fires (300 and 920 successors).

## Mutation check

The mutant deletes one guard of a correct process's `AddVertexTn`, in both the TLA+ copy and the model:
the parents of `v` must be in `p`'s DAG (TLA+ l. 142, `/\ \A u \in v.parents: u \in
dag[p][u.round][u.source].vertices`, and the matching conjunct of `CordialMiners.lean`). The mutant
copies are kept outside the package. Per-depth new states on the
`n = 2` instance:

| depth | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| repaired, TLC = Veil | 1 | 2 | 5 | 8 | 12 | 18 | 27 | 38 | 52 | 70 |
| mutant, TLC | 1 | 10 | 65 | 300 | 1,100 | 3,328 | 8,602 | 19,391 | 38,686 | 69,110 |
| mutant, Veil | 1 | 10 | 65 | 300 | 1,100 | 3,328 | 8,602 | 19,391 | 38,686 | 69,110 |

- TLC (`SPEC=<mutant> ./levels.sh n2 8`) closes at depth 8 with 71,483 distinct states and no
  violation.
- Veil (`validate-protocol --allow-partial`, `maxDepth := 8`) reports depths 0-9, 140,593 states,
  no violation and no error. TLC agrees at depth 9: an earlier, longer TLC run on the mutant, stopped
  by hand, found 69,110 new states at depth 9 (and 111,554, 163,823 and 216,779 at depths 10-12).
- The mutant's counts differ from the repaired spec's from depth 1 on. TLC and Veil agree on the
  mutant at every depth checked, so both tools see the deleted guard and neither ignores it. No goal
  is violated within these depths.

## check-invariants

`inveil check-invariants benchmark/bft/cordial_miners/inference.json concrete`, with no invariant
file (the package holds none), checks the goals alone: 4 clauses (`doesNotThrow` and the three
goals) × 4 transitions = 16 obligations. Of these, 13 are proven, 3 are unknown and 0 are refuted
(no counterexample); before the finite-set laws were stated, 11 were proven and 5 unknown.

## Reproduction

From the InVeil checkout:

```bash
PATH=$HOME/tla-tools/tlapm/bin:$PATH PYTHONPATH="$PWD/src:$PWD" .venv/bin/python \
  scripts/benchmark/tlaps_smt_compare.py benchmark/bft/cordial_miners/CordialMiners.lean \
  benchmark/bft/cordial_miners/smt.toml --jobs 2 --smt-timeout 3 --out /tmp/cordial-miners-smt
./inveil validate-protocol benchmark/bft/cordial_miners/inference.json --output /tmp/cordial-miners-validation.json
./inveil check-invariants benchmark/bft/cordial_miners/inference.json concrete
# TLC (tla2tools.jar, and tlapm's library for SequenceOps' imports):
export TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=$HOME/tla-tools/tlapm/lib/tlapm/stdlib
cd benchmark/bft/cordial_miners/reference/tlc
./levels.sh n2                                      # per-depth counts (closes at depth 41)
./run.sh n2_decide                                  # a correct process decides
./run.sh n2_two                                     # both correct processes decide
./run.sh n1                                         # n = 1: no decision
./levels.sh n4f1 6                                  # n = 4, f = 1, to depth 6
./run.sh leader_out                                 # ChooseLeader(1) outside Proc
./run.sh nil_vs                                     # "Nil" in VertexSet
SPEC=$PWD/CordialMinersSpecification.dummy-defect.tla ./run.sh verbatim MC_verbatim     # R1 evidence
SPEC=$PWD/CordialMinersSpecification.approves-defect.tla ./run.sh defect_n1v MC_vnext   # R2 evidence
SPEC=$PWD/CordialMinersSpecification.approves-defect.tla ./run.sh defect_n2             # likewise defect_n1, _n3, _n2_end, _n3_end, _n4f1
```
