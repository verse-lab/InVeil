# Porting notes: simplified HotStuff

## Source

- `tla/hotstuff.tla` and `tla/Tree.tla` from
  [leandernikolaus/hotstuff-ivy](https://github.com/leandernikolaus/hotstuff-ivy)
  at `21ef22e655338d70936807ea8689971e78888402`. `reference/` holds verbatim
  extracts (`hotstuff.tla` lines 1–142 and 155–166, `Tree.tla` lines 1–38; see
  `reference/SOURCE.md`): the constants, the quorum assumption, `Init`, the
  two actions, `Next`, `Spec` and the properties `Correct` and `Safe`. The
  rest of the upstream files and the upstream `ivy/` directory were not
  consulted.
- The upstream ships no TLC configuration for this model. We use
  `INIT Init`, `NEXT Next`, `INVARIANT Correct Safe` and
  `CHECK_DEADLOCK FALSE` (`Spec` is `Init /\ [][Next]_vars`, which allows
  stuttering everywhere).
- Tools: TLC 2.19 (`tla2tools.jar`, `$TLA2TOOLS`), `tlapm` 1.6.0-pre
  (`922c3a2`). The extracts `EXTEND` `TLAPS`, `NaturalsInduction` and (through
  `Tree`) `SequenceTheorems`; SANY and TLC find them with
  `-DTLA-Library=<tlapm stdlib>`.

## Mapping

| TLA+ | Veil |
| --- | --- |
| `CONSTANT Blocks` (Tree.tla) | `type block` |
| `CONSTANT CNodes, FNodes`, `Nodes == CNodes \cup FNodes` | `type node` (all of `Nodes`), `immutable relation CNodes : node → Bool` |
| `CONSTANT Quorums` | `type quorum`, `instantiate mem : Membership node quorum` |
| `ASSUME QuorumAssumption` | `assumption [QuorumIntersection]`, `assumption [NodesQuorum]`; see below |
| `ASSUME ExistsBlock == Blocks /= {}` | sort fact (`gen` is a block) |
| `gen == CHOOSE b \in Blocks: TRUE` | `immutable individual gen : block` |
| `Rounds == Nat \cup {-1}` | `Int`, with `r \in Rounds` written `r ≥ 0 ∨ r = -1` |
| `VARIABLE round` (Tree.tla) | `function round : block → Int` |
| `VARIABLE parent` (Tree.tla), `parent \in [Blocks -> Blocks]` | `individual parent : parentMap`, a value of the sort of functions in `[Blocks -> Blocks]`; `parent[c]` is `get parent c` |
| `[parent EXCEPT ![b] = p]`, `[b \in Blocks \|-> b]` | `set parent b p`, `identity` (`immutable` functions with their laws) |
| `VARIABLE votes` (`[Blocks -> SUBSET Nodes]`) | `relation votes : block → node → Bool` (`votes b n` is `n \in votes[b]`) |
| `VARIABLE lock, max` | `function lock : node → block`, `function max : node → Int` |
| `Ancestor(b, c)` (Tree.tla, through `ancestors`, `Extend`, `A0`) | `ghost relation Ancestor b c := AncestorOf parent b c`, with `immutable relation AncestorOf : parentMap → block → block → Bool` the closure of a function; see below |
| `Proposed`, `Confirmed`, `chain`, `Committed`, `cc` | `ghost relation`s of the same names |
| `Init` | `after_init` |
| `\E b, p \in Blocks: \E r \in Rounds: Propose(b, p, r)` | `action Propose (b p : block)`, `r` a choice in the action |
| `\E b \in Blocks: \E n \in Nodes: Vote(n, b)` | `action Vote (n : node) (b : block)` |
| `Correct`, `Safe` | `safety [Correct]`, `safety [Safe]` |

`TypeOK` is not a property of the source's `Spec` and is not ported; the Veil
sorts give its conjuncts except the range `Rounds` of `round` and `max`, which
are `Int`.

## Encoding

### Nodes and quorums

- `node` is `Nodes`. `FNodes` occurs in the source only inside `Nodes`, and
  `Vote` asks only `n \notin CNodes`, so a node is faulty exactly when it is
  not in `CNodes`. A source instance whose `CNodes` and `FNodes` overlap
  behaves as the Veil instance with `node = CNodes \cup FNodes`.
- `quorum` is the set `Quorums`: each element is a quorum, a set of nodes
  through its membership (`n ∈ Q`). `Q \subseteq Nodes` is a sort fact.
- `Confirmed(b)` tests `votes[b] \in Quorums`, set equality with a quorum. The
  port tests instead that some quorum is a subset of `votes[b]`:
  `∃ Q, ∀ n, n ∈ Q → votes b n`. The two agree under `QuorumAssumption`:
  `votes[b] \subseteq Nodes`, so if a quorum `Q` is a subset of `votes[b]`,
  upward closure (the third conjunct) puts `votes[b]` in `Quorums`; and if
  `votes[b] \in Quorums`, `votes[b]` is itself such a `Q`.
- So the port states only the conjuncts it still needs: the intersection in a
  correct node (`QuorumIntersection`) and `Nodes \in Quorums`, as the
  existence of a quorum with every node (`NodesQuorum`). Upward closure is
  not stated: it is not first-order over an abstract quorum sort, and it is
  used up in `Confirmed`. Every source instance gives a Veil theory with the
  same `Confirmed` (its `Quorums` as `quorum`). Every Veil theory gives a
  source instance with the same `Confirmed`: take as `Quorums` the supersets
  (within `Nodes`) of the member sets of `quorum`; they intersect in a correct
  node because the member sets do, they are closed upwards, and they contain
  `Nodes` because one member set is all of it. So the two have the same
  behaviours.

### Ancestor

`Tree.tla` defines `Ancestor(b, c) == \E i \in Nat: <<b, c>> \in ancestors[i]`
with `ancestors[0] = A0` (the identity on `Blocks`) and
`ancestors[i] = Extend(ancestors[i-1])`, where `Extend(A)` adds `<<b, c>>` when
`<<b, parent[c]>> \in A`: `b` is reached from `c` by zero or more `parent`
steps, the reflexive-transitive closure of the function `parent`. It reads the
state only through `parent`, and it reads all of `parent`.

The port makes that dependence explicit, so that `Ancestor` is the closure of
the current `parent` in **every** state, by construction:

- `parent` is a value, `individual parent : parentMap`, of a sort of functions
  in `[Blocks -> Blocks]`, with `get m c` (`m[c]`), `set m b p`
  (`[m EXCEPT ![b] = p]`) and `identity` (`[b \in Blocks |-> b]`), and their
  laws `get_set_same`, `get_set_other`, `get_identity`.
- `AncestorOf m b c` is a theory relation: `Ancestor(b, c)` evaluated with
  `parent = m`. The model's `Ancestor b c` is `AncestorOf parent b c`. There is
  no separate state for it, and no reachability argument is involved: every
  state's `Ancestor` is `AncestorOf` of that state's `parent`.
- The closure of a function is not first-order definable, so the solver sees
  `AncestorOf` through laws that hold for the closure of **every** function `m`
  on a finite set (proved in `Support.lean` for the executable maps of any
  size, `ParentMaps.reach_*`):

  | Law | Statement (for every `m`) |
  | --- | --- |
  | `Ancestor_unfold` | `AncestorOf m b c ↔ b = c ∨ AncestorOf m b (get m c)`: `ancestors[i] = Extend(ancestors[i-1])`, `ancestors[0] = A0` |
  | `Ancestor_root` | `get m c = c → (AncestorOf m b c ↔ b = c)`: a block that is its own parent has no other ancestor |
  | `Ancestor_trans` | `AncestorOf m a b → AncestorOf m b c → AncestorOf m a c` |
  | `Ancestor_set_other` | `¬ AncestorOf m b c → (AncestorOf (set m b p) x c ↔ AncestorOf m x c)`: changing the parent of a block off the walk from `c` leaves `c`'s ancestors alone |
  | `Ancestor_set_root` | `get m b = b → (AncestorOf (set m b p) x c ↔ AncestorOf m x c ∨ (AncestorOf m b c ∧ AncestorOf (set m b p) x p))`: giving a parent to a block that was its own parent |

  None mentions the protocol's state, rounds, votes or quorums: they are facts
  about functions, as `TLA.FinSet`'s laws are facts about finite sets. The
  unfold law alone does not pin down the closure (on a cycle, a larger relation
  also satisfies it); the root and update laws pin it down from `identity`
  through every sequence of `set`s.
- `Init` sets `parent := identity`; `Propose` sets `parent := set parent b p`.
  `Vote`, `chain`, `Correct` and `Safe` read `get parent`.

An earlier draft of this port kept `ancestor` as a separate state relation
updated by `Propose`, equal to `Ancestor` only on reachable states. This
revision replaces it.

### Rounds

- Rounds are `Int`; `-1` is the source's "not yet in the tree" round. `chain`
  adds `1` to a round, so the arithmetic sort is needed.
- `Propose` quantifies `r` over `Rounds`, which is infinite. The port keeps
  `\E r \in Rounds` as a choice in the action,
  `let r : Int :| (r ≥ 0 ∨ r = -1) ∧ r > round p` (an awkward range for an
  action parameter, which Veil also cannot enumerate for `Int`). The symbolic
  model takes every such `r`.
- For the finite runs only, `Support.lean` gives this choice the candidate
  list `-1..4` (`roundsWindow`, a `MultiExtractor.PartialCandidates` instance,
  filtered by the choice's own predicate). This is the counterpart of TLC's override
  `Rounds <- MCRounds` with `MCRounds == -1..4` (`MaxRound = 4`): both runs truncate the rounds
  a block can be proposed with to the same set. The truncation is part of the
  instance, not of the model. `validate-protocol` reports such a run with
  `concrete_executable: partial`; within the truncated rounds it is
  exhaustive.

### Actions

- `Propose`: the guards are written as in the source (`b \in Blocks` is the
  parameter's sort). The two `EXCEPT` updates are at the same point `b` of
  two different fields.
- `Vote`: the disjunction `n \notin CNodes \/ (...)` is one `require`. The
  `IF` on the lock is an `if` without `else`, an unwritten field being
  `UNCHANGED`. Every read is of the old state: `lock n` is read before it is
  written and `round`, `parent` are not written.
- No `termination` clause, so Veil reports no deadlock, as TLC with
  `CHECK_DEADLOCK FALSE`.
- The field `max` shadows Lean's `max` inside the module; it elaborates and
  translates as written, and no assumption uses it.

## SMT comparison

`smt.toml` pairs each Veil goal with the source formula; the actions are the
two disjuncts of `Next` with their existentials. The TLAPS side gets the
named source facts `QuorumAssumption` and `ExistsBlock`, expands the source
definitions (`Ancestor`, `ancestors`, `Extend` and `A0` among them), and uses
`reference/smt/HotStuffSmt.tla` (ours) for the context premise `VeilTypes`:
the state variables in the sorts Veil gives them, with `round` and `max` in
`Int`.

Results at 3 s per attempt (`--jobs 3 --threads 1`, this server, 2026-12-02), the bare model with no strengthening:

| Goal | Veil | TLAPS |
| --- | --- | --- |
| `initializer` / `Correct` | proven (solver) | timeout |
| `initializer` / `Safe` | proven (solver) | timeout |
| `Propose` / `Correct` | unknown (timeout) | timeout |
| `Propose` / `Safe` | unknown (timeout) | timeout |
| `Vote` / `Correct` | unknown (timeout) | timeout |
| `Vote` / `Safe` | unknown (timeout) | timeout |
| proved | 2 / 6 (33.3 %) | 0 / 6 |

Gap 33.3 percentage points, all of it the two initial goals. No translation
error and no dropped hypothesis on the Veil side; the three Veil-only
`doesNotThrow` goals are proven. The four action goals are not inductive by
themselves (below), so neither side can prove them.

The initial goals differ because of the `Ancestor` encoding, not the
protocol. Both need `Ancestor(gen, gen)` (only `gen` is confirmed initially).
In Veil the solver gets it from `Ancestor_root` and `get_identity`
(`parent = identity` initially). On the TLAPS side `Ancestor` unfolds to the recursive function `ancestors`, which
the SMT backend cannot evaluate at `0` without the recursion theorem for
functions on `Nat` (which needs an interactive proof step). A scratch rerun
confirmed this: `Init => Correct` with the same facts and definitions still
times out at 10 s, and proves at 3 s when `\A b \in Blocks : Ancestor(b, b)`
is added as a premise with `Ancestor` left unexpanded.

## Inductiveness of the bare properties

`inveil check-invariants benchmark/bft/hotstuff/inference.json concrete` with
no candidate clauses (this server): `not_inductive` in substance, reported as
`error` ("2 verification conditions could not be discharged automatically").
Of the six property obligations, two are proven (`initializer` / `Correct`
and `/ Safe`), two fail with a counterexample to induction (`Vote` / `Correct`,
`Vote` / `Safe`), and two are `unknown` (`Propose` / `Correct`,
`Propose` / `Safe`: cvc5 runs out of resources or time both proving them and
searching for a finite counterexample, which must now build a `parentMap`
value closed under `set`). So **4 of 6** property obligations are not
discharged. The three `doesNotThrow` goals are proven. The model is 194 lines
including the quoted TLA+, 75 without comments and blank lines.

## TLC and Veil

### Instances

| TLC cfg (`reference/tlc/`) | Veil | Notes |
| --- | --- | --- |
| `MC_p2b5r4.cfg` | `instance.toml`, `Validate.check.lean` (`p2b5r4Theory`) | **The validation profile**: 1 correct + 1 faulty node, 5 blocks, rounds -1..4 |
| `MC_n4b4r4.cfg` | theory `n4b4r4Theory`, sorts as below | 4 nodes (1 faulty), 4 blocks, rounds -1..4 |
| `MC_n4b4r3.cfg`, `MC_n4f0b4r3.cfg` | `n4b4r4Theory`, `n4f0b4r4Theory` with `roundsWindow` cut back to `-1..3` (a scratch copy) | Rounds -1..3; the earlier profile |

- **`MC_p2b5r4`** (the review's instance): `Blocks = {b1, ..., b5}` as `block := Fin 5`,
  `CNodes = {n1}` and `FNodes = {n2}` as `node := Fin 2` (`cnodes1`), and `Quorums` the sets of nodes
  that contain the correct `n1`, `{n1}` and `{n1, n2}`, as `quorum := CQuorum` (Support: `Fin 2`, with
  `n ∈ q` iff `n = n1` or `q` is the second quorum). `QuorumAssumption` holds: any two quorums share
  `n1`, the set is upward closed and contains `Nodes`. TLC's cfg gets these quorums from
  `MCQuorums` with `QuorumSize = 1` and `QuorumCorrect = 1` (at least one correct member).
- **Why five blocks.** With four blocks no instance tells the spec from a mutant without the correct
  nodes' lock rule (`round[lock[n]] <= round[parent[b]]`): the review found the mutant's state space
  identical to the spec's on `MC_n4b4r3` (290,617 states). With five, it differs: on `MC_p2b5r4` TLC
  finds the mutant (a scratch copy of `hotstuff.tla` without that conjunct) violating `Correct` in a
  9-state behavior (197,023 states explored), while the spec closes with `Correct` and `Safe`
  holding. One correct and one faulty node keep five blocks within reach (four nodes and five
  blocks passed 4.27 million TLC states in 3 minutes).
- The four-node instances: `Blocks = {b1, b2, b3, b4}` as `block := Fin 4` (TLC's `gen` is the
  block its `CHOOSE` picks, Veil's is block `0`; the model treats every other block alike, so the
  choice does not change the counts), four nodes as `node := Fin 4`, `Quorums` the sets of at least
  three nodes as `quorum := Quorum (Fin 4)` (Veil's majority sets of `Fin 4`). `MC_n4b4r4` and
  `MC_n4b4r3`: `CNodes = {n1, n2, n3}`, `FNodes = {n4}`, as `cnodes4` (node 3 faulty); with n = 3f +
  1, f = 1, any two quorums share two nodes, one of them correct. `MC_n4f0b4r3`: `CNodes = {n1, ...,
  n4}`, `FNodes = {}`, as `cnodesAll`.

Support's `assumptions_p2b5r4`, `assumptions_n4b4r4` and `assumptions_n4f0b4r4` prove that the
theories satisfy the model's assumptions: the quorum facts by `decide`, the
laws of `get`, `set`, `identity` and `AncestorOf` from the general lemmas of
`ParentMaps` (vectors `Vector (Fin n) n` for every `n`, `AncestorOf` decided
by `ancestorOf`, which tries the walks of length `0..n`; `ancestorOf_iff`
shows by pigeonhole that this is the unbounded closure `Reach`). They are
registered as `ConfiguredAssumptions`; the four-block ones depend only on `propext`,
`Classical.choice` and `Quot.sound` (`#print axioms` in a scratch copy with
Support spliced at `-- INVEIL_CHECK`), and `validate-protocol` checks the profile's for
unsupported axioms.

`MC_hotstuff.tla` (ours) extends the source and overrides what TLC cannot
enumerate:

- `Rounds <- MCRounds`, `MCRounds == -1..MaxRound`: the truncation above.
- `Quorums <- MCQuorums`, the sets of at least `QuorumSize` nodes of which at
  least `QuorumCorrect` are correct (`QuorumCorrect = 0` in the four-node cfgs).
- `Ancestor <- MCAncestor`,
  `MCAncestor(b, c) == \E i \in 0..Cardinality(Blocks) : <<b, c>> \in ancestors[i]`.
  This bound is exact, unlike the rounds one: `ancestors[i]` holds the pairs
  `<<b, c>>` with `b` reached from `c` in at most `i` parent steps, and the
  walk `c, parent[c], ...` reaches every block it ever reaches within
  `Cardinality(Blocks) - 1` steps, before it repeats one. TLC evaluates the
  recursive `ancestors` on demand.
- `DepthBound == TLCGet("level") <= MaxDepth`, a `CONSTRAINT` for smoke runs;
  the cfgs set `MaxDepth = 1000`, above every closing depth.

No `SYMMETRY` or `VIEW`.

### Smoke

`MC_n4b4r3` with `MaxDepth` 0, 1, 2: TLC 1, 10 and 73 distinct states.
`inveil run-model … --mode bfs --max-depth 1 --minutes 1` completed depth 1
in 21 s including elaboration, 73 explored, which includes the unfinished depth-2 frontier
(1 + 9 + 63).

### Exhaustive comparison

TLC levels are computed by BFS over the state graph TLC dumps with
`-dump dot,actionlabels`; Veil's are the `levels` of `validate-protocol`'s
record. Both searches close (TLC `0 states left on queue`, Veil
`exhaustive: true`, no Lean errors, no dead actions). `Correct` and `Safe`
hold on both sides.

| Instance | TLC distinct / depth | Veil distinct | Levels (both, identical) |
| --- | --- | --- | --- |
| **p2b5r4** (profile) | 793,941 / 14 levels | 793,941 | 1, 16, 128, 744, 3584, 14072, 44472, 109512, 194892, 219120, 144592, 52944, 9312, 552 |
| n4b4r3 | 290,617 / 17 levels | 290,617 | 1, 9, 63, 306, 1188, 3753, 9819, 21492, 38790, 55674, 61242, 50112, 30132, 13320, 4032, 648, 36 |
| n4f0b4r3 | 102,241 / 16 levels | 102,241 | 1, 9, 63, 297, 1080, 3051, 6870, 12564, 18612, 21372, 18036, 11610, 6048, 2160, 432, 36 |
| n4b4r4 | 887,827 / 17 levels | 887,827 | 1, 12, 96, 532, 2292, 7920, 22492, 53128, 102966, 158706, 188646, 168624, 111132, 52416, 16128, 2592, 144 |

Transitions per action (TLC: edges of the dumped graph; Veil: the record's
`action_coverage`, the states each action generated):

| Instance | `Propose` TLC / Veil | `Vote` TLC / Veil |
| --- | --- | --- |
| p2b5r4 | 612,688 / 612,688 | 6,220,293 / 4,480,005 |
| n4b4r3 | 57,246 / 57,246 | 2,341,471 / 1,836,763 |
| n4f0b4r3 | 26,886 / 26,886 | 323,652 / 323,652 |
| n4b4r4 | 149,940 / 149,940 | 7,199,839 / 5,641,447 |

TLC generated 6,832,982 (p2b5r4), 2,398,718, 350,539 and 7,349,780 states,
Veil 5,092,693, 1,894,009, 350,538 and 5,791,387 (Veil does not count the
initial state). The `Vote`
difference on p2b5r4, n4b4r3 and n4b4r4 is TLC's
enumeration of the guard `\/ n \notin CNodes \/ (...)`: for the faulty node
both disjuncts can hold, and TLC then generates the successor once per true
disjunct. A scratch variant of `hotstuff.tla` with the guard written
`IF n \notin CNodes THEN TRUE ELSE (...)` generates 5,092,694 states on
p2b5r4, 1,894,010 on n4b4r3 and 5,791,388 on n4b4r4, the initial state plus
Veil's count, with the same distinct states (793,941 on p2b5r4). On n4f0b4r3 no node is faulty and the counts agree as
they are.

Negative checks of `Ancestor` (scratch, n4b4r3): the false properties
"`Ancestor(b, c)` only for `b = c` or `b = parent[c]`" and the same with
`parent[parent[c]]` added are violated on both sides, by TLC (with
`MCAncestor`) at depths 5 and 9 and by Veil (with `AncestorOf parent`,
executed by Support's `ancestorOf`) at depths 5 and 9.

The model has no known violation to reproduce. Verdict: the port agrees with
TLC on these three instances, level by level, with every action exercised and
the per-action transition counts accounted for.

On this 4-core server `validate-protocol` takes 11 min 30 s on the profile p2b5r4 (exit 0,
exhaustive, no dead action), 3 min 43 s on n4b4r3 and 1 min 25 s on n4f0b4r3; TLC takes 16 minutes
on p2b5r4 (1 worker, with the dump, on a loaded machine) and TLC (2 workers) about 40 s each. n4b4r4 takes about 13 minutes in Veil (with a Lean elaboration running alongside).
The TLC side (`hotstuff.tla`, `MC_hotstuff.tla`, the cfgs) did not change with the
`Ancestor` re-encoding: TLC was rerun here on n4b4r3 and n4f0b4r3 (same totals and
depths), and its n4b4r4 numbers and level vectors are from the first laptop run.
The Veil numbers above are all from this server, on the current model. The p2b5r4 rows are from
the review fixes (2026-12-03): the model did not change, only Support (five blocks, the `CQuorum`
quorums, `roundsWindow` to 4), the profile and `MC_hotstuff.tla`'s `QuorumCorrect`.

## Reproduction

From the InVeil checkout, with `$TLA2TOOLS` the TLC jar and `$TLAPM_LIB` the
`tlapm` standard library (for `TLAPS`, `NaturalsInduction`,
`SequenceTheorems`):

```sh
# TLC; -DTLA-Library finds the extracts one folder up and the TLAPS modules
cd benchmark/bft/hotstuff/reference/tlc
java -DTLA-Library=..:$TLAPM_LIB -cp "$TLA2TOOLS" tlc2.TLC -workers 4 \
  -metadir /tmp/tlc-states -dump dot,actionlabels /tmp/p2b5r4.dot \
  -config MC_p2b5r4.cfg MC_hotstuff.tla
# the mutant: a scratch copy of ../hotstuff.tla without the line
#   /\ round[lock[n]] <= round[parent[b]]
# violates Correct on MC_p2b5r4.cfg (9-state behavior)
# smoke: set MaxDepth = 0, 1 or 2 in a copy of the cfg

# Veil
inveil validate-protocol benchmark/bft/hotstuff/inference.json --output validation.json
inveil run-model benchmark/bft/hotstuff/HotStuff.lean \
  --support benchmark/bft/hotstuff/Support.lean \
  --cfg benchmark/bft/hotstuff/instance.toml --mode bfs --max-depth 1 --minutes 1 \
  --output veil-smoke.json
# MC_n4b4r4: in a scratch copy of the package, Validate.check.lean's
#   #model_check { block := Fin 4, node := Fin 4, quorum := Quorum (Fin 4), parentMap := ParentMap4 } n4b4r4Theory
# MC_n4b4r3, MC_n4f0b4r3: the same with roundsWindow := [-1, 0, 1, 2, 3] in Support.lean
#   and n4b4r4Theory or n4f0b4r4Theory

# SMT comparison
PYTHONPATH="$PWD/src:$PWD" python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/hotstuff/HotStuff.lean benchmark/bft/hotstuff/smt.toml \
  --jobs 3 --threads 1 --smt-timeout 3 --tlapm tlapm --out <scratch>

# Bare-property inductiveness
inveil check-invariants benchmark/bft/hotstuff/inference.json concrete
```

## Open points

- `AncestorOf` is a theory relation with five laws of the closure of a
  function (*Ancestor* above), in place of Tree.tla's recursive definition,
  which is not first-order.
- `Validate.check.lean` runs `#refinement_partial_executable` before
  `#model_check`. `validate-protocol` splices `concrete.setup` as written
  (`validation.read_setup`) and, unlike `run-model` and an agent's setup
  (`simulation.executable_setup`), does not add that command when the setup
  gives a `PartialCandidates` instance; without it the profile fails with
  "could not extract executable choices".
- `inference.json` has no `upstream` object: the manifest loader
  (`inveil.tlaps.parse_upstream`) accepts only `"benchmark": "tlaps-bench"`.
  The provenance is in `reference/SOURCE.md` and above.
