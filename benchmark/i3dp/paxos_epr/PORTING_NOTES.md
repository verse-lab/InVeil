# paxos_epr → Veil

## Status

`PaxosEpr.lean` ports all of mypyvy's `paxos_epr.pyv`:

- the four sorts, `none`, `le` and `member`;
- the five axioms, as assumptions;
- the six relations and `init`;
- the five transitions `send_1a`, `join_round`, `propose`, `cast_vote` and `decide`;
- the `safety` property.

The package holds no invariant, lemma or hint.

## Source

`reference/paxos_epr.pyv`: mypyvy `examples/pd/paxos_epr.pyv` at
`12a8f5434a25587c56814d090b6ab7fa95851e71`, without its header comment and its `invariant`
declarations (see [reference/SOURCE.md](reference/SOURCE.md)).

### Endive's TLA+ translation, and why it is not the source

Endive's `benchmarks/paxos_epr.tla` (`8b6f2ab`) was the first source tried. TLC shows two defects in
it.

1. **`Decide` never fires.** `Next` calls `Decide(n,v,r,Q)`, while the definition is
   `Decide(n,r,v,Q)`. The guard then looks for `<<m, value, round>>` in `vote`, which holds
   `<<node, round, value>>`. Coverage run: Node = {a1,a2,a3}, Value = {v1,v2}, the cfg's Quorum,
   Round = {0,1,2}, depth ≤ 7, 21,503 distinct states. Decide's guard is evaluated 1,161,162 times
   and never holds, and `decision` stays `{}`. `Safety` holds only because nothing is decided.
2. **With the call fixed, `Safety` fails.** No action writes `left_rnd` (mypyvy's `left_round`,
   which `join_round` updates), and TLC finds a 14-step violation of `Safety` (Round = {0,1}).

`reference/tlc/MC_paxos_epr.tla` and `MC_n3v2r1.cfg` reproduce both defects.

## Mapping

| mypyvy | Veil |
| --- | --- |
| `sort node`, `value`, `quorum`, `round` | `type node`, `value`, `quorum`, `round` |
| `immutable constant none: round` | `immutable individual none : round` |
| `immutable relation le`, `member` | `immutable relation le : round → round → Bool`, `member : node → quorum → Bool` |
| the four `le` axioms, the quorum axiom | `assumption [le_refl]`, `[le_trans]`, `[le_antisymm]`, `[le_total]`, `[quorum_intersection]`, the same formulas |
| `mutable relation R(...)` | `relation R`, same argument sorts |
| `init !R(...)` | `after_init { R ... := false }` |
| `transition t(params)` | `action t (params)`, the same parameters (`propose` takes `maxr` and `v`) |
| guard conjuncts | `require`, in the source's order |
| `new(R(X)) <-> R(X) \| X = a` | `R a := true` |
| `new(left_round(N,R)) <-> left_round(N,R) \| N = n & !le(r,R)` | `left_round n R := if left_round n R ∨ ¬ le r R then true else false` |
| `safety` | `safety [Safety]`, the same formula |

**Renaming.** The transition `decide` is the action `decide_value`, because `decide` is Lean's
decision function: an action of that name shadows it in the module.

**Bounds.** The model has none. Rounds are an abstract sort with the axioms' total order, and
instance sizes go only in `instance.toml` and the profile.

**Assumptions.** These are the source's axioms only; nothing is added.

## Executable instance and assumption witness

`Support.lean` interprets:

- `node` as `Fin nn` and `value` as `Fin nv`;
- `quorum` as `MinQuorum (Fin nn)`, the sets of exactly `nn / 2 + 1` nodes, with `member n q` as
  `n ∈ q`;
- `round` as `Fin nr`, with `le` the order of `Fin` and `none` as 0.

`theoryOf_assumptions` proves the model's generated `Assumptions` for every `nn`, `nv` and `nr`. Its
axioms are only `propext`, `Classical.choice` and `Quot.sound`.

The validation profile is `n3v2r3`: three nodes (the quorums are the three pairs), two values, and
rounds `none`, 1 and 2.

## Comparison with mypyvy

No TLC or TLAPS applies to this source. The mypyvy side is mypyvy `12a8f54`'s
`enumerate-reachable-states` on `reference/paxos_epr.pyv`, with `reference/mypyvy/instance_<name>.pyv`
appended. That file pins the universe to the Veil instance, with every element named by a constant
and `le` and `member` fixed.

`reference/mypyvy/enumerate.sh` runs it. It works around two limitations of the tool:

- it lifts the tool's built-in bound of two elements per sort, since the instance file fixes the
  sizes itself;
- it passes the printed states through `dedupe.py`, which counts each distinct state once
  (`enumerate-reachable-states` can report a state more than once, because the clause that blocks
  each found state is popped with its solver frame).

The search is not by levels, so the comparison is of exhaustive totals.

| Instance | mypyvy reported / distinct | Veil (exhaustive) |
| --- | --- | --- |
| `n3v2r2`: 3 nodes (quorums the three pairs), 2 values, rounds `none`, 1 | 137 / 105 | 105, depth 9 |
| `n2v2r3`: 2 nodes (one quorum, both nodes), 2 values, rounds `none`, 1, 2 | 234 / 185 | 185, depth 14 |

The profile's instance `n3v2r3` (7,377 states in Veil; `instance_n3v2r3.pyv`) is out of reach of
the enumeration: mypyvy had reported 2,179 states after 25 minutes when the run was stopped.

Neither side finds a violation of `Safety`. mypyvy's `bmc --depth=6` on the unpinned model (any
universe) finds none either.

**Mutant.** The quorum guard `(forall N. member(N, q) -> vote(N, r, v))` is deleted from `decide` in
scratch copies of `paxos_epr.pyv` and `PaxosEpr.lean`.

- mypyvy `bmc --depth=3` finds a violation in two `decide` steps, both on the unpinned model and on
  the model with `instance_n2v2r3.pyv` appended. The unmutated pinned model has no violation at
  `--depth=6`.
- Veil's BFS finds a violation of `Safety` at depth 2 (`decide_value` twice, with different values),
  on `n2v2r3` and on `n3v2r3`.

## validate-protocol

`inveil validate-protocol benchmark/i3dp/paxos_epr/inference.json` exits 0. It is exhaustive at
7,377 states, with no errors and no dead actions.

New states per depth: 1, 2, 7, 12, 29, 72, 139, 270, 401, 600, 830, 1062, 1246, 1168, 876, 474,
158, 28, 2.

Action coverage, in distinct successors:

| Action | Distinct successors |
| --- | --- |
| `send_1a` | 14,754 |
| `join_round` | 27,984 |
| `propose` | 2,040 |
| `cast_vote` | 24,768 |
| `decide_value` | 11,904 |

## check-invariants

`inveil check-invariants benchmark/i3dp/paxos_epr/inference.json concrete`, with only `Safety`:
12 obligations (6 initializer and action groups × `doesNotThrow` and `Safety`). 11 are proven and 1
fails: `decide_value` × `Safety`.

## Reproduction

From the repository root, with `MYPYVY_SRC` the mypyvy `src/` directory at `12a8f54` and `MYPYVY_PY`
a Python with its dependencies (z3):

```bash
inveil validate-protocol benchmark/i3dp/paxos_epr/inference.json
inveil check-invariants benchmark/i3dp/paxos_epr/inference.json concrete
benchmark/i3dp/paxos_epr/reference/mypyvy/enumerate.sh n3v2r2
benchmark/i3dp/paxos_epr/reference/mypyvy/enumerate.sh n2v2r3
for i in n3v2r2 n2v2r3; do
  inveil run-model benchmark/i3dp/paxos_epr/PaxosEpr.lean --support benchmark/i3dp/paxos_epr/Support.lean \
    --cfg benchmark/i3dp/paxos_epr/instance-$i.toml --mode bfs
done

# Endive defects (TLC, $TLA2TOOLS)
cd benchmark/i3dp/paxos_epr/reference/tlc && cp ../paxos_epr.tla . && \
  java -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config MC_n3v2r1.cfg MC_paxos_epr.tla; rm paxos_epr.tla
```
