# MongoLoglessDynamicRaft → Veil

## Source

[will62794/endive](https://github.com/will62794/endive) at
`8b6f2abd1988eeb308f965813635e9871f253e2d`, `benchmarks/MongoLoglessDynamicRaft.tla` and
`.cfg`, copied verbatim to [`reference/`](reference/SOURCE.md). The translated model is
`INIT Init`, `NEXT Next` and the safety goal `Safety == OnePrimaryPerTerm`.

| File | Role |
| --- | --- |
| [`MongoLoglessDynamicRaft.lean`](MongoLoglessDynamicRaft.lean) | The protocol, module `MongoLoglessDynamicRaftConcrete`. |
| [`Support.lean`](Support.lean) | `concrete.setup`: executable sorts, the instances' theories, the assumption witness. |
| [`instance.toml`](instance.toml), [`Validate.check.lean`](Validate.check.lean) | The validation instance, `reference/tlc/MC_n3t2v2.cfg`. |
| [`smt.toml`](smt.toml), [`reference/smt/`](reference/smt/) | TLAPS/Veil SMT comparison: `MongoLoglessDynamicRaft_smt.tla` (sort facts), `Randomization.tla` (TLC's standard module with TABs expanded, which `tlapm` rejects). |
| [`reference/tlc/`](reference/tlc/) | TLC cfgs and the per-depth count script `levels.sh`. |

`inference.json` has no `upstream` entry.

## Constants

| TLA+ | Veil |
| --- | --- |
| `Server` (model values) | sort `node`; `Fin n` in the instances, `n1, n2, …` as `0, 1, …` |
| `SUBSET Server` values | sort `nodeSet`, `instantiate ns : TLA.FinSet node nodeSet`; `OrdList (Fin n)` in the instances |
| `Secondary`, `Primary` | `enum serverState = { Secondary, Primary }` |
| `InitTerm` | `immutable individual InitTerm : Int` |
| `MaxTerm`, `MaxConfigVersion` | `immutable individual … : Int`, read only by the `state_constraint` |
| `Nil`, `MaxLogLen` | not used by `Init`, `Next` or `Safety`; not translated |
| `Nat <- NatFinite` | affects only `TypeOK`/`TypeOKRandom`, which are not translated |

The source has no `ASSUME`, and the model adds no assumption beyond the finite-set laws.

**Finite sets.** `Cardinality` is `FinSet.card` (an `Int`). The `set_*` assumptions are
laws of `TLA.LawfulFinSet`: membership in `{}`, `\cap` and `\cup`, `Cardinality`
non-negative, `Cardinality({}) = 0`,
`Cardinality(S \cup T) + Cardinality(S \cap T) = Cardinality(S) + Cardinality(T)` and
`S \subseteq T => Cardinality(S) <= Cardinality(T)`. The source uses membership, `\cap` and
`Cardinality`. `{}` and `\cup` appear only in the laws that fix `Cardinality`. Without those
laws `Cardinality` would be unconstrained by membership. Each law holds for every finite set.
`Support.lean` proves them for `OrdList (Fin n)` for every `n`, from
`TLA.FinSet.ofLawfulTSet_lawful` (`configuredAssumptions`). They mention no state or protocol
constant.

## State

| TLA+ | Veil |
| --- | --- |
| `currentTerm \in [Server -> Nat]` | `function currentTerm : node → Int` |
| `state \in [Server -> {Secondary, Primary}]` | `function state : node → serverState` |
| `configVersion`, `configTerm` | `function … : node → Int` |
| `config \in [Server -> SUBSET Server]` | `function config : node → nodeSet` |

Terms and versions are compared and incremented, so they stay integers. They are not
abstracted to an ordered sort.

## Init, actions, property

Each helper of the source is a ghost relation of the same name: `Quorums` (as the membership
test `Quorums S Q`, i.e. `Q \in Quorums(S)`), `QuorumsAt`, `IsNewerConfig`,
`IsNewerOrEqualConfig`, `CanVoteForConfig`, `QuorumsOverlap`, `ConfigIsCommitted`. They are
unfolded for the solver (`nextSimp`, `smtSimp`). `Empty`, `NewerConfig`,
`NewerOrEqualConfig`, `CV` and `ConfigDisabled` are not used by `Next` or `Safety`, so they
are not translated.

- `Init`: the constant fields, then `\E initConfig \in SUBSET Server : initConfig # {}` is a
  choice of a `nodeSet` with a member, the same for every server.
- `Next` has one action per disjunct. The `\E` over `Server` become parameters: `Reconfig i`,
  `SendConfig i j`, `BecomeLeader i`, `UpdateTerms i j`. `\E newConfig \in SUBSET Server`
  (Reconfig) and `\E Q \in Quorums(config[i])` (BecomeLeader) are local choices of a
  `nodeSet`, constrained by the guards that mention them. The finite instance enumerates every
  subset, as TLC does.
- `qx \cap qy # {}` and `initConfig # {}` are written as "has a member". These are equivalent
  for TLA+ sets.
- `BecomeLeader`'s `newTerm` is a `let` read before any update. `SendConfig` snapshots
  `configVersion[i]`, `configTerm[i]` and `config[i]` before writing `j`. `IsNewerConfig(i, i)`
  is false, so `i = j` is disabled anyway. Unassigned fields are `UNCHANGED`.
- `OnePrimaryPerTerm` is `safety [OnePrimaryPerTerm]`. `Safety` is its one conjunct.
  `TypeOK`, `TypeOKRandom`, `Test`, `NextUnchanged` are not translated.

## Bounds, symmetry, deadlock

- **`CONSTRAINT StateConstraint`** is `state_constraint [StateConstraint]` over the source
  constants `MaxTerm` and `MaxConfigVersion`. Only the model checker reads it, so no proof
  obligation assumes it. The protocol itself is unbounded. The bounds' values are in each
  instance's theory (`Support.lean`, `instance.toml`) and TLC cfg.
- **`SYMMETRY Symmetry`** is dropped in the parity cfgs, so the counts are raw. Veil has no
  symmetry reduction.
- **Deadlock.** The upstream cfg checks deadlock. The upstream instance (below) reports no
  deadlock. The parity cfgs set `CHECK_DEADLOCK FALSE`. Veil reports none because the model
  has no `termination` clause, and with a state constraint it would report pruned frontiers
  as deadlocks.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), 3 s per SMT attempt,
`--jobs 3 --threads 1`, `tlapm` 1.6.0-pre (`922c3a2`). The TLAPS context is `StateSorts`
(field sorts only). The facts are `ConstantSorts`: `Server` finite, `Secondary # Primary`
and `InitTerm \in Int`.

| | Proved | Goals |
| --- | --- | --- |
| Veil | 4 / 5 (80 %) | init, Reconfig, SendConfig, UpdateTerms; BecomeLeader `unknown` (timeout) |
| TLAPS | 4 / 5 (80 %) | init, Reconfig, SendConfig, UpdateTerms; BecomeLeader timeout |

All 5 matched goals translated. There were no translation errors and no dropped hypotheses,
and the 5 Veil-only `doesNotThrow` goals were proven. The gap is 0 points and the two sides
agree goal by goal. `inveil check-invariants benchmark/i3dp/mongo_logless_dynamic_raft/inference.json concrete`
reports `not_inductive`. 1 of its 10 obligations fails, `BecomeLeader / OnePrimaryPerTerm`;
the other 9, including the 5 `doesNotThrow` goals, are proven.

## TLC and Veil

TLC 2.19 (`$TLA2TOOLS`), `-workers 2`, `-Xmx4g`. Per-depth counts come from
`reference/tlc/levels.sh`, which adds `CONSTRAINT TLCGet("level") <= d`. Veil counts come from
`validate-protocol`'s `levels`, or from `inveil run-model --mode bfs` for the total.
Counts are cumulative distinct states, and depth 0 is the initial states.

| Instance | Depths | TLC | Veil | Safety |
| --- | --- | --- | --- | --- |
| `MC_n3t2v2` (3 servers, MaxTerm = 2, MaxConfigVersion = 2), validation profile | 0–9, closed | 7, 25, 112, 418, 1282, 2980, 4576, 5260, 5350, 5362 | same | holds on both |
| `MC_n3t3v3` (3 servers, MaxTerm = 3, MaxConfigVersion = 3) | closed, depth 13 | 63,859 | 63,859 (`exhaustive: true`) | holds on both |
| `MC_upstream` (upstream cfg: 4 servers, bounds 3/3, `SYMMETRY`, deadlock checked) + `INVARIANT Safety` | closed, depth 20 | 400,668 (with symmetry) | not run | holds; no deadlock |

The initial count, 7, is the number of nonempty subsets of 3 servers.

**Coverage.** On `MC_n3t2v2`, every action fires on both sides, and no action is dead in
`validate-protocol`. Veil generated states: `BecomeLeader` 1,656, `Reconfig` 1,545,
`SendConfig` 11,844, `UpdateTerms` 8,418. TLC `-coverage` gives `UpdateTerms` 8,418,
`SendConfig` 11,844, `Reconfig` 7,566 and `BecomeLeaderAction` 10,119. The two actions that
cannot cross the bounds agree exactly. The other two differ because TLC counts successors
pruned by `StateConstraint` as generated, while Veil drops them before counting. The distinct
counts are equal at every depth.

**Mutation check.** A scratch copy of the source without `QuorumsOverlap(config[i], newConfig)`
in `Reconfig` was run on `MC_n3t2v2`. TLC reports `Safety` violated after 4 steps:
`BecomeLeader(n2)` with config `{n2}`, then `Reconfig` to `{n1, n2, n3}`, then `SendConfig` to
`n1`, then `BecomeLeader(n1)` in the same term 1 with votes from `n1` and `n3`. The validation
instance therefore separates the mutant from the source.

## Assumption witness

`Support.lean`'s `configuredAssumptions n th` proves the model's generated `Assumptions` for
every `Fin n` with `n > 0` and every theory, from `TLA.FinSet.ofLawfulTSet_lawful`. It is
registered as `ConfiguredAssumptions` for both instances.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
P=benchmark/i3dp/mongo_logless_dynamic_raft
lake env lean $P/MongoLoglessDynamicRaft.lean
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  $P/MongoLoglessDynamicRaft.lean $P/smt.toml --jobs 3 --threads 1 --smt-timeout 3 \
  --tlapm "$(command -v tlapm)" --out /tmp/mldr-smt
./inveil validate-protocol $P/inference.json --output /tmp/mldr-validation.json
./inveil check-invariants $P/inference.json concrete

# TLC, from a directory holding ../MongoLoglessDynamicRaft.tla and the cfg
cd $P/reference/tlc
./levels.sh n3t2v2 10
cp ../MongoLoglessDynamicRaft.tla /tmp/ && cp MC_*.cfg /tmp/ && cd /tmp
java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config MC_n3t3v3.cfg MongoLoglessDynamicRaft.tla
java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -coverage 1 -config MC_n3t2v2.cfg MongoLoglessDynamicRaft.tla
java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config MC_upstream.cfg MongoLoglessDynamicRaft.tla
```

Veil `MC_n3t3v3`: `./inveil run-model $P/MongoLoglessDynamicRaft.lean --support $P/Support.lean
--cfg <copy of instance.toml with theory = "MongoLoglessDynamicRaftConcrete.n3t3v3Theory"> --mode bfs`.
