# Single-height Tendermint

The source is [`tendermint_single_indinv.tla` at `af360379b7cbcd1e16c1a801ff8ac64eb9aca038`][source].
The benchmark starts from the empty-log `Init` and runs `Step`.
The source imports `Integers`, `FiniteSets` and `Sequences`.

The [reference TLA+ module](reference/tendermint_single_indinv.tla) contains
the upstream definitions through `IndTypeOk` for the paired SMT runner.
The [Veil protocol](TendermintSingle.lean) is shared by the SMT and
executable checks. The checks cover `Agreement`, `Validity` and
`IndTypeOk`. Enum tags, fixed function domains and message record shapes
account for the structural parts of `IndTypeOk`; its Veil clause checks
decision and lock values, process rounds and message payloads and senders.

## State and actions

| TLA+ | Veil |
| --- | --- |
| `Corr`, `Faulty`, `Corr \union Faulty`, `N`, `T` | `corr`, `faulty`, `allReplicas`, `replicaCount`, `faultBound` |
| `ValidValues`, `InvalidValues`, `MaxRound`, `Proposer` | `validValues`, `invalidValues`, `maxRound`, `proposer` |
| `round`, `step`, `decision` | `round`, `step`, `decision` |
| `locked_value`, `locked_round`, `valid_value`, `valid_round` | `lockedValue`, `lockedRound`, `validValue`, `validRound` |
| `msgs_propose[r]` contains a record with proposal `v`, sender `p`, valid round `vr` | `p` belongs to `msgsPropose r v vr` |
| `msgs_prevote[r]`, `msgs_precommit[r]` contain a vote for `v` from `p` | `p` belongs to `msgsPrevote r v` or `msgsPrecommit r v`, respectively |
| `last_action` | `lastAction` with an enum tag for each string. `FaultyStep` leaves it unchanged. |

The ten branches of `CorrectStep` become same-named actions with the
`Corr` guard and the source frames. `FaultyStep` picks three independent
subsets of faulty nodes, uses a common round, and picks each kind's payload
independently. The empty subsets can yield a self-loop. All correct-node state
has a fixed initializer outside `Corr` and is accessed by protocol actions
only for nodes in `Corr`.

For a fixed round, vote kind and value, the remaining vote-record field is
the sender, so counting the corresponding sender bucket counts the original
records. For the guards using existential subsets of messages
(`UponQuorumOfPrevotesAny`, `UponQuorumOfPrecommitsAny`, `OnRoundCatchup`),
projecting the source witnesses onto their distinct participating senders
gives a Veil witness of the same cardinality. Conversely, each sender in a
Veil witness has at least one matching record and selecting one such record
per sender gives the required source evidence. This also preserves sender
deduplication across message kinds in `OnRoundCatchup`.
[Support.lean](Support.lean) uses `OrdList` for the sender buckets and
evidence subsets. Its enumeration includes every subset and its canonical
sorted representation gives equal sets equal state identity.

## Constant domains

The constant contract follows the upstream verification setup associated
with the source specification. The two replica roles are disjoint,
`allReplicas` contains exactly their union, its cardinality is `N`,
and at most `T` replicas are faulty. The port uses the upper bound
`N ≤ 3*T + 1` from the upstream size condition `N = 3*T + 1`.
The nil value `-1` is outside both value sets, as in the upstream instances.
These are theory assumptions. The actions and initial state retain their
source definitions. [`reference/Resilience.tla`](reference/Resilience.tla)
adds the same constant contract to the SMT comparison.

## Executable instances

[`instance.toml`](instance.toml) matches the upstream `MCn4t1f0` module.
[`instance.f1.toml`](instance.f1.toml) matches `MCn4t1f1`. In both,
`N = 4`, `T = 1`, `MaxRound = 3`, valid values are `{0, 1}`, the
invalid value is `2`, and proposer `r` is replica `r`. The `f0` module
makes all four replicas correct. The `f1` module makes replica 3 faulty.
Replicas retain their integer IDs. Each `Fin` round or value index represents
the source integer one less than its index, including `-1` at index 0.
Lean checks `f0Assumptions` and `f1Assumptions` against the generated
`Assumptions`. The upstream `f2` instance has two faulty replicas with
`T = 1`, so it falls outside the constant contract. The earlier
`Agreement` counterexample used that instance.

Upstream supplies instance modules and no TLC cfg. [`reference/tlc.cfg`](reference/tlc.cfg)
selects `INIT Init`, `NEXT Step`, and the three state properties without
symmetry, a view, fairness or behavioral constraints. For bounded counts,
the TLC reference helper disables deadlock checking and adds a calibrated
`TLCGet("level")` state constraint. The explicit empty-subset
`FaultyStep` gives a successor in every state of the selected instances.

The package validation profile uses [`instance.coverage.toml`](instance.coverage.toml)
and [`reference/Coverage.tla`](reference/Coverage.tla). This has three
correct participants, `T = 1`, `MaxRound = 2`, one valid value and an
empty invalid-value set. The proposer for round 0 is ID 3, which is outside
the participant set. All participants can time out and cast nil prevotes
in that round. Replica 0 proposes in rounds 1 and 2, which exercises the
valid-proposal and re-proposal paths. This schedule uses the source's
integer-valued `Proposer` map.

[`instance.fault-coverage.toml`](instance.fault-coverage.toml) and
[`reference/FaultCoverage.tla`](reference/FaultCoverage.tla) use three
participants with replica 2 faulty, `T = 1`, `MaxRound = 1`, one valid
value, an empty invalid-value set and the rotating proposer. A quorum of
three matching prevotes in this instance includes a faulty vote.

## Reproduce the checks

```sh
pkg=benchmark/bft/tendermint
lake env lean "$pkg/TendermintSingle.lean"
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  "$pkg/TendermintSingle.lean" "$pkg/smt.toml" --jobs 6 --threads 1 --smt-timeout 3
./inveil run-model "$pkg/TendermintSingle.lean" --support "$pkg/Support.lean" \
  --cfg "$pkg/instance.toml" --mode bfs --max-depth 1 --minutes 1
./inveil validate-protocol "$pkg/inference.json" --output /tmp/tendermint-validation.json
```

For TLC, copy `reference/tlc.cfg` next to the pinned upstream module and
its instance module, then run:

```sh
java -cp "$TLA2TOOLS" tlc2.TLC -config tlc.cfg MCn4t1f0_tendermint_single_indinv.tla
```

For the exhaustive coverage instance, run the same TLC command with
`Coverage.tla` next to the source module and cfg. For a bounded comparison,
use `scripts.benchmark.tlc_reference` from the repository root. In a
temporary directory containing the pinned module and `FaultCoverage.tla`,
the following applies the helper's calibrated bound and returns each
complete BFS layer.

```python
from os import environ
from pathlib import Path
from scripts.benchmark import tlc_reference as ref

folder = Path(environ["TENDERMINT_TLC_DIR"])
jar = Path(environ["TLA2TOOLS"]).resolve()
cfg = ref.checked_cfg(Path("benchmark/bft/tendermint/reference/tlc.cfg").read_text())
module = "FaultCoverage"
(folder / f"{ref.WRAPPER}.tla").write_text(ref.wrapper(module))
tlc = ref.Tlc("java", jar, folder, cfg, timeout=180)
offset = ref.calibrate("java", jar, 60)
print(ref.levels_of(ref.cumulative(tlc.distinct, offset, depth=5)))
```

To obtain the corresponding Veil layer counts, use the validation profile
with `configuredSorts (Fin 3) (Fin 3) (Fin 2)`,
`faultCoverageTheory` and `maxDepth := 5`, and run
`validate-protocol --allow-partial`. A bounded profile can produce a
layer record and report missing actions in the same run. For the TLC
quorum probe, add `INVARIANT NoFaultyPrevoteQuorum` to a separate copy of
the cfg and run `FaultCoverage.tla`. The diagnostic should be violated
once the first faulty vote contributes to a prevote quorum.

## Validation results

The SMT run completed all 36 paired obligations at 3 seconds per solver
attempt. Veil discharged 35 and TLAPS discharged 26. Both timed out on
`UponProposalInPrecommitNoDecision / Agreement`. The other nine differences
were TLAPS timeouts on `IndTypeOk`. On the TLA+ side these goals reason about
record comprehensions, function domains and bucket consistency. The Veil
encoding carries those constraints in the shape of the fields and leaves
the checks on payload values, senders and round bounds. The run reported
zero translation errors or dropped hypotheses. Lean's axiom report for
`f0Assumptions`, `f1Assumptions` and `faultCoverageAssumptions` listed
`propext`, `Classical.choice` and `Quot.sound`.

With TLC 2026.09.25 (rev `8f4bc8b`), the baseline comparison reached **3,499**
distinct states through depth 8 in `MCn4t1f0`. The complete levels were
`[1, 5, 23, 61, 78, 192, 520, 936, 1683]`. Both checked `Agreement`
and `Validity` without finding a violation. Veil also checked `IndTypeOk`
through depth 8. On TLC that property passed the depth-1 smoke run and
its depth-8 run exceeded the 130-second budget. The `f0Assumptions`
witness confirms the baseline configuration remains admissible.

TLC counted one initial state and 1,024 newly reached depth-1 states
in `MCn4t1f1`. TLC's three-property check passed at depth 0.
The original Veil smoke attempt reached its 60-second wall-clock limit.

TLC and Veil both exhausted `Coverage` with **8,203 distinct states**.
The 33 BFS layers matched, all three properties held, and Veil reported
all eleven actions fired. The normal `validate-protocol` command passed.

Both checkers reached **6,312 distinct states** through depth 5 in
`FaultCoverage`. The matched levels were `[1, 32, 313, 989, 2086, 2891]`.
All three properties passed within the bound. A TLC reachability probe found
a round-0 quorum of three prevotes for value 0 at depth 4, with senders 0, 1
and 2. The bounded Veil search exercised
`UponProposalInPrevoteOrCommitAndPrevote`. Each such transition needs three
matching prevotes and only replicas 0 and 1 are correct in this instance.

[source]: https://github.com/konnov/apalache-examples/blob/af360379b7cbcd1e16c1a801ff8ac64eb9aca038/tendermint/tendermint_single_indinv.tla
