# Porting notes: Tendermint_1round_safety

## Source

- `lmcs20/Tendermint_1round_safety.tla` from
  [konnov/fault-tolerant-benchmarks](https://github.com/konnov/fault-tolerant-benchmarks)
  at `c9e8de463e0a6bc378d8f05270ffc7db043e79e6`, verbatim in
  `reference/Tendermint_1round_safety.tla` (see `reference/SOURCE.md`).
- The module has no `Spec` and the upstream ships no TLC cfg; it was written
  for counter-system checkers (ByMC). We use `INIT Init`, `NEXT Next` and
  `INVARIANT RoundAgreementInv`. The ByMC encoding beside it upstream was not
  consulted.
- Tools: TLC 2.19 (`tla2tools.jar` v1.7.4, `$TLA2TOOLS`), `tlapm` 1.6.0-pre
  (`922c3a2`).

## Mapping

| TLA+ | Veil |
| --- | --- |
| `CONSTANTS N, T, F` | `immutable individual N T F : Int` |
| `ASSUME(N = 3 * T + 1 /\ F <= T /\ F >= 0)` | `assumption [NTF]`, the same formula |
| `Locs` (six strings) | `enum loc = { propose, prevote, precommit, decide0, decide1, nodecision }` |
| `Values == {"0", "1"}` | `enum value = { v0, v1 }` (`v0` is `"0"`) |
| `Nil`, `ValuesExt == Values \union {Nil}` | no sort; see the next two rows |
| `VARIABLE counters` (a function on `Locs`) | `function counters : loc → Int` |
| `VARIABLE nproposals` (a function on `Values`) | `function nproposals : value → Int` |
| `VARIABLE nprevotes` (a function on `ValuesExt`) | `function nprevotes : value → Int` (its restriction to `Values`) and `individual nprevotesNil : Int` (its entry at `Nil`) |
| `VARIABLE nprecommits` (a function on `ValuesExt`) | `function nprecommits : value → Int` and `individual nprecommitsNil : Int`, likewise |
| `Init` | `after_init` |
| `\exists v \in Values: Line22(v)` | `action Line22 (v : value)` |
| `\exists v \in Values: Line36(v)` | `action Line36 (v : value)` |
| `\exists v \in Values: Line44` | `action Line44 (_v : value)` |
| `\exists v \in Values: Line49(v)` | `action Line49 (v : value)` |
| `OnTimeoutPropose`, `Line34OnTimeoutPrevote`, `Line47OnTimeoutPrecommit` | actions of the same names |
| `UNCHANGED <<counters, nproposals, nprevotes, nprecommits>>` in `Next` | `action Stutter { pure () }` |
| `RoundAgreementInv` | `safety [RoundAgreementInv]` |

The split of the two `ValuesExt` functions is one-to-one: a TLA+ function
`f \in [ValuesExt -> Int]` corresponds to the pair
`(fun v => f[v], f[Nil])`. Reads `f[v]` with `v \in Values` become `f v`,
reads `f[Nil]` the scalar, and the sums `f["0"] + f["1"] + f[Nil]` in
`Line34OnTimeoutPrevote` and `Line47OnTimeoutPrecommit` become
`f v0 + f v1 + fNil`.

## Encoding

- Every counter is `Int`, so the problem is linear integer arithmetic over
  six-, two- and one-valued enumerations; there is no abstract carrier. The
  source states no type for the variables (a comment calls the counters
  naturals). All arithmetic writes are annotated `: Int`.
- `Init`: `nproposals \in [Values -> {0, 1}]` is two independent choices,
  `pick Bool` for each value, giving the four initial states.
- `Line22`: the disjunction of the two `nprevotes'` updates is a `pick Bool`
  choosing between line 24 and line 26. The two branches never give the same
  successor (`v` differs from `Nil`).
- `Line49`: `\E loc \in {"propose", "prevote", "precommit"}` with
  `counters[loc] > 0` is a local choice
  `let l :| (l = propose ∨ l = prevote ∨ l = precommit) ∧ counters l > 0`.
  `decision` is a `let`. The two-point `EXCEPT` becomes two sequential
  updates; `l` is never `decision`, so the second read of `counters` sees the
  same value TLA+'s `@` does.
- Multi-point `EXCEPT`s on `counters` elsewhere update two distinct constant
  locations, so the sequential writes agree with the simultaneous ones.
- Frames: each action writes only the fields its TLA+ action changes; the
  others are left unwritten, which is `UNCHANGED`.
- `Support.lean` adds nothing to execution. It holds `decide` proofs that the
  generated `Assumptions` hold for the three checked theories; each depends
  only on `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` in a
  scratch copy with Support spliced at `-- INVEIL_CHECK`).

### Quirks kept as written

- `Next` has `\exists v \in Values: Line44`, though `Line44` takes no
  parameter. The port keeps the existential as the unused parameter `_v`, so
  Veil fires `Line44` twice per enabled state with the same successor. This
  changes generated counts, not distinct states.
- `Next` has an explicit `UNCHANGED` disjunct, so no state deadlocks in TLC.
  `Stutter` is its counterpart; the model has no `termination` clause, so Veil
  reports no deadlock either.
- The comments in the source call `nprecommits` "the numbers of prevotes";
  the port follows the definitions, not the comment.

## SMT comparison

`smt.toml` pairs each Veil goal with the source formula. The TLAPS side uses
`reference/smt/Tendermint1RoundSmt.tla` (ours), which gives:

- `ConstantsInt`: `N, T, F \in Int`, the sort Veil gives them;
- `NTF`: the upstream `ASSUME`, restated verbatim under a name. `tlapm`
  1.6.0-pre did not put the upstream's unnamed `ASSUME` into this module's
  obligations, not even for `OBVIOUS`, and `BY ONLY` can only cite a name;
- `TypeOK`: every state function is `Int`-valued on its domain, the sorts of
  the Veil fields. It is not a property of the source and is used only as the
  comparison's context premise.

Results at 3 s per attempt (`--jobs 4`), the bare model with no strengthening:

| | Proved | Undecided |
| --- | --- | --- |
| Veil | 8 / 9 | `Line49` / `RoundAgreementInv` (`unknown`, `INCOMPLETE`) |
| TLAPS | 8 / 9 | `Line49` / `RoundAgreementInv` (`timeout`) |

Gap 0 percentage points, no per-goal disagreement, no translation error, no
dropped hypothesis; all nine Veil `doesNotThrow` goals are proven. Both sides
proved the eight goals through the solver. The undecided goal is the one that
is not inductive by itself (below), so neither side can prove it.

## Inductiveness of the bare property

`inveil check-invariants benchmark/bft/tendermint_1round/inference.json concrete`
with no candidate clauses: of the nine `RoundAgreementInv` obligations
(the initializer and eight actions), eight are proven and one fails,
`Line49` / `RoundAgreementInv`. All nine `doesNotThrow` goals are proven.

**Is it too easy?** By the benchmark README's retirement criterion (under
about 125 lines, one or two failed inductiveness obligations) it falls on the
easy side: the model is 184 lines including the quoted TLA+, about 90 without
comments, and exactly one obligation of the bare property fails. That
criterion describes the shape of the earlier retired entries, not a
measurement; no inference run on this package has been made yet, so whether
an arm closes it in a handful of checker calls is untested.

## TLC and Veil

### Instances

| TLC cfg (`reference/tlc/`) | Veil | Notes |
| --- | --- | --- |
| `MC_N4T1F1.cfg`: `N = 4, T = 1, F = 1` | `instance.toml`, `Validate.check.lean`: `#model_check {} { N := 4, T := 1, F := 1 }` | The validation profile |
| `MC_N4T1F0.cfg`: `N = 4, T = 1, F = 0` | same, theory `{ N := 4, T := 1, F := 0 }` | No Byzantine process: every threshold needs correct votes only |
| `MC_N7T2F2.cfg`: `N = 7, T = 2, F = 2` | same, theory `{ N := 7, T := 2, F := 2 }` | Larger quorums, `F = T` |

`MC_Tendermint_1round_safety.tla` (ours) extends the source and only adds the
smoke bound `DepthBound == TLCGet("level") <= MaxDepth`, used as a
`CONSTRAINT`; with `MaxDepth = d` TLC keeps the states at most `d` steps from
an initial state (checked: `d = 0` gives the 4 initial states, `d = 1` 12).
The cfgs set `MaxDepth = 1000`, far above every closing depth, so their
searches are unbounded. No `SYMMETRY` or `VIEW`; deadlock checking is TLC's
default, which the explicit `UNCHANGED` disjunct makes moot. All three
instances satisfy the `ASSUME` (Support's witnesses).

### Smoke

At depth 0 and 1 on N4T1F1, under 60 s each: TLC 4 and 12 distinct states.
`inveil run-model … --mode bfs --max-depth 1 --minutes 1` completed depth 1
in 6 s (`completed_depth: 1`, 25 explored, which includes the unfinished
depth-2 frontier: 4 + 8 + 13). `run-model` rejects `--max-depth 0`.

### Exhaustive comparison

TLC levels are computed by BFS from the initial states over the full state
graph TLC dumps with `-dump dot,actionlabels`; Veil's are the `levels` of
`validate-protocol`'s record. Both searches close (TLC `0 states left on
queue`, Veil `exhaustive: true`, no Lean errors, no dead actions).

| Instance | TLC distinct / depth | Veil distinct | Levels (both, identical) | `RoundAgreementInv` |
| --- | --- | --- | --- | --- |
| N4T1F1 | 712 / 10 levels | 712 | 4, 8, 13, 36, 50, 68, 145, 160, 119, 109 | holds on both |
| N4T1F0 | 1304 / 13 levels | 1304 | 4, 8, 13, 19, 49, 63, 77, 95, 189, 237, 238, 166, 146 | holds on both |
| N7T2F2 | 5804 / 16 levels | 5804 | 4, 8, 13, 19, 49, 97, 129, 165, 291, 525, 820, 972, 946, 852, 520, 394 | holds on both |

Action coverage agrees action by action: the number of distinct edges of each
action in TLC's graph equals Veil's `action_coverage` count.

| Instance | Line22 | Line36 | Line44 | Line49 | OnTimeoutPropose | Line34… | Line47… | Stutter / `UNCHANGED` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| N4T1F1 | 328 | 162 | 96 | 288 | 117 | 225 | 383 | 712 |
| N4T1F0 | 708 | 304 | 136 | 508 | 242 | 461 | 771 | 1304 |
| N7T2F2 | 4060 | 1898 | 448 | 4246 | 1304 | 2247 | 3809 | 5804 |

Generated totals: TLC 2315 / 4438 / 23820, Veil (sum of
`statesGenerated` over actions) 2311 / 4434 / 23816. The difference, 4 in
each, is the initial states, which TLC counts as generated and Veil's action
statistics do not.

The model has no known violation to reproduce. Verdict: the port agrees with
TLC on these three instances, level by level, with every action exercised.

## Reproduction

From the InVeil checkout, with `$TLA2TOOLS` the TLC jar:

```sh
# TLC; -DTLA-Library=.. finds the verbatim source one folder up
cd benchmark/bft/tendermint_1round/reference/tlc
java -DTLA-Library=.. -cp "$TLA2TOOLS" tlc2.TLC -workers 4 -metadir /tmp/tlc-states \
  -dump dot,actionlabels /tmp/N4T1F1.dot -config MC_N4T1F1.cfg MC_Tendermint_1round_safety.tla
# smoke: set MaxDepth = 0 or 1 in a copy of the cfg and run with -workers 1

# Veil
inveil validate-protocol benchmark/bft/tendermint_1round/inference.json --output validation.json
inveil run-model benchmark/bft/tendermint_1round/Tendermint1Round.lean \
  --support benchmark/bft/tendermint_1round/Support.lean \
  --cfg benchmark/bft/tendermint_1round/instance.toml --mode bfs --max-depth 1 --minutes 1 \
  --output veil-smoke.json
# other instances: change the theory in Validate.check.lean in a scratch copy of the package

# SMT comparison
PYTHONPATH="$PWD/src:$PWD" python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/bft/tendermint_1round/Tendermint1Round.lean benchmark/bft/tendermint_1round/smt.toml \
  --jobs 4 --smt-timeout 3 --tlapm tlapm --out <scratch>

# Bare-property inductiveness
inveil check-invariants benchmark/bft/tendermint_1round/inference.json concrete
```

## Open points

- `inference.json` has no `upstream` object: the manifest loader
  (`inveil.tlaps.parse_upstream`) accepts only `"benchmark": "tlaps-bench"`
  and requires TLAPS proof units, so a konnov/fault-tolerant-benchmarks entry
  would make the manifest fail to load. The provenance is in
  `reference/SOURCE.md` and above.
