# Tenderbake Agreement

This Veil proof task asks whether the finalized chains of any two correct
processes are prefix-comparable. The protocol stores chains newest first. Both
versions drop the head before comparing prefixes from genesis.

The port pins `consensus/Tenderbake` in `tezedge/tezedge-specification` at
`bd4538407bd54b137a436e71cbb491b3b7f2e03e`. The [TLA+ comparison model](reference/Tenderbake.tla)
rewrites the five recursive helpers described below. The TLC wrapper, hash
files, and MIT license come from the same revision. The local copy of
`MC_safety.cfg` selects `Agreement`. The benchmark uses the symbolic TLA+
definition of `Hash`.
[Pinned upstream source](https://github.com/tezedge/tezedge-specification/tree/bd4538407bd54b137a436e71cbb491b3b7f2e03e/consensus/Tenderbake)

## TLA+ helper rewrites

| Helper | Nonrecursive definition |
| --- | --- |
| `BiMap` | Accept the empty chain. Otherwise check genesis at the end and test `F` on each adjacent pair. The original accumulator conjoins those same tests. |
| `isPrefix` | Align the two newest-first sequences at their genesis ends and compare the entries of the shorter sequence. This is the original prefix test on the reversed sequences. |
| `phase_change`, `broadcast` | Construct the result over the original function domain. Each recipient's point update occurs once, and updates to distinct keys commute. |
| `chain_and_certs` | Form the set image of the process set. The original traversal unions those same singletons. |

## State and transitions

| TLA+ | [Veil model](Tenderbake.lean) |
| --- | --- |
| `messages`, `blockchain`, `head_cert` | `localState` fields `messages`, `blockchain`, `headCert` |
| `level`, `round`, `phase` | `localState` fields `level`, `round`, `phase` |
| `locked_value`, `locked_round` | `localState` fields `lockedValue`, `lockedRound` |
| `endorsable_value`, `endorsable_round`, `preendorsement_qc` | `localState` fields `endorsableValue`, `endorsableRound`, `preendorsementQC` |
| `events` | `events`, a set of pending tagged events for each process |
| `Init` | `after_init`, with an empty message buffer, the genesis chain, and level and round 1 |
| The 16 disjuncts of `Next` | Sixteen same-named actions. [`smt.toml`](smt.toml) lists the full mapping. `Propose_` and `Preendorse_` are defined upstream outside `Next`. |
| `Agreement` | `safety [Agreement]` |

`Finset` preserves extensional equality, membership, and cardinality for
messages, events, and certificates. Lean records and constructors encode TLA+
records and their tags. `none` encodes `NULL`. Level and round arithmetic
uses `Int` with the source initial values and updates. Chains use `List`
in source order. The source lookup at position `i` uses Lean index `i - 1`.
The typed theory represents the unspecified result of an out-of-range
chain lookup with `Choices.outsideChain`.

The source conjoins simultaneous updates. Each handler computes from the old
state before assigning the new fields. When `HandleNewChain` would update
the chain, `filterEvents` requires retaining the pending `NewChain` event
while `HandleEvent` requires removing it. Accordingly, a `NewChain` event
can only be consumed when its chain is valid and shorter than the local
chain. If the chains have equal lengths and `better_head` is false, the
source disables the action. `handleEvent_split` checks the new handler
against the direct transcription with that guard. `advanceState_split`
checks the split between the local and event updates for advancing.

Lean verification conditions use the concrete records, lists, and sets
through `prove_on_instantiation`, with the node type and protocol
configuration still generic. SMT sees abstract sorts and first-order
constraints on `TenderbakeOps`. The initial local state starts at level and
round 1 in the scheduled proposal phase, with a one-block genesis chain and
zero endorsements. The endorsement count rises by one precisely when the
handler inserts a fresh accepted endorsement. Advancing retains a subset
of the previous message buffer. Below `2f+1` endorsement records, advancing
preserves the chain. At or above the threshold, it prepends one block, with
the new chain determined by the old local state and configuration. The concrete
operation builds that block from the locked round and value and the stored
endorsement certificate. The configured theory witness proves the
first-order constraints for the executable instance.

The SMT view abstracts the contents of certificates and chains. A model
returned by SMT can use operations that differ from their Lean
instantiation. Operations taking a process-state function only write the
event buffer. Agreement queries can discard those writes during
weakest-precondition simplification. A property that reads the event
buffer may require additional operation laws or a first-order encoding for
the process-state function.

`MC_safety.cfg` uses `SPECIFICATION Spec` and TLC's default deadlock policy.
Both TLC configurations and the Veil task select `Agreement`. Stuttering
preserves it. The SMT map uses source `TypeOK` as context. The Lean record
types enforce field shape, while source constraints such as natural rounds
are facts about reachable states.

## Instance

[`Support.lean`](Support.lean) supplies the interpretation of
[`instance.toml`](instance.toml). [`inference.json`](inference.json) names the
same shared model and support file for InVeil.

| Source setting | Veil interpretation |
| --- | --- |
| `CORRECT_PROCS`, `FAULTY_PROCS`, `Procs` | `Fin 5` IDs `0` through `4`, correct IDs `1` through `4`, faulty ID `0` |
| `COMMITTEE_SIZE` | `committeeSize = 4` |
| `COMMITTEE` | At level zero, all processes. Otherwise, remove the ID `level % 4`. |
| `PROPOSER` | ID `(level + 1) % 4` if `round % 4 = 0`, otherwise ID `(level + round) % 4` |
| `NULL` | `none` at each corresponding option type |
| `Hash(val)` | A single arbitrary `hashValue : Int` in the symbolic model. The executable instance selects `0`. |

The theory requires each deterministic typed `Pick` to return a member of its
nonempty input. Support picks the member with the least `Encodable` code and
uses a default for empty sets and out-of-range chain reads. This supplies one
interpretation of the choices. It can differ from TLC's internal choice order.
The candidate enumeration for action picks over stored sets is complete by
`memOrderedMembers`. `configuredTheory_assumptions` checks all the generated
model assumptions in the Lean kernel for this schedule and any `hashValue`.
The executable check enumerates the schedule assumptions over `1..10` and
uses proofs for the laws that quantify over all chains and collections.

The source `Hash.tla` uses `CHOOSE n \in Int : TRUE` and its argument is unused.
TLC alone cannot enumerate that `CHOOSE`. The optional upstream `Hash.java`
computes `v.hashCode()` when installed as an override and would require a
corresponding Veil hash for a paired run. The source configuration is also
unbounded. With its empty message buffer, faulty process `0` can repeatedly
take `Endorse_advance`, incrementing its round each time.

## Checks

- SANY parses and semantically checks the `MC_safety` wrapper and all
  imports. TLC's expression evaluator reports that `Int` is unenumerable in
  the source `CHOOSE`.
- Lean elaborates the bare protocol and generates the executable model with
  Support spliced in. The assumption witness and the `NewChain` result use
  only Lean's standard axioms. Automatic `Ord` derivation warns for several
  record carriers containing `Finset`.
- [`SymbolicAssumptions.check.lean`](SymbolicAssumptions.check.lean) checks the
  reported custom operation dictionary. Its all-`E` initialization and its
  node-specific append with an empty message buffer each contradict a model
  assumption.
- [`TenderbakeFrames.tla`](TenderbakeFrames.tla) proves the chain frame for
  `HandleEvent` from the source transition relation and `TypeOK`. TLAPS build
  `6126334` proved all 75 obligations in that module. The SMT map uses this
  checked lemma in the action comparison.
- At a 3-second solver budget per obligation, Veil and TLAPS discharge the
  same 15 of 17 `Agreement` obligations. The remaining two are
  `Endorse_advance` and `ObserveE_advance`. Both solvers time out on both.
  All 17 queries translate and Veil reports zero dropped hypotheses.
- A concrete one-step check confirms that `Agreement` by itself is not
  inductive. Start the advancing process in phase `E_` at level 2 with chain
  `[x, genesis]` and three endorsements for level 2 from processes `0`, `1`,
  and `3`. Process `4` has chain `[tip, y, genesis]`, with `x` and `y`
  differing in their contents. Initialize the other processes normally. The
  finalized chains agree initially. `Endorse_advance(1)` or, with process `2`
  advancing instead, `ObserveE_advance(2)` each have a successor in which `x`
  becomes finalized and conflicts with `y`. These are induction pre-states
  whose reachability was not established.

## Bounded BFS parity

The current Lean file uses
`#register_module` in place of `#export_refinement_module` after the check
marker. The protocol, property and finite instance are unchanged. The
updated port reproduced all six recorded layer counts and the action
counts in the Veil report.

[`MC_parity.tla`](MC_parity.tla) and [`tlc.cfg`](tlc.cfg) select `Agreement`,
give `Hash` the same constant value `0` as Veil, and use a `Pick` override
that fails if it sees a candidate set of size other than one. TLC passed
this audit throughout the comparison, so its choice order and Veil's
`Encodable` order select the same values in the compared scope. The same
bounded counts also reproduced against the pinned upstream recursive
model with its original `Pick` and the constant hash override.

[`Validate.check.lean`](Validate.check.lean) uses the original five-process
schedule and stops at depth 5. The runner calibrates TLC's `TLCGet("level")`
numbering, uses one TLC worker and sequential Veil BFS, and disables TLC
deadlock checking in the bounded wrapper. It checks `Agreement` on each
side. Coverage reports recorded successors for all 16 actions on both
sides. The per-action generated counts include duplicates and can extend
beyond the last layer compared below.

| Depth from `Init` | New distinct TLC states | New distinct Veil states |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 11 | 11 |
| 2 | 83 | 83 |
| 3 | 642 | 642 |
| 4 | 4,489 | 4,489 |
| 5 | 27,116 | 27,116 |
| **Total through depth 5** | **32,342** | **32,342** |

Neither checker found an `Agreement` violation in this bounded check. The
matching layer counts cover the recorded prefix. An exhaustive search and
formal benchmark admission remain open because the source has unbounded
rounds. The [machine-readable report](parity.json) records the scope,
counts, checker verdicts and Veil action coverage.

```sh
./inveil validate-protocol benchmark/bft/tenderbake/inference.json --allow-partial
```

## Check commands

Run these checks from the repository root with `TLA2TOOLS` set to the TLC jar path.

```sh
(cd benchmark/bft/tenderbake/reference && java -cp "$TLA2TOOLS" tla2sany.SANY MC_safety.tla)
java -cp "$TLA2TOOLS" tlc2.REPL 'CHOOSE n \in Int : TRUE'
lake env lean benchmark/bft/tenderbake/Tenderbake.lean
proof_dir=$(mktemp -d)
cp benchmark/bft/tenderbake/reference/Tenderbake.tla benchmark/bft/tenderbake/reference/Hash.tla "$proof_dir/"
cp benchmark/bft/tenderbake/TenderbakeFrames.tla "$proof_dir/"
(cd "$proof_dir" && tlapm --strict -k --nofp --threads 4 TenderbakeFrames.tla)
```

The paired SMT check used the development `tlaps_smt_compare.py` helper.
To repeat it, set `SMT_COMPARE` in a checkout with that helper and its
matching InVeil API. The bounded BFS runner uses the tools on `main`.

```sh
PYTHONPATH=src:. .venv/bin/python "$SMT_COMPARE" \
  benchmark/bft/tenderbake/Tenderbake.lean benchmark/bft/tenderbake/smt.toml \
  --tlapm "$(command -v tlapm)" --jobs 4 --smt-timeout 3
```

Check executable extraction and the symbolic regression from the shared model.

```sh
scratch=$(mktemp -d)
python3 - "$scratch/TenderbakeCheck.lean" <<'PY'
import sys
from pathlib import Path

root = Path("benchmark/bft/tenderbake")
model = (root / "Tenderbake.lean").read_text()
support = (root / "Support.lean").read_text()
marker = "-- INVEIL_CHECK"
checks = "\n".join((
    "#print axioms configuredTheory_assumptions",
    "#print axioms TenderbakeData.handleEvent_split",
    "#print axioms TenderbakeData.advanceState_split",
    "#gen_executable",
))
Path(sys.argv[1]).write_text(model.replace(marker, f"{marker}\n{support}\n{checks}\n"))
regression = (root / "SymbolicAssumptions.check.lean").read_text()
Path(sys.argv[1] + ".regression.lean").write_text(
    model.replace(marker, f"{marker}\n{support}\n{regression}\n")
)
PY
lake env lean "$scratch/TenderbakeCheck.lean"
lake env lean "$scratch/TenderbakeCheck.lean.regression.lean"
```
