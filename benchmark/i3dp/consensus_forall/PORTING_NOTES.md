# consensus_forall → Veil

## Status

`ConsensusForall.lean` ports all of `consensus_forall.tla`'s `Init` and `Next`: the six actions
`SendRequestVote`, `SendVote`, `RecvVote`, `ChooseVotingQuorum`, `BecomeLeader` and `Decide`. The
property is the source's `Safety`. The package holds no invariant, lemma or hint. `TypeOK`,
`TypeOKRandom`, `NoLeader`, `Symmetry` and `NextUnchanged` are not ported.

## Source

`reference/consensus_forall.tla` and `reference/consensus_forall.cfg`, verbatim from
will62794/endive, `benchmarks/`, at `8b6f2abd1988eeb308f965813635e9871f253e2d` (see
[reference/SOURCE.md](reference/SOURCE.md)). Only these two files were read.

## Mapping

| TLA+ | Veil |
| --- | --- |
| `CONSTANT Node`, `Value` | sorts `node`, `value` |
| `CONSTANT Quorum` | sort `quorum` with `instantiate qm : Membership node quorum` (`n ∈ Q`) |
| `vote_request_msg`, `vote_msg`, `votes` ⊆ `Node \X Node` | `relation _ : node → node → Bool`; `<<i,j>> \in S` is `S i j` |
| `decided` ⊆ `Node \X Value` | `relation decided : node → value → Bool` |
| `voted`, `leader` ∈ `[Node -> BOOLEAN]` | `relation _ : node → Bool` |
| `voting_quorum` | `individual voting_quorum : quorum` |
| `Init` | `after_init`; `voting_quorum \in Quorum` is `voting_quorum := *` |
| `XAction == \E i,j \in Node : X(i,j)` | `action X (i j : node)`, the `\E` as parameters |
| `ChooseVotingQuorum`'s `\E Q \in Quorum` | local choice `let Q : quorum :| ∀ v, v ∈ Q → votes i v` |
| `BecomeLeader`'s `voting_quorum # {}` | `require ∃ n, n ∈ voting_quorum`, kept as written |
| `Safety` | `safety [Safety]`, the same formula |

Each action's guards and updates are the source's, in its tuple order (`SendVote(src,dst)` reads
`vote_request_msg dst src` and writes `vote_msg src dst`; `RecvVote(i,sender)` reads
`vote_msg sender i` and writes `votes i sender`). An unwritten field is `UNCHANGED`.

## Assumptions and restrictions

- **Added assumption `[QuorumIntersection]`**: `∀ Q1 Q2 : quorum, ∃ n, n ∈ Q1 ∧ n ∈ Q2`. The source
  has no `ASSUME`. Reason: without it the property fails in the source. TLC on the source with
  `Quorum = {{n1},{n2,n3}}` (`reference/tlc/MC_n3v2_disjoint.cfg`, otherwise as `MC_n3v2.cfg`)
  reports `Invariant Safety is violated` with a 15-state trace ending in
  `decided = {<<n1, v1>>, <<n2, v2>>}`. The cfg's `Quorum` satisfies the assumption.
- **Sort facts.** A Veil sort is inhabited, so `Quorum # {}`. With `Quorum = {}` the source has no
  initial state (`voting_quorum \in Quorum`), so this drops only an instance without behaviours.
  Each quorum is a set of nodes through `qm`, as `Quorum \subseteq SUBSET Node` intends.
- **No encoding laws.** The quorum sort is not assumed extensional; an interpretation with two
  quorum elements of equal membership only duplicates states. The finite instance
  (`MinQuorum`) is extensional.
- **Bounds.** The source has no protocol bounds; the cfg's finite `Node`, `Value` and `Quorum` are
  the instance (`instance.toml`). The cfg's `SYMMETRY` is dropped for raw counts. TLC checks deadlock
  (no `CHECK_DEADLOCK` line) and finds none; Veil has no `termination` clause.

## Support and instance

`Support.lean` interprets `node` as `Fin n`, `value` as `Fin v` and `quorum` as
`MinQuorum (Fin n)` (the sets of exactly `n / 2 + 1` nodes; for `n = 3` the cfg's
`{{n1,n2},{n1,n3},{n2,n3}}`). The theory is empty. `configuredAssumptions` proves the model's
generated `Assumptions` for every `n` and `v` from `MinQuorum.quorum_intersection`; the 3-node,
2-value theory `n3v2Theory` is registered as `ConfiguredAssumptions`. `instance.toml` and
`Validate.check.lean` are the cfg's instance: node 0..2 is n1..n3, value 0..1 is v1..v2.

## SMT comparison

`scripts/benchmark/tlaps_smt_compare.py` with [`smt.toml`](smt.toml), `--jobs 2 --threads 1
--smt-timeout 3`, `tlapm` `290e5f0`. Context: the source's `TypeOK` (the sorts of the Veil state;
a premise here, not a goal). Facts: `QuorumIntersection` and `ConstantSorts`
(`Quorum # {} /\ Quorum \subseteq SUBSET Node`) from `reference/smt/ConsensusForallSmt.tla`.
`reference/smt/Randomization.tla` is a stub of TLC's module, which tlapm does not ship; the source
uses it only in `TypeOKRandom`.

| SMT time limit | Veil proved | TLAPS proved | Gap |
| --- | --- | --- | --- |
| 3 s | 6 / 7 (85.7 %) | 6 / 7 (85.7 %) | 0 pp |

All 7 goals (init and 6 actions × `Safety`) were mapped and translated, with no translation error
and no dropped hypothesis. Both sides fail on `Decide` × `Safety` (Veil `unknown`, TLAPS timeout).

## TLC and Veil

TLC 2.19, `-workers 2`, on `reference/tlc/MC_n3v2.cfg` (the upstream cfg without `SYMMETRY`).
Per-depth TLC counts from `reference/tlc/levels.sh`; Veil's from `validate-protocol`'s `levels`.
Cumulative distinct states, depth 0 the initial states:

| Instance | Depths | TLC | Veil |
| --- | --- | --- | --- |
| `MC_n3v2` (Node = {n1,n2,n3}, Value = {v1,v2}, cfg's Quorum) | 0–17, closed | 3, 30, 165, 660, 2091, 5466, 12117, 23169, 38667, 56994, 75183, 90222, 100653, 106926, 110247, 111669, 112074, 112128 | same; 112,128, exhaustive |

`Safety` holds on both.

**Coverage** (TLC `-coverage`, distinct new : generated; Veil `action_coverage`):
`SendRequestVote` 1,581 : 1,009,152 (Veil 1,009,152), `SendVote` 23,108 : 115,776 (115,776),
`RecvVote` 74,453 : 259,200 (259,200), `ChooseVotingQuorum` 0 : 31,104 (31,104),
`BecomeLeader` 4,118 : 18,432 (18,432), `Decide` 8,865 : 9,216 (9,216). Every action fires.
TLC attributes no new distinct state to `ChooseVotingQuorum`, so the level counts do not exercise
its update; the evidence for that action is the exact match of Veil's `action_coverage` with TLC's
generated count (31,104).

**Mutation check.** Deleting `SendVote`'s guard `~voted[src]` (one vote per node) from a scratch
copy of the source, TLC on `MC_n3v2.cfg` reports `Invariant Safety is violated` (17-state trace
ending in `decided = {<<n1, v2>>, <<n2, v1>>}`); the source closes at 112,128 states with no
violation.

## validate-protocol

`inveil validate-protocol benchmark/i3dp/consensus_forall/inference.json`: exit 0, exhaustive,
112,128 states, no violation, no error, no dead action.

## check-invariants

`inveil check-invariants benchmark/i3dp/consensus_forall/inference.json concrete` with no
invariant: 14 obligations (7 groups × `doesNotThrow`, `Safety`); 13 proven, 1 failed:
`Decide` × `Safety`, with a counterexample to induction. `Safety` alone is not inductive.

## Reproduction

From the repository root, with `TLA2TOOLS` pointing to `tla2tools.jar`:

```bash
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/i3dp/consensus_forall/ConsensusForall.lean benchmark/i3dp/consensus_forall/smt.toml \
  --jobs 2 --threads 1 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out /tmp/cf-smt
inveil validate-protocol benchmark/i3dp/consensus_forall/inference.json
inveil check-invariants benchmark/i3dp/consensus_forall/inference.json concrete

cd benchmark/i3dp/consensus_forall/reference
mkdir -p /tmp/cf-tlc && cp consensus_forall.tla tlc/MC_n3v2.cfg tlc/MC_n3v2_disjoint.cfg /tmp/cf-tlc/
(cd /tmp/cf-tlc && java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -coverage 1 -config MC_n3v2.cfg consensus_forall.tla)
(cd /tmp/cf-tlc && java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config MC_n3v2_disjoint.cfg consensus_forall.tla)
tlc/levels.sh n3v2 17

# Mutation check: SendVote without ~voted[src]
mkdir -p /tmp/cf-mut && sed 's/^    \/\\ ~voted\[src\]$/    \/\\ TRUE/' consensus_forall.tla > /tmp/cf-mut/consensus_forall.tla
cp tlc/MC_n3v2.cfg /tmp/cf-mut/ && (cd /tmp/cf-mut && java -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -config MC_n3v2.cfg consensus_forall.tla)
```
