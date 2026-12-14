# Byzantine fault tolerance benchmarks

| Protocol | Veil input | Archived result |
| --- | --- | --- |
| Ben-Or | [BenOr83.lean](ben_or83/BenOr83.lean) | [Proof](../../results/bft/proofs/ben-or-83/Safety.lean) |
| Tendermint | [TendermintSingle.lean](tendermint/TendermintSingle.lean) | [Proof](../../results/bft/proofs/tendermint/Safety.lean) |
| HotStuff | [HotStuff.lean](hotstuff/HotStuff.lean) | [Proof](../../results/bft/proofs/hotstuff/Safety.lean) |
| DAG-Rider | [DagRider.lean](dag_rider/DagRider.lean) | [Proof](../../results/bft/proofs/dag-rider/Safety.lean) |
| Bullshark | [Bullshark.lean](bullshark/Bullshark.lean) | [Proof](../../results/bft/proofs/bullshark/Safety.lean) |
| Cordial Miners | [CordialMiners.lean](cordial_miners/CordialMiners.lean) | [Proof](../../results/bft/proofs/cordial-miners/Safety.lean) |
| Mysticeti | [Mysticeti.lean](mysticeti/Mysticeti.lean) | [Proof](../../results/bft/proofs/mysticeti/Safety.lean) |
| Dugong | [DugongDecider.lean](dugong_decider/DugongDecider.lean) | [Proof](../../results/bft/proofs/dugong-decider/Safety.lean) |
| Hydrozoan | [Hydrozoan.lean](hydrozoan/Hydrozoan.lean) | [Proof](../../results/bft/proofs/hydrozoan/Safety.lean) |
| PBFT | [Pbft.lean](pbft/Pbft.lean) | [TLA+ counterexamples to OneResultInv](../../results/counterexamples/pbft-counterexamples/counterexamples/) |
| Tenderbake | [Tenderbake.lean](tenderbake/Tenderbake.lean) | [TLA+ counterexamples](../../results/counterexamples/tenderbake-counterexamples/counterexamples/) |

Tenderbake has two distinct tasks. The Veil model checks `Agreement`.
For the reported `Validity` violation, use the [original TLA+ model](../../results/counterexamples/tenderbake-counterexamples/Tenderbake.tla)
and its [TLC configuration](../../results/counterexamples/tenderbake-counterexamples/MC_safety.cfg).

## Additional inputs

- [Steelhead](steelhead/) covers agreement and integrity for the Mysticeti/Mahi-Mahi pair.
- [NEO dBFT 2.0](dbft/) models one block across multiple views.
- Tendermint variants cover [one round](tendermint_1round/),
  [agreement](tendermint_agreement/), [accountability](tendermint_accountability/),
  [Byzantine validators](tendermint_byzantine/) and [partial synchrony](tendermint_partialsync/).

## Running a package

From the repository root, prepare an input without starting an agent, or
check its finite instance locally after [setup](../../README.md#set-up-inveil).

```sh
python3 scripts/infer benchmark/bft/ben_or83 --prepare-only
./inveil validate-protocol benchmark/bft/ben_or83/inference.json
```

## Finite validation scope

The supplied profiles found no safety violation. Five passed strict
`validate-protocol` checks. The other thirteen exited nonzero because the
search stopped at a depth bound or some actions never fired.

| Search and action coverage | Packages |
| --- | --- |
| Exhaustive, all actions fired | Ben-Or, HotStuff, dBFT, single-height Tendermint, one-round Tendermint |
| Exhaustive, some actions never fired | Cordial Miners, Mysticeti, Dugong, Hydrozoan, PBFT and the Tendermint accountability, agreement, Byzantine and partial synchrony variants |
| Depth bound, all actions fired | Tenderbake |
| Depth bound, some actions never fired | DAG-Rider, Bullshark, Steelhead |

Read `exhaustive` and `dead_actions` alongside `holds`. These checks cover
only the selected finite instances. For example, the PBFT profile has one
replica and cannot reproduce the multi-replica counterexample. Each
package's `PORTING_NOTES.md` explains its validation scope.
