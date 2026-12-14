# Byzantine fault tolerance case studies

InVeil proved the safety properties of nine Veil models and found safety
violations in two published TLA+ models. The counterexamples concern the
models and do not establish flaws in the protocols.

| Protocol | Source | Actions | Clauses | Model validation | Result | Agent min | USD |
| --- | --- | ---: | ---: | --- | --- | ---: | ---: |
| [Ben-Or](../../benchmark/bft/ben_or83/) | TLA+ | 4 | 21 | TLC parity | [Proved](proofs/ben-or-83/Safety.lean) | 43.8 | 6.18 |
| [Tendermint](../../benchmark/bft/tendermint/) | TLA+ | 11 | 22 | TLC parity | [Proved](proofs/tendermint/Safety.lean) | 25.9 | 4.71 |
| [HotStuff](../../benchmark/bft/hotstuff/) | TLA+ | 2 | 17 | TLC parity | [Proved](proofs/hotstuff/Safety.lean) | 21.6 | 3.58 |
| [DAG-Rider](../../benchmark/bft/dag_rider/) | TLA+ | 6 | 23 | TLC parity | [Proved](proofs/dag-rider/Safety.lean) | 55.5 | 5.62 |
| [Bullshark](../../benchmark/bft/bullshark/) | TLA+ | 6 | 22 | TLC parity | [Proved](proofs/bullshark/Safety.lean) | 89.5 | 8.14 |
| [Cordial Miners](../../benchmark/bft/cordial_miners/) | TLA+ | 3 | 29 | TLC parity | [Proved](proofs/cordial-miners/Safety.lean) | 60.7 | 7.70 |
| [Mysticeti](../../benchmark/bft/mysticeti/) | Lean | 3 | 14 | Differential testing | [Proved](proofs/mysticeti/Safety.lean) | 52.9 | 5.21 |
| [Dugong](../../benchmark/bft/dugong_decider/) | Lean | 3 | 4 | Differential testing | [Proved](proofs/dugong-decider/Safety.lean) | 35.0 | 8.23 |
| [Hydrozoan](../../benchmark/bft/hydrozoan/) | Lean | 3 | 22 | Equivalence proof | [Proved](proofs/hydrozoan/Safety.lean) | 63.9 | 8.68 |
| [PBFT](../../benchmark/bft/pbft/) | TLA+ | 20 | — | TLC parity | [Violation · 44 steps](../counterexamples/pbft-counterexamples/counterexamples/) | — | — |
| [Tenderbake](../../benchmark/bft/tenderbake/) | TLA+ | 14 | — | TLC parity | [Violation · 26 steps](../counterexamples/tenderbake-counterexamples/counterexamples/) | — | — |

The PBFT trace violates `OneResultInv`. The Tenderbake trace violates
`Validity` in the [original TLA+ model](../counterexamples/tenderbake-counterexamples/Tenderbake.tla).
The Veil benchmark checks `Agreement`.

## Model validation

- **TLC parity** compares reachable states at each depth on small instances
  and checks the safety obligations against the TLA+ model.
- **Differential testing** compares the Veil model with the source's executable
  Lean definitions.
- **Equivalence proof** establishes that Hydrozoan reaches exactly the valid
  block configurations and makes the same decisions as its Lean source.

The clause counts exclude the stated safety properties.
