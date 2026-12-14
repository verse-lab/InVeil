# Experiment results

Each experiment stores its Lean proofs in `proofs/<package>/`. Start with
`Safety.lean` for safety or `Liveness.lean` for liveness.

## TLAPS-Bench

On [TLAPS-Bench](TLAPS-Bench/), InVeil solved **92 of 94 specifications**.
The TLAPS harness solved 90. InVeil proved the two cases where the harness
timed out, ZooKeeper and CCF Raft.

The 94 specifications produce 95 tasks because etcd Raft has separate safety
and liveness goals. InVeil proved safety for etcd Raft and found a
counterexample to liveness.

| Outcome | InVeil | TLAPS harness |
| --- | ---: | ---: |
| Proved | 92 | 90 |
| Found a counterexample | 3 | 0 |
| Timed out | 0 | 2 |
| No run recorded | 0 | 3 |

Both tools used [the same hardware, agent models and 12-hour limit](TLAPS-Bench/README.md#main-comparison-settings).

## Ablation experiments

Each [study](ablation/) compares configurations on the same tasks.
Time and cost differences are totals across all attempts, including timeouts.

| Study | Tasks | Result |
| --- | ---: | --- |
| [Abstraction](ablation/abstraction/) | 10 | Refinement chains solved all 10 cases. Direct inference solved 9 and timed out on CCF Raft. |
| [Premise selection and goal framing](ablation/premise-selection/) | 10 | Enabling both features raised the number solved from 9 to 10 and reduced agent time by 14%. |
| [Given invariants](ablation/given-invariant/) | 10 | Both tools proved all 10 cases. InVeil cost 40% less and used 70% less agent time than the TLAPS harness. |
| [LTL library](ablation/ltl-library/) | 5 | All four configurations solved all five liveness tasks. The full Lentil library used 36% less time than syntax alone. |

## Byzantine fault tolerance

In the [BFT case studies](bft/), InVeil proved safety for **nine Veil models**
and found violations in two published TLA+ models. The PBFT trace violates
`OneResultInv` and the Tenderbake trace violates `Validity`.

## Counterexamples

The [six counterexample cases](counterexamples/) include three from TLAPS-Bench
(etcd Raft, PirateShip and ZooKeeper LowLevel), two from the BFT studies
(PBFT and Tenderbake) and one additional invariant check.
In the [I3DP case](counterexamples/I3DP/), a single step in a four-server
MongoLoglessDynamicRaft model shows that the proposed invariant is not inductive.
