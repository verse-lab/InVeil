# TLAPS-Bench models

These are the Veil translations of the [TLAPS-Bench tasks](https://github.com/specular-org/TLAPS-Bench)
used in the [main comparison](../../results/TLAPS-Bench/).

[SlateDBWAL_fixed](SlateDBWAL_fixed/) applies the fix described in
[Example 9 of the TLAPS-Bench paper](https://arxiv.org/pdf/2611.02849#page=28).
The writer checks its epoch after replaying the write-ahead log.

## Liveness examples

Start with the [ticket lock model](ivy_examples_ticket/ivy_examples_ticket.lean).
Compare `MutualExclusion` (two threads cannot enter together) with
`NonStarvation` (a waiting thread eventually enters under the stated fairness
assumption). The [saved proof](../../results/TLAPS-Bench/proofs/ticket-lock/Liveness.lean)
uses the number of tickets ahead of the waiting thread as a progress measure.

| Example | Goal to find in the model |
| --- | --- |
| [Peterson](Peterson/) and [two-thread mutex](two_thread_mutex/) | `Liveness` |
| [Ticket lock](ivy_examples_ticket/) and [nested ticket lock](ivy_examples_ticket_nested/) | `NonStarvation` |
| [Alternating bit](ivy_examples_alternating_bit_protocol/) | `DataDelivery` |
| [Hybrid reliable broadcast](ivy_examples_hybrid_reliable_broadcast_cisa/) | `Correctness`, `Relay` |
| [Split queue](ivy_examples_split_queue_2_new/) | `WorkCompletion` |
| [Ivy TLB](ivyTLB/) | `NonStarvation` |
| [BufferedRandomAccessFile](tlaplus_examples_braf/) | `Inv2CanAlwaysBeRestored` |
| [FLASH](FlashProtocol/) | Eight goals ending in `Progress` |
| [Paxos consensus](tlaplus_examples_Paxos/ConsensusLiveness/) | `LivenessTheorem` |
| [Byzantine Paxos consensus](tlaplus_examples_byzpaxos/Consensus/) and [voting](tlaplus_examples_byzpaxos/VoteProof/) | `Liveness` |
| [FiniteMonotonic](tlaplus_examples_FiniteMonotonic/) | `Convergence` in [CRDT](tlaplus_examples_FiniteMonotonic/CRDT.lean) and `OGLiveness` in [gossip](tlaplus_examples_FiniteMonotonic/CRDTGossip.lean) |
| [Synchronous](tlaplus_examples_ewd840/SyncTerminationDetection_proof/) and [asynchronous](tlaplus_examples_ewd998/AsyncTerminationDetection_proof/) termination detection | `Liveness` and `Live`, respectively |
| [etcd Raft](etcd_raft/CommitLiveness/) | `CommitLiveness` · [counterexample](../../results/counterexamples/etcd-raft/) |

See the [upstream license](UPSTREAM-LICENSE), [attributions](NOTICE)
and [third-party licenses](LICENSES/).
