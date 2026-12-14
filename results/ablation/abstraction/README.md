# Abstraction

We compared invariant inference on the original model with inference on a
simplified model connected to the original by a refinement chain. Both
configurations used prover subagents and a 12-hour limit per specification.

**The refinement chain solved all 10 cases.** Plain inference timed out
on CCF Raft. Across all attempts, abstraction reduced total cost by 10%
and increased total agent time by 2%.

| Specification | Plain inference | Refinement chain |
| --- | --- | --- |
| ZooKeeper protocol | [$126.12 · 311.0 min](proofs/zookeeper-protocol-direct/Safety.lean) | [$110.85 · 390.0 min](../../TLAPS-Bench/proofs/zookeeper-protocol-chain/Safety.lean) |
| CCF Raft | Unsolved · $107.62 · 713.0 min | [$121.35 · 576.1 min](../../TLAPS-Bench/proofs/ccf-raft-chain/Safety.lean) |
| HashiCorp Raft | [$77.75 · 189.6 min](proofs/hashicorp-raft-direct/Safety.lean) | [$42.38 · 151.8 min](../../TLAPS-Bench/proofs/hashicorp-raft-chain/Safety.lean) |
| MongoDB distributed transactions | [$16.49 · 115.2 min](proofs/mongodb-distributed-transactions-direct/Safety.lean) | [$16.29 · 121.5 min](../../TLAPS-Bench/proofs/mongodb-distributed-transactions-chain/Safety.lean) |
| OpenAddressing | [$14.32 · 62.9 min](proofs/openaddressing-direct/Safety.lean) | [$17.38 · 80.9 min](../../TLAPS-Bench/proofs/openaddressing-chain/Safety.lean) |
| Tencent Paxos | [$3.53 · 14.6 min](proofs/tencent-paxos-direct/Safety.lean) | [$4.69 · 24.8 min](../../TLAPS-Bench/proofs/tencent-paxos-chain/Safety.lean) |
| Bosco Byzantine consensus | [$2.69 · 11.3 min](proofs/bosco-byzantine-consensus-direct/Safety.lean) | [$2.49 · 14.1 min](../../TLAPS-Bench/proofs/bosco-byzantine-consensus-chain/Safety.lean) |
| Sailfish BFT consensus | [$12.71 · 37.5 min](proofs/sailfish-bft-consensus-direct/Safety.lean) | [$14.62 · 42.1 min](../../TLAPS-Bench/proofs/sailfish-bft-consensus-chain/Safety.lean) |
| Walgit WAL | [$10.71 · 83.0 min](proofs/walgit-wal-direct/Safety.lean) | [$11.12 · 91.3 min](../../TLAPS-Bench/proofs/walgit-wal-chain/Safety.lean) |
| SlateDB WAL (fixed) | [$32.11 · 175.4 min](proofs/slatedb-wal-fixed-direct/Safety.lean) | [$22.75 · 262.6 min](../../TLAPS-Bench/proofs/slatedb-wal-fixed-chain/Safety.lean) |
| **Total** | **9/10 solved · USD 404.05 · 1,713.5 min** | **10/10 solved · USD 363.92 · 1,755.2 min** |
