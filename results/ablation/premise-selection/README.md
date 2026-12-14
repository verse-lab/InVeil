# Premise selection and goal framing

We ran the refinement chain with both features enabled and with both
disabled. Both configurations used prover subagents.

**Enabling both features saved 294.7 agent minutes (14%) and 51.1 million
tokens (10%).** InVeil also solved CCF Raft, which timed out with both
features disabled.

| Specification | Both disabled | Both enabled |
| --- | --- | --- |
| OpenAddressing | [$21.05 · 87.5 min](proofs/openaddressing-premises-off/Safety.lean) | [$17.38 · 80.9 min](../../TLAPS-Bench/proofs/openaddressing-chain/Safety.lean) |
| HashiCorp Raft | [$47.83 · 143.3 min](proofs/hashicorp-raft-premises-off/Safety.lean) | [$42.38 · 151.8 min](../../TLAPS-Bench/proofs/hashicorp-raft-chain/Safety.lean) |
| Walgit WAL | [$12.95 · 99.1 min](proofs/walgit-wal-premises-off/Safety.lean) | [$11.12 · 91.3 min](../../TLAPS-Bench/proofs/walgit-wal-chain/Safety.lean) |
| ZooKeeper protocol | [$147.27 · 513.8 min](proofs/zookeeper-protocol-premises-off/Safety.lean) | [$110.85 · 390.0 min](../../TLAPS-Bench/proofs/zookeeper-protocol-chain/Safety.lean) |
| Tencent Paxos | [$4.02 · 14.6 min](proofs/tencent-paxos-premises-off/Safety.lean) | [$4.69 · 24.8 min](../../TLAPS-Bench/proofs/tencent-paxos-chain/Safety.lean) |
| CCF Raft | Unsolved · $84.11 · 713.5 min | [$121.35 · 576.1 min](../../TLAPS-Bench/proofs/ccf-raft-chain/Safety.lean) |
| Bosco Byzantine consensus | [$5.11 · 20.6 min](proofs/bosco-byzantine-consensus-premises-off/Safety.lean) | [$2.49 · 14.1 min](../../TLAPS-Bench/proofs/bosco-byzantine-consensus-chain/Safety.lean) |
| Sailfish BFT consensus | [$14.08 · 52.8 min](proofs/sailfish-bft-consensus-premises-off/Safety.lean) | [$14.62 · 42.1 min](../../TLAPS-Bench/proofs/sailfish-bft-consensus-chain/Safety.lean) |
| MongoDB distributed transactions | [$20.97 · 132.3 min](proofs/mongodb-distributed-transactions-premises-off/Safety.lean) | [$16.29 · 121.5 min](../../TLAPS-Bench/proofs/mongodb-distributed-transactions-chain/Safety.lean) |
| SlateDB WAL (fixed) | [$44.03 · 272.4 min](proofs/slatedb-wal-fixed-premises-off/Safety.lean) | [$22.75 · 262.6 min](../../TLAPS-Bench/proofs/slatedb-wal-fixed-chain/Safety.lean) |
| **Total** | **9/10 solved · USD 401.42 · 2,049.9 min** | **10/10 solved · USD 363.92 · 1,755.2 min** |
