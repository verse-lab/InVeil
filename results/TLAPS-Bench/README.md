# TLAPS-Bench results

**InVeil solved 92 of 94 specifications** and the
[TLAPS-Bench v2.0.0 harness](https://github.com/specular-org/TLAPS-Bench/releases/tag/v2.0.0)
solved 90. InVeil solved the two cases the harness left open,
[ZooKeeper](proofs/zookeeper-protocol-chain/Safety.lean) and [CCF Raft](proofs/ccf-raft-chain/Safety.lean).

InVeil also found [three property violations](../counterexamples/).
The 95 tasks include separate safety and liveness checks for etcd Raft.
A dash indicates that no harness run was recorded.

<details>
<summary>Show all 95 results with costs, agent times and saved files</summary>

| Specification | TLAPS harness | InVeil |
| --- | --- | --- |
| [FLASH Cache coherence](https://github.com/tlaplus/Examples/blob/a94afef81388fe268528781cfb7ce207fa8bcac1/specifications/FlashProtocol/FlashWithMutex.tla) | [Solved · $45.91 · 302 min](tlaps/flash-cache-coherence/) | [Solved · $14.66 · 177.2 min](proofs/flash-cache-coherence) |
| [ZooKeeper protocol](https://github.com/Disalg-ICS-NJU/zookeeper-tla-spec/blob/9e9eb2e6ce1019fe70b6f5002aa5927e037fddf6/high-level-spec/Zab.tla) | [Unsolved · $124.27 · 720 min](tlaps/zookeeper-protocol/) | [Solved · $110.85 · 390 min](proofs/zookeeper-protocol-chain/Safety.lean) |
| [Cahill’s serializable snapshot isolation](https://github.com/pron/amazon-snapshot-spec/blob/9c60cb18151889d7b4c0a4ffd7de0b6fc2db0fb2/serializableSnapshotIsolation.tla) | [Solved · $26.75 · 293.1 min](tlaps/cahill-s-serializable-snapshot-isolation/) | [Solved · $25.42 · 129 min](proofs/cahills-serializable-snapshot-isolation-chain/Safety.lean) |
| [Ivy TLB](https://github.com/kenmcmil/ivy/blob/8858a0241ed37141757b7a051acc24c58e49c2f3/examples/liveness/tlb.ivy) | [Solved · $48.80 · 232.1 min](tlaps/ivy-tlb/) | [Solved · $19.52 · 69.9 min](proofs/ivy-tlb) |
| [OpenAddressing](https://github.com/lemmy/Examples/blob/42c1c0b294757cf219536a1a84c442c533952050/specifications/TLC/OpenAddressing.tla) | [Solved · $36.61 · 460.5 min](tlaps/openaddressing/) | [Solved · $17.38 · 80.9 min](proofs/openaddressing-chain/Safety.lean) |
| [etcd Raft (safety)](https://github.com/etcd-io/raft/blob/1931ff5beacc1e2539003c0c70f096285f04c425/tla/etcdraft.tla) | [Solved · $110.55 · 669.5 min](tlaps/etcd-raft/) | [Solved · $21.48 · 129.8 min](proofs/etcd-raft-safety-chain/Safety.lean) |
| [etcd Raft (liveness)](https://github.com/specular-org/TLAPS-Bench/blob/548406c6bc88c379c1febf3521c3d06d6aca852c/benchmark/proof-from-scratch-module/etcd_raft/etcd_raft.tla) | — | [Violation found](../counterexamples/etcd-raft/) |
| [HashiCorp Raft](https://github.com/specula-org/specula-case-studies/blob/8885d2c0687d1e197f261585919718a035ce4464/systems/hashicorp-raft/modules/core/runs/case-studies-hashicorp-raft/spec/base.tla) | [Solved · $120.09 · 720 min](tlaps/hashicorp-raft/) | [Solved · $42.38 · 151.8 min](proofs/hashicorp-raft-chain/Safety.lean) |
| [ZooKeeper implementation](https://github.com/Disalg-ICS-NJU/zookeeper-tla-spec/blob/9e9eb2e6ce1019fe70b6f5002aa5927e037fddf6/low-level-spec/zk-3.7/ZkV3_7_0.tla) | — | [Violation found](../counterexamples/tlaps-bench-counterexamples/) |
| [MongoDB distributed transactions](https://github.com/mongodb-labs/vldb25-dist-txns/blob/74526c1201109405172eb845413154f547a815ee/MultiShardTxn.tla) | [Solved · $43.41 · 468.7 min](tlaps/mongodb-distributed-transactions/) | [Solved · $16.29 · 121.5 min](proofs/mongodb-distributed-transactions-chain/Safety.lean) |
| [CCF Raft](https://github.com/microsoft/CCF/blob/6a2dc420f0166c93f92b773aa49c5203b0767750/tla/consensus/ccfraft.tla) | [Unsolved · $114.32 · 720 min](tlaps/ccf-raft/) | [Solved · $121.35 · 576.1 min](proofs/ccf-raft-chain/Safety.lean) |
| [PirateShip consensus](https://github.com/PirateshipOrg/pirateship-tla/blob/19096c1de2f87c68a21311c9100a5bab423caa0e/pirateship.tla) | — | [Violation found](../counterexamples/tlaps-bench-counterexamples/pirateship-tla-counterexample/) |
| [Atomic Bakery](https://github.com/hengxin/tlaps-examples/blob/master/AtomicBakery/AtomicBakery.tla) | [Solved · $3.30 · 13.4 min](tlaps/atomic-bakery/) | [Solved · $1.33 · 4.9 min](proofs/atomic-bakery-chain/Safety.lean) |
| [Atomic Bakery (without SMT)](https://github.com/hengxin/tlaps-examples/blob/master/AtomicBakery/AtomicBakeryWithoutSMT.tla) | [Solved · $2.62 · 19.8 min](tlaps/atomic-bakery-without-smt/) | [Solved · $1.56 · 6.6 min](proofs/atomic-bakery-without-smt-chain/Safety.lean) |
| [Bakery (TLAPS example)](https://github.com/tlaplus/tlapm/blob/main/examples/Bakery.tla) | [Solved · $3.85 · 14.3 min](tlaps/bakery-tlaps-example/) | [Solved · $1.59 · 5.9 min](proofs/bakery-tlaps-example-chain/Safety.lean) |
| [Peterson](https://github.com/tlaplus/tlapm/blob/main/examples/Peterson.tla) | [Solved · $5.68 · 32.7 min](tlaps/peterson/) | [Solved · $3.07 · 9.8 min](proofs/peterson) |
| [Simple mutex](https://github.com/tlaplus/tlapm/blob/main/examples/SimpleMutex.tla) | [Solved · $1.17 · 20.4 min](tlaps/simple-mutex/) | [Solved · $0.64 · 1.5 min](proofs/simple-mutex-chain/Safety.lean) |
| [Bakery (TLA+ example)](https://github.com/tlaplus/Examples/blob/master/specifications/Bakery-Boulangerie/Bakery.tla) | [Solved · $4.27 · 18.5 min](tlaps/bakery-tla-example/) | [Solved · $1.26 · 4.3 min](proofs/bakery-tla-example-chain/Safety.lean) |
| [Boulangerie](https://github.com/tlaplus/Examples/blob/master/specifications/Bakery-Boulangerie/Boulanger.tla) | [Solved · $4.70 · 20.4 min](tlaps/boulangerie/) | [Solved · $2.68 · 16.9 min](proofs/boulangerie-chain/Safety.lean) |
| [Lamport mutex](https://github.com/tlaplus/Examples/blob/master/specifications/lamport_mutex/LamportMutex_proofs.tla) | [Solved · $8.17 · 35.3 min](tlaps/lamport-mutex/) | [Solved · $3.65 · 27.8 min](proofs/lamport-mutex-chain/Safety.lean) |
| [Lock](https://github.com/tlaplus/Examples/blob/master/specifications/locks_auxiliary_vars/Lock.tla) | [Solved · $0.67 · 1.9 min](tlaps/lock/) | [Solved · $0.66 · 1.4 min](proofs/lock-chain/Safety.lean) |
| [LockHS](https://github.com/tlaplus/Examples/blob/master/specifications/locks_auxiliary_vars/LockHS.tla) | [Solved · $3.95 · 15.3 min](tlaps/lockhs/) | [Solved · $3.75 · 10.2 min](proofs/lockhs-chain) |
| [Peterson (auxiliary variables)](https://github.com/tlaplus/Examples/blob/master/specifications/locks_auxiliary_vars/Peterson.tla) | [Solved · $1.50 · 5.5 min](tlaps/peterson-auxiliary-variables/) | [Solved · $3.02 · 10.3 min](proofs/peterson-auxiliary-variables-chain) |
| [Two-thread mutex](https://github.com/anvil-verifier/anvil/blob/main/src/tla_demo.rs) | [Solved · $1.83 · 5.8 min](tlaps/two-thread-mutex/) | [Solved · $1.94 · 5.8 min](proofs/two-thread-mutex) |
| [Ticket lock](https://github.com/kenmcmil/ivy/blob/master/examples/liveness/ticket.ivy) | [Solved · $9.16 · 38.2 min](tlaps/ticket-lock/) | [Solved · $2.15 · 5.9 min](proofs/ticket-lock) |
| [Nested ticket lock](https://github.com/kenmcmil/ivy/blob/master/examples/liveness/ticket_nested.ivy) | [Solved · $11.16 · 40.2 min](tlaps/nested-ticket-lock/) | [Solved · $2.91 · 8 min](proofs/nested-ticket-lock) |
| [Allocator](https://github.com/tlaplus/tlapm/blob/main/examples/Allocator.tla) | [Solved · $1.70 · 5.2 min](tlaps/allocator/) | [Solved · $0.62 · 1.5 min](proofs/allocator-chain/Safety.lean) |
| [Allocator implementation](https://github.com/tlaplus/Examples/blob/master/specifications/allocator/AllocatorImplementation_proof.tla) | [Solved · $2.75 · 10.5 min](tlaps/allocator-implementation/) | [Solved · $1.42 · 4.9 min](proofs/allocator-implementation-chain/Safety.lean) |
| [Scheduling allocator](https://github.com/tlaplus/Examples/blob/master/specifications/allocator/SchedulingAllocator_proof.tla) | [Solved · $0.74 · 2.4 min](tlaps/scheduling-allocator/) | [Solved · $0.84 · 2.4 min](proofs/scheduling-allocator-chain/Safety.lean) |
| [Simple allocator](https://github.com/tlaplus/Examples/blob/master/specifications/allocator/SimpleAllocator_proof.tla) | [Solved · $1.11 · 3.3 min](tlaps/simple-allocator/) | [Solved · $0.63 · 1.4 min](proofs/simple-allocator-chain/Safety.lean) |
| [Barriers](https://github.com/tlaplus/Examples/blob/master/specifications/barriers/Barriers.tla) | [Solved · $4.77 · 21.4 min](tlaps/barriers/) | [Solved · $6.26 · 22.8 min](proofs/barriers-chain) |
| [Readers–writers](https://github.com/tlaplus/Examples/blob/master/specifications/ReadersWriters/ReadersWriters_proof.tla) | [Solved · $1.18 · 3.6 min](tlaps/readers-writers/) | [Solved · $0.85 · 2.4 min](proofs/readers-writers-chain/Safety.lean) |
| [Cigarette smokers](https://github.com/tlaplus/Examples/blob/master/specifications/CigaretteSmokers/CigaretteSmokers_proof.tla) | [Solved · $0.96 · 2.8 min](tlaps/cigarette-smokers/) | [Solved · $0.81 · 2.1 min](proofs/cigarette-smokers-chain/Safety.lean) |
| [LLVM libomp](https://github.com/specula-org/specula-case-studies/blob/8885d2c0687d1e197f261585919718a035ce4464/systems/libomp/modules/core/runs/case-studies-libomp/spec/base.tla) | [Solved · $10.48 · 73.4 min](tlaps/llvm-libomp/) | [Solved · $6.39 · 46.8 min](proofs/llvm-libomp-chain/Safety.lean) |
| [Blocking queue (fair)](https://github.com/lemmy/BlockingQueue/blob/main/BlockingQueueFair_proofs.tla) | [Solved · $1.56 · 7 min](tlaps/blocking-queue-fair/) | [Solved · $2.56 · 7.4 min](proofs/blocking-queue-fair-chain) |
| [Blocking queue (split)](https://github.com/lemmy/BlockingQueue/blob/main/BlockingQueueSplit_proofs.tla) | [Solved · $1.20 · 4 min](tlaps/blocking-queue-split/) | [Solved · $2.55 · 6.8 min](proofs/blocking-queue-split-chain) |
| [Blocking queue](https://github.com/lemmy/BlockingQueue/blob/main/BlockingQueue_proofs.tla) | [Solved · $0.89 · 3 min](tlaps/blocking-queue/) | [Solved · $1.07 · 3.8 min](proofs/blocking-queue-chain/Safety.lean) |
| [Disruptor (MPMC)](https://github.com/tlaplus/Examples/blob/master/specifications/Disruptor/Disruptor_MPMC.tla) | [Solved · $6.25 · 50.6 min](tlaps/disruptor-mpmc/) | [Solved · $3.52 · 17.6 min](proofs/disruptor-mpmc-chain/Safety.lean) |
| [Disruptor (SPMC)](https://github.com/tlaplus/Examples/blob/master/specifications/Disruptor/Disruptor_SPMC.tla) | [Solved · $7.50 · 38.5 min](tlaps/disruptor-spmc/) | [Solved · $1.67 · 7.7 min](proofs/disruptor-spmc-chain/Safety.lean) |
| [Split queue](https://github.com/kenmcmil/ivy/blob/master/examples/liveness/split_queue_2_new.ivy) | [Solved · $4.34 · 15.2 min](tlaps/split-queue/) | [Solved · $2.73 · 8.2 min](proofs/split-queue) |
| [TLC DiskStateQueue](https://github.com/tlaplus/tlaplus/blob/f959b37fb8dcd62a236abb6d0ca4c1cff7c96b55/tlatools/org.lamport.tlatools/spec/queue/DiskStateQueueWorkload.tla) | [Solved · $24.58 · 163.1 min](tlaps/tlc-diskstatequeue/) | [Solved · $5.84 · 56.3 min](proofs/tlc-diskstatequeue-chain/Safety.lean) |
| [B-tree](https://github.com/tlaplus/Examples/blob/master/specifications/btree/btree.tla) | [Solved · $17.52 · 97.1 min](tlaps/b-tree/) | [Solved · $12.86 · 77.4 min](proofs/b-tree-chain/Safety.lean) |
| [Key-value store](https://github.com/tlaplus/Examples/blob/master/specifications/KeyValueStore/KeyValueStore_proof.tla) | [Solved · $0.84 · 2.6 min](tlaps/key-value-store/) | [Solved · $0.75 · 2.4 min](proofs/key-value-store-chain/Safety.lean) |
| [German control](https://github.com/tlaplus/Examples/blob/91c22ea537853196ed1e03e9ad91693ec37642de/specifications/GermanProtocol/GermanControl.tla) | [Solved · $2.53 · 10.9 min](tlaps/german-control/) | [Solved · $1.07 · 4.4 min](proofs/german-control-chain/Safety.lean) |
| [German data](https://github.com/tlaplus/Examples/blob/91c22ea537853196ed1e03e9ad91693ec37642de/specifications/GermanProtocol/GermanData.tla) | [Solved · $3.14 · 10.6 min](tlaps/german-data/) | [Solved · $4.02 · 10.6 min](proofs/german-data-chain) |
| [Paxos: Consensus (TLAPS example)](https://github.com/hengxin/tlaps-examples/blob/master/Paxos/Consensus.tla) | [Solved · $0.70 · 3 min](tlaps/paxos-consensus-tlaps-example/) | [Solved · $0.62 · 1.4 min](proofs/paxos-consensus-tlaps-example-chain/Safety.lean) |
| [Paxos](https://github.com/hengxin/tlaps-examples/blob/master/Paxos/Paxos.tla) | [Solved · $5.00 · 17.5 min](tlaps/paxos/) | [Solved · $2.74 · 7.8 min](proofs/paxos-chain) |
| [Paxos (history variable)](https://github.com/hengxin/tlaps-examples/blob/master/Paxos/PaxosHistVar.tla) | [Solved · $3.69 · 12.7 min](tlaps/paxos-history-variable/) | [Solved · $2.51 · 16.8 min](proofs/paxos-history-variable-chain/Safety.lean) |
| [Consensus: Consensus](https://github.com/tlaplus/tlapm/blob/main/examples_draft/consensus/Consensus.tla) | [Solved · $0.98 · 3 min](tlaps/consensus-consensus/) | [Solved · $0.65 · 1.4 min](proofs/consensus-consensus-chain/Safety.lean) |
| [Consensus: PaxosProof](https://github.com/tlaplus/tlapm/blob/main/examples_draft/consensus/PaxosProof.tla) | [Solved · $5.48 · 23.3 min](tlaps/consensus-paxosproof/) | [Solved · $3.96 · 10.2 min](proofs/consensus-paxosproof-chain) |
| [Consensus: Voting](https://github.com/tlaplus/tlapm/blob/main/examples_draft/consensus/Voting.tla) | [Solved · $2.47 · 9.5 min](tlaps/consensus-voting/) | [Solved · $2.77 · 8.1 min](proofs/consensus-voting-chain) |
| [Record](https://github.com/hengxin/tlaps-examples/blob/master/Record/Record.tla) | [Solved · $0.88 · 2.9 min](tlaps/record/) | [Solved · $1.42 · 3.9 min](proofs/record-chain) |
| [Paxos: Consensus (TLA+ example)](https://github.com/tlaplus/Examples/blob/master/specifications/Paxos/Consensus.tla) | [Solved · $0.79 · 2.6 min](tlaps/paxos-consensus-tla-example/) | [Solved · $1.11 · 2.8 min](proofs/paxos-consensus-tla-example) |
| [Paxos: Voting](https://github.com/tlaplus/Examples/blob/master/specifications/Paxos/Voting.tla) | [Solved · $2.73 · 13.6 min](tlaps/paxos-voting/) | [Solved · $2.22 · 7 min](proofs/paxos-voting-chain) |
| [Paxos lecture: Consensus](https://github.com/tlaplus/Examples/blob/master/specifications/PaxosHowToWinATuringAward/Consensus.tla) | [Solved · $0.35 · 1.2 min](tlaps/paxos-lecture-consensus/) | [Solved · $0.55 · 1.2 min](proofs/paxos-lecture-consensus-chain/Safety.lean) |
| [Paxos lecture: Voting](https://github.com/tlaplus/Examples/blob/master/specifications/PaxosHowToWinATuringAward/Voting.tla) | [Solved · $2.25 · 9.9 min](tlaps/paxos-lecture-voting/) | [Solved · $2.35 · 6.5 min](proofs/paxos-lecture-voting-chain) |
| [Paxos lecture: Voting proof](https://github.com/tlaplus/Examples/blob/master/specifications/PaxosHowToWinATuringAward/Voting_proof.tla) | [Solved · $1.00 · 3.6 min](tlaps/paxos-lecture-voting-proof/) | [Solved · $1.13 · 3.4 min](proofs/paxos-lecture-voting-proof-chain/Safety.lean) |
| [Tencent Paxos](https://github.com/Starydark/Tencent-Paxos-TLA/blob/master/TPaxosWithProof.tla) | [Solved · $4.63 · 19.1 min](tlaps/tencent-paxos/) | [Solved · $4.69 · 24.8 min](proofs/tencent-paxos-chain/Safety.lean) |
| [Byzantine Paxos: BPConProof](https://github.com/tlaplus/Examples/blob/master/specifications/byzpaxos/BPConProof.tla) | [Solved · $13.44 · 141.1 min](tlaps/byzantine-paxos-bpconproof/) | [Solved · $9.09 · 22.4 min](proofs/byzantine-paxos-bpconproof-chain) |
| [Byzantine Paxos: Consensus](https://github.com/tlaplus/Examples/blob/master/specifications/byzpaxos/Consensus.tla) | [Solved · $1.39 · 4.1 min](tlaps/byzantine-paxos-consensus/) | [Solved · $1.74 · 4.2 min](proofs/byzantine-paxos-consensus) |
| [Byzantine Paxos: PConProof](https://github.com/tlaplus/Examples/blob/master/specifications/byzpaxos/PConProof.tla) | [Solved · $0.46 · 1 min](tlaps/byzantine-paxos-pconproof/) | [Solved · $1.44 · 3.1 min](proofs/byzantine-paxos-pconproof-chain) |
| [Byzantine Paxos: VoteProof](https://github.com/tlaplus/Examples/blob/master/specifications/byzpaxos/VoteProof.tla) | [Solved · $11.41 · 53.5 min](tlaps/byzantine-paxos-voteproof/) | [Solved · $11.68 · 30.4 min](proofs/byzantine-paxos-voteproof) |
| [Byzantine reliable broadcast](https://github.com/tlaplus/Examples/blob/master/specifications/bcastByz/bcastByz.tla) | [Solved · $1.96 · 9.2 min](tlaps/byzantine-reliable-broadcast/) | [Solved · $2.41 · 8.7 min](proofs/byzantine-reliable-broadcast-chain) |
| [Bosco Byzantine consensus](https://github.com/tlaplus/Examples/blob/master/specifications/bosco/bosco.tla) | [Solved · $3.60 · 14.8 min](tlaps/bosco-byzantine-consensus/) | [Solved · $2.49 · 14.1 min](proofs/bosco-byzantine-consensus-chain/Safety.lean) |
| [Sailfish BFT consensus](https://github.com/tlaplus/Examples/blob/master/specifications/dag-consensus/Sailfish.tla) | [Solved · $12.70 · 76.3 min](tlaps/sailfish-bft-consensus/) | [Solved · $14.62 · 42.1 min](proofs/sailfish-bft-consensus-chain/Safety.lean) |
| [Nano blockchain](https://github.com/tlaplus/Examples/blob/master/specifications/NanoBlockchain/Nano.tla) | [Solved · $0.95 · 2.7 min](tlaps/nano-blockchain/) | [Solved · $1.78 · 5.2 min](proofs/nano-blockchain) |
| [Hybrid reliable broadcast](https://github.com/kenmcmil/ivy/blob/master/examples/liveness/hybrid_reliable_broadcast_cisa.ivy) | [Solved · $7.73 · 35.1 min](tlaps/hybrid-reliable-broadcast/) | [Solved · $8.65 · 24.2 min](proofs/hybrid-reliable-broadcast) |
| [Two-phase handshake](https://github.com/tlaplus/Examples/blob/master/specifications/TwoPhase/TwoPhase.tla) | [Solved · $0.61 · 1.6 min](tlaps/two-phase-handshake/) | [Solved · $2.55 · 6 min](proofs/two-phase-handshake-proof-chain) |
| [Two-phase handshake (proof)](https://github.com/tlaplus/Examples/blob/master/specifications/TwoPhase/TwoPhase_proof.tla) | [Solved · $0.77 · 2.2 min](tlaps/two-phase-handshake-proof/) | [Solved · $2.55 · 6 min](proofs/two-phase-handshake-proof-chain) |
| [Paxos commit](https://github.com/tlaplus/Examples/blob/master/specifications/transaction_commit/PaxosCommit_proof.tla) | [Solved · $0.70 · 1.9 min](tlaps/paxos-commit/) | [Solved · $1.03 · 2.8 min](proofs/paxos-commit) |
| [Transaction commit](https://github.com/tlaplus/Examples/blob/master/specifications/transaction_commit/TCommit_proof.tla) | [Solved · $0.57 · 2.9 min](tlaps/transaction-commit/) | [Solved · $0.64 · 1.5 min](proofs/transaction-commit-chain/Safety.lean) |
| [Two-phase commit](https://github.com/tlaplus/Examples/blob/master/specifications/transaction_commit/TwoPhase_proof.tla) | [Solved · $0.98 · 2.9 min](tlaps/two-phase-commit/) | [Solved · $0.72 · 2.5 min](proofs/two-phase-commit-chain/Safety.lean) |
| [Walgit WAL](https://github.com/Vanlightly/s3-wal-collection/blob/06d5cc60990cf8e5995dc56f28e5d56128eca227/walgit/Walgit.tla) | [Solved · $20.34 · 169.4 min](tlaps/walgit-wal/) | [Solved · $11.12 · 91.3 min](proofs/walgit-wal-chain/Safety.lean) |
| [SlateDB WAL (fixed)](https://github.com/Vanlightly/s3-wal-collection/blob/06d5cc60990cf8e5995dc56f28e5d56128eca227/slatedb/SlateDBWAL.tla) | [Solved · $32.16 · 231.3 min](tlaps/slatedb-wal/) | [Solved · $22.75 · 262.6 min](proofs/slatedb-wal-fixed-chain/Safety.lean) |
| [OSWALD WAL](https://github.com/Vanlightly/s3-wal-collection/blob/06d5cc60990cf8e5995dc56f28e5d56128eca227/oswald/Oswald.tla) | [Solved · $12.26 · 142.7 min](tlaps/oswald-wal/) | [Solved · $5.36 · 36.1 min](proofs/oswald-wal-chain/Safety.lean) |
| [BufferedRandomAccessFile](https://github.com/tlaplus/Examples/blob/master/specifications/braf/BufferedRandomAccessFile.tla) | [Solved · $10.60 · 55 min](tlaps/bufferedrandomaccessfile/) | [Solved · $19.68 · 42.3 min](proofs/bufferedrandomaccessfile) |
| [EWD840 termination detection](https://github.com/tlaplus/tlapm/blob/main/examples/EWD840.tla) | [Solved · $1.22 · 3.8 min](tlaps/ewd840-termination-detection/) | [Solved · $0.68 · 1.9 min](proofs/ewd840-termination-detection-chain/Safety.lean) |
| [EWD840](https://github.com/tlaplus/Examples/blob/master/specifications/ewd840/EWD840_proof.tla) | [Solved · $3.44 · 12.9 min](tlaps/ewd840/) | [Solved · $7.89 · 20.2 min](proofs/ewd840) |
| [EWD840: synchronous detection](https://github.com/tlaplus/Examples/blob/master/specifications/ewd840/SyncTerminationDetection_proof.tla) | [Solved · $1.73 · 5.5 min](tlaps/ewd840-synchronous-detection/) | [Solved · $1.40 · 2.6 min](proofs/ewd840-synchronous-detection) |
| [Dijkstra–Scholten (EWD687a)](https://github.com/tlaplus/Examples/blob/91c22ea537853196ed1e03e9ad91693ec37642de/specifications/ewd687a/EWD687a_proof.tla) | [Solved · $8.23 · 82.5 min](tlaps/dijkstra-scholten-ewd687a/) | [Solved · $3.83 · 15.8 min](proofs/dijkstra-scholten-ewd687a-chain/Safety.lean) |
| [EWD998: asynchronous detection](https://github.com/tlaplus/Examples/blob/master/specifications/ewd998/AsyncTerminationDetection_proof.tla) | [Solved · $1.92 · 6 min](tlaps/ewd998-asynchronous-detection/) | [Solved · $1.11 · 3.3 min](proofs/ewd998-asynchronous-detection) |
| [EWD998 (PlusCal)](https://github.com/tlaplus/Examples/blob/master/specifications/ewd998/EWD998PCal_proof.tla) | [Solved · $2.88 · 21.4 min](tlaps/ewd998-pluscal/) | [Solved · $1.03 · 2.1 min](proofs/ewd998-pluscal) |
| [EWD998](https://github.com/tlaplus/Examples/blob/master/specifications/ewd998/EWD998_proof.tla) | [Solved · $11.60 · 120.9 min](tlaps/ewd998/) | [Solved · $13.31 · 33.5 min](proofs/ewd998) |
| [Termination detection](https://github.com/nano-o/Distributed-termination-detection/blob/main/Termination_proof.tla) | [Solved · $2.68 · 20.4 min](tlaps/termination-detection/) | [Solved · $3.06 · 12.1 min](proofs/termination-detection-chain/Safety.lean) |
| [Misra reachability (parallel)](https://github.com/tlaplus/Examples/blob/master/specifications/MisraReachability/ParReachProofs.tla) | [Solved · $1.31 · 4.3 min](tlaps/misra-reachability-parallel/) | [Solved · $1.97 · 4.7 min](proofs/misra-reachability-parallel) |
| [Misra reachability (sequential)](https://github.com/tlaplus/Examples/blob/master/specifications/MisraReachability/ReachableProofs.tla) | [Solved · $2.20 · 7.4 min](tlaps/misra-reachability-sequential/) | [Solved · $1.13 · 4.6 min](proofs/misra-reachability-sequential-chain/Safety.lean) |
| [Spanning tree (SpanTree)](https://github.com/tlaplus/Examples/blob/master/specifications/SpanningTree/SpanTree_proof.tla) | [Solved · $0.71 · 2.2 min](tlaps/spanning-tree-spantree/) | [Solved · $0.74 · 1.8 min](proofs/spanning-tree-spantree-chain/Safety.lean) |
| [Spanning tree (spanning)](https://github.com/tlaplus/Examples/blob/master/specifications/spanning/spanning_proof.tla) | [Solved · $0.82 · 2.5 min](tlaps/spanning-tree-spanning/) | [Solved · $0.61 · 1.6 min](proofs/spanning-tree-spanning-chain/Safety.lean) |
| [TCP](https://github.com/tlaplus/Examples/blob/master/specifications/tcp/tcp_proof.tla) | [Solved · $4.57 · 43.8 min](tlaps/tcp/) | [Solved · $2.48 · 12.7 min](proofs/tcp-chain/Safety.lean) |
| [Alternating-bit protocol](https://github.com/kenmcmil/ivy/blob/master/examples/liveness/alternating_bit_protocol.ivy) | [Solved · $9.44 · 44.4 min](tlaps/alternating-bit-protocol/) | [Solved · $7.09 · 19.8 min](proofs/alternating-bit-protocol) |
| [FiniteMonotonic CRDT](https://github.com/tlaplus/Examples/blob/master/specifications/FiniteMonotonic/CRDT_proof.tla) | [Solved · $5.04 · 21.6 min](tlaps/finitemonotonic-crdt/) | Solved · $10.04 · 28.1 min · [CRDT](proofs/finitemonotonic-crdt) · [Gossip](proofs/finitemonotonic-crdt-gossip) |
| [Multi-car elevator](https://github.com/tlaplus/Examples/blob/master/specifications/MultiCarElevator/Elevator_proof.tla) | [Solved · $3.93 · 17.1 min](tlaps/multi-car-elevator/) | [Solved · $1.90 · 9.8 min](proofs/multi-car-elevator-chain/Safety.lean) |
| [Voucher lifecycle](https://github.com/tlaplus/Examples/blob/master/specifications/byihive/VoucherLifeCycle_proof.tla) | [Solved · $0.52 · 1.4 min](tlaps/voucher-lifecycle/) | [Solved · $0.80 · 1.2 min](proofs/voucher-lifecycle-chain/Safety.lean) |
| [PCR workflows: clean](https://github.com/tlaplus/Examples/blob/master/specifications/glowingRaccoon/clean_proof.tla) | [Solved · $0.77 · 2 min](tlaps/pcr-workflows-clean/) | [Solved · $0.68 · 1.6 min](proofs/pcr-workflows-clean-chain/Safety.lean) |
| [PCR workflows: stages](https://github.com/tlaplus/Examples/blob/master/specifications/glowingRaccoon/stages_proof.tla) | [Solved · $0.32 · 0.9 min](tlaps/pcr-workflows-stages/) | [Solved · $0.62 · 1.4 min](proofs/pcr-workflows-stages-chain/Safety.lean) |

</details>

## Main comparison settings

| Setting | Value |
| --- | --- |
| Machine | AWS EC2 `r8i.4xlarge` |
| CPU | Intel Xeon (Granite Rapids), 8 physical cores, 1 thread per core (Hyper-Threading disabled) |
| Memory | 128 GiB |
| Time limit | 12 hours per run |
| Main agent | Claude Opus 5.5, thinking effort `max` |
| Subagent options | Claude Opus 5.5 or Claude Sonnet 5.5, both at thinking effort `high` |

We replayed the Lean proofs on the same machine type with four Lean threads
(`export LEAN_NUM_THREADS=4`).

## Replay InVeil proofs

After [setup](../../README.md#set-up-inveil), run these commands from the
repository root with package IDs from the [proof index](proofs/index.csv).

```sh
# Replay one proof
python3 scripts/replay proofs lock-chain

# Replay multiple proofs in one command
python3 scripts/replay proofs hashicorp-raft-given ccf-raft-chain
```

Without package IDs, `python3 scripts/replay proofs` checks all compatible
proofs across TLAPS-Bench, the ablations and [BFT](../bft/).
To verify each ablation under its own restrictions, create the three
[reduced-library worktrees](../../benchmark/ablation/liveness/README.md#configurations)
and run the same command in each. Each worktree checks five packages.

The command builds the [safety theorem](proofs/) when present and runs
each additional file with `lake lean`. Run large proofs one at a time.
The script doubles proof time limits and allows four hours per command.
Use `--timeout SECONDS` to change the command limit. For direct Lake builds,
`lake -R -Kreplay=true build <target>` enables the same proof limits.
Lake remembers that setting until you run `lake -R build <target>` to reset it.

## Replay TLAPS submissions

The [task index](tlaps/sources.csv) records the source revisions and adaptations for each submission.

For a native Linux x86-64 installation, put Git, Make, curl, tar, uv, and
a JDK 21+ (`java` and `javac`) on your PATH. Use this revision of
[TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench/tree/0f56adfcfd21fa314432ddb4246bceb46e6ff935)
for replay.

```sh
git clone https://github.com/specular-org/TLAPS-Bench.git ../TLAPS-Bench
export TLAPS_BENCH_ROOT="$(cd ../TLAPS-Bench && pwd)"
git -C "$TLAPS_BENCH_ROOT" switch --detach 0f56adfcfd21fa314432ddb4246bceb46e6ff935
UV_PYTHON=3.12 make -C "$TLAPS_BENCH_ROOT" setup
```

```sh
python3 scripts/replay tlaps lock
python3 scripts/replay tlaps --timeout 10800
```

The second command checks all 100 solved submissions, including the
given-invariant study. It allows three hours per submission because some
checks exceed the one-hour default.
