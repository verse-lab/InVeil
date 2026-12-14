# Given invariant

We gave InVeil and the TLAPS harness the same [fixed invariants](../../../benchmark/ablation/given_inv/)
for the ten cases that cost the harness the most to solve. Each tool used one
agent without subagents. The etcd Raft task covers all eight safety theorems.

**Both tools proved all ten cases.** InVeil cost 40% less overall and
used 70% less agent time.

| Specification | TLAPS harness | InVeil |
| --- | --- | --- |
| FLASH Cache coherence | [$34.47 · 335.1 min](tlaps/flash-cache-coherence-given/) | [$7.82 · 96.0 min](proofs/flash-cache-coherence-given) |
| MongoDB distributed transactions | [$50.58 · 342.8 min](tlaps/mongodb-distributed-transactions-given/) | [$16.90 · 65.0 min](proofs/mongodb-distributed-transactions-given/Safety.lean) |
| HashiCorp Raft | [$120.26 · 691.9 min](tlaps/hashicorp-raft-given/) | [$87.34 · 239.1 min](proofs/hashicorp-raft-given/Safety.lean) |
| Cahill’s serializable snapshot isolation | [$22.94 · 203.6 min](tlaps/cahill-s-serializable-snapshot-isolation-given/) | [$19.25 · 68.5 min](proofs/cahills-serializable-snapshot-isolation-given/Safety.lean) |
| TLC DiskStateQueue | [$14.96 · 153.2 min](tlaps/tlc-diskstatequeue-given/) | [$8.75 · 41.3 min](proofs/tlc-diskstatequeue-given/Safety.lean) |
| OpenAddressing | [$17.24 · 194.9 min](tlaps/openaddressing-given/) | [$16.27 · 66.8 min](proofs/openaddressing-given/Safety.lean) |
| Walgit WAL | [$28.16 · 341.0 min](tlaps/walgit-wal-given/) | [$7.52 · 52.1 min](proofs/walgit-wal-given/Safety.lean) |
| Ivy TLB | [$35.16 · 216.8 min](tlaps/ivy-tlb-given/) | [$14.63 · 101.0 min](proofs/ivy-tlb-given) |
| SlateDB WAL (fixed) | [$31.85 · 196.6 min](tlaps/slatedb-wal-given/) | [$27.69 · 158.8 min](proofs/slatedb-wal-fixed-given/Safety.lean) |
| etcd Raft (safety) | [$60.64 · 719.9 min](tlaps/etcd-raft-given/) | [$42.17 · 138.9 min](proofs/etcd-raft-safety-given/Safety.lean) |
| **Total** | **10/10 solved · USD 416.26 · 3,395.8 min** | **10/10 solved · USD 248.34 · 1,027.5 min** |
