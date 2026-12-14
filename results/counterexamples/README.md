# Counterexamples

Replay the traces with Java and TLC. The [I3DP example](../../benchmark/i3dp/)
checks the inductiveness of a proposed invariant.

| Case | Expected observation |
| --- | --- |
| [etcd Raft](etcd-raft/) | The leader repeatedly receives rejections without committing. [TLAPS-Bench #207](https://github.com/specular-org/TLAPS-Bench/pull/207) rules out this loop. |
| [PirateShip](tlaps-bench-counterexamples/pirateship-tla-counterexample/) | The committed branch changes at state 33. A second check shows a fair continuation. |
| [ZooKeeper LowLevel](tlaps-bench-counterexamples/) | The SNAP path fails at state 135 before the upstream change. The stale acknowledgement path fails at state 140 after it. |
| [PBFT](pbft-counterexamples/counterexamples/) · [Model](https://github.com/heidihoward/pbft-tlaplus/blob/b051d12f9ae0e6b6247f21c0cb34f305211e27e4/pbft.tla) | Two traces violate OneResultInv. |
| [Tenderbake](tenderbake-counterexamples/counterexamples/) · [Model](https://github.com/tezedge/tezedge-specification/blob/bd4538407bd54b137a436e71cbb491b3b7f2e03e/consensus/Tenderbake/Tenderbake.tla) | Check Validity and the preendorsement condition. |
| [I3DP](I3DP/) | A single step breaks the proposed invariant in a four-server instance. |
