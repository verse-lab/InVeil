# Benchmarks

| Directory | Contents | Results |
| --- | --- | --- |
| [TLAPS-Bench](TLAPS-Bench/) | Veil translations of TLA+ tasks | [Main comparison](../results/TLAPS-Bench/) |
| [Ablations](ablation/) | Models with supplied invariants and liveness goals | [Ablation data](../results/ablation/) |
| [BFT](bft/) | 18 Byzantine fault tolerance packages | [BFT case studies](../results/bft/) |
| [Endive and I3DP](i3dp/) | Five safety problems covering consensus, reconfiguration and learning switches | [Raft invariant counterexample](../results/counterexamples/I3DP/) |

## Inside an example package

Take [Allocator](TLAPS-Bench/Allocator/) as an example.

- [Allocator.lean](TLAPS-Bench/Allocator/Allocator.lean) is the Veil translation of the [TLA+ protocol](https://github.com/specular-org/TLAPS-Bench/blob/548406c6bc88c379c1febf3521c3d06d6aca852c/benchmark/proof-from-scratch-module/Allocator/Allocator.tla). It defines the actions and the two safety properties to prove, `TypeInvariant` and `Mutex`.
- [inference.json](TLAPS-Bench/Allocator/inference.json) specifies the model and proof goals.

The other files help compare the translation with the TLA+ protocol. You can skip them when reading the example.

### Following the Raft results

- **Safety.** Compare the [original model](../results/TLAPS-Bench/proofs/etcd-raft-safety-chain/Original.lean)
  with the [final model](../results/TLAPS-Bench/proofs/etcd-raft-safety-chain/V7.lean).
  The [refinement steps](../results/TLAPS-Bench/proofs/etcd-raft-safety-chain/Steps/) show how the
  [safety proof](../results/TLAPS-Bench/proofs/etcd-raft-safety-chain/Safety.lean) carries back to the original model.
- **Liveness.** The [counterexample](../results/counterexamples/etcd-raft/)
  shows how the leader can keep receiving rejections without committing.
  The eight safety properties can hold throughout such an execution.

## Licenses

[TLAPS-Bench license](TLAPS-Bench/UPSTREAM-LICENSE) · [Notices](TLAPS-Bench/NOTICE) · [Third-party licenses](TLAPS-Bench/LICENSES/)
