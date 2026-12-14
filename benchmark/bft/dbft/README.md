# dBFT 2.0, one block, with faulty and dead nodes

Prove that no two nodes accept blocks in different views, and that at most `F` nodes are ever
faulty or dead.

`N >= 4` nodes, numbered `0..N-1`, agree on one block through a shared pool of messages. In view
`v` the primary is node `v % N`. The primary sends a PrepareRequest. The other nodes answer it with
a PrepareResponse. A node that sees `M = N - F` preparations for its view (with
`F = (N - 1) \div 3`) sends a Commit. A node that sees `M` Commits for its view, together with the
view's PrepareRequest, accepts the block. On a timeout a node sends ChangeView instead. A node that
sees ChangeView messages from `M` nodes for its view or a later one moves to the next view, unless
it has committed or accepted. A node that has sent ChangeView may still prepare or commit once
more than `F` nodes have committed. Nodes in the constant set `RMFault` may become faulty: they
then send any message for their current view, and change views at will. Nodes in `RMDead` may
die and do nothing more. The views are bounded by a constant `MaxView`.

## Source

[`Dbft.lean`](Dbft.lean) translates the basic dBFT 2.0 TLA+ model `dbft.tla` from
[nspcc-dev/dbft](https://github.com/nspcc-dev/dbft/tree/3baff19bed01379919535c7f1193c2e1c0e11217/formal-models/dbft)
at `3baff19bed01379919535c7f1193c2e1c0e11217` (MIT; copied verbatim under
[`reference/`](reference/SOURCE.md)). dBFT is the consensus of the Neo blockchain. The properties
are the specification's invariants `InvTwoBlocksAccepted` and `InvFaultNodesCount`. Its liveness
property is not part of this package: dBFT 2.0 is known to violate it.

The model bounds the views by `MaxView`, as the source's `MaxViewConstraint` does in its TLC
model. The source's `MaxView <= 2` is not assumed, so `MaxView` is arbitrary and a proof covers
every view count. [PORTING_NOTES.md](PORTING_NOTES.md) records this and the other translation
decisions, the SMT comparison with TLAPS, and the state counts compared with TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/dbft/inference.json   # exits 0: exhaustive, every action fires; 18 to 22 minutes
./inveil check-invariants benchmark/bft/dbft/inference.json concrete
./inveil run-model benchmark/bft/dbft/Dbft.lean \
  --support benchmark/bft/dbft/Support.lean \
  --cfg benchmark/bft/dbft/instance.toml --mode bfs
```
