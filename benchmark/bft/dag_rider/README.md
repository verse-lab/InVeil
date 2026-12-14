# DAG-Rider, with faulty processes and leader consensus

Prove that correct processes agree on the vertices of their DAGs, and that the leader sequences
they commit are prefixes of each other and only grow.

`N` processes, of which at most `f = (N - 1) \div 3` may become faulty, build a DAG of vertices
round by round. A vertex records its round, its source, a block, and its strong and weak edges,
which are sets of earlier vertices, so a vertex carries its whole causal history. A process that
has added more than `2f` vertices of its current round moves to the next one. It then broadcasts a
new vertex whose strong edges are those vertices and whose weak edges are the older vertices it
cannot otherwise reach. A process buffers a received vertex only if the vertex has more than `2f`
strong edges, and adds it to its DAG once it holds all of them. Every four rounds form a wave, and
`ChooseLeader(w)` names the process whose round-`4w-3` vertex leads wave `w`. On the move out of
round `4w`, a process decides wave `w` if more than `2f` of its round-`4w` vertices reach the leader
by strong edges. A leader-consensus module turns the decided waves into each process's leader
sequence. A faulty process may broadcast any vertex, one per round, and its receive and add steps
skip the checks.

## Source

[`DagRider.lean`](DagRider.lean) translates `DAGRiderSpecification.tla` from
[pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus](https://github.com/pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus)
at `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d` (BSD-3-Clause), with the leader-consensus module
`GPCOrderingSpecification.tla` it instantiates (copied verbatim under
[`reference/`](reference/SOURCE.md)). The properties are the conjuncts of the source's `Safety`:
`DagConsistency`, `LeaderConsistency` and `LeaderMonotonicity`.

The model follows a repaired copy of the source with three repairs, each recorded with its
evidence in [PORTING_NOTES.md](PORTING_NOTES.md):

- the spec instantiates `GPCOrderingProofs`, read as `GPCOrderingSpecification`;
- it reads a nonexistent field `v.edges`, read as `v.strongedges`;
- it never lets a process receive its own vertex, after which no correct process could ever commit
  a leader.

The model adds one assumption that the source does not state, `"Nil" \notin BlockSet`: `"Nil"` is
the source's marker for an empty DAG slot, and with it in `BlockSet` `DagConsistency` is false
(TLC finds a 5-state counterexample; PORTING_NOTES.md, "Added assumption").

Veil's searches never take `FaultyBcastTn`: its choice of any vertex has no finite source that the
compiled search can use. TLC covers faulty broadcasts. The validation profile (N = 4, one wave)
never reaches a commit, so `validate-protocol` does not exercise the deciding step or the leader
goals after it; the two-wave instance that commits does not elaborate within the heartbeat limit.
TLC covers commits.

PORTING_NOTES.md also records the encoding
of vertices, the SMT comparison with TLAPS, the state counts compared with TLC, the commit witness
and the mutation check.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/dag_rider/inference.json --allow-partial   # exits nonzero: dead actions, see above
./inveil check-invariants benchmark/bft/dag_rider/inference.json concrete
./inveil run-model benchmark/bft/dag_rider/DagRider.lean \
  --support benchmark/bft/dag_rider/Support.lean \
  --cfg benchmark/bft/dag_rider/instance.toml --mode bfs
```
