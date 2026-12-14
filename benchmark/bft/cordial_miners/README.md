# Cordial Miners, with faulty processes and leader consensus

Prove that correct processes ratify the same vertex in each DAG slot, and that the leader sequences
they decide are prefixes of each other and only grow.

`n` processes, of which at most `f` (with `3f < n`) may become faulty, each build a DAG out of a
given set of vertices. A vertex records a block, its source, its round and its parents, which are
earlier vertices, so a vertex carries its whole causal history; a vertex observes the vertices it
reaches through parents. A correct process adds a vertex only if its parents are in its DAG,
include the source's own previous vertex and vertices of the previous round from `n-f` processes.
Its own vertex for a round comes once, and must observe every vertex of a lower round in its DAG.
It adds another process's vertex only if that process, when correct, holds it. A vertex
approves a vertex it observes when it observes no other vertex of the same source and round.
It ratifies a vertex when it observes approvers of it from `n-f` sources. A process ratifies a
vertex of its DAG when approvers from `n-f` sources are in its DAG and it has ratified every vertex
that the vertex ratifies. Every five rounds form a wave, and `ChooseLeader(x)` names the process
whose round-`5x-4` vertex leads wave `x`. Ratifying a leader vertex records the earlier waves whose
leaders it ratifies. When a correct process adds its own round-`5x` vertex, it decides wave `x` if
it has ratified the leader and vertices from `n-f` sources ratify it. A leader-consensus module
turns the decided waves into each process's leader sequence. A faulty process may add any vertex
without these checks, as long as the vertex's source, if correct, holds it.

## Source

[`CordialMiners.lean`](CordialMiners.lean) translates `CordialMinersSpecification.tla` from
[pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus](https://github.com/pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus)
at `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d` (BSD-3-Clause), with the leader-consensus module
`GPCOrderingSpecification.tla` it instantiates (copied verbatim under
[`reference/`](reference/SOURCE.md)). The properties are the conjuncts of the source's `Safety`:
`SafetyInv`, `LeaderConsistency` and `LeaderMonotonicity`.

The model follows a repaired copy of the source with three repairs, each recorded with its TLC
evidence in [PORTING_NOTES.md](PORTING_NOTES.md):

- the spec instantiates `GPCOrderingProofs`, read as `GPCOrderingSpecification`;
- `DummyVertex(p)`, the round-0 vertex, is written as a set of records (`[block : "Empty", …]`),
  read as the record (`[block |-> "Empty", …]`); as written TLC cannot evaluate the ASSUMEs;
- `Approves(v, u)` excludes every vertex of `u`'s source and round, `u` included, so nothing is ever
  approved, ratified or decided; the repair excludes only the others (`x # u`).

`ReadyWave(p, x)` asks the quorum about the leader vertex of `ChooseLeader(w)` (`w` the number of
waves) where `ChooseLeader(x)` seems meant. The model keeps it as written; with one wave, as in
every instance checked here, the two are the same (PORTING_NOTES.md).

The validation profile (`n = 2`, one wave) closes, with the same state counts as TLC at every depth,
and reaches decisions: both correct processes decide wave 1. `3f < n` forces `f = 0` at `n = 2`, so
`ProcessFailureTn` never fires there. `validate-protocol` reports it as a dead action and exits 1
although the search closes. Faulty steps need `n ≥ 4`. At `n = 4`, `f = 1`, TLC and Veil agree to
depth 5, and Veil fires `ProcessFailureTn` there. PORTING_NOTES.md also records the
encoding, the SMT comparison with TLAPS and the mutation check.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/cordial_miners/inference.json
./inveil check-invariants benchmark/bft/cordial_miners/inference.json concrete
./inveil run-model benchmark/bft/cordial_miners/CordialMiners.lean \
  --support benchmark/bft/cordial_miners/Support.lean \
  --cfg benchmark/bft/cordial_miners/instance.toml --mode bfs
```
