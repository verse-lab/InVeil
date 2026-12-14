# Leader-based consensus with vote requests (consensus_forall)

Prove that no two nodes decide different values.

Nodes send vote requests to each other. A node votes at most once, for a node that requested its
vote, and a node records the votes it receives. A node that has received votes from every member
of a quorum can make that quorum the current voting quorum; a node with votes from every member of
the current voting quorum becomes leader. A leader decides a value, once. Quorums are a constant
set of sets of nodes.

## Source

[`ConsensusForall.lean`](ConsensusForall.lean) translates `consensus_forall.tla` from
[will62794/endive](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks)
at `8b6f2abd1988eeb308f965813635e9871f253e2d` (William Schultz, Ian Dardik and Stavros Tripakis;
source details in [`reference/`](reference/SOURCE.md)), a TLA+ translation of the mypyvy example
`consensus_forall`. The property is the specification's `Safety`.

The source states no assumption on `Quorum`; the model assumes that any two quorums intersect,
which the source's TLC configuration satisfies. [PORTING_NOTES.md](PORTING_NOTES.md) records this
and the other translation decisions, the SMT comparison with TLAPS, and the state counts compared
with TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/i3dp/consensus_forall/inference.json
./inveil check-invariants benchmark/i3dp/consensus_forall/inference.json concrete
./inveil run-model benchmark/i3dp/consensus_forall/ConsensusForall.lean \
  --support benchmark/i3dp/consensus_forall/Support.lean \
  --cfg benchmark/i3dp/consensus_forall/instance.toml --mode bfs
```
