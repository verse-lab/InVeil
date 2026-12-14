# Paxos in the style of Paxos Made EPR (paxos_epr)

Prove that no two different values are decided.

A proposer starts a round by sending a 1a message. A node joins a round it has a 1a for, unless it
has already left that round, and in joining it leaves every lower round. Once every member of a
quorum has joined round `r`, a value is proposed for `r`. It is either any value, if no quorum
member voted below `r`, or the value of a quorum member's vote at `maxr`, where `maxr` is the
highest round below `r` in which a quorum member voted. A node votes for the proposal of a round it
has not left. A value is decided in round `r` once every member of a quorum has voted for it in `r`.
Rounds are a totally ordered sort with a distinguished non-round `none`. Quorums are a sort, and any
two quorums share a node.

## Source

[`PaxosEpr.lean`](PaxosEpr.lean) translates the mypyvy model `paxos_epr.pyv` from
[wilcoxjay/mypyvy](https://github.com/wilcoxjay/mypyvy/blob/12a8f5434a25587c56814d090b6ab7fa95851e71/examples/pd/paxos_epr.pyv)
at `12a8f5434a25587c56814d090b6ab7fa95851e71` (MIT; copied under [`reference/`](reference/SOURCE.md)
without its header comment and its invariants). The protocol is from O. Padon, G. Losa, M. Sagiv and
S. Shoham, *Paxos Made EPR: Decidable Reasoning about Distributed Protocols*, OOPSLA 2017. The
property is the model's `safety`.

Endive's TLA+ translation of this model (`paxos_epr.tla`) was tried first and is not the
source. [PORTING_NOTES.md](PORTING_NOTES.md) records why, along with the translation and its comparison
with mypyvy.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/i3dp/paxos_epr/inference.json
./inveil check-invariants benchmark/i3dp/paxos_epr/inference.json concrete
./inveil run-model benchmark/i3dp/paxos_epr/PaxosEpr.lean \
  --support benchmark/i3dp/paxos_epr/Support.lean \
  --cfg benchmark/i3dp/paxos_epr/instance.toml --mode bfs
```
