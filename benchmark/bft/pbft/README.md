# PBFT, with checkpoints and the view change

Prove that a client never accepts two results for one request, or one result
for two requests, and that a request committed locally at a correct replica
is prepared at (or checkpointed past by) `F + 1` correct replicas.

`N = 3F + 1` replicas run Castro and Liskov's Practical Byzantine Fault
Tolerance. The primary of the view assigns a sequence number to a request and
multicasts a pre-prepare; backups prepare; a replica that has `2F` matching
prepares commits; one with `2F + 1` matching commits executes the request in
sequence order and replies; every request in `Checkpoints` also produces a
checkpoint message, which becomes stable at `2F + 1` matching ones and prunes
the logs. A client accepts a result once `F + 1` replicas reply with it.
A replica that suspects the primary sends a view-change message carrying its
stable checkpoint proof and its prepared requests; the primary of the next view
collects `2F` of them and its own, and multicasts a new-view message that
re-issues the prepared requests as pre-prepares in the new view. Byzantine
replicas (`ByzR`) also inject arbitrary messages, including view-change and
new-view messages.

## Source

[`Pbft.lean`](Pbft.lean) translates Heidi Howard's TLA+
specification `pbft.tla` from
[heidihoward/pbft-tlaplus](https://github.com/heidihoward/pbft-tlaplus/tree/b051d12f9ae0e6b6247f21c0cb34f305211e27e4)
at `b051d12f9ae0e6b6247f21c0cb34f305211e27e4` (MIT; copied verbatim under
[`reference/`](reference/SOURCE.md)). The protocol is from M. Castro and
B. Liskov, *Practical Byzantine Fault Tolerance*, OSDI 1999. The properties
are the specification's `SafetyInv` (`OneReplyInv /\ OneResultInv`) and
`CommittedInv`.

The model adds an assumption the specification leaves out:
`Cardinality(ByzR) <= F`. It bounds `Tstamps` and `Views` by the constants
`MaxT` and `MaxView`, as upstream's TLC model does.
[PORTING_NOTES.md](PORTING_NOTES.md) records these and the other translation
decisions, the SMT comparison with TLAPS, and the state counts compared with
TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/pbft/inference.json   # exits 1: dead actions on the closed profile, see the notes
./inveil check-invariants benchmark/bft/pbft/inference.json concrete
./inveil run-model benchmark/bft/pbft/Pbft.lean --support benchmark/bft/pbft/Support.lean \
  --cfg benchmark/bft/pbft/instance.toml --mode bfs
```
