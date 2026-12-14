# Tendermint with Byzantine validators, all rounds

Prove that no two honest validators decide different values, and that an honest validator decides
only a valid value.

Validators run one height of Tendermint consensus (Buchman, Kwon and Milosevic, Algorithm 1) over
unbounded rounds. In each round the designated proposer proposes a value, or the value it last saw
a prevote quorum for. Validators prevote and then precommit. A validator locks on a value when it
sees a prevote quorum for it, and decides when it sees a precommit quorum for a proposed valid
value. Validators move to the next round on a timeout, or skip to a later round once a weak quorum
has sent messages there. Faulty validators have no algorithm state: they send any message with
themselves as the sender, including equivocating proposals and votes. Quorums are constants given
by axioms: any two Byzantine quorums share an honest validator, and every weak quorum has one.

## Source

[`TendermintByzantine.lean`](TendermintByzantine.lean) translates Hernán Vanzetto's TLA+
specification `TendermintByzantine.tla` from
[circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint/tree/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla)
at `0d8a39ee3683c6d0472a4030f6fc337648f0dce1` (Apache-2.0; copied verbatim under
[`reference/`](reference/SOURCE.md)). The protocol is from E. Buchman, J. Kwon and Z. Milosevic,
*The latest gossip on BFT consensus*, arXiv:1807.04938. The properties are the specification's
`Agreement` and `Validity`.

The model bounds the rounds by a constant `MaxRound`, as upstream's TLC model does; the property
holds for the source exactly when it holds for every `MaxRound`. Quorum systems are nonempty sorts.
[PORTING_NOTES.md](PORTING_NOTES.md) records these and the other translation decisions, the SMT
comparison with TLAPS, and the state counts compared with TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/tendermint_byzantine/inference.json   # exits 1: FaultyStep is dead on the closed profile, see the notes
./inveil check-invariants benchmark/bft/tendermint_byzantine/inference.json concrete
./inveil run-model benchmark/bft/tendermint_byzantine/TendermintByzantine.lean \
  --support benchmark/bft/tendermint_byzantine/Support.lean \
  --cfg benchmark/bft/tendermint_byzantine/instance.toml --mode bfs
```
