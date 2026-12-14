# Tendermint under partial synchrony, with timers and Byzantine validators

Prove that no two honest validators decide different values, and that an honest validator decides
only a valid value.

`3f + 1` validators run one height of Tendermint consensus (Buchman, Kwon and Milosevic,
Algorithm 1) over unbounded rounds, with at most `f` faulty. This level adds time to the
protocol:

- **Clock and timers.** A global clock advances one tick at a time. Each honest validator arms
  propose, prevote and precommit timers whose durations grow with the round, and gives up on a
  step when its timer expires.
- **Partial synchrony.** Messages reach a validator only through its own received set. Delivery
  may be delayed arbitrarily before a global stabilization time `GST`, and by at most `Delta`
  after it.
- **Maximal progress.** Time does not advance while an honest validator can act.
- **Faulty validators** activate any message with themselves as the sender, at its first receipt
  by an honest validator.
- **Quorums** are the sets of at least `2f + 1` validators (Byzantine) and `f + 1` (weak).

## Source

[`TendermintPartialSync.lean`](TendermintPartialSync.lean) translates Hernán Vanzetto's TLA+
specification `TendermintPartialSync.tla` from
[circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint/tree/0d8a39ee3683c6d0472a4030f6fc337648f0dce1/tendermint/tla)
at `0d8a39ee3683c6d0472a4030f6fc337648f0dce1` (Apache-2.0; copied verbatim under
[`reference/`](reference/SOURCE.md)). The protocol is from E. Buchman, J. Kwon and Z. Milosevic,
*The latest gossip on BFT consensus*, arXiv:1807.04938. The properties are the specification's
safety properties `Agreement` and `Validity`. Its liveness property, `Termination`, is not part of
this package.

The model bounds the rounds by a constant `MaxRound`. The properties hold for the source exactly
when they hold for every `MaxRound`. The clock is an unbounded integer.
[PORTING_NOTES.md](PORTING_NOTES.md) records these and the other translation decisions, the SMT
comparison with TLAPS, the state counts compared with TLC, and how a liveness package would be set
up.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/tendermint_partialsync/inference.json   # exits 1: dead actions on the closed profile, see the notes
./inveil check-invariants benchmark/bft/tendermint_partialsync/inference.json concrete
./inveil run-model benchmark/bft/tendermint_partialsync/TendermintPartialSync.lean \
  --support benchmark/bft/tendermint_partialsync/Support.lean \
  --cfg benchmark/bft/tendermint_partialsync/instance.toml --mode bfs
```
