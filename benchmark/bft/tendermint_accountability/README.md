# Tendermint consensus: fork accountability (one height)

Prove that, with fewer than `2T + 1` faulty processes among `N = 3T + 1`, the
correct processes of Tendermint consensus decide only valid values, and that
whenever two of them decide differently, the evidence the correct processes
collected convicts at least `T + 1` faulty processes of equivocation or
amnesia.

`N = 3T + 1` processes run one height of Tendermint (Algorithm 1 of the paper
below) over rounds `0..MaxRound`. In each round the round's proposer
broadcasts a proposal; the processes prevote, precommit, lock and decide on
quorums of `2T + 1` messages, and move to a later round on a quorum of
precommits or on `T + 1` messages of that round. Faulty processes take no
steps: every message they could send is injected, as an arbitrary set, in the
initial state. Every quorum a correct process acts on is recorded as evidence.

With more than `T` faulty processes two correct processes can decide
differently, so agreement is not a property here; the companion package
[`../tendermint_agreement`](../tendermint_agreement/README.md) proves it with
at most `T` faulty processes.

## Source

[`TendermintAccountability.lean`](TendermintAccountability.lean) translates
Igor Konnov and Zarko Milosevic's TLA+ specification
`TendermintAcc_004_draft.tla` from
[cometbft/cometbft](https://github.com/cometbft/cometbft/tree/05dbaef8511712aabd088fcf91cc2ca1151452b3/spec/light-client/accountability)
at `05dbaef8511712aabd088fcf91cc2ca1151452b3` (Apache-2.0; copied verbatim
under [`reference/`](reference/SOURCE.md)). The protocol is from E. Buchman,
J. Kwon, Z. Milosevic, *The latest gossip on BFT consensus*,
arXiv:1807.04938. The properties are the specification's `Accountability`
and `Validity`.

The model adds assumptions the specification leaves out: `N = 3T + 1`, fewer
than `2T + 1` faulty processes, and `Corr` and `Faulty` disjoint.
[PORTING_NOTES.md](PORTING_NOTES.md) records these and the other translation
decisions, the SMT comparison with TLAPS, and the state counts compared with
TLC.

## Running

From the InVeil repository root:

```bash
./inveil validate-protocol benchmark/bft/tendermint_accountability/inference.json
./inveil check-invariants benchmark/bft/tendermint_accountability/inference.json concrete
./inveil run-model benchmark/bft/tendermint_accountability/TendermintAccountability.lean \
  --support benchmark/bft/tendermint_accountability/Support.lean \
  --cfg benchmark/bft/tendermint_accountability/instance.toml --mode bfs
```
