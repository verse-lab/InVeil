# Tendermint, one round (counter system)

A Veil port of `Tendermint_1round_safety.tla` by Igor Konnov, Marijana Lazić,
Ilina Stoilkovska and Josef Widder (2020). The source abstracts one height and
one round of binary Tendermint consensus as a counter system: `N = 3T + 1`
processes, `F ≤ T` of them Byzantine, counters of the correct processes at
each location of the round, and counts of the proposals, prevotes and
precommits sent. Byzantine messages enter only through the `+ F` terms in the
threshold guards. The property is the source's `RoundAgreementInv`: no two
correct processes decide different values in the round.

The package is an invariant-inference problem. It ships the model, its
assumption and the safety property, and no invariant.

## Source

- Upstream: [konnov/fault-tolerant-benchmarks](https://github.com/konnov/fault-tolerant-benchmarks),
  `lmcs20/Tendermint_1round_safety.tla` at
  `c9e8de463e0a6bc378d8f05270ffc7db043e79e6`, copied verbatim in
  [`reference/`](reference/) with its BSD-style [licence](reference/LICENSE).
- Paper (not verified): the `lmcs20` folder probably accompanies I. Konnov,
  M. Lazić, I. Stoilkovska, J. Widder, *Survey on Parameterized Verification
  with Threshold Automata and the Byzantine Model Checker*, LMCS 19(1), 2023,
  [arXiv:2011.14789](https://arxiv.org/abs/2011.14789). Its authors are those of
  the specification and it discusses Tendermint, but the upstream repository
  does not name the paper.
- Tendermint itself: E. Buchman, J. Kwon, Z. Milosevic, *The latest gossip on
  BFT consensus*, [arXiv:1807.04938](https://arxiv.org/abs/1807.04938), which
  the specification cites.

## Files

| File | Role |
| --- | --- |
| `Tendermint1Round.lean` | The protocol, module `Tendermint1RoundConcrete` |
| `Support.lean` | Witnesses that the checked instances satisfy the assumption (`concrete.setup`) |
| `instance.toml`, `Validate.check.lean` | The finite instance N = 4, T = 1, F = 1 |
| `inference.json` | The package manifest |
| `smt.toml`, `reference/smt/` | The TLAPS/Veil SMT comparison |
| `reference/tlc/` | Our TLC wrapper and cfgs (the upstream has none) |
| `PORTING_NOTES.md` | Mapping, encoding and validation results |

## Running

```sh
./inveil validate-protocol benchmark/bft/tendermint_1round/inference.json
```

searches the N = 4, T = 1, F = 1 instance exhaustively (712 states). The TLC
and SMT comparisons are in [PORTING_NOTES.md](PORTING_NOTES.md).
