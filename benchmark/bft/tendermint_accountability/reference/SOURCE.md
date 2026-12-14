# Source

- **Upstream:** [cometbft/cometbft](https://github.com/cometbft/cometbft), directory `spec/light-client/accountability/`, commit `05dbaef8511712aabd088fcf91cc2ca1151452b3`.
- **Authors:** Igor Konnov and Zarko Milosevic (Informal Systems), 2019–2020.
- **License:** Apache-2.0; see [LICENSE](LICENSE).
- **Paper:** E. Buchman, J. Kwon, Z. Milosevic, *The latest gossip on BFT consensus*, arXiv:1807.04938 (Algorithm 1).

| File | Upstream path | Notes |
| --- | --- | --- |
| `TendermintAcc_004_draft.tla` | `spec/light-client/accountability/TendermintAcc_004_draft.tla` | Verbatim. One height of Tendermint consensus, all rounds, with Byzantine messages preloaded. Properties `Agreement`, `Validity`, `Accountability`. |
| `typedefs.tla` | `spec/light-client/accountability/typedefs.tla` | Verbatim. Apalache type aliases. |

Not included, because each contains an inductive invariant for this protocol:
- `TendermintAccInv_004_draft.tla` in the same directory
- the same algorithm in [konnov/apalache-examples](https://github.com/konnov/apalache-examples) `tendermint/tendermint_single_indinv.tla` (commit `af360379`), which has a TLAPS proof

The benchmark asks a pipeline to find the invariant. Konnov's single-height spec is the same protocol, so it is not ported separately.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/TendermintAccountabilitySmt.tla` | Names the source's ASSUME, the port's added assumptions and the Veil sort facts, for the SMT comparison (`../smt.toml`). |
| `tlc/MC_n4f2v1r0c.tla`/`.cfg` | N = 4, T = 1, two faulty processes, one valid value, MaxRound = 0: the validation profile's instance. |
| `tlc/MC_n4f2r0c.tla`/`.cfg`, `tlc/MC_n4f2r0f.tla`/`.cfg` | N = 4, T = 1, two faulty processes, two valid values, MaxRound = 0, a correct (`c`) or faulty (`f`) proposer, with the source's `Init`: per-depth state counts. |
| `tlc/MC_n4f2r0f_fam.tla`/`.cfg`, `tlc/MC_n4f2r1cc_amn.tla`/`.cfg`, `tlc/MC_n4f2r1fc.tla`/`.cfg` | The same setting with `Init` restricted to a family of injected messages (`MCInit`, a subset of `Init`'s states), MaxRound = 0 and 1: `Accountability` holds and `Agreement` fails. |
| `tlc/levels.sh` | Per-depth TLC counts. |
