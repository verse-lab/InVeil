# Source

- **Upstream:** [konnov/fault-tolerant-benchmarks](https://github.com/konnov/fault-tolerant-benchmarks), file `lmcs20/Tendermint_1round_safety.tla`, commit `c9e8de463e0a6bc378d8f05270ffc7db043e79e6`.
- **Authors:** Igor Konnov, Josef Widder and co-authors (Forsyte, TU Wien).
- **License:** BSD-style; see [LICENSE](LICENSE).
- **Context:** the LMCS 2020 benchmark set for threshold automata. A ByMC encoding, `tendermint-1round-safety.ta`, sits beside it upstream.

| File | Upstream path | Notes |
| --- | --- | --- |
| `Tendermint_1round_safety.tla` | `lmcs20/Tendermint_1round_safety.tla` | Verbatim. A counter-system abstraction of one Tendermint round with `F` Byzantine processes. |

## Files written for the InVeil port

Not part of the upstream benchmark, which has no TLC configuration:

| File | Purpose |
| --- | --- |
| `tlc/MC_Tendermint_1round_safety.tla` | TLC wrapper: extends the upstream module and adds only a `TLCGet("level")` depth bound for smoke runs |
| `tlc/MC_N4T1F1.cfg`, `tlc/MC_N4T1F0.cfg`, `tlc/MC_N7T2F2.cfg` | TLC instances (`INIT Init`, `NEXT Next`, `INVARIANT RoundAgreementInv`) |
| `smt/Tendermint1RoundSmt.tla` | Premises of the TLAPS side of the SMT comparison: constant and field sorts, and the upstream `ASSUME` under a name |
