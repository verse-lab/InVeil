# Source

- **Upstream:** [konnov/apalache-examples](https://github.com/konnov/apalache-examples), directory `ben-or83/`, commit `af360379b7cbcd1e16c1a801ff8ac64eb9aca038`.
- **Author:** Igor Konnov (2024).
- **License:** MIT; see [LICENSE](LICENSE).
- **Paper:** M. Ben-Or, *Another advantage of free choice: completely asynchronous agreement protocols* (extended abstract), PODC 1983.

| File | Upstream path | Notes |
| --- | --- | --- |
| `Ben_or83.tla` | `ben-or83/Ben_or83.tla` | Verbatim. Constants, `Init`, `Step1`–`Step3`, `FaultyStep`, `Next`, `AgreementInv`. |
| `typedefs.tla` | `ben-or83/typedefs.tla` | Verbatim. Message constructors as Apalache variants. |
| `Variants.tla` | `ben-or83/Variants.tla` | Verbatim. Apalache's `Variants` module, which TLC can evaluate. |

The upstream directory also contains `Ben_or83_inductive.tla` and `Ben_or83_proofs.tla`, an inductive invariant with its TLAPS proof. They are **not** included: the inductive invariant is what the benchmark asks a pipeline to find.

## Files added for the InVeil port (not upstream)

| File | Role |
| --- | --- |
| `tlc/MC_n3t0f0.tla`, `tlc/MC_n3t0f0.cfg` | TLC instance N = 3, T = 0, F = 0, ROUNDS = 1..2: the validation profile's instance. |
| `tlc/MC_n6t1f1.tla`, `tlc/MC_n6t1f1.cfg` | TLC instance N = 6, T = 1, F = 1, ROUNDS = 1..2: upstream's `MC_n6t1f1` sizes (upstream uses ROUNDS = 1..3), depth-bounded parity. |
| `tlc/MC_n6t1f1_silent.tla`, `tlc/MC_n6t1f1_silent.cfg` | TLC instance N = 6, T = 1, F = 1, ROUNDS = 1..2 with the faulty replica silent (`NEXT` is the source's `CorrectStep`): closes, and reaches Step2's Q2 branch and Step3's coin and blocked cases. |
| `tlc/MC_n3t0f1.tla`, `tlc/MC_n3t0f1.cfg` | TLC instance N = 3, T = 0, F = 1: F > T, which violates `AgreementInv`. |
| `tlc/levels.sh` | Distinct states per BFS depth, from TLC runs bounded by `TLCGet("level")`. |
| `smt/Ben_or83_smt.tla` | Named ASSUMEs, the port's `F <= T`, and sort facts for the TLAPS side of `../smt.toml`. |

The upstream MC modules are Apalache configurations (`INSTANCE` with
constant definitions); the `tlc/` modules are TLC wrappers written for the
port with the same constant shape.
