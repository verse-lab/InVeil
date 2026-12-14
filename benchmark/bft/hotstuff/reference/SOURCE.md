# Source

- **Upstream:** [leandernikolaus/hotstuff-ivy](https://github.com/leandernikolaus/hotstuff-ivy), directory `tla/`, commit `21ef22e655338d70936807ea8689971e78888402`.
- **Author:** Leander Jehl (2020).
- **License:** MIT; see [LICENSE](LICENSE).
- **Paper:** M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta, I. Abraham, *HotStuff: BFT Consensus with Linearity and Responsiveness*, PODC 2019. The model is the "simplified HotStuff" of the upstream repository.

| File | Upstream path | Notes |
| --- | --- | --- |
| `hotstuff.tla` | `tla/hotstuff.tla`, lines 1–142 and 155–166 | **Extract**, verbatim lines. Constants, quorum assumption, `Init`, `Propose`, `Vote`, `Next`, and the properties `Correct` and `Safe`. |
| `Tree.tla` | `tla/Tree.tla`, lines 1–38 | **Extract**, verbatim lines. The block tree and the recursive `Ancestor` relation. |

The upstream files continue with TLAPS lemmas, the inductive invariant (`Inv`) and the proof of `Spec => []Correct`. These are **omitted** because the benchmark asks a pipeline to find the invariant. The upstream `ivy/` directory, an Ivy proof of the same protocol, is likewise not included.

## Files written for the InVeil port

Not part of the upstream model, which has no TLC configuration for it:

| File | Purpose |
| --- | --- |
| `tlc/MC_hotstuff.tla` | TLC wrapper: extends `hotstuff` and gives finite stand-ins for `Rounds` (truncated to `-1..MaxRound`), `Quorums` (sets of at least `QuorumSize` nodes) and `Ancestor` (the `\E i \in Nat` bounded by `Cardinality(Blocks)`, which is exact), and a `TLCGet("level")` depth bound for smoke runs |
| `tlc/MC_p2b5r4.cfg`, `tlc/MC_n4b4r3.cfg`, `tlc/MC_n4f0b4r3.cfg`, `tlc/MC_n4b4r4.cfg` | TLC instances (`MC_p2b5r4` is the validation profile's) (`INIT Init`, `NEXT Next`, `INVARIANT Correct Safe`, `CHECK_DEADLOCK FALSE`) |
| `smt/HotStuffSmt.tla` | Context premise of the TLAPS side of the SMT comparison: the sorts the Veil model gives the state variables |
