# Simplified HotStuff

Prove the commit safety of a simplified HotStuff: a committed block is an
ancestor of every block confirmed at an equal or later round, and any two
committed blocks lie on one branch of the block tree.

Blocks form a tree rooted at a genesis block. A block is *proposed* by giving
it a parent that is *confirmed* (a quorum has voted for it) and a round larger
than its parent's. Nodes vote for proposed blocks. A correct node votes only
for a block whose round exceeds `max`, the round of the last block it voted
for, and whose parent's round is at least the round of its locked block
(`lock`); voting moves the voter's lock to the voted block's grandparent when
that has a larger round. Faulty nodes vote for any proposed block. A block is
*committed* when it is the grandparent of a confirmed block and the rounds
along that two-chain grow by at most one per step. Quorums are an abstract
family: any two share a correct node, and the set of all nodes is one.

The properties are the source's `Correct` and `Safe`. The package is an
invariant-inference problem: it ships the model, its assumptions and these two
properties, and no invariant.

`Tree.tla`'s `Ancestor` is the reflexive-transitive closure of `parent`. The
model keeps `parent` as a value of a sort of functions on blocks and
`Ancestor` as a theory relation of that value, so it is the closure of the
current `parent` in every state; the solver sees the closure through laws that
hold for every function (PORTING_NOTES.md, *Ancestor*).

## Source

- Upstream: [leandernikolaus/hotstuff-ivy](https://github.com/leandernikolaus/hotstuff-ivy),
  `tla/hotstuff.tla` and `tla/Tree.tla` at
  `21ef22e655338d70936807ea8689971e78888402`, by Leander Jehl (2020), MIT.
  [`reference/`](reference/SOURCE.md) holds verbatim extracts: the protocol
  and the two properties, without the proof that follows them upstream.
- The model is the upstream's *simplified* HotStuff: its `Vote` uses a round
  comparison with the lock instead of the original protocol's `Ancestor`-based
  safety rule (the original rule is commented out in the source).
- HotStuff itself: M. Yin, D. Malkhi, M. K. Reiter, G. Golan Gueta,
  I. Abraham, *HotStuff: BFT Consensus with Linearity and Responsiveness*,
  PODC 2019, [doi:10.1145/3293611.3331591](https://doi.org/10.1145/3293611.3331591),
  [arXiv:1803.05069](https://arxiv.org/abs/1803.05069).

## Files

| File | Role |
| --- | --- |
| `HotStuff.lean` | The protocol, module `HotStuffConcrete` |
| `Support.lean` | Executable support and assumption witnesses (`concrete.setup`) |
| `instance.toml`, `Validate.check.lean` | The finite instance: 2 nodes (1 faulty; quorums the sets containing the correct node), 5 blocks, rounds -1..4 |
| `inference.json` | The package manifest |
| `smt.toml`, `reference/smt/` | The TLAPS/Veil SMT comparison |
| `reference/tlc/` | Our TLC wrapper and cfgs (the upstream ships none for this model) |
| `PORTING_NOTES.md` | Mapping, encoding and validation results |

## Running

From the InVeil repository root:

```sh
./inveil validate-protocol benchmark/bft/hotstuff/inference.json
./inveil check-invariants benchmark/bft/hotstuff/inference.json concrete   # 4 of 6 obligations open
```

The first searches the 4-node, 4-block instance exhaustively (290,617
states, the same per BFS level as TLC). The TLC and SMT comparisons are in
[PORTING_NOTES.md](PORTING_NOTES.md).
