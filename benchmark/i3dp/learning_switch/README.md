# Learning switch (Endive)

Prove the safety property of a learning switch's forwarding tables. Packets
`<<ps, pd, sw0, sw1>>` (source, destination, previous hop, current switch) wait
in `pending`. `NewPacket` injects a packet at its source; `Forward` moves a
pending packet on to every node, drops the other pending packets except those of
one source, and, if the current switch has not yet learned a route back to the
packet's source, extends that source's table with the route through the
previous hop. `table(t, x, y)` says that, for destination `t`, the route from
`x` passes through `y`.

The property is the source's `Safety`: for every destination, the table relation
is reflexive, transitive and antisymmetric, and the nodes reachable from any node
are totally ordered. The package is an invariant-inference problem: it ships the
model and this property, and no invariant.

## Source

- Upstream: [will62794/endive](https://github.com/will62794/endive),
  `benchmarks/learning_switch.tla` and `.cfg` at commit
  `8b6f2abd1988eeb308f965813635e9871f253e2d`, by William Schultz, Ian Dardik
  and Stavros Tripakis (*Plain and Simple Inductive Invariant Inference for
  Distributed Protocols in TLA+*, FMCAD 2022). The upstream repository has no
  license file. It is the learning switch of the mypyvy examples, translated
  to TLA+. [Source details](reference/SOURCE.md).

## Files

| File | Role |
| --- | --- |
| `LearningSwitch.lean` | The protocol, module `LearningSwitchConcrete` |
| `Support.lean` | Executable support (`concrete.setup`); empty, nothing needs it |
| `instance.toml`, `Validate.check.lean` | The finite instance: two nodes |
| `inference.json` | The package manifest |
| `smt.toml`, `reference/smt/` | The TLAPS/Veil SMT comparison |
| `reference/tlc/` | Our TLC harness, cfg and per-depth count script |
| `PORTING_NOTES.md` | Mapping, encoding and validation results |

## Running

From the InVeil repository root:

```sh
./inveil validate-protocol benchmark/i3dp/learning_switch/inference.json
./inveil check-invariants benchmark/i3dp/learning_switch/inference.json concrete   # 1 of 6 obligations open
```

The first searches the two-node instance exhaustively (1,344 states, the same
per BFS level as TLC). The TLC and SMT comparisons are in
[PORTING_NOTES.md](PORTING_NOTES.md).
