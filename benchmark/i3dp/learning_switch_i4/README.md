# Learning switch (I4 version)

Prove that the routes a network of learning switches learns stay consistent. Packets travel
between switches (`Node`) over a fixed symmetric link function without self-loops. A switch that
sees a packet learns a route back to the packet's source. It forwards the packet along a learned
route to the destination (`Route`), or floods it to its neighbour when it has no such route
(`Flood`). `route_tc` holds, for each destination, the learned forwarding relation between
switches.

The property is the source's `Safety`: for every destination, `route_tc` is reflexive,
transitive and antisymmetric, and any two switches reachable from one switch are ordered. The
package is an invariant-inference problem: it ships the model and this property, and no
invariant.

## Source

- Upstream: [will62794/endive](https://github.com/will62794/endive),
  `benchmarks/learning_switch_i4.tla` and `.cfg` at commit
  `8b6f2abd1988eeb308f965813635e9871f253e2d`, by William Schultz, Ian Dardik and Stavros
  Tripakis (Endive, *Plain and Simple Inductive Invariant Inference for Distributed Protocols in
  TLA+*, FMCAD 2022). The model is the learning switch of the I4 benchmarks, translated to TLA+.
  The upstream repository has no license file. [Source details](reference/SOURCE.md).

## Files

| File | Role |
| --- | --- |
| `LearningSwitchI4.lean` | The protocol, module `LearningSwitchI4Concrete` |
| `Support.lean` | Executable support (`concrete.setup`); empty, the model needs none |
| `instance.toml`, `Validate.check.lean` | The finite instance: 4 nodes, 2 packets |
| `inference.json` | The package manifest |
| `smt.toml`, `reference/smt/` | The TLAPS/Veil SMT comparison |
| `reference/tlc/` | Our TLC wrapper, cfgs and per-depth script |
| `PORTING_NOTES.md` | Mapping, encoding and validation results |

## Running

From the InVeil repository root:

```sh
./inveil validate-protocol benchmark/i3dp/learning_switch_i4/inference.json
./inveil check-invariants benchmark/i3dp/learning_switch_i4/inference.json concrete   # 2 of 4 Safety obligations open
```

The first searches the 4-node, 2-packet instance exhaustively (18,336 states, the same per BFS
level as TLC). The TLC and SMT comparisons are in [PORTING_NOTES.md](PORTING_NOTES.md).
