# Porting notes: learning switch (I4 version)

## Source

- `benchmarks/learning_switch_i4.tla` and `learning_switch_i4.cfg` from
  [will62794/endive](https://github.com/will62794/endive) at
  `8b6f2abd1988eeb308f965813635e9871f253e2d`, verbatim in `reference/`. No other upstream file
  was consulted.
- Upstream cfg: `INIT Init`, `NEXT Next`, `Node = {n1,n2,n3,n4}`, `Packet = {p1,p2,p3}`,
  `INVARIANT Safety`, `INVARIANT TypeOK`, `SYMMETRY Symmetry`; deadlock checking on (default).
- Tools: TLC 2.19 (`$TLA2TOOLS`), `tlapm` (commit `290e5f0`).

## Mapping

| TLA+ | Veil |
| --- | --- |
| `CONSTANT Packet`, `CONSTANT Node` | `type packet`, `type node` |
| `VARIABLE pending` (`SUBSET (Packet \X Node \X Node)`) | `relation pending : packet → node → node → Bool` |
| `VARIABLE src`, `dst` (`[Packet -> Node]`) | `function src`, `function dst : packet → node` |
| `VARIABLE link` (`[Node -> Node]`) | `function link : node → node` |
| `VARIABLE route_dom` (`SUBSET (Node \X Node)`) | `relation route_dom : node → node → Bool` |
| `VARIABLE route_tc` (`SUBSET (Node \X Node \X Node)`) | `relation route_tc : node → node → node → Bool` |
| `Init` | `after_init` |
| `\E p \in Packet : NewPacket(p)` | `action NewPacket (p : packet)` |
| `\E p \in Packet, sw0,sw1,sw2 \in Node : Flood(p,sw0,sw1,sw2)` | `action Flood (p : packet) (sw0 sw1 _sw2 : node)` |
| `\E p \in Packet, sw0,sw1,sw2 \in Node : Route(p,sw0,sw1,sw2)` | `action Route (p : packet) (sw0 sw1 sw2 : node)` |
| `Safety` (`INVARIANT`) | `safety [Safety]`, one clause with the four conjuncts |

Not ported: `TypeOK` (the Veil sorts give it), `TypeOKRandom`, `Symmetry` and `NextUnchanged`
(not used by the cfg).

## Encoding

- `src`, `dst` and `link` are chosen by `Init` and never written, so they stay state, chosen
  with `:= *` in `after_init`. `Init`'s two `link` conjuncts (no self-loops, symmetric) are
  `assume`s there, as in the source; they are not `ASSUME`s. The source has no `ASSUME`, and the
  port adds no `assumption` and no encoding law.
- `Flood` and `Route` bind `cond1` and `cond2` with `let` before any write. The `route_tc` update
  assigns the whole relation: for `PA = src p` it is the old `route_tc PA X Y ∨ (route_tc PA X
  sw1 ∧ route_tc PA sw0 Y)`, otherwise the old value. A whole-relation assignment evaluates its
  right-hand side on the pre-state, as TLA+ does. `Flood`'s `pending` update writes the
  `(p, sw1, ·)` slice as `link sw1 = Y ∧ Y ≠ sw0`. Each `IF ... ELSE x` is an `if` without
  `else`; an unwritten field is `UNCHANGED`.
- `Flood` does not read `sw2`. The parameter is kept (named `_sw2` for Lean's linter) so that
  the action has the source's existentials. It changes generated counts, not distinct ones.
- Deadlock: `NewPacket` is always enabled, so TLC's default deadlock check never fires, and Veil
  without a `termination` clause reports none.
- Bounds: the source has no protocol bound. The cfg sizes (`Node`, `Packet`) are instance data
  (`instance.toml`). `Init` has no state when `Node` has an odd number of elements, because `link`
  must then be a fixed-point-free involution. Every instance here uses 2 or 4 nodes.

## SMT comparison

`smt.toml` pairs `Init` and the three disjuncts of `Next` with `Safety`. The context premise is
`VeilTypes` (`reference/smt/LearningSwitchI4Smt.tla`, ours), the conjuncts of `TypeOK`.

tlapm cannot load the source module as it is. When a module that contains a tuple-pattern set
filter such as `{<<a,b>> \in S : P}` is `EXTEND`ed, tlapm stops with
`Failure("use instead the class E_visit.iter_concrete")`; the same filter in the root module
loads. The comparison therefore uses `reference/smt/learning_switch_i4_tlapm.tla`, a copy of the
source in which only the five tuple-pattern filters are rewritten as
`{t \in S : LET a == t[1] b == t[2] c == t[3] IN P}`. That form is equal because every element of
`S`, a product of three sets, is `<<t[1], t[2], t[3]>>`. As a check, TLC on the copy, with
`MC_n4p2.cfg`, also finds 18,336 distinct states. A second file,
`reference/smt/Randomization.tla`, is TLC's `Randomization` module from `tla2tools.jar` with
its tabs expanded: tlapm does not parse the original.

Results at 3 s per attempt (`--jobs 4 --threads 1`, 2026-12-08), bare model:

| Goal | Veil | TLAPS |
| --- | --- | --- |
| `initializer` / `Safety` | proven | proved |
| `NewPacket` / `Safety` | proven | proved |
| `Flood` / `Safety` | unknown | timeout |
| `Route` / `Safety` | unknown | timeout |
| proved | 2 / 4 (50 %) | 2 / 4 (50 %) |

The gap is 0 points. There was no translation error and no dropped hypothesis, and the four
Veil-only `doesNotThrow` goals are proven.

```sh
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/i3dp/learning_switch_i4/LearningSwitchI4.lean benchmark/i3dp/learning_switch_i4/smt.toml \
  --jobs 4 --threads 1 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out /tmp/ls-i4-smt
```

## Inductiveness of the bare property

`inveil check-invariants benchmark/i3dp/learning_switch_i4/inference.json concrete`
returns `not_inductive`. Of the four `Safety` obligations, two are proven
(`initializer` and `NewPacket`). Two fail with a counterexample to induction (`Flood` and
`Route`). All four `doesNotThrow` goals are proven.

## TLC and Veil

`reference/tlc/MC_learning_switch_i4.tla` (ours) extends the source unchanged and adds
`DepthBound == TLCGet("level") <= MaxDepth`. TLC's level is 0 at the initial states. The cfgs
drop `SYMMETRY` for raw counts and set `MaxDepth = 1000`, so the bound does not cut their
searches. `reference/tlc/levels.sh` reruns a cfg at `MaxDepth = 0..d`.

| Instance | TLC | Veil |
| --- | --- | --- |
| `MC_n4p2.cfg` / `instance.toml` (`packet := Fin 2`, `node := Fin 4`): **the validation profile** | 18,336 distinct, closes at depth 8, `Safety` holds | 18,336, `exhaustive: true`, no violation |
| `MC_n2p1`, `MC_n2p2`, `MC_n4p1` (TLC only, instance selection) | 16 / 240 / 240 distinct, all close | not run |
| `MC_n4p3.cfg` (upstream sizes, no symmetry) | more than 79,000 distinct after 60 s, stopped | not run |

New states per BFS depth 0..8 on n4p2. TLC's counts are the differences between successive
`levels.sh n4p2 9` totals. Veil's are `levels` from `validate-protocol`:

| | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TLC | 768 | 1536 | 1920 | 3456 | 3888 | 2844 | 2340 | 1320 | 264 |
| Veil | 768 | 1536 | 1920 | 3456 | 3888 | 2844 | 2340 | 1320 | 264 |

The 768 initial states are 4² `src` × 4² `dst` × 3 `link` functions (the three perfect
matchings of four nodes).

Coverage on n4p2 (TLC `-coverage 1`, distinct:generated): `Init` 768, `NewPacket` 5,871:36,672,
`Flood` 11,555:156,864, `Route` 142:432. Veil's `action_coverage` gives the same generated
counts (`NewPacket` 36,672, `Flood` 156,864, `Route` 432) and no dead action. `MC_n4p1` was
rejected because `Route` never fires on it.

**Mutation check** (n4p2, a scratch copy of the source). Removing `src[p] # sw1` from both
`cond1`s gives 19,896 distinct states against 18,336, so the instance distinguishes the mutant.

**Diagnostic variant for the `route_tc` update.** To compare the `route_tc` update with TLC on
more pre-states than the source's `Init` allows, we ran scratch copies of both sides with
`Init`'s two `link` conjuncts (and Veil's two `assume`s) removed and without `Safety`, on 3
nodes and 1 packet. TLC reaches states where one source is learned at two switches, and where
`route_tc` relates two other distinct switches for that source. Both
searches close with 990 states and the same new states per depth (243, 243, 108, 216, 144, 36).
The generated counts are also equal: `NewPacket` 990, `Flood` 3,321 and `Route` 0 (`Route` is
dead on both sides). The variant is a diagnostic only; the package keeps the source's `Init`.

Commands, from `reference/tlc/`:

```sh
java -XX:+UseParallelGC -Xmx4g -DTLA-Library=.. -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -coverage 1 \
  -config MC_n4p2.cfg MC_learning_switch_i4.tla
TLA2TOOLS=... ./levels.sh n4p2 9
```

and from the repository root:

```sh
inveil validate-protocol benchmark/i3dp/learning_switch_i4/inference.json
```
