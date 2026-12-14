# Porting notes: learning switch

## Source

`reference/learning_switch.tla` and `reference/learning_switch.cfg`, from
will62794/endive at `8b6f2abd1988eeb308f965813635e9871f253e2d`
(`reference/SOURCE.md`). Spec: `INIT Init`, `NEXT Next`. The upstream cfg sets
`Node = {n1,n2,n3,n4}`, `SYMMETRY Symmetry`, `CONSTRAINT StateConstraint`
(`Cardinality(pending) < 5`) and checks no invariant (`INVARIANT Safety` is
commented out). Deadlock checking is TLC's default (on).

## Mapping

| TLA+ | Veil (`LearningSwitch.lean`) |
| --- | --- |
| `CONSTANT Node` | `type node` |
| `VARIABLE table` (set of triples) | `relation table : node → node → node → Bool` |
| `VARIABLE pending` (set of 4-tuples) | `relation pending : node → node → node → node → Bool` |
| `Init` | `after_init`: `table T N1 N2 := N1 = N2`, `pending := false` everywhere |
| `NewPacket(ps,pd)` | `action NewPacket (ps pd : node)` |
| `Forward(ps,pd,sw0,sw1,nondet)` | `action Forward (ps pd sw0 sw1 nondet : node)` |
| `Next` | the two actions, the `\E` of `Next` as their parameters |
| `Safety` (four conjuncts) | `safety [Safety]`, the same four conjuncts |

`TypeOK` is the sorts of the two relations. `NextUnchanged`, `StateConstraint`,
`Symmetry`, `Test` and `TypeOKRandom` are not part of the model.

## Encoding decisions

- Each set of tuples is one relation over all its components.
- `Forward` reads only the old state, as TLA+'s simultaneous update does: the
  `table` condition is bound by `let` before either update, `pending` is
  assigned from the old `pending`, and the whole-relation assignment of `table`
  evaluates its right-hand side before writing. `pending'` keeps exactly the old
  tuples whose first component is `nondet` and adds `<<ps, pd, sw1, d>>` for
  every `d`. The source's `IF … THEN table \cup {…} ELSE table` is an `if`
  around the `table` assignment, with no `else`.
- No assumptions: the source has no `ASSUME`, and the model uses no abstract
  operation that needs a law. `Support.lean` is empty: Veil stores and
  enumerates the two relations itself.

## Source bounds

`Node` is finite in the protocol; the model leaves `node` an arbitrary sort.
`Node = 4`, `SYMMETRY` and `StateConstraint` are TLC instance settings and are
not in the model. The parity instance (`reference/tlc/MC_n2.cfg`,
`instance.toml`) takes two nodes with no symmetry and no state constraint: its
search closes without them (depth 12). `MC_learning_switch.tla` adds only a
depth bound `TLCGet("level") <= MaxDepth`, set to 1000 in the cfg, for
per-depth counts.

## SMT comparison

`smt.toml`, with `reference/smt/LearningSwitchSmt.tla` on the TLAPS side.
tlapm (build 290e5f0) fails with `Failure("use instead the class
E_visit.iter_concrete")` when it loads an extended module containing a
tuple-pattern set filter, so it cannot load the source itself. The TLAPS copy
writes those three filters with projections (its header lists them). TLC gives
the copy the same per-depth counts as the source on `MC_n2.cfg`
(`MODULE=../smt/LearningSwitchSmt.tla ./levels.sh n2 13`). Context `TypeOK`;
`expand_premises` on.

```sh
PYTHONPATH="$PWD/src:$PWD" .venv/bin/python scripts/benchmark/tlaps_smt_compare.py \
  benchmark/i3dp/learning_switch/LearningSwitch.lean benchmark/i3dp/learning_switch/smt.toml \
  --jobs 4 --smt-timeout 3 --tlapm "$(command -v tlapm)" --out <dir>
```

| Goal | Veil | TLAPS |
| --- | --- | --- |
| `Init` ⇒ `Safety` | proven | proved |
| `NewPacket` preserves `Safety` | proven | proved |
| `Forward` preserves `Safety` | unknown (timeout) | timeout |

3 mapped goals, 2/3 proved on each side (gap 0 points). No translation errors,
no dropped hypotheses, no unmapped Veil goal; the three `doesNotThrow` goals are
Veil-only and proved.

## TLC and Veil

Instance `Node = {n1, n2}` ↔ `node := Fin 2` (n1 = 0, n2 = 1). Both searches
are exhaustive; `Safety` holds on both.

```sh
cd benchmark/i3dp/learning_switch/reference/tlc && TLA2TOOLS=$TLA2TOOLS ./levels.sh n2 13
inveil validate-protocol benchmark/i3dp/learning_switch/inference.json
```

| Depth | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| TLC distinct within depth | 1 | 5 | 15 | 39 | 90 | 182 | 332 | 550 | 810 | 1052 | 1232 | 1324 | 1344 |
| Veil new at depth | 1 | 4 | 10 | 24 | 51 | 92 | 150 | 218 | 260 | 242 | 180 | 92 | 20 |
| Veil cumulative | 1 | 5 | 15 | 39 | 90 | 182 | 332 | 550 | 810 | 1052 | 1232 | 1324 | 1344 |

TLC: 1,344 distinct, 22,353 generated, 0 left on queue. Veil: 1,344 explored,
`exhaustive: true`, no errors, no dead actions.

Coverage. TLC (`-coverage 1`): `NewPacket` 5,376 generated / 877 distinct,
`Forward` 16,976 / 466; the `THEN` branch of the `table` update is taken 848
times. Veil `action_coverage`: `NewPacket` 5,376, `Forward` 16,976.

Deadlock. TLC checks deadlock (its default, as upstream) and reports none
(`NewPacket` is always enabled); the model has no `termination` clause, so Veil
reports none either.

## Bare safety property

`inveil check-invariants benchmark/i3dp/learning_switch/inference.json concrete`:
result `not_inductive`; 1 of 6 obligations fails (`Forward` / `Safety`,
preservation); the other five (three `doesNotThrow`, `Init` and `NewPacket` for
`Safety`) are proved.
