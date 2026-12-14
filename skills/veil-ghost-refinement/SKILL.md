---
name: veil-ghost-refinement
description: Build an inductive invariant on a chain of Veil models, from an abstract level 0 to the original model with ghost fields. For the level-model and migration stages of `--pipeline ghost`.
---

# Refinement with ghost state

The proof is built on a chain of models, levels 0..n, each in `levels/<k>/` of
the package. Level 0 is the most abstract. Each next level adds concrete state
and keeps the state of the level before as ghost fields, so the clauses proved
there stay true and keep their names. The last level is the original model
plus ghost fields. History that a clause would otherwise state with `∃` (an
order, a witness, the step at which something first happened) becomes a field,
and the clause becomes a `∀` clause over it.

Each level runs two sessions, one after the other, and every session is new:
state lives in the level's files, never in a conversation.

1. The **model stage** (the main agent) designs and writes the level's model.
2. The **migration stage** carries the clauses over from the level before and
   closes the level's goals, with a prover subagent per changed action.

A model problem the migration agent reports sends the level back to its model
stage, with the report in `feedback.md`.

For Veil syntax, read only `## Writing one` and its subsections in
`../veil-sketch/SKILL.md` (a model file's layout, what to keep and drop in an
abstract model, ordered sorts, what costs a check), and for the `run_model`
modes only its `### Testing a scenario`. "Scenario tests" below says how to
configure them for a level. Nothing else in the other skills is needed for the
model stage. The migration stage has a guide of its own,
`../veil-ghost-migration/SKILL.md`.

## Files of a level

| File | Writer | Content |
|---|---|---|
| `design.md` | model stage | what this level adds; each field classified (see below) |
| `model.lean` | model stage | the level's model (none when level 0 is the original) |
| `model-notes.md` | model stage | decisions for the next model session |
| `mapping.json` | both | `level`, `kind`, `state`, `actions` (model stage); `clauses` (migration) |
| `invariants.lean` | migration | the level's clauses |
| `inference-notes.md` | migration | rejected candidates and why (job id, failing goal or trace) |
| `model-problem.md` | migration | only when the model must change: what, why, evidence |
| `feedback.md` | driver | why the last attempt at this level did not finish |
| `carry.json` | driver | per action: what it refines, whether its text is unchanged, earlier proofs |

## The model stage

### Choosing level 0

Start from the smallest model that states the safety property and the
mechanism that keeps it: the decisions and the history they depend on, not
the messages and buffers that implement them. Abstract types are fine on an
abstract level (an ordered type, a TLA class), and a value that is only
compared or ordered should be one: see "Scenario tests".

For a protocol whose invariant is likely short and direct, make level 0 the
original model itself (`"kind": "original"`). The run is then one design note,
one migration session that finds the invariant on the original, and the final
check: close to working on the model directly, at little extra cost.

### Adding a level

Each level adds one mechanism back. Read the level before (its `design.md`,
`model-notes.md` and `mapping.json`) and the original model. In `design.md`,
classify every field of the level before:

- **history** (what happened, which the current concrete state no longer
  shows): kept as a ghost field, updated where the event it records happens;
- **a function of the current concrete state**: kept as a definition with the
  same name, not as a field, for example
  `ghost relation proposed (b : ballot) (v : value) := msg2a b v`. The earlier
  clauses that read it then mean the same over the new state, with no linking
  clause and no ghost update to prove;
- **neither**: the level before cannot be refined this way; redesign it.

Only history becomes a ghost field. Carry the level before's definitions that
the clauses use (its `ghost relation`s, `def`s) into this level too: the
clauses carried over name them.

Actions: each action of the level refines one action of the level before, or a
stutter (it changes no field of the level before). Do not merge several
concrete actions into one abstract action. Keep an action's text unchanged
when it does not need to change: the migration of an unchanged action starts
from the earlier proofs (`carry.json`).

### The last level

The last level is the original model with ghost fields (`"kind": "ghost"`).
Copy the original model and add:

- ghost declarations in blocks, each between a line `-- ghost begin` and a line
  `-- ghost end`: the ghost fields in a block before `#gen_state`, and the
  definitions carried from the level before (`ghost relation`, `def`) in a
  block after `#gen_state` when they read the state;
- each ghost assignment on a line of its own, ending in `-- ghost`: exactly one
  assignment, with `:=`, to a field of a ghost block (no `;`, no second `:=`,
  no `←`, no `:|`, no call).

The checker erases the blocks and the marked lines, and the rest must be the
original byte for byte: no original line changes, field types included. A
ghost field or definition may not have the name of anything in the original.
An abstract level's axioms must become `theory ghost` definitions or proved
clauses: the last level adds no assumption. An independent judge reviews
each submission's control flow when the migration agent submits the level.

A complete example. The original:

```lean
veil module Relay
type node
relation sent : node → Bool
relation acked : node → Bool
#gen_state

after_init {
  sent N := false
  acked N := false
}
action send (n : node) {
  sent n := true
}
action ack (n : node) {
  require sent n
  acked n := true
}
action reset (n : node) {
  sent n := false
  acked n := false
}

safety [acked_sent] acked N → sent N
-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end Relay
```

The last level, with a history field `everSent` and a definition `pending`
carried from the level before (`levels/1/model.lean`):

```lean
veil module Relay
type node
relation sent : node → Bool
relation acked : node → Bool
-- ghost begin
relation everSent : node → Bool
-- ghost end
#gen_state

-- ghost begin
ghost relation pending (n : node) := sent n ∧ ¬ acked n
-- ghost end
after_init {
  sent N := false
  acked N := false
  everSent N := false -- ghost
}
action send (n : node) {
  sent n := true
  everSent n := true -- ghost
}
action ack (n : node) {
  require sent n
  acked n := true
}
action reset (n : node) {
  sent n := false
  acked n := false
}

safety [acked_sent] acked N → sent N
-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
end Relay
```

Removing the two blocks and the two marked lines gives the original exactly.

### Registering the level

In `inference.json`:

- an abstract level `k`: under `sketches`,
  `"level<k>": {"module": "<its veil module>", "model": "levels/<k>/model.lean", "invariants": "levels/<k>/invariants.lean"}`;
  its checker layer is `sketch:level<k>`;
- the last level: `"ghost": {"module": …, "model": "levels/<k>/model.lean", "invariants": "levels/<k>/invariants.lean"}`;
- level 0 as the original: nothing (layer `baseline`).

Create an empty `invariants.lean` for the migration agent.

### `mapping.json`

The model stage writes `level`, `kind`, `state` and `actions`; the migration
stage may add a `clauses` map. The whole file, for level 1 of the example above:

```json
{
  "level": 1,
  "kind": "ghost",
  "state": {
    "new": [],
    "ghost": ["everSent"],
    "functions": {"pending": "sent n ∧ ¬ acked n, a definition carried from level 0"}
  },
  "actions": {"send": "send", "ack": "ack", "reset": "stutter"},
  "clauses": {"sent_once": ["sent_ever"], "quiet": ["quiet_a", "quiet_b"]}
}
```

- `level`: k. `kind`: `abstract`, `ghost` (the last level) or `original`
  (level 0 only: the original model itself).
- `state.new`: fields this level adds. `state.ghost`: fields kept as history
  (on the last level, the fields of the ghost blocks). `state.functions`: each
  field of the level before that is now a definition, with the definition.
- `actions`: every action of this level, mapped to the action of the level
  before that it refines, or to `"stutter"` (it changes nothing of the level
  before). Not at level 0.
<!-- premise-selection: clause-map -->
- `clauses` (optional, the migration stage's): the clauses it renamed or split,
  each mapped to what replaced it (`sent_once` became `sent_ever`; `quiet` was
  split in two). It only carries premise selections over; a clause it does not
  name keeps its name, or is gone.
<!-- /premise-selection -->

Before ending your turn, call `check_level(level=k)`: it runs the driver's
checks of the files, the mapping, the registration and, on the last level, the
erasure, and lists what to fix.

At level 0, `actions` is not needed. Make the model compile (`run_model`
compiles it), run the scenario tests the level needs (none is required; see
"Scenario tests"), and end your turn: the driver checks the level again.

### Scenario tests

Scenario tests are yours to choose: add them where they answer a question
about the level (does the new mechanism take the steps you meant? does a clause
you will carry still hold?), skip them where they do not. Keep them within a
budget:

- **a small model:** skip them, or keep them to a few minutes in total;
- **a large model:** no more than half an hour in total;
- an exhaustive `bfs` only on an instance that closes quickly; a search that
  does not end soon tells you little more than a short one.

Run them on the level's own model, `levels/<k>/model.lean`, never on a copy
written for testing: the same model must be provable and runnable, and a test
of a copy says nothing about the level. So on an abstract level, write a
value that is only compared or ordered (a ballot, a term, an epoch) as an
abstract sort, `type ballot` with `instantiate tot : TotalOrder ballot`, not
as `Int`: a run gives the sort `Fin n`, and the solver keeps it abstract.

The tested example in `example/` beside this guide is an abstract level with
uninterpreted sorts, an ordered sort, a membership relation of the theory, an
`Int` field, an `Int` choice and a clause quantified over `Int`: `Level.lean`,
`Support.lean`, `instance.toml`.

A long reply gives each trace as its steps (the action and the fields it
changed). The whole reply, with the full traces that `certify_trace` and replay
take, is in the file it names (`full_reply`): page it with `read_artifact`.

Recommended, when you run any (add or skip them as the level needs):

- **`bfs` on a small instance**: `cfg` gives each sort a size (`[sorts]`,
  `node = { size = 2 }`). A sort with `instantiate … : TotalOrder` needs nothing
  more; `Int` and `Nat` fields need nothing.
- **`walk`, or `guided`** with a pattern of the steps the new mechanism takes,
  to see them happen.
- **`bmc`** is optional, for a shallow check, with a small `max_depth` (its
  depth bound; default 50) and `minutes` (for example 8 and 1); it needs no
  `cfg`.

A run in this stage takes 1 minute unless you pass `minutes`.

**A support file** in the level's directory, `import Veil` and declarations
only, is needed for what execution cannot pick by itself:

- an immutable function or relation of the theory (a membership relation):
  define it in the support file on the instance's sorts (`Fin n`) and bind it
  by name under `bindings`, `member = "memberOf"`. `bindings` gives one field
  each; `theory` names a whole theory record;
- a `let x :| P x` choice of an infinite type (`Int`, `Nat`): the run fails
  with "deterministic pick". Give it a `MultiExtractor.Candidates` instance
  whose predicate is the choice's, word for word, and whose `find` lists
  every value that satisfies it. An `Int` action parameter cannot be
  enumerated ("failed to synthesize … Enumeration"): take the value with a
  bounded choice inside the action instead;
- a clause (a `safety` or `invariant`, scenario clauses included) that
  quantifies over `Int` or `Nat`: the run fails with "failed to synthesize
  instance of type class". Bound the quantifier (`∀ k : Int, 0 ≤ k → k < n →
  …`) and give a `Decidable` instance for that bounded form in the support
  file. The example's `below_count` clause and its `decBoundedIntForall`
  instance in `example/Support.lean` show one.

```python
run_model(model="levels/0/model.lean", support="levels/0/Support.lean",
          cfg={"sorts": {"node": {"size": 2}, "round": {"size": 3}, "quorum": {"size": 2}},
               "bindings": {"member": "memberOf"}},
          mode="bfs", max_depth=4)
```
