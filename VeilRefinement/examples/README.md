# VeilRefinement examples

`VeilRefinement` checks that a concrete Veil model refines an abstract one. It
uses a forward simulation: a function `state_map` maps each concrete state to an
abstract state, and every concrete step must then be either invisible or one
abstract step. The library uses only Veil's public API, so Veil itself is not
modified.

Each example is one self-contained file. Run it from the repository root:

```bash
lake build VeilRefinement
lake env lean VeilRefinement/examples/LockServer.lean
```

| File | What it shows |
|---|---|
| [LockServer.lean](LockServer.lean) | The whole workflow on a correct model: two models, `refinement … { state_map … }` with inline instances, an action map, then an exhaustive BFS and a time-budgeted random walk. |
| [FindingBugs.lean](FindingBugs.lean) | Three typical mistakes and the counterexample each one produces: a bug in the concrete model, a wrong action map, and a wrong `state_map` (an initial-state violation). |
| [Budgets.lean](Budgets.lean) | A model with an infinite state space: action budgets, depth bounds, random-walk options, and seeds. Also how to read a "no violation" from a bounded search, and observation paths, which catch a projection that hides everything. |
| [Transfer.lean](Transfer.lean) | Property transfer: whether the abstract safety clauses imply the concrete ones through the projection. It shows a clause that transfers, a clause that needs a concrete invariant (case b), a clause the concrete model violates (case a), and a vacuous abstraction that refines but proves nothing. |
| [Symbolic.lean](Symbolic.lean) | Symbolic bounded model checking with an SMT solver, for **every** number of nodes up to a given depth. It covers `symbolic_refinement` (sort map, `theory_map`, action map with or without witnesses), a wrong mapping, a wrong witness, and a `theory_map` that breaks the abstract assumptions. |

Run `Symbolic.lean` and `Transfer.lean` with **`lake lean`**, not `lake env lean`. Its solver, cvc5,
is a native library that only `lake lean` loads.

`tests/e2e/test_refinement_examples.py` runs the first five files and checks every
verdict they promise.

## The pieces

```lean
veil module A ... #gen_spec
#register_module
end A

veil module C ... #gen_spec
#register_module
end C

refinement R : C.Three { node := Fin 3 } {} => A.Three { node := Fin 3 } {} {
  state_map c => { tokenAtServer := c.serverHoldsLock, tokenAt := fun n => ... }
}

#check_refinement R { actionMap := [(`HandleRequest, .action `Grant), (`SendRequest, .stutter)] }
```

- **`refinement R : C.I { sorts } { theory } => A.I { sorts } { theory } { state_map c => { … } }`**
  instantiates both exported models and defines their state map. A later
  refinement can reuse either endpoint by name. The state map reads the
  concrete fields through `c`; relations are Boolean functions.
  - The record must assign every abstract field.
  - It defines `R.check : Config → Execution → IO Json` (`Execution` has
    defaults: `R.check cfg` runs the check interpreted).
- **`refinement_map M c => { … }`** declares the map once; then
  `refinement R : C.I => A.I using M` for any instance, and `state_map using M`
  in a `symbolic_refinement`. The map is type-checked where it is used.
  `tests/refinement/shared_state_map.lean` shows it.
- **`#check_refinement R cfg`** runs the check and prints one JSON object. By
  default a violation is a Lean error. Use `set_option veil.violationIsError
  false` to only print it.
  - It runs interpreted at once and hands over to a native checker, compiled
    from the file, once that is built (a few seconds, plus a minute or so for
    the very first build); the result's `execution` object says what ran.
    `set_option refinement.execution "interpreted"` (or `"native"`) picks one.
    The checks of a file run one at a time, in order. See
    `VeilRefinement/Native.lean`.

## `Config`

| Field | Default | Meaning |
|---|---|---|
| `actionMap` | `[]` | For each concrete action, one of four matches. **`.stutter`**: the projection must not change. **`.action A`**: a step of abstract action `A` must lead from the projected pre-state to the projected post-state. **`.actionOrStutter A`**: either of the two, with `A` only. **`.any`** (the default for unlisted actions): either of the two, with any abstract action. |
| `mode` | `.bfs` | `.bfs` explores every reachable state of the instance. `.simulate` runs random walks. |
| `actionLimits` | `[]` | `[(A, k)]`: each path may take action `A` at most `k` times. `0` disables `A`. |
| `maxDepth` | `0` | Cut every path after this many steps. `0` means no bound. |
| `observationPaths` | `[]` | Exact executions, replayed before the search. An `ObservationPath` is `{ name, initial, steps }`; each step is `{ act, args, post }`, for example ``{ act := `Apply, args := json% {"n": 1} }``: the action, its parameter values and, where those leave several transitions, fields of the state it leads to (`initial`: fields of the initial state). Nothing is searched. The result's `observation_path_steps` gives each step's `action` and `class`: the matched abstract action, `stutter`, or `<Action>.unchanged`. See `Budgets.lean`. |
| `timeLimit` | `60` | Simulate only. Total wall-clock budget in seconds. `0` means none. |
| `numTraces` | `0` | Simulate only. Stop after this many walks. `0` means unlimited. |
| `maxSteps` | `100` | Simulate only. Length of each walk. It is also capped by `maxDepth`. |
| `seed` | `0` | Simulate only. Walk `i` draws from element `i` of a SplitMix64 stream started at `seed`, so walks are independent of each other and of runs with nearby seeds; the same seed replays the same walks. `0` picks a fresh seed, and the seed actually used is always reported. |

`actionMap`, `actionLimits`, `maxDepth` and the model's state constraints mean
exactly the same in both modes.

## Reading the result

The `result` field is one of:

| `result` | Meaning |
|---|---|
| `no_violation_found` | Nothing failed within the searched scope. To see how much that covers, read `termination_reason` (next table). |
| `refinement_violation` | A counterexample. `obligation: "initial"` means a concrete initial state does not project to an abstract initial state. `obligation: "step"` means a concrete step has no permitted abstract match. |
| `found_violation` | The concrete model itself failed (an assertion or a deadlock), independently of the refinement. |
| `observation_path_failed` | An observation path could not be replayed: a step (or `initial`) names no transition or more than one, or the map permits no abstract match for a step. `path`, `step` and `reason` say where and why. |
| `budget_exhausted` | The deadline came first: no verdict. `phase: "initial_state_obligation"` means it came while the initial states were being checked (`initial_state_obligation.checked` of `concrete_initial_states`); otherwise the search reports how far it got (`explored_states`, `completed_depth`). |
| `error` | The configuration is invalid (an unknown action, a duplicate entry, …), or a theory assumption fails. |

**How much a `no_violation_found` covers:**

| `termination_reason` | Mode | What it covers |
|---|---|---|
| `explored_all_reachable_states` | BFS | Every reachable state of this instance was checked. It is complete **within `search_scope.actionLimits`**: budgets are part of the claim, and with budgets it covers only the states reachable inside them. |
| `early_termination` / `reached_depth_bound` | BFS | Some path was cut at `maxDepth`. Transitions beyond the bound were not checked. A bound that cuts nothing still reports `explored_all_reachable_states`. |
| `time_limit` or `trace_limit` | simulate | Random sampling only, never a guarantee. Check `action_coverage`: a `0` there means that action was never executed. |
| `coverage_stall` | simulate | Random sampling that stopped because no action, and no (action, observed class) pair, was taken for the first time within the window its caller set (`refinement.coverageStallMs`, off by default). `transition_classes` counts the steps per action and how the map observed them (`stutter`, the matched abstract action, or `<Action>.unchanged` when that action left the abstract state as it was). Never a guarantee. |

**What a counterexample contains:**

- `trace`: the concrete execution. Its last state is marked `"failing": true`.
  BFS traces are shortest.
- `concrete_action`, plus `concrete_pre_state` and `concrete_post_state`: the
  failing step.
- `projected_pre_state` and `projected_post_state`: the same step after
  `state_map`.
- `permitted_abstract_actions` and `abstract_outcomes`: what the abstract model
  was allowed to do from the projected pre-state, and what it actually could do.
- `seed` and `trace_index` (simulate only): rerun with that `seed` to replay the
  same walk.

## Symbolic BMC

```lean
symbolic_refinement R : C => A {          -- modules, not finite instances
  sorts node := node                      -- each abstract sort ↦ a concrete sort
  theory_map th => { le := ... }          -- abstract immutable fields; optional if A has none
  state_map c => { ... }                  -- or `state_map th c => ...`
  action_map
    HandleRequest n => Grant n            -- witnesses: abstract arguments from concrete ones
    HandleRelease   => Release            -- no witnesses: any arguments
    SendRequest     => stutter            -- `C => any` is also allowed; unlisted actions are `any`
    Receive n       => Finish n | stutter -- `.actionOrStutter`: that step, or no change
}
#check_refinement_bmc R (depth := 6) (expect := holds)
```

- **Queries:** one per depth `d = 0 … depth`. Depth 0 is the initial
  obligation. Before those, if the abstract model has assumptions, one more
  query checks that `theory_map` satisfies them.
- **Stopping:** the run stops at the first satisfiable query, which is the
  shortest counterexample, or at the first `unknown` (a solver timeout).
  `unknown` is never reported as success.
- **Output:** a readable message, plus one JSON line with these fields:
  - `"kind": "refinement_bmc"`
  - `result`: `no_violation_found`, `refinement_violation` or `unknown`
  - `obligation` (`assumptions`, `initial` or `step`) and `depth`
  - `trace`: the concrete states plus the projected pre- and post-states
  - `per_depth`: the status and time of each query
- **Options:** `timeout`, `expect`, `show_queries` and `fmf`. `Symbolic.lean`
  explains each one.
- **Enums:** concrete enums work as they are. An abstract `enum` must be left
  out of `sorts`: it then stays the abstract model's own sort, and `state_map`
  computes it from concrete data. Enum constants can be written unqualified in
  the maps and witnesses (`if c.pc n = acked then Stopped else Running`). In
  these queries an enum is a type variable with axioms, not an inductive type,
  so write the map as an `if` chain, not a `match`. If it is a helper
  definition, list it under `unfold f`.
- **Limits:**
  - An abstract `enum` cannot be mapped to a concrete sort.
  - Witnesses may use only the concrete action's parameters.
  - The cost grows quickly with depth: about 20 s at depth 4 and 205 s at
    depth 5 on `examples/raft_election`.

## Property transfer

Refinement alone proves nothing about the concrete model's safety property.
The abstraction argument has three legs:

1. **refinement** `C ⊑ A` (BFS, random walks or BMC above);
2. **the abstract proof** `A ⊨ □P_A`;
3. **property transfer**: the abstract property implies the concrete one
   through the projection.

   `T : ∀ th s, C.assumptions th → P_A (theory_map th) (state_map th s) → P_C th s`

Only all three together give `C ⊨ □P_C`. `#check_refinement_transfer R` checks
`T` with an SMT solver. `P_C` and `P_A` are the modules' `safety` clauses, and
there is one query per concrete clause. Each query is about a single, arbitrary
state, with no transitions and no invariants, so the answer is exact, not
bounded. Run it **before** proving `A`. It is the only check that rejects a
*vacuous* abstraction: a one-state `A` with a constant `state_map` refines
every concrete model, but its safety clause cannot imply a real `P_C`. The
check also flags this case directly. If the abstract clauses hold for the
projection of every concrete state, the clause is listed under `vacuous`.

An optional `property` block in `symbolic_refinement` says which abstract
clauses each concrete clause should follow from:

```lean
  property
    mutual_exclusion => mutual_exclusion      -- P_C clause => P_A clause(s), comma-separated
```

With the block, only the listed concrete clauses are checked. The others are
reported as `not_covered`, which is not a failure, since they may be proved
elsewhere. Without the block, every concrete clause is checked against all
abstract clauses together. If `A` has assumptions, they are assumed only after
`C.assumptions → A.assumptions ∘ theory_map` has been checked in the same
command.

**Reading a failure.** A failing clause comes with a counterexample: a concrete
theory and state whose projection satisfies `P_A` but which violates `P_C`. The
check then classifies it with bounded model checking of `C` alone (up to
`classify_depth`, default 4):

| Classification | Meaning | `result` |
|---|---|---|
| `reachable_violation` (case a) | `C` itself reaches a state violating `P_C`; the trace is reported. No abstraction can help: fix the concrete model or the property. | `does_not_transfer` |
| `not_reachable_within` (case b) | No such execution was found, so the counterexample is most likely unreachable. The abstraction is **not** rejected. The concrete proof will need a concrete-only invariant `J` with `P_A (state_map s) ∧ J s → P_C s`. | `needs_concrete_invariant` |

If every checked clause is valid, the result is `transfers`. If anything is
undecided (a solver timeout, or `classify_depth := 0`), the result is
`unknown`, never success. The JSON line has `"kind": "refinement_transfer"` and
gives each clause's status, counterexample and classification.

## Per-VC theorems

```lean
veil module A ...
set_option veil.smt.trust false   -- kernel-checked proofs: before #gen_spec
#gen_spec
#inveil_gen_theorems              -- one theorem per VC (an SMT axiom, without the option)
#register_module
end A
```

`#inveil_gen_theorems` (`VeilRefinement/GenTheorems.lean`), after `#gen_spec`, waits for Veil's dischargers and declares one proof per (action, clause) under `A.inveil_vc`. It picks the primary VC if proved, else a proved alternative, and records its declaration for the chain's certificate. A proof without `sorry` is a theorem (with `set_option veil.smt.trust false` before `#gen_spec`, the SMT backend reconstructs them). A VC the solver proved under Veil's default trust is an axiom stated exactly as that VC. `#harness_audit` accepts exactly these axioms and lists their names. Any other `sorry` is refused.

## Which mode to use

| Mode | Instance | Depth | What "no violation" means |
|---|---|---|---|
| BFS | finite | all reachable states (or the budget) | The refinement holds on this instance (within the budget). |
| Random walks | finite | `maxSteps` per walk | Nothing. Use it to find bugs fast in spaces too large for BFS. |
| BMC | **every size** | `depth` steps | No execution of up to `depth` steps breaks the simulation, whatever the number of nodes. |

None of the three is an unbounded proof. For that, use the lockstep product
proof in `skills/veil-refinement-proof`.

A typical order:

1. Run random walks on a large instance to find bugs quickly.
2. Run BMC to a small depth to catch bugs that need more nodes than your finite
   instance has.
3. Run BFS on the largest instance that still finishes.
