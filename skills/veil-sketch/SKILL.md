---
name: veil-sketch
description: Explore a local safety argument in a small Veil model and check candidate invariant clauses before trying them on the target model.
---

# Sketching

A *sketch* is a small model for exploring a protocol mechanism. Dropping
bookkeeping makes checks cheaper and counterexamples easier to inspect.
InVeil's sketch pipeline starts with a sketch and its SMT check
before the first invariant check of the target model. The direct pipeline
can be run with sketching disabled.

A sketch is scratch work. Nothing checks it against the model and nothing
rests on it: the only clauses that count are the ones you write over the
model's own state and check on the model. So a sketch does not have to be
faithful, complete or proven. It has to be cheap and to tell you something.

Repository paths below resolve under the checkout root given in the stage
prompt.

When the stage provides a `sketcher` subagent, the author delegates as soon
as they can describe the actors, steps and safety question. The author creates
a directory such as `sketch/handover/`, creates the files and registers the sketch
in `inference.json` before delegating. Give the Sketcher the target model path,
registered layer, Lean module name and sketch file paths. Direct all file edits
to the assigned sketch directory.

Start a new Sketcher for every revision; do not resume an earlier one with
SendMessage. A resumed Sketcher rereads its whole earlier context on every
call, and after an hour away that context has to be cached again. The
Sketcher keeps `sketch-notes.md` in the sketch directory, with its design
decisions and the candidates it rejected and why, and reads it first, so a
new Sketcher does not retry what failed. In the revision's assignment, say
what to change and why.

The author specifies the checks and what each should establish. For an optional
scenario test, give the mode, instance or bounds, time budget, and expected
evidence. The Sketcher drafts supporting clauses, runs one SMT check,
and reviews the remaining VCs. In the handoff, give the sketch path, the
candidate invariant path and SMT summary, any scenario test results, and the
rationale. Leave further checks to the author to request. Launch independent
Sketchers in one background batch, then immediately call `wait_for_sketches`
with their agent IDs. If the tool returns `refresh` after 50 minutes, call it
again with only the returned `batch_id`. Leave work on the safety argument and target clauses
until the batch returns `finished`. Then read the candidate invariant files
from the handoff. Use their clauses, check results, and any counterexamples
to decide what to write and check on the target model.

## What a sketch is for

Use a sketch to clarify a mechanism and try candidate invariants before
spending hand proofs on it. A focused check of one clause can be enough.

- **Expose the assumptions.** A fact a sketch takes for granted goes in as a named
  `assumption` of the sketch, for example a counting fact, an intersection
  across different configurations, or arithmetic. Record each such assumption
  in your log as a fact the model must establish, and prove it on the model
  where it is first needed. In your log, say what each sketch covers.
- **Riskiest part first.** Sketch first the mechanism you are least sure of,
  not the one that will close fastest.
- **Keep it alive.** Maintain the sketch for the whole run. Whenever the
  argument gets stuck, work that part out on the sketch first, extending or
  revising it, and then return to the model. A group of goals that will not
  close, a clause that turns out wrong, or a mechanism you do not understand
  all count as stuck.
- **Gate before hand proofs.** Before starting or delegating a hand proof
  for a goal on the model, name the sketch SMT result that supports its
  argument. If there is none, go back to the sketch first.

## Choosing and iterating on a sketch

Choose the form of each sketch and explain the choice in your log. Start
with the part that benefits most from a smaller model. Use later sketches
to investigate new questions as they come up.

- **The whole model, at the start**, when it is large and its invariant is not
  obvious: find the shape of the invariant on the sketch, then write it over
  the model's state.
- **One mechanism, in the middle**, when the open goals keep coming back to
  one part (an exchange of messages, a handover, a counter): sketch that part
  alone, with the rest replaced by what it assumes of it.
- **The part the solver cannot translate**. Goals that use lists, arithmetic
  or higher-order terms would each need a proof by hand. Writing that part in
  EPR lets the solver check candidate clauses quickly, before hand proofs are
  spent on clauses that may still change. Weigh this against the proofs
  themselves: when they are few and short, proving them on the model directly
  is cheaper.

Go back to the sketch when either of these happens:

- a model counterexample, disproof or model concern shows that an invariant
  clause, guarantee or rely is wrong or cannot support the argument. Fix the
  argument on the sketch first, then the clauses on the model;
- the same group of goals stays open across several model checks.

Then run the sketch's SMT check on the revised clauses, update a sketch
that has drifted from the model, or split a part carrying too much of the
argument into smaller sketches. Record what you did and why in the log.

Several named sketches may be registered and checked at once (below).

## Writing one

Edit the sketch files specified by the author, or use the paths in the
manifest entry when writing a sketch yourself.

Use the relevant actions in the target as syntax examples. Start by saving the
state, initializer, and one core action in the first few minutes. Add the
remaining steps in small edits, then draft candidate invariant clauses.

The model file is one `veil module` with a name of its own, laid out like the
concrete model (same imports;
`-- INVEIL_INVARIANTS` once, before `#gen_spec`; `-- INVEIL_CHECK` once, after
it; `end <Module>`).

- In the model file, put the properties the sketch should establish in
  `safety` clauses above `-- INVEIL_INVARIANTS`. For example, `Recorder.lean`
  declares `safety [consistent_sample] ¬ (sampleHot ∧ sampleCold)`.
- The checker accepts only `invariant` and `derive` in the companion file.
  Put supporting facts there, as in
  `invariant [exclusive_lamps] ¬ (hot ∧ cold)` in `recorder-invariants.lean`.
  The checker inserts this file at `-- INVEIL_INVARIANTS`.

Keep what decides the question; drop or merge the rest:

- message buffers, channels, retries and acknowledgements become the fact they
  deliver, set by the step that would have sent it;
- program counters, loop cursors and per-step flags go, with the steps that
  only move them;
- several actions that differ only in bookkeeping become one;
- a value that is only compared for equality becomes an element of a sort.

Keep it inside the fragment the solver decides (EPR) where you can, so that a
goal is proven or refuted and not left unknown:

- state is relations and individuals over uninterpreted sorts and enums; no
  `Nat`, `Int`, `List` or arithmetic. An order is a relation with its axioms
  as `assumption`s; a count that only matters as "a majority" is a sort of
  quorums with an intersection `assumption`;
- a function from one sort to another is a relation, unless no function goes
  back the other way, directly or through other sorts;
- no clause, guard or `assumption` puts `∃` under `∀` in a way that makes a
  cycle among sorts.

An ordered sort, either way (assumptions come after `#gen_state`):

```lean
type round
instantiate tot : TotalOrder round   -- Veil's `le`: reflexive, transitive,
open TotalOrder                      -- antisymmetric and total
type node
immutable relation before : node → node → Bool
individual cur : round
#gen_state
assumption [before_trans] before X Y ∧ before Y Z → before X Z
assumption [before_irrefl] ¬ before X X
assumption [before_total] X ≠ Y → before X Y ∨ before Y X
```

Then `require le cur r` in an action, or `voted N R → le R cur` in a clause.

### Restrictions that cost a check

- Declare a `ghost relation` in the sketch model, or inline its definition
  into each clause that needs it.
- `#gen_spec` needs finite action labels, including for SMT checks. Give
  action parameters a finite type. For an unbounded integer choice inside
  an action, write `let x : Int :| x > cnt`. Explicit-state runs can use
  a support file with executable candidates; a clause that quantifies over
  `Int` or `Nat` needs a `Decidable` instance there for its bounded form
  (`../veil-ghost-refinement/example/Support.lean` has one). The Sketcher can use a support
  file supplied by the author. If the requested test needs new support,
  tell the author and suggest BMC or a smaller executable scenario when
  either can answer the question.
- The right-hand side of a relation assignment is a `Bool`, not a `Prop`:
  `r n := ∃ R, voted n R` is a type mismatch; write
  `r n := if ∃ R, voted n R then true else false`.
- Names that are already Lean globals break elaboration with confusing
  errors. The clause variable `W` (Lean's W-type) gives "Application type
  mismatch: The argument W has type (t : Type ?u) → …"; an `enum mt` (`mt`
  is modus tollens) gives "argument mt has type (?m → ?m) → ¬?m → ¬?m … but
  is expected to have type Type". `le` exists only once a `TotalOrder` is
  instantiated and opened. `stop` is refused as a tactic word wherever it
  starts a line or follows `(`. Rename rather than debug: use other letters
  (`N`, `R`, `A`) and descriptive names.
- Veil implicitly universally quantifies free variable names made of uppercase
  letters and digits. For `Unbound uncapitalized variable: Sh`, use `SH` or bind it with `∀ Sh, …`.
- A clause or assumption that is a bare relation application over free
  capitals, with no `→`, fails with "type expected" (`tle (f A) (g A)`, or
  the assumption `tle X X`). Quantify explicitly: `∀ A, tle (f A) (g A)`.
- Avoid Boolean operators such as `decide` and `!` in clauses and
  assumptions: write `¬ p`, `p ∧ q` and `x = y`. The solver backend has
  produced queries it cannot parse from such terms ("Expected SMT-LIBv2 sort
  constructor"). Such a clause is then left out of every other goal's query,
  so it helps none of them, and its own goals fail.

### SMT translation pitfalls

- A self-referencing field update such as `x i := x i + 1` can trigger the
  monomorphization fallback, where enum distinctness facts can be lost.
  Inspect the solver's reason and any dropped hypotheses before changing
  the model or its clauses. `SAT_WITH_MONO` means the fallback query was
  satisfiable. The checker records it as `unknown` because the model is
  evidence about the translated query only.
- Private helper definitions and projections from structure literals can
  stay opaque to SMT. If the query needs their meaning, expose it with a
  first-order defining equation. For a state-dependent equation, add a
  clause you can establish at initialization and preserve at each action.
- Reading a post-state field inside an existential can leave its
  initializer goal undecided. If the field read does not depend on the
  witness, name its value in an outer antecedent. For example,
  `∀ i, ∃ j, R j (f i)` is equivalent to
  `∀ i t, f i = t → ∃ j, R j t`. For a witness-dependent read, inspect the
  initializer goal. On the target model, a prover can supply a Lean proof
  when it holds. On a sketch, simplify the witness or record the needed
  assumption.

## Recommended patterns

Four forms that often pay off are below. They are examples, not a list to choose
from: any other sketch that answers your question cheaply is fine.

### A scaled-down protocol (any protocol)

When a full check takes minutes or yields a counterexample with many irrelevant
fields, keep just the fields and actions involved in the candidate invariant.
For example, collapse a send and its acknowledgement into a single delivery
if the question only concerns delivered values. Check the candidate on this
smaller protocol while counterexamples are cheap to inspect.

### Two distinguished processes plus an environment (symmetric protocols)

For a symmetric protocol whose safety depends on how two processes interact,
keep the full local state and actions of two arbitrary processes `i` and `j`.
Merge all other processes into one `env` action. It must over-approximate
their effects on the pair, including sending either process any message the
protocol allows. An outside step with no visible effect can stutter.

In the [bulletin model](example-bulletin/Concrete.lean), any reader may post
the first colour on a shared board, then readers independently copy the
posted colour. The [pair sketch](example-bulletin/sketch/Pair.lean) keeps
two readers. Its environment can publish either colour on a blank board or
leave the board alone. If `env` lacked the blank-board guard, a counterexample
could show it replacing red with blue. To diagnose that step, ask which
outside action could change a red board to blue. The board is write-once,
so no reader could make that change. One reader can, however, see red while
the other still sees a blank because posting updates only the reader who posted.

On the sketch, agreement between the two readers is an ordinary invariant.
On the model, generalise pairwise facts to `∀ i j` and local facts to `∀ i`.
Keep any distinctness premise the argument needs, or check the equal-index
case separately. Here each reader with a colour agrees with the board, so
two readers with colours agree with each other. Check those clauses on the
model. Direct inference may suffice once they are inductive, without the
action obligations on the target model.

### Split by protocol thread (asymmetric protocols)

When the protocol has distinct roles, such as readers and writers or clients
and a server, and a property depends on how one role reacts to another, keep
one role's state and actions in full. Replace the other roles with an `env`
action that makes the writes they can make to the shared state that role
reads. Check the property for that role. Then check, on the model, that the
other roles' actual actions only make the writes `env` allowed. For example,
check a reader against any write a writer may make, then check the writer's
actions against that assumption.

### Rely–guarantee (a natural ownership split)

When actions have a natural ownership split, sketch the promises a component
makes to its neighbours and the interference it can tolerate.

**A component.** Keep component C's view and its simplified owned actions.
Put the properties to establish in `safety` clauses in the sketch model.
Put supporting `invariant` clauses and any `derive` declarations in the
companion file. Replace the other components with one `env` action that
chooses new values for externally writable fields.

- With an explicit rely, admit the before/after pairs satisfying C's rely.
- Otherwise choose one other mover D per step. Admit any step satisfying D's
  guarantee on D's view together with **C's frame**. Keep enough of D's view
  to interpret its promise.
  An absent frame is `True`. Leaving a field unassigned in Veil preserves it,
  so use unconstrained values where the guarantee and frame allow changes.
  This also matters for fields both components can write.

For C's guarantee, make a ghost copy of each field whose **previous** value
it reads. Snapshot them at the start of every owned action and set an
owned-step flag. Clear the flag in the initializer and in `env`. Check the
guarantee with a one-state `safety` clause in the sketch model, guarded by
that flag. Use the ghosts for pre-state values and the live fields for
post-state values.

**Non-interference.** For an explicit rely, take each other mover D and test
whether its guarantee implies C's rely, using the observer frame and the
exported facts about the pre-state. A tiny sketch of a pair of states can
help try a candidate. Establish the implication on the target model.

**Reading a counterexample.** First identify the action, failed clause and
pre-state. An unreachable pre-state suggests a missing inductive clause in
C's invariant or an import. If `env` takes a step the model's movers cannot
take, inspect C's rely, the chosen mover's guarantee and C's frame. Tighten
the responsible relation and check that the real mover can meet it. If a
reachable owned step fails the guarded guarantee, compare the saved pre-state
and actual post-state with the promised change. Correct the guarantee or the
simplified action if it lost a relevant guard or update.

**An interface fact.** Try inductive forms of a shared fact in its own sketch.
Write it as a clause over the target model's state or prove it as a shared
lemma, then check it on the target model. Record what suggested the fact.

In the worked example, the [recorder sketch](example/sketch/Recorder.lean)
keeps one station from the model's panel. Its
[invariant](example/sketch/recorder-invariants.lean) rules out both lamps being
lit together during an exposure. Check which action premises establish this
fact when you carry the clause over to the [target model](example/Concrete.lean).

## Checking one

The author registers each sketch under `sketches` in `inference.json`,
keeping every other key and every sketch already registered.
`lake lean <file>` can elaborate a standalone scratch model for syntax
diagnostics.

```json
"sketches": {
  "handover": {"module": "HandoverSketch", "model": "sketch/handover.model.lean",
               "invariants": "sketch/handover.invariants.lean"},
  "exchange": {"module": "ExchangeSketch", "model": "sketch/exchange.model.lean",
               "invariants": "sketch/exchange.invariants.lean"}
}
```

A name matches `[a-z][a-z0-9_-]{0,31}`. Check each with the `veil_checker`
tool `check`, `kind="invariants"`, `layer="sketch:handover"` (or
`layer="sketch:exchange"`). Use `mode="full"` for the first check and
`mode="incremental"` by default after a revision to reuse valid VC results.
Use the usual checker timeout unless the author specifies one, and use
`action=...` to isolate a failing step when the author asks. The CLI fallback is
`inveil check-invariants inference.json sketch:handover`.

### Reading the check

If the check returns `state="running"`, continue it with
`continue_check(job_id=...)` using the same job ID.
Each name has separate results (`sketch-handover-invariant-result.json`),
ledger records and cached goals. Editing one sketch does not touch the model's
layer or another sketch. Sketch results never establish the protocol or feed
its gates, certificates or full check.

<!-- premise-selection: open-goals -->
Read the open VCs and report the clues or counterexamples they show. Partial
SMT results can be enough to hand back a candidate. One `check_premises` call
can test selected premises on a few named open VCs. An undecided premise
check leaves the goal open. Skip sweeps, clause deletion tests, and dependency
reports. Manual VC proofs
belong to the target model and use `try_proof`.
<!-- /premise-selection -->
A counterexample to induction gives a pre-state and a step that violate a
clause. A search can confirm reachability by finding a matching execution.
If you establish that the pre-state is unreachable, look for the inductive
fact that excludes it.

### Testing a scenario

Scenario tests are optional. A short test can help confirm that the sketch
admits the intended steps, even when the invariant check passes. Consider a
guided search to exercise those steps and a bounded search to explore
nearby interleavings. The author can request a rerun when the test's result
matters after a change. If the model is hard to execute or translate, continue
with the SMT check.

`run_model` takes the package-relative `model` path declared in the
sketch's manifest entry. Pass the corresponding
`invariants` path to search for violations of companion clauses as well.
For a CLI run, pass that path with `--invariants`. Pass the same file for
replay to evaluate the same properties. Use the sketch's SMT check to test
inductiveness.

The bundled bulletin pair's manifest names `sketch/Pair.lean` and
`sketch/pair-invariants.lean`. Inspect the returned trace to see whether a
post can be followed by a read. The sorts are enums, so an empty instance
configuration suffices.

```python
run_model(
    model="sketch/Pair.lean", mode="guided", cfg={}, minutes=0.5,
    pattern={"stages": [{"action": "Post"}, {"action": "ReadBoard"}]},
)
```

To explore the other reachable interleavings of this sketch, try BMC.

```python
run_model(
    model="sketch/Pair.lean", invariants="sketch/pair-invariants.lean",
    mode="bmc", minutes=0.5,
)
```

Record whether the intended sequence was reached, any violation, and the
instance and coverage. A bounded run with no witness leaves reachability
beyond its coverage open.

The modes are:

- `bmc` symbolically, for every size of the sorts, depth after depth. It
  handles an `env` action when the solver can translate it. Omit `cfg`.
  `depth_checked` is the deepest depth ruled out. An inconclusive query can
  stop the run before `depth_bound`.
  Read `violates` for the clauses falsified by the solver's witness when
  available.
- `guided` searches for a particular sequence of actions with shared
  parameter values. Add `pattern.goal` to look for a violation of a named
  clause after the sequence. Read `safety_violation` for the first
  `safety` failure on the returned witness or a prefix, even without a goal.
  See the [model runner reference](references/model-runner.md).
- `walk` and `bfs` execute actions on a supplied instance (`cfg`). Walk
  reports `state_visits`, including repeats. BFS reports `completed_depth`,
  the deepest fully explored layer. Only `exhaustive: true` confirms BFS
  covered the entire reachable graph of that instance. Bool, enum and
  small-sort parameters are enumerated, but a pick of a whole new relation or
  function (`let r' :| rely r r'`) is not executable. Before you walk a
  sketch, write such an `env` as small parameterised steps, for example one
  that flips one tuple of the relation, or use `bmc`. A walk reports
  `instance_violates_assumptions` before taking a step if the configured
  theory violates the sketch's assumptions.

A violation of an `invariant` clause on a reachable state means the clause is
wrong. If the SMT check finds a counterexample to induction and the search
is inconclusive, keep reachability open. Use the counterexample to try a
strengthening or design a more focused test. A trace on the sketch describes
the sketch's behavior. A test on the target model can help check whether
the corresponding scenario is reachable there.
- A sketch is ready to hand back once it explains the local argument and gives
  the author plausible candidate clauses and a brief check result. Record the
  assumptions and summarize any open VCs for the author.

## Carrying it over

Carry the argument over, not the clause list. The sketch's proofs do not
carry over: on the target, each clause is a goal at every action, posed over
the target's own actions. A supporting clause costs seconds on the sketch,
whose actions are small and whose goals are in EPR. On the target it costs a
goal per action, and on a heavy action (picks from sets, arithmetic, lists, a
large post-state) even a goal about fields the action leaves alone may need a
hand proof. Many small clauses that the sketch proved in a minute can cost
dozens of hand proofs on the target.

- **Start from the argument.** Use the sketch's safety argument to select the
  facts the target proof needs, starting from the clauses the Sketcher's
  handoff marks as carrying the argument. Write those facts over the
  target's state.
- **Merge where the target allows it.** Combine candidates that express the
  same fact on the target (one per message kind, per phase or per stored
  copy) into one clause when the target's state lets you state it directly.
- **Leave sketch-specific facts in the sketch.** The clauses the handoff marks
  as added only to close the sketch's goals stay there. Add one to the target
  when a check on the target asks for it (a counterexample to induction, or a
  goal the solver closes only with it), not ahead of time.
- **Count what the sketch simplified.** Where the sketch replaced part of the
  target with something simpler (an assumed maximum, an order relation
  instead of `Int`, one relation for a value the target keeps in two places),
  the target needs clauses the sketch did not have. So does state the sketch
  left out, such as buffer well-formedness or the meaning of a flag.

Check the resulting clauses on the target model. In your log, say for each
sketch which clauses came from it, and which of its clauses you merged or
left in the sketch.
