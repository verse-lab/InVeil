---
name: veil-invariant-direct
description: Infer an inductive invariant for a Veil model by iterating on counterexamples to induction from #check_invariants, on the target model alone.
---

# Veil Invariant Inference

Find a strengthening that makes the target model's safety properties
inductive. Run the check, read each
counterexample to induction (CTI), and add a clause that excludes it.
**Do your genuine best**: use everything below.

For set, sequence, map, bag or order operations, look up the exact signatures
in the [TLA standard-module law index](TLA-LAWS.md).

A package declaring `concrete.temporal` also
requires temporal proofs in this turn. When you start those proofs, normally after
completing the safety certificate, read the [temporal proof skill](../veil-temporal/SKILL.md).
Use the same baseline clause file for helper invariants.

For `concrete.theorem_goal`, prove the named statements under the module assumptions.
Follow the [theorem goal proof skill](../veil-theorem-goal/SKILL.md).

**When you are done.** Every goal of the layer has an entry in its
certificate (the `certificate` tool says `complete`). Then end your turn: the
driver runs the layer's check, which proves each goal with its entry, and
that record is the stage's safety result. You need not run that check yourself.
If the package declares temporal goals, finish when your submissions also pass
`check_temporal`.

## Given invariant runs

When the driver supplies a fixed invariant, follow [the proof-only instructions](GIVEN.md).
The translation agent prepares its clauses using [the TLA+ import skill](../veil-tla-invariant-import/SKILL.md).

## The loop

Use `veil_checker.check(kind="invariants", layer="baseline", mode="incremental")`
to iterate on the baseline. If it returns `state="running"`, read any
`new_unresolved` progress and resume the same job with
`continue_check(job_id=...)`. Start with `unresolved` for a finished check.
Read the CTI you are working on with `inspect_check(job_id=..., failure_id=...)`.
Use `failure_id="full"` only when the summary and individual failures leave a
question open. Record candidate rationale and rejected attempts with `save_note`.
Use the CLI fallback if the checker MCP server does not connect.

```bash
inveil check-invariants <package>/inference.json baseline
```

Put `invariant` and `derive` declarations in `baseline-invariants.lean`.
The checker inserts them at `-- INVEIL_INVARIANTS` in the concrete model.

A check whose `result` is `inductive` proved every goal it ran. A failure entry gives:

- `group` — `initializer`, or the action that fails to preserve the clause;
- `clause` — which clause failed;
- `kind` — `initiation` or `preservation`;
- `counterexamples` — the rendered CTI: a pre-state, the action and arguments.
  The post-state is not shown: work it out by applying the action to the
  pre-state, or, when it matters, confirm it with a finite search (case 2
  below).

The checker records each finished check in the package's run ledger. Use the
record to decide which goals need another check.

Consider using `run_model` early when reachability matters to your argument.
A guided run on a small instance can check whether the concrete model
admits an important sequence from a sketch. Inspect `safety_violation` along
the returned trace. Try a short BMC or BFS run if nearby interleavings matter.
For tests you run, record the instance or bounds, which sequence was reached,
and any violation or timeout in `baseline-log.md`. The layer check covers
the candidate invariant clauses in the companion file.

## Reading a CTI

A CTI is a pre-state satisfying every current clause, from which one action
reaches a state violating one. It is **not** a reachable-state counterexample —
the solver invents it from the clauses alone. Four cases:

1. **The pre-state is unreachable.** The usual case. Some fact true of every
   reachable state is missing from your invariant. Name it and add it.
2. **The pre-state is reachable and the post-state really violates safety.**
   The model violates its own property. Find a trace with a finite search and
   raise a model concern ("If the model is wrong" below); note it in
   `baseline-log.md`. The concrete model is read-only: never edit the model or
   its safety clauses to get past it.
3. **Your clause is wrong.** You added something too strong earlier and this CTI
   correctly refutes it. Weaken or delete it.
4. **`unknown`.** Not a CTI. `SAT_WITH_MONO` means the monomorphized query
   was satisfiable and the checker treated the result as inconclusive.
   Inspect the backend reasons from the attempts without and with cvc5's
   finite model finding, including any dropped hypotheses. Then classify
   the open obligation as described in "Open obligations" below.

## Open obligations: classify, then close

Guess, check and revise the invariant freely with incremental checks and the
finite search. Classify each open obligation you work on, in a line of
`baseline-log.md`, as one of:

- *clauses insufficient*: the clauses do not imply it. Give the CTI, or the
  argument that they do not imply it, and name what is missing. Strengthen;
  a hand proof cannot close it.
- *implied but solver-hard*: the clauses imply it, and the solver did not find
  the proof. Say which clauses imply it, and how.

<!-- premise-selection: open-goals -->
Close a solver-hard obligation as soon as it is classified: run
`check_premises` on its goal with exactly the clauses its argument uses (up to 100
named goals per call, with a default of 60 s per attempt). By default every assumption of the
model is kept. If the goal still times out, try again naming only the
assumptions its argument uses (`assumptions`). Heavy assumptions the goal does
not need (quantifier alternations, arithmetic, laws about data the goal never
reads) can swamp the solver. For example, a goal about a counter rarely needs
the laws of a sequence type. A goal proven from fewer assumptions holds with all
of them. A goal not proven from them is undecided, not refuted: a model then
found may simply lack an assumption you left out. If it still times out,
send it for a hand proof without further premise trials or another check.
See “Delegating hand proofs” below. If the picked clauses admit a model
(`PREMISES_INSUFFICIENT`, shown as `premises_model`, which is not a
counterexample to the invariant), the argument needs a clause you did not
name: use the model to correct the list once, or reclassify the obligation.
A goal the corrected list does not prove either goes to a hand proof. A hand proof that shows the
argument wrong means clauses insufficient.

**Sweep the easy goals after adding clauses.** After adding a batch of
clauses, use `check_premises` with a `sweep` to try narrow premise sets in
bulk. For example, `check_premises(layer="baseline", sweep={"goals":"open",
"assumptions":[]}, seconds=15)` tries open action goals from their own target
clauses. Use `clauses` or `since_job` inside `sweep` to narrow the selection.
A sweep skips initializer and derivation goals. Select those individually in
the top-level `goals` argument. For goals the first sweep leaves open, try
`backend: "smgmt"` in `sweep` when the available premises look sufficient.
The default solver's `INCOMPLETE` and `SAT_WITH_MONO` answers are not a model.
After a check or a sweep, the checker retries such goals itself with the smgmt
backend, each from its target clause alone. The reply's `smgmt_retry` says what
it proved; those goals now have certificate entries. The reply's
`smgmt_candidates` lists the goals still open. Before a hand proof, try an smgmt
sweep on those with premises or `related`.
This sweep uses finite model finding off and records any reconstructed proofs
with their backend and limits for the final check. Sweep in this order:

1. No premises: each goal from its target clause alone. This proves a goal
   whose action writes none of the clause's fields.
2. `related: true`: also the clauses over the fields the action writes or the
   target clause reads. This proves a goal the action changes, when those
   fields' own constraints settle it.
3. The `premises` (or `components`) a protocol argument uses: the clauses your
   log maps the argument's steps to.

Start at 10 to 20 s per attempt (`seconds`), keeping only the assumptions the
goals need (`assumptions: []` for the first pass); give more seconds only to
the goals left. A goal a sweep does not prove is only not proven from those
premises. Then run the layer's check on what is left, and hand a goal to a
prover only after a sweep has tried it.
<!-- /premise-selection -->

<!-- premise-selection: certificate-title -->
## The certificate, and component tags
<!-- /premise-selection -->

<!-- premise-selection: certificate-entries -->
Every goal proven, by any check or by a hand proof, is recorded with the
clauses it was proven from: an entry of the layer's certificate, valid while
those clauses, its action and the model keep their text, whatever happens to
the others. `certificate(layer="baseline")` shows the goals with and without
entries, and the entries an edit invalidated.

The gate gives valid hand proofs precedence. For SMT it replays the valid
entry that proved fastest; of entries about as fast, the one with the fewest
clause premises, then the newest. Derived goals use their derivation and
source proofs.
<!-- /premise-selection -->

Use `open_goals(layer="baseline", action=...)` to get the latest attempts and
`export_goal` IDs for the action you are working on. Filter by `clause` when
following one property across actions. The `blocked` summaries count goals
waiting on a derivation or its sources. Work on the listed
prerequisites first. To inspect an individual blocked goal, filter by action
and clause and set `expand_blocked=true`. Set `limit` to the size of the batch
you can work on next and use `next_offset` when you need another page.

<!-- premise-selection: replay-failure -->
The layer's check (`check` with mode full, the default) proves a goal that has
an entry with that entry alone: one attempt at exactly what proved it (the
same premises, at 1.5 times the resource limit it was proven under), or its
hand proof. So a goal SMT proved near its limit needs no second proof or
consolidation: spend the time on goals still open. A goal without an entry
gets no such margin: it is attempted as usual, at the normal limits. An entry that does not prove its goal again
leaves the goal unproven, and nothing else is tried for it; the result lists
it under `entry_failures`, with the reason, and the goal's earlier proofs no
longer count. Prove such a goal anew, from premises that do imply it
(`check_premises`) or by a hand proof; if you believe the tool is at fault,
report it (`report_tool_problem`).
<!-- /premise-selection -->

<!-- premise-selection: clause-edits -->
An entry proven from some of the clauses (a tagged goal's first attempt,
`check_premises`) stays valid when you add clauses. One proven from the whole
invariant does not: with a clause added, its goal has no entry until a check
proves it again (the layer's check attempts it). `certificate` lists such
goals with the clauses added since.

Tag clauses as you add them: once the invariant has many clauses, a goal
tried from all of them can time out even when its argument uses only a few.
Tag each with the components it is about, each one part of the state (say,
the messages in flight, or a recorded history): `-- components: a, b`
directly above its `invariant [name]`, or `-- components of <clause>: a, b`
for a clause the model declares. Untagged is basic. Each goal is then tried
from its target clause alone (with or without tags), then from the basic
clauses and its target's components, then from all; failing an earlier try is
no counterexample. Tags are comments: retagging
invalidates no entry.
<!-- /premise-selection -->

## Working a concrete model directly

A concrete model has many more components than the property mentions, and most
CTIs will be about the ones it does not. These are the moves that pay off:

- **Separate the argument from the representation.** Some clauses say why the
  protocol is correct (a vote is cast once; a quorum was collected); others say
  how the state encodes things (a value is meaningful only when its flag is set;
  two fields are never set at once). Write them as separate clauses and label
  which is which. Bundling them makes every failure ambiguous.
- **Follow the history.** Components that only record history, and are never
  read by a guard, are usually where the property lives. Clauses relating live
  state to that history (`this node is a leader → the history says so`) tend to
  be the load-bearing ones.
- **Chase each CTI to its enabling guard.** Ask what the failing action assumed
  about its pre-state, and whether any clause says it. That question, not
  pattern-matching on the state dump, is what produces a clause that generalizes.
- **Look for the message-in-flight cases.** In a model with a transport layer,
  the states no execution reaches are usually the ones where a message exists
  without the state that must have produced it. A clause tying each message to
  its precondition often kills a whole family of CTIs at once.

## Writing clauses

- One fact per `invariant [name] ...`. A conjunction tells you the bundle
  failed, not which conjunct.
- Name clauses for the fact, not the CTI.
- Veil implicitly universally quantifies free variable names made of uppercase
  letters and digits. For `Unbound uncapitalized variable: Sh`, use `SH` or bind it with `∀ Sh, …`.
  Use distinct names (`N1`, `N2`) where two positions may differ. A clause that is a bare
  relation application, with no `→`, fails with "type expected"
  (`tle (f A) (g A)`): write `∀ A, tle (f A) (g A)`. Avoid names Lean
  already has: the variable `W` (a Lean type) gives "Application type
  mismatch: The argument W has type (t : Type ?u) → …".
- Prefer the weakest clause that kills the CTI. A clause false of some reachable
  state returns later as a CTI on an unrelated obligation.
- Balance the form of your clauses. Write most of them first-order over the
  model's fields: the SMT solver takes those, and they are the bulk of a typical
  invariant. A few core facts may rest on reasoning the solver cannot carry,
  such as what happened earlier in the run, what will happen later, or a fact
  about a whole collection of values. For those, a higher-order clause proved
  in Lean can cost less than a long chain of first-order clauses. For example,
  quantify existentially over a set or list that the state does not hold, as a
  history (or prophecy) witness: `∃ H : List …, …`. If the solver cannot
  translate such a clause, its own goals come back as `error` (cannot
  translate) and each needs a hand proof. The check also sets the clause aside
  in the other goals, so it neither helps nor slows them. If the solver can
  translate it, the clause stays in their queries; check that it does not make
  them slower.
- Write numbers in the model's own types. In an `Int` model, quantify over the
  naturals as `∀ n : Int, 0 ≤ n → …`, not with a `Nat` variable: a single
  `Nat` in a goal makes the SMT backend rewrite the whole context on every
  check, which dominates its time. Write numeric types directly, not through
  an alias. Give literals the intended type at the expression, such as
  `(0 : Int) ≤ counter N` and `index N + (1 : Int) ≤ length N`. This also
  applies when the referenced field is already declared as `Int`.
- State clauses as propositions. Avoid Boolean operators such as `decide` and
  `!`: write `¬ p`, `p ∧ q` and `x = y`. The solver backend has produced
  queries it cannot parse from such terms ("Expected SMT-LIBv2 sort
  constructor"). Such a clause is then left out of every other goal's query,
  so it helps none of them, and its own goals fail.
- See [SMT translation pitfalls](../veil-sketch/SKILL.md#smt-translation-pitfalls)
  for opaque definitions and existential clauses at initialization.
<!-- premise-selection: incremental -->
- Add clauses in small batches and use incremental checks. A proof that
  used only named premises can survive changes to other clauses. A proof
  that used the whole invariant is retried when clauses are added.
  Incremental checks can also reuse an unchanged `unknown`. To retry one,
  set `mode="incremental", rerun_unknown=true`, or select specific goals
  with `check_premises`.
<!-- /premise-selection -->
- Comment each clause with the CTI that motivated it.

## When the loop does not converge

- **A new CTI every iteration, each slightly different.** You are enumerating
  states instead of generalizing. Look at the last three together and write the
  one clause that excludes all of them.
- **Ping-ponging between two clauses.** One is too strong; delete both and
  re-derive.
- **A clause needs a fact the model does not record.** The model is fixed in
  this arm: look for a component that records it after all (see "Follow the
  history"), and if none does, say so in `baseline-log.md`.
- **The invariant looks too large for the backend.** An estimate of how many
  clauses or goals the whole invariant needs is not evidence that it cannot
  be checked. Build it a layer at a time with incremental checks, and
  classify every open obligation as "Open obligations" says. Only what a run
  measured counts.
- **Many iterations, little progress.** Step back: reread the open
  obligations together, drop clauses that no longer have a stated reason,
  and rethink the argument before adding more. An iteration count is not a
  reason to stop (see "When to stop").

## When to stop, and the run's time

You are done when every goal of the layer has an entry (`certificate`); you
need not run the layer's check yourself. When your turn ends, the driver
checks that every goal has an entry and runs the layer's check: if it holds,
the stage ends; otherwise it continues your session with the goals still
uncovered, or whose entries did not prove them again, the time left and the
stages still ahead.

The run has a total time, which covers every stage after yours too; every
checker result gives what is left (`run_time`, with the share the wait you
asked for would use). The run ends at its deadline. Don't give up before
then; get as far as you can: when the argument still needed looks too large
for the time left, do the part that fits, smallest checkable step first, and
keep every result in your files (clauses, certificate entries, hand proofs),
since anything not written down by the deadline is lost. When the time is up,
the driver stops your turn and the run ends.

Estimate the work left at your own speed, not a person's. You and your
provers are much faster than a person proving by hand: in recent runs a
prover closed a hand-proof goal in about three minutes of its own time on
average (about ten on the hardest models), several provers worked at once,
and single runs closed a few hundred hand proofs. Dozens of hand proofs are
an hour or two of work here, not days. So when an argument looks like a
paper-sized proof (history or quorum witnesses across several objects, a
chain of facts to carry through every action), do not conclude that it
cannot fit: compare it with `run_time`. If hours are left, it fits: check
the argument on a sketch, split it into clauses and lemmas, and hand the
goals to provers. Hard arguments of exactly this kind have been finished
within a single run; you can finish this one.

The evaluation counts only whether the final invariant is correct and how
many goals are proven. Write no final report or summary during the run, and
never stop early to write one: keep working until the driver stops your turn.
While time remains, use the open goals to choose what to try next. End your
turn when a model concern certifies a violation, or after you report a
reproducible blocker with `report_tool_problem`. If the same goal keeps
failing, revisit how you classified it in "Open obligations".

## Required artifacts

- `baseline-invariants.lean` — the clauses, each commented with its motivating
  CTI.
- `baseline-log.md` — a short working log: one or two lines per iteration
  (the failing obligation, which of the four cases it was, the clause added or
  removed).
- The layer's record: the layer's full check, which the driver runs when your
  turn ends with every goal covered. You write nothing for it and need not
  run it. A shell run is a fallback only if the checker server is
  unavailable, and leaves no record.

Register the file in `inference.json` if it is not already there:

```json
"baseline": {"invariants": "baseline-invariants.lean"}
```


## Delegating hand proofs

When provers are available, follow the prover delegation instructions in the
system prompt. Run any SMT checks yourself before delegating and ask provers
only for hand proofs. If no prover is available, read [PROOFS.md](PROOFS.md).

## Goal-driven checking and manual proofs

<!-- premise-selection: delegation -->
The author uses `check(action=...)` to diagnose a failing action. For a goal
that `check_premises` leaves open and whose argument is understood, the
assigned prover uses the following steps. An author working without a prover
uses the same steps.
<!-- /premise-selection -->

1. Call `export_goal(job_id=..., failure_id=...)` and read its `artifact`.
   Keep the generated statement and work on the proof body.
2. Use `beam_probe(job_id=..., failure_id=..., body=...)` to inspect the goal
   at an indented `sorry` on the last line. Add `tactics=[...]` to try
   candidate tactic blocks independently at that point. The probe point is
   one goal: end the draft at it (`· sorry`, or `case a =>` with `sorry` on
   the next line, after closing the other goals with `case b => sorry`).
   Never end a draft with `all_goals sorry` or `any_goals sorry`: several
   goals remain there, and the probe refuses it. In a joint proof, start the
   body on a new line below `by`, one tactic per line. Close each branch
   yourself, e.g. with `first | omega | grind only [h₁, lemma] | grind |
   inveil_smgmt`, and compare approaches in one probe with `tactics=[...]`
   (PROOFS.md, "Tactics and library lemmas").
3. Submit the finished body with `try_proof(job_id=..., failure_id=..., body=...)`.
   For an ordinary theorem, include `by` in the body. With diagnostics from
   `trace_state` in your body, `show=["has"]` expands the model assumptions.
   Failures are compact: a goal lists only the hypotheses that differ from
   the goal shown before it, goals past the first two are one line naming
   their cases, and messages not shown are one line each (`other_errors`).
   `show=["case pos"]` prints the goals tagged `case pos`, `show=["goals"]`
   every goal, and the `details` file keeps Lean's full text.
   The checker reports a successful attachment in `attached`. With
   `attach: pending`, the live check must finish before the manifest is updated.

For goals of one action that share a case split or post-state fact, start
with a [joint proof](#several-goals-of-one-action-a-joint-proof). Batch
independent goals from the same job with
`export_goal(job_id=..., failure_ids=[...])`, then
`try_proof(job_id=..., attempts=[{failure_id, body}, ...])`.
Each batch takes up to 32 goals and returns per-goal diagnostics.
Send a first body or lemma module inline (`body`, `text`): writing it to a
file first costs a turn. A file is for resubmitting a long text after a small
change, or for a batch: `body_path` to `try_proof` (also per attempt) and
`beam_probe`, `path` to `add_lemma` and `replace_lemma`. Bodies a script writes from a
template, passed as `body_path` per attempt in one `try_proof` batch, are
fine. The checker uses a file's text exactly as inline text.

<!-- premise-selection: heavy-jobs -->
The author runs one heavy job at a time: a check of any kind (`check_premises`
included) or its `continue_check`, a model run or search. Light calls can be
sent together: independent `beam_probe` candidates, `try_proof` on different
goals (or one call with up to 32 `attempts`), and file reads go in one turn.
The checker may queue them, which costs wall time, not turns.
<!-- /premise-selection -->

`beam_probe`, `try_proof` and `add_lemma` may run while a check is live. A
proof that closes then attaches when the check ends (`attach: "pending"`,
with the check it waits for in `attach_waits_for`), and a lemma module is
added then (`pending`); both count as done. A prover shares the checker with
you and the other provers, so it sends only a few calls per turn.

A fact several proofs need goes in the layer's lemma library (`add_lemma`,
"Lemmas your proofs share" in [PROOFS.md](PROOFS.md)), which `try_proof` imports, not in another proof
file. If the proof needs a state relation no clause states, the
obligation is clauses insufficient: add the clause. If it needs unfolding, case analysis, mathematical lemmas
or quantifier instantiation, finish the local proof. Incomplete proofs and
proofs depending on admissions are not success. Every check loads the
proofs the manifest declares; one that proves its goal is that goal's entry.

When you hand goals to provers, keep each group that shares an action and a
proof idea with one prover and ask for a joint proof. Independent groups can
go to different provers in parallel.

### Several goals of one action: a joint proof

When one action has several goals left for hand proof, start with
`export_goal(job_id=..., failure_ids=[...], joint=true)` on goals from the
same job. The [tested example](example/joint-proof.txt) unfolds
the action once and handles each clause in its own case. The export gives one file:

```lean
prove_veil_invariant_goals <action> [c₁, c₂, c₃] using wp by
  unveil_named [<the clauses your argument uses>]
  case c₁ => <proof>
  case c₂ => <proof>   -- has c₁ in the post-state as a hypothesis
  case c₃ => <proof>   -- has c₁ and c₂ in the post-state
```

`unveil_named` (or `unveil`) unfolds the action once and gives one goal per
listed clause, named after it, in the listed order; each goal has the post-states
of the clauses before it as hypotheses (`h_<clause>` are the pre-state's, as
for one goal). List a clause before any goal that needs its post-state fact.
A `have` after `unveil_named` is local to the current goal. Use `all_goals`
for a tactic that applies to every goal, or a shared lemma for reusable facts.
Pass the joint goal's `failure_id` and its `job_id` to `try_proof`. Submit the
tactics after the exported `by` in `body`.
One proof covers each listed goal and replaces the proofs attached
before for any of them. Keep working with the same goal IDs after a clause edit.
The proof tools refresh statements as needed and check the existing body against
the current candidate. Revisit a proof when its own clause, any of its joint goal
clauses, or a premise it uses is edited or removed. If joint
`unveil_named` is slow or hits `simp max steps`, try a smaller joint group
or use separate proofs with a shared lemma.

### A clause that follows from others: `derive`

When a clause (or a `safety` property of the model) follows from other clauses
in a single state, do not prove its goal for every action: derive it, in the
clause file, after the clauses it names:

```lean
derive [D] from [S₁, S₂]
```

It carries no proof. The derivation is a goal of its own, `derive`/`D`
(theorem `D_derived`): `∀ th st, Assumptions th → S₁ th st → S₂ th st → D th st`,
in one state, with no action. Every check attempts it with the solver, as any
goal, on the model as the solver sees it (its sorts and the laws its
assumptions state). Each goal of `D` is then proven, for every action and the
initializer, from that goal and the goals of `S₁` and `S₂` of the same action:
it is proven when they all are, and fails, naming which is not, when one is
not. So close the derivation's goal and the sources' goals, not `D`'s.
<!-- premise-selection: derivation -->
The author can use `check_premises` on the derivation's goal too (`action: "derive"`,
`clause: D`), from some of its sources (all of them when you name none).
<!-- /premise-selection -->

Use `derive [D] from []` when the model's assumptions alone imply `D` in every
state. Use `check(action="derive", mode="incremental")` to check the derivation
goals before checking per-action preservation.

A `trusted invariant` is a pre-state assumption for actions and has no
initialization or preservation proof. To use such a fact as a derivation
source, declare an ordinary `invariant` with the same formula and a fresh
name. Name the ordinary invariant in `derive` and prove its goals as usual.

When the solver does not prove the derivation's goal, follow the same
delegation and hand-proof workflow as for an action goal.
`unveil_named` starts it: `has` (the model's assumptions) and one hypothesis
`h_<Sᵢ>` per source, over the state's fields (`st.<field>`), and `D` as the
goal; `unveil_named [S₁]` keeps only the sources listed. On a model with
`prove_on_instantiation`, the goal is stated on the instantiation, as every
hand-proved goal is: the instantiated sorts are their concrete types, so Lean's
and Mathlib's lemmas about them apply, and the layer's lemmas too. Use the
solver first. A hand proof is useful when the implication needs induction,
sorting or counting. A counterexample to the derivation's goal is a state where the
sources hold and `D` does not: add the missing source, or derive `D` from
other clauses.

The goals of `D` count in `certificate` only once a check has made the
derivation as it is now (`unelaborated_derivations` names those it has not).
Changing the sources of a derivation changes its goal: an attached proof of the
old one no longer proves it. `D` stays a clause of the invariant, and its text
is not touched. A clause is derived once, never from itself, and derivations
form no cycle. Use `derive` for a property that the other clauses imply
outright. Consider a joint proof when a clause needs others in the post-state
of one action.

## If the model is wrong

If you believe the concrete model violates its own property (a `safety` clause
does not hold of it), raise a model concern with the `raise_model_concern`
checker tool: your reasons and, if you can, a trace on a finite instance. The
call waits. A trace that certifies on the concrete model disproves the target,
and you end your turn; otherwise an independent judge reviews the concern and
either asks you for a certified trace, with pointers, or declines it with
reasons. Only a certified trace disproves. To look for one, call
[`run_model`](../veil-sketch/references/model-runner.md) with the concrete model's package-relative
path. For BFS, guided search or a walk, give it an instance as `cfg`, for
example `{"sorts":{"server":{"size":4}}}` for a model with just that sort
and no theory. Set every size-dependent constant consistently with the
carrier. BMC chooses its own instance.

Send the trace, `encoding`, and the reported `instance.sorts` and
`instance.theory` to `certify_trace` as the top-level `sorts` and `theory`
arguments. A long `run_model` reply gives its traces as steps; take the full
trace from the file it names (`full_reply`). If replay needs declarations from your support file, supply them
as Lean text in `choices`. If BMC gives a trace without a replayable
instance, use the trace to guide a configured run. Include a replayable trace
and its instance arguments when raising the model concern.

## If a tool is broken

If a defect in InVeil, Veil or the checker itself blocks your progress, and
you can reproduce it, report it with the `report_tool_problem` checker tool:
the tool or command, what it did and what it should have done, the smallest
reproduction (files and commands, or job and run ids), and what it blocks. A
hard goal, a solver `unknown` or a slow check is not a tool problem: keep
working on those. A report ends the run, not established, so file one only
with that evidence; once it is recorded, end your turn. Your session
continues after a fix.

If a declared safety property is false, call `refute_target(proof=...)` with
Lean tactics proving the negation of the original model's reachable-state
safety statement. For a false `concrete.theorem_goal`, pass its name as
`goal` and refute its registered `ProofObligation`, including the model
assumptions. Use local `let` definitions and `have` lemmas inside the tactic
body. The checker audits the resulting theorem and ends the run on `disproved`.
