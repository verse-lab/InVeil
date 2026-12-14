---
name: veil-temporal
description: Prove a benchmark's declared temporal properties against its concrete Veil model.
---

# Temporal proofs

Keep the model's initial condition, actions and temporal formula unchanged.
Prove each declared goal in two layers:

1. **Choose the temporal rules** that produce the goal, such as WF1 for one
   fair action, or `leads_to_lattice` for a well-founded descent. Compose them
   in Lentil's temporal proof mode. [RULES.md](RULES.md) lists the rules by the
   shape of the goal.
2. **Prove what the rules leave.** These are facts about one state or one step,
   such as `⌜P⌝ ∧ ⟨next⟩ ⇒ ◯ ⌜Q⌝`. `unveil_temporal` turns each of them into an
   ordinary Lean goal over the fields of one or two states.

**Stay in proof mode.** Leave it only at a terminal goal, which is the ordinary
Lean goal that `unveil_temporal` produces. Do not unfold
`Lentil.ProofMode.Entails` to reason over execution indices in a proof body. If a
step of the argument seems to need indices, it is a missing temporal lemma: see
[Derive a temporal lemma](#derive-a-temporal-lemma-when-no-rule-fits). Do not
write the `[tlfml| … ]` wrapper either: the proof-mode tactics take temporal
formulas directly. Ordinary Lean tactics on Lean variables and hypotheses, such
as `by_cases hm : m = 0` on a stage index, keep the proof-mode goal, so they are
fine.

Lentil's own guide for agents (typically at `.lake/packages/lentil/docs/Lentil-agent-appendix.md`)
states these constraints and points to Lentil's cheat sheet and reference manual.
**Read it before drafting a proof.** When a tactic fails, work through the
troubleshooting checklist in the reference before changing the approach.

The examples are complete and benchmark-independent:

- [FairCountdown](example/FairCountdown.lean) proves termination under weak
  fairness. It uses `leads_to_lattice` over the counter's value, WF1 for each
  positive value, and the initial value from `hInit` only at the end. Start
  from it for proof structure and syntax.
- [GroupProgress](example/GroupProgress.lean) uses weak fairness of a group of
  actions, `𝒲ℱ (leftClear ∨ rightClear)`, as the fair action of WF1.
- [ProjectedPulse](example/ProjectedPulse.lean) proves a fairness property of a
  projection without a rank, with `wf_as_implies` and `tmap`.
- [ReuseProgress](example/ReuseProgress.lean) derives one progress property
  from another through a generic temporal lemma.
- The [FairDrain package](example/drain/FairDrain.lean) shows the submission
  form: a [model lemma module](example/drain/RankLemmas.lean) and the
  [temporal body](example/drain/temporal-proofs.json). Submit that module with
  `add_lemma` on the baseline, kind `model`.

For a named fixed simulation, open the [fixed-map proof guide](FIXED-MAP.md).

## Establish helper invariants first

The proof starts with `hInit`, `hNext`, and `hInv` in Lentil proof mode. Add
every state invariant the temporal argument needs to the baseline clause file,
then check those clauses with the ordinary baseline invariant checker.

**A temporal-only package.** When the model declares no safety clause, the
baseline is a formality, but it still needs a complete certificate. Keep it
small:

1. Write the clauses you expect the proof to need into the baseline file.
   Then draft the temporal proof and check it with `check_temporal`.
2. Delete every clause that the checked proof does not use. If none remain,
   keep one cheap clause. Run one baseline check and confirm with
   `certificate`.
3. Write hand proofs or start provers only for clauses the proof uses. If SMT
   cannot prove a clause the proof does not use, delete that clause.

Prove the declared goals as stated. A goal without `□`, such as one that only
holds in the initial state, was checked against the source when the package
was ported. Do not work on stronger properties that the goal does not state.
The invariant skill's CTI loop does not apply.

## Write and split the proof body

Write the temporal tactic bodies in `temporal-proofs.json` at the package
root. If the manifest also declares `concrete.refinement_goal`, put all
bodies in `refinement-proofs.json`. The final JSON object needs a key for
every declared goal. Each temporal body is the tactic sequence after
`prove_temporal_by [goal]`, starting with the first tactic or a scoped
`set_option`. For a long body, write it to a `.lean` file of yours in the
package (for example `.proof-workspace/scratch/live.lean`) and give
the goal as `{"file": "proofs/live.lean"}`: the checker uses the file's text
exactly as the same body inline, and you edit the file instead of rewriting
the JSON.

**Keep each check short.** `check_temporal` elaborates the whole body on each
attempt, even when it lives in a separate file. Split the body before the next
attempt if it starts to become monolithic, with several substantial stages or
obligations proved together, or if elaboration takes minutes or times out.
If you start copying or generating the same proof block for several cases,
prove it once as a parameterized lemma.

**How to split.** Use [lemma modules](LEMMAS.md) to check stages separately.

1. Start with a stage or obligation that already checks. Extract its statement
   and proof as a `veil_temporal_lemma` in its own `clause` module, and submit
   it with `add_lemma`. For several long stages, you can declare their
   statements in one module and prove each in its own module with
   `prove_veil_temporal_lemma`.
2. Bring the stage lemmas into the goal body with `thave_veil_temporal_lemma`
   and compose them with the outer temporal rule.
3. Work on one failing lemma at a time. The checker reuses compiled modules
   while their inputs stay the same.

When the proof uses individual clauses from `hInv`, name only those clauses at
the start of the body:

```lean
temporal_named_invariants [bounded, ordered]
```

This adds `h_bounded : □⌜bounded⌝` and `h_ordered : □⌜ordered⌝` while
retaining `hInv`. The tactic is opt-in; omitting its list names every clause,
which is usually unnecessary on a large model.

## Choose the temporal rules

Read the goal first. Note what holds initially (`hInit`), what holds at every
step (`hNext`, `hInv`), and what must eventually happen. Note each fair action
or group of actions, and whether its fairness is weak or strong. Then choose
the outer rule from the shape of the goal. [RULES.md](RULES.md) lists the
rules by goal shape, with the tactics that apply them and the goals they leave.

**Use `hInit` last.** Prove progress for every position of the run, so clear
`hInit` before the progress argument. Bring in the initial state only at the
end, to start the progress at the first position, as
[The first position](RULES.md#the-first-position) shows. A fact from `hInit`
holds at the first position only, so `tadvance` and `tmonotone` cannot carry it
along.

### Derive a temporal lemma when no rule fits

When you can state a useful step in temporal terms, write down its premises
and conclusion. Look for it in the pinned Lentil library first. Otherwise
prove it as a lemma of its own in proof mode. Use a local `thave` for a short
argument. Give a long stage its own lemma ([LEMMAS.md](LEMMAS.md)) so you can
check it separately, even when only one goal uses it. Put generic Lentil
lemmas in a `model` module.
Apply them with
`tapply`, and prove its model-specific premises with `unveil_temporal`.

For example, suppose a stage `P` can only be left towards `Q`, and `P` is
always left eventually. Then `P ↝ Q`:

```lean
theorem leaveStage {σ : Type} (P Q : Lentil.pred σ) :
    ((P ⇒ ◯ (P ∨ Q)) ∧ (P ↝ ¬ P)) |-tl- (P ↝ Q)
```

Its argument is temporal too. Fix a position in `P`, and suppose that `Q` never
holds. The first premise then keeps `P` forever, and the second premise gives a
later `¬ P`, a contradiction. Lentil's `until_induction` provides this kind of
case split. [ReuseProgress](example/ReuseProgress.lean) proves a lemma of this
kind, `transferProgress`, entirely in proof mode, with `Lentil.leads_to_conseq`.

**Before you state a new rule, try to put the premises into the shape of an existing one.**
[RULES.md](RULES.md) shows how to fold a fairness premise written out, how to
move a quantifier across `□` or `◇`, and how to split a leads-to from an `∃` or
an `∨`.

A WF1 or SF1 for a premise in another form, or with `⟨next⟩` dropped from an
obligation, is not a missing lemma.

Only a lemma that Lentil genuinely lacks may unfold the semantics and reason
over execution indices. Keep that reasoning inside the lemma's proof, so that
its callers see a temporal statement.

## Fairness of a group of actions

A model may assume fairness of a group of actions rather than of each action:
`𝒲ℱ (send ∨ recv)`. The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` is then an
*action formula*, which reads only the current and the next state. Each action
of the module in it is read as `⟨ · ⟩`. A group can contain:

- an action with parameters left open, `hop · dst`, or omitted, `hop`;
- an existential, `∃ n, c n`;
- a guard on the current state, `⌜ g ⌝ ∧ (a ∨ b)`.

**Keep the group as the fair action of the rule.** Apply WF1 or SF1 with the
group as it is, as [GroupProgress](example/GroupProgress.lean) does. The
fairness of each member alone is a different assumption, so do not replace the
group by its members. `unveil_temporal` handles both obligations about the
group:

- A step of the group becomes one goal per member, with that member's guard
  and updates.
- `Enabled` of the group becomes the disjunction of its members' enabledness.
  `grind` finds the enabled member ([GRIND.md](GRIND.md#what-grind-does-by-itself)).

In proof mode, `tsimp_action_of_pred at *` does the same on temporal formulas:
`⟨ action_of_pred (⟨ a ⟩ ∨ ⟨ b ⟩) ⟩` becomes `⟨ a ⟩ ∨ ⟨ b ⟩`, and `Enabled` of a
group is distributed over `∨`, `∃` and a leading guard. Use it when you
compose formulas about a group before `unveil_temporal`.

**A fairness premise written out**, such as `◇ □ Enabled … → □ ◇ ⟨ … ⟩`, is the
`𝒲ℱ` or `𝒮ℱ` of an action or a group. Fold it before you apply a rule, as
[Fairness written out](RULES.md#fairness-written-out) shows.

Check the meaning of a group before you rely on it. `Enabled (a ∧ b)` needs a
common successor of `a` and `b`, so it can fail while both are enabled.
`⟨ a ⟩ ∧ ◯ ⌜ h ⌝` constrains the post-state; `unveil_temporal` does not
distribute `Enabled` over it.

## Share definitions and lemmas

Do not repeat a large rank expression in every `thave`. Enum quantifier
expansions need no lemma: Veil generates them, as
[Enum cases](GRIND.md#enum-cases) describes. Put
shared material in the baseline layer's lemma library with
`add_lemma`. `check_temporal` imports that library on the same cached model and
clauses as the proof. Do not repeat a pure fact, such as a bound on the rank,
either: prove it once at the start of the scope that shares it, as
[Prove the state and one-step facts](#prove-the-state-and-one-step-facts) shows.

Use a `model` module for declarations about model definitions that use no clause,
and a `clause` module for declarations that name an invariant. Either kind may
define helpers such as a rank function in `namespace InVeilLemma.<module name>`.
The checker compiles and audits them before adding the module. See
[the lemma library guide](../veil-invariant-direct/PROOFS.md#lemmas-your-proofs-share).

Look across the declared goals before proving them one by one. A proved goal
may imply another one, possibly with an invariant, or several goals may share
one progress argument. For a consequence of a leads-to, prove that the new
precondition implies the old one and that the old postcondition implies the new
one, then apply `Lentil.leads_to_conseq`. [ReuseProgress](example/ReuseProgress.lean)
derives `¬ ⌜sent n⌝ ↝ ⌜sent n⌝` this way from `¬ ⌜acked n⌝ ↝ ⌜acked n⌝` and
the invariant `acked n → sent n`.

For a stage that mentions model fields or actions, prove it as a temporal lemma
in a `clause` module, as [LEMMAS.md](LEMMAS.md) describes. When such lemmas
share a long premise, such as the fairness of a process's actions, name it once
with `veil_temporal_def` ([Name a shared premise](LEMMAS.md#name-a-shared-premise)).

## Formula syntax in a proof body

Begin a body that uses module fields or actions with:

```lean
set_option veil.temporal.moduleAtoms true in
  ...
```

With this proof-only option, formulas in the body read the module as the
declaration of a property does:

- `⌜ counter = 0 ⌝` reads `counter` as the current module state field.
- The name of an action stands for its transition relation, at the module
  parameters and the theory `th`: `⟨ tick ⟩`, `Enabled (send n)`.
- A parameter left open, `⟨ send · dst ⟩`, stands for some value of it.
- `⟨ NextStep ⟩` is the step of `hNext`.
- An action formula, such as `Enabled (⌜ g ⌝ ∧ (down ∨ up ·))`, is read as in
  the declaration.

The option only affects elaboration of intermediate formulas; the declared
theorem still has to be proved, and the driver audits its axioms. The checker
permits this option only in temporal proof bodies.

Without the option, spell a state atom out as follows. Use `have`, not a
`let`-bound accessor: `unveil_temporal` concretises the former.

```lean
⌜fun st =>
  have f := (χ_rep State.Label.f).get (getFrom st : State χ).f
  <predicate using f>⌝
```

## Prove the state and one-step facts

Before `unveil_temporal`, keep only the boxed hypotheses that the obligation
uses, and strip the common box with `tmonotone`. For a fact about every
transition, keep `hNext`. `unveil_temporal` exposes the fields of the states
and, for each action in a hypothesis, its guard, its frame and its updates.
Finish in ordinary Lean, with `grind`, case splits and arithmetic.
[GRIND.md](GRIND.md) says what `grind` does by itself on these goals, where it
stops, and how to read its failures.

A typical one-step fact, stated with `thave`:

```lean
thave hTick : ∀ n : Nat, □ (⌜ counter = n + 1 ⌝ ∧ ⟨ tick ⟩ → ◯ ⌜ counter = n ⌝) by
  tclear * -
  tintro n
  tmonotone
  unveil_temporal
  grind
```

**A step: `unveil_temporal_wp`.** For a fact with a step, such as the first two
obligations of WF1, prefer `unveil_temporal_wp` to `unveil_temporal` when
`grind` closes the goals. Its goals leave out the frame of each action, so
`grind` closes them faster, most of all on a model with many fields or
actions. A `⟨ NextStep ⟩` premise becomes one goal per action, named after the
action (`case send`). The goals read a field as
`FieldRepresentation.get (getFrom s).f x`, not as `s.f x`. When a later tactic
names a field, use `unveil_temporal`. Where `unveil_temporal_wp` cannot help,
such as on WF1's `Enabled` obligation, it unveils as `unveil_temporal` does.

**Write the fact its caller needs.** State the consequence that the temporal
argument uses, such as the preservation of another process's control point or
the removal of one pending item. Its premise can be one action, a group of
actions such as `⟨ a ⟩ ∨ ⟨ b n ⟩`, or `⟨ NextStep ⟩`. `unveil_temporal` splits a
step of several actions into one goal per action, and a conjunction in the
conclusion into one goal per conjunct. It reduces every goal it makes. When
several stages use a fact, name it once and reuse it.

**Which actions `unveil_temporal` unfolds.** A hypothesis with the step of a
named action narrows the goal to that action: `NextStep` is dropped, and only
the action's guard, frame and updates appear. A step of a group gives one such
goal per member. WF1's second obligation, `P ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ Q`, therefore
unfolds `a` alone, and removing `⟨next⟩` from it gains nothing. Only a goal
whose sole step is `⟨ NextStep ⟩`, such as WF1's first obligation, unfolds
every action.

**Prove shared pure facts at the start of their scope.** A pure fact, such as
a bound on a rank `def`, does not read the state. Prove it with `have` at the
start of the scope whose goals use it: the body, or the proof of a `thave`.
Every goal in that scope then has it, also after `unveil_temporal`, for `grind`
to use.

**`NextStep` and enums.** After `unveil_temporal`, `hNext` is a disjunction
with one case per action. Split it when the cases need different facts:
`rcases hNext with h | h | …`. `unveil_temporal_wp` makes one goal per action
already. How `grind` compares enum values is in
[What `grind` does by itself](GRIND.md#what-grind-does-by-itself); goals that
need one case per value are in
[Enum cases](GRIND.md#enum-cases).
Prefer `unveil_temporal` followed by case splits and `grind` to
`veil_solve_temporal` or `smt [...]`, which can fail under the checker's
`veil.smt.trust false` ([Habits](GRIND.md#habits)).

**The heartbeat budget.** The whole `prove_temporal_by` declaration, every
`thave` in it included, shares one heartbeat budget, counted from the
declaration's start. By default it is 10000000, or the model's own
`maxHeartbeats` when that is higher. To raise it, open the body with
`set_option maxHeartbeats N in` on its own line, before the first tactic.
When the budget runs out, the timeout is placed at the body line that was
running, and the attempt's `heartbeats` lists the heartbeats of the body's
costliest top-level steps (each `thave` is one step). The step that ran out
is not necessarily the expensive one. Each lemma module is compiled on its
own, with its own budget, so put heavy case analysis there.

## Progress of several processes

When progress comes from processes moving through an `enum` of control points,
fix one process and follow it through stages:

- **One leads-to per stage.** A stage is a control point, or a band of the rank.
  Prove each stage with WF1 or SF1 on the generated actions, with the process's
  fair action or group as the fair action. Join the stages with
  `Lentil.leads_to_trans`, or with `Lentil.leads_to_lattice` for a descent
  through rank values.
- **Split a stage only as far as its fair action changes.** Suppose a stage is
  a pair of control points `(p, q)`, and the first process moves whenever
  `p = busy`. Prove the case `p = busy` once, with that process's fairness,
  whatever `q` is. Keep `q` symbolic: `grind` compares ranks such as
  `rank idle + rank q < rank busy + rank q`. Splitting every component into all
  its values repeats the same WF1 proof for each value. In the cases left at
  the end, no fair action applies: the target holds there, or the stage is
  impossible. Name their values with `complete`.
- **The rank as a `def` in a `clause` lemma module**, together with any helper
  function (which process must move next). Introduce it before the first
  probe: goal states then show `rank p q t (pc p) (pc q)` instead of the
  expanded expression. Choose the helper so that it depends only on the rank's
  value. The stage for one value then has a single fair group, the helper's
  actions.
- **Facts over the generated system.** State the facts that the stages need,
  such as "a step of another process leaves `pc p` alone", over the generated
  actions or `⟨ NextStep ⟩`. Do not restate the actions as relations over plain
  field values: such a copy has to follow every field of every action, also
  those that the fact ignores. Put heavy case analysis over control points in a
  lemma module, which has its own heartbeat budget.

**Finiteness for a rank.** Identify the set that the rank counts, and the time
at which a finite cover of it is available. For an unbounded process type, try
proving that the relevant set is finite in every reachable state. A finite
initial set and a bound on what one step adds often suffice.
`Lentil.always_induction` turns such a `□` fact into its initial case and its
step case: `□ P` is `P ∧ □ (P → ◯ P)`. Keep the original
domain assumptions: assuming a finite process type strengthens the goal's
premises. Prove the counting inequality in ordinary Lean, and use it in the
stage that consumes it.

**A second transition system.** If a projection or abstraction simplifies the
argument, state which fields it forgets or which steps it combines. State and
prove the transfer facts that the goal needs. To get fairness of an abstract
action from concrete fairness, show that abstract enabledness supplies the
concrete enabledness, and that a concrete occurrence supplies the abstract
occurrence. Check the final goal's observation on the same mapped run. If the
proposed system copies each field and action, first try to prove one whole
progress stage on the generated system.

## Checking a proof

Pass `goal` to `check_temporal` while editing one proof. A body of
`trace_state` and `sorry` returns the goal state at that point. Read
`attempts` for failed bodies. Omit `goal` to check the complete submission.
The driver checks all proofs and the baseline certificate against the same
model, clauses, and lemma library.

The checker uses a cached model. For a failed attempt it merges repeated errors
and shows up to four goal states, one per `trace_state` line. It groups similar
conclusions that differ in at most two names and reports how many matched.
`omitted_goal_states` counts additional states. The `abbreviations` field
expands repeated subterms such as `$t1`. Use a named `show` option such as
`show: ["hNext"]` to expand the hypothesis you need. Use `show: ["all"]`
for the full messages. If inputs change during the check, `changed`
identifies them.

## Reporting a counterexample

Call `raise_model_concern` with the concrete instance (`sorts`, `theory`)
and a labelled `trace.states` from `after_init` through the closing step.
The last state repeats the loop entry. Add `trace.lasso` with these fields:

- `goal` names the violated property in `concrete.temporal`.
- `loop_start` is the zero-based index of the loop entry.
- `assumptions` explains why the instance satisfies every model assumption.
- `fairness` accounts for each premise on the repeated loop, including which
  actions are enabled and taken. Say explicitly when there are no premises.
- `violation` explains how the infinite run falsifies the goal.
- If the model differs from its source, describe the discrepancy in
  `porting_defect` and cite the source in your reasons.

The checker replays the lasso on the original concrete model. If complete
extraction or replay is blocked, the judge must verify init, every step,
loop closure, fairness and the failed formula against the model. A confirmed
porting defect disproves the declared goal. End your turn on `disproved`.
