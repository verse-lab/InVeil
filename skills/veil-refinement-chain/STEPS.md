# Taking a step

How to make a step of the refinement chain: `chain_step`, how its obligation is split and closed,
the prover for what stays open, the step kinds and their overrides, what every version keeps, read
laws, and two worked examples. When a step is worth taking at all is in [SKILL.md](SKILL.md).

A step snapshots the working copy as the next version and proves that it refines the head, through
a map from the old version to the new one (each kind has a default; you override the entries it
cannot infer). The obligation is split into small leaves, and tactics close most of them in seconds
([How leaves close](#how-leaves-close)). What they leave open goes to a prover, then to you. So the
cost of a step is set by how many leaves stay open, not by how large the change looks.

**Keep each step small enough that the tactics close almost all of it.** Make one kind of change per
step, rewrite readers one action at a time, and state couplings in the terms the new guards read.
After each step, read the counts by tactic and `open_after_first_pass`. When many leaves stay open,
the step is usually too large or misses a coupling: undo it and split it, or add the coupling,
rather than proving the leaves one by one.

## Making a step

1. For local changes pass an ordered `edits` list of `{"old": "...", "new": "..."}` to `chain_step`.
   Each old string must occur exactly once. For larger changes, edit `chain/work/Model.lean` directly. Keep its
   `veil module` line: the tool renames each version itself.
2. Call `chain_step` with a step name and its `kind` (and `prover`, see below). It snapshots the working copy as
   the next version, builds the map from the head to it (each kind's default, with your
   `overrides`), and proves the step's obligations leaf by leaf. A step takes minutes.
3. Read the counts by closer and the residuals, with each leaf's expectation and solver preview.
   `map` shows overrides and default counts. Read `record_file` for the full map and step record.
   After the first pass (up to `chain.firstPassSeconds`, default 10 seconds per leaf), read
   `open_after_first_pass` and `pool_available_ms` in the obligation's `chain_size` line.
   Reports appear in `chain/store/tmp/report-*.jsonl`; the reply's `size_estimates` adds the
   actual `pool_used_ms`. When a full turn per open leaf exceeds the remaining pool, consider
   splitting a multi-action edit by action, as in the [single-action reader change](examples/AgreementRead.lean).
   Attachments run first. An obligation ends at `chain.obligationSeconds` (default 1800) or the
   runner's reporting margin, whichever comes first. Each remaining leaf reports the cutoff.
   The reply includes the editable goal file when the step stays pending.
4. With no residual, the head moves to the new version. With residuals, the version stays open
   with its source as the head. Submit its proofs against that saved version or make a new step
   when the model, map or coupling changes. Use `chain_undo` to return to an earlier closed version.
   Every version is kept in the store, so you do not need copies of the working copy.
5. When every difficulty on your list is removed or kept with a reason, call `chain_ready`. The
   build ends there: the head is handed over and the step tools close.

### How leaves close

A step's obligation is proved per action. The old action's transition is taken apart into paths,
one per `if` branch, with the branch conditions, guards and picks as the path's facts. On each path
the new version's step is split into leaves: one per guard conjunct of the new action, one per field
of the new post-state, and one per pick that needs a witness. Attached proofs run first. Each
remaining leaf then tries the tactics below in order, with a short first pass (about 10 seconds per
leaf):
- `rfl`, `assumption`: the new guard or update is the old one, or is one of the path's facts.
- `absurd`: the path's facts contradict each other.
- `frame`: the action leaves the field unchanged.
- `rewrite`: rewriting with the laws and maps (read laws, enum maps) closes it.
- `native` (`grind`, `simp_all`, `omega`) and `smt` (the solver, its proof checked in Lean): the leaf
  follows from the path's facts, the proved coupling (`coupled_by`) and the model's assumptions.
- `reuse`, after the first pass, with its own 15 seconds, for a clause with an `∃`: it gives each `∃`
  the witness the same clause had before the step, in the same position, and closes the rest. A
  witness that must change (an appended element, say) is left to your proof; the leaf stays as it was.

`add_ghost` uses only the first three: erasing the ghost fields must give back the old version.
`abstract_type` checks that the instantiated version is the old one, up to unfolding. A coupling set
is proved the same way, one leaf per clause and action.

So the leaves that close are those where the new term is the old one, the field is untouched, or the
fact follows from the path and the coupling by quantifier-free reasoning or a direct instantiation.
A leaf that needs a witness for an `∃` that is not among the path's terms, an induction, or a chain
of facts about several fields stays a residual: the step's prover tries it, and otherwise it is yours
([RESIDUALS.md](RESIDUALS.md)). A rewrite that keeps each changed guard close to the old one, under a
coupling stated with `∀`, closes almost entirely. A rewrite that changes many actions at once, or
relies on a coupling with `∃`, leaves many residuals. The reply's `counts` say which tactic closed
how many leaves.

### Choosing a prover

Leave open goals to a prover. `prover` defaults to `basic` on `chain_step` and
`chain_add_coupling`: when the automatic closers leave goals, the driver runs a prover on them and
the call returns once it has proved them or its time expires. It has up to 20 minutes
(`REPORT_MINUTES`), capped by the run deadline. You do not read or write the
proofs yourself, which keeps them out of your context.

- Start with `basic`. Each leaf gets a bounded share of the prover's time, and every open leaf is tried
  before any is retried, so a `basic` attempt that fails costs little.
- `advanced` uses the stronger, more expensive prover. Choose it after `basic` failed on the same
  leaves, or for a leaf that clearly needs nonlinear arithmetic or induction.
- `self` returns the goal file to you without a prover. Choose it only when you expect the open
  goals to show a modeling problem you need to inspect, such as a wrong witness or a missing
  coupling.

The driver replays the saved proofs and advances the chain when the entire step closes.
If it runs out of time, the reply points to the saved proofs and lists the open leaves with their
latest obstacles. Read the open goals then: change the model or map if they
show a modeling problem; otherwise continue from the file with the single-leaf checks, or hand
independent leaves to prover subagents in parallel.

## Step kinds

| Kind | Default map and overrides | What the step checks |
|---|---|---|
| `delete_field` | Project onto retained fields. Give `actions` entries for removed actions, e.g. `stutter`. | On each path, prove the new guards and retained updates, or equality of the projected states on a stutter. Open leaves use the same closers as `modify_action`, including SMT. |
| `edit_declarations` | Add or drop theory laws or declare coupling clauses. Keep sorts, state fields, and action signatures. Supply a `theory` entry for each new immutable. | Lean checks the initializer, each complete action, and the original checked properties under the map. Prove new laws from the old assumptions. Prove a new coupling set on the resulting head with `chain_add_coupling`. |
| `modify_action` | Keep fields and map actions by name by default. Override the entries needed for the new guards or updates. | Per path, establish the new guards and mapped updates, with the proved `coupled_by` set in scope. |
| `abstract_type` | Keep same-name entries. Give each new sort's concrete type in `sorts` and new operations in `theory`. | The instantiated initializer, actions and checked properties must match the originals. Fix a mismatch in the working copy or map. Only new instance laws (`assumptions` leaves) need prover work. |
| `add_ghost` | Fixed erasure map. `actions` accepts explicit identities only. | Adding history fields preserves the original guards and erased updates. Ghost choices need witnesses. |

The first three kinds accept `sorts` for new sorts, `state` from the old state `s`, `theory` from
the old theory `th`, and `actions` as `<new action> <args>` or `stutter`, where `<args>` may read
the pre-state as `s` and the theory as `th` ([example](examples/prestate.lean)). Every override
sees the namespaces the models `open`, so it names things as the model does. State and theory default
to same-name projections. An old action defaults to the same name and parameter count. Supply
each needed entry without a default.

For a guard or pick edit, the checker first matches the remaining transition under the map.
A matching continuation leaves only the new condition to prove. For a pick, the goal uses the
value fixed by the old update. For an `if`, a proved source coupling can establish that both
versions choose the same branch. A one-way implication may leave a goal for the old and new arms
on the inputs that switch branches. The ordinary path and field checks handle other changes.

`overrides` is an object with up to four parts, each mapping a name of the **new** version to Lean
text over the **old** version. A few typical calls:

```json
{"name": "DropTimer", "kind": "delete_field", "overrides": {"actions": {"Tick": "stutter"}}}
{"name": "MergeFlags", "kind": "modify_action", "coupled_by": ["flags_agree"],
 "overrides": {"state": {"ready": "s.readyA"}, "actions": {"Fire": "Fire p"}}}
{"name": "AbstractClock", "kind": "abstract_type",
 "overrides": {"sorts": {"tm": "Nat"}, "theory": {"le": "fun a b => a ≤ b"}}}
```

The reply's `map` lists your overrides and how many entries took their default. `record_file` has
the full map.

**What carries the target's property through a step.** Version 0's checked clauses (its
`invariant` and `safety` clauses) must exist, under the same names, in every version. A step that
drops or renames one is refused. You may rewrite a clause's text. Each step proves that the new
version's clause implies the previous one through the maps, so the final theorem still states the
target's own clauses. Other clauses you declare in a version, such as coupling clauses and helpers,
are not carried, and a later version may drop them. A step that relied on a coupling keeps that
coupling's proof in its own obligations.

For an abstract action's `let … :| …` pick, the tool matches unused concrete picks by type in
source order. Two picks of the same type pair first with first and second with second.
Reordering those picks can leave a residual. To change the pairing, turn the abstract pick into
an action parameter and pass the intended concrete value in the `actions` override. The override
can refer to concrete picks when they are all at the action's top level. A ghost pick checks
that a reused pick satisfies its condition. A concrete existential guard can supply a witness.

An `add_ghost` action can use a statement-level branch, such as `if active then seen n := true`,
or an expression-level update, such as `seen n := if active then true else seen n`. In each
branch, retain the original updates after erasing the ghost fields. For a new ghost pick such as
`let witness :| witness = n ∧ eligible witness`, the tool can choose `n` and report the pick's
condition as a `witness.…` leaf. When the tool needs a witness from a proof of existence,
provide it in that leaf's `#chain_prove` block. For an unconstrained ghost pick, the tool
uses `default` when the type has an `Inhabited` instance and otherwise leaves the witness
to prove. A ghost field initialized with `*` uses this rule as well. A shared `*` initializer
reuses the source version's choice so the original field keeps its value.

### Sorts and assumptions

A plain `type t` is abstract. Veil supplies `Inhabited t` and `DecidableEq t` in the
model's proof context. A proof needing `Finite t` or `Fintype t` needs an actual finiteness
argument. Use the constructors of a declared enum, an explicit finite carrier, or a finite
subset when the argument only ranges over that subset. For a maximum, prove that the relevant
finite set or bounded index range is nonempty and take its maximum.

A simulation's `assumptions` leaves prove the new theory's laws from the old theory's
assumptions, after applying the `sorts` and `theory` maps. Supply a new immutable's concrete
implementation in `theory`, using the old theory `th`. In the tested
[abstract counter step](examples/abstract.lean), `sort_map tm := Nat` becomes
`sorts={"tm": "Nat"}` in the tool call and the `theory_map` entries become `theory`
overrides. The leaves ask for the [abstract order laws](examples/CntA.lean) on those operations.

An `assumption` is a law about sorts and immutable theory. A mutable ghost field belongs
to the state. Express a fact about it as an invariant or coupling and prove it by induction,
as in the [recorded decision](examples/AgreementGhost.lean). If the ghost version extends
the immutable theory, the ghost theory obligation proves that every old theory satisfying
its assumptions extends to one satisfying the new laws and agreeing on the old fields.

## What every version keeps

The step tools refuse a version that breaks one of these:
- **Trusted clauses.** Each `trusted invariant` of the target stays verbatim in every version, and
  so does every field and definition it reads. Do not add trusted clauses. The final theorem
  assumes the target's clauses, as a direct proof does.
- **`prove_on_instantiation`.** The target's block stays unchanged in every version.
- **Enums.** Keep the constants and constructor order of each retained `enum`. Both versions use
  the same values for a retained enum. Drop an enum when the new version no longer uses its sort.
  A new enum needs an `abstract_type` step with an explicit map. The store also reuses unchanged
  declarations of supported module-local `@[veil_decl]` types. Leave those declarations in the working copy; the store handles sharing without a separate step. When resuming an older chain with a
  shared import, keep that import and its `open` directives.

And plan the last steps: near the run deadline, a step is refused when the time left is
below about twice the longest step so far (at least three minutes).

## Read laws

When a step introduces a record constructor as a theory function, declare its read laws
(`field (mk a₁ … aₙ) = aᵢ`) and its eta law as assumptions of the new version. The step's
assumptions obligation then requires them to follow from the version before (a strict data
abstraction). The closers rewrite with them; without them, leaves that read a field of a freshly
built record do not close.

## Worked examples

### Replace a field by a ghost

This is [the general recipe](SKILL.md#a-general-recipe) as tool calls. Deleting the original in the
last step removes its goals as well. If you stop before it, the ghost must still make the hard goals
decidable on its own (see [When a ghost pays](SKILL.md#when-a-ghost-pays)).
1. **Add the ghost representation** (`add_ghost`).
2. **State the coupling** "field = f(ghost)" and prove it with `chain_add_coupling`, after proving the
   facts it needs as an earlier batch.
3. **Rewrite the guards and updates** to read the ghost (`modify_action`, with the coupling in
   `coupled_by`).
4. **Delete the original** (`delete_field`). Rewrite checked clauses that read the deleted field
   over its replacement, and prove that they carry back through the coupling.

Prove supporting protocol facts as an earlier batch. See [Proving a coupling set](COUPLING.md#proving-a-coupling-set)
when preservation needs the safety property itself.

### Replace an agreement sub-protocol

When several actions run an agreement protocol to choose one value, find the point where that
value is fixed.

1. Record the result in a ghost at that point with `add_ghost`.
2. Prove the supporting protocol facts as a batch, then the coupling between the ghost and the old
   result as a later one.
3. Use `modify_action` to make the deciding and reading actions use the ghost, with the coupling
   in `coupled_by`.
4. Delete the old fields in stages using `delete_field`. Map an erased action to `stutter` once its
   writes are all gone.

The Lean examples are in `skills/veil-refinement-chain/examples/`. The tested [two-vote model](examples/Agreement.lean) fixes the decision in `Decide`.
[Record the decision](examples/AgreementGhost.lean), then prove `decision_recorded` and
`decision_has_votes` together with `chain_add_coupling`. Pass that set in `coupled_by` when
[rewriting the readers](examples/AgreementRead.lean). Next
[drop the coordinator field](examples/AgreementDropCoordinator.lean). Finally
[drop the votes](examples/AgreementDropVotes.lean), mapping `VoteLeft` and `VoteRight` to
`stutter` through the `actions` override.
