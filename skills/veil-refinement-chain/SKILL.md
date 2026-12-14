---
name: veil-refinement-chain
description: Rewrite a Veil target model by steps proved in Lean into a version that is easier to prove, then find and prove that version's invariant, in one session. For `--pipeline chain`.
---

# The refinement chain

Your goal is to prove the target protocol's checked clauses (its `invariant` and `safety` clauses).
Instead of proving them on the target directly, you can first rewrite the protocol by a series of
local steps, each proved to preserve refinement, into a version whose invariant is easier to prove,
and then prove that version. The driver accepts the result when Lean proves the target's checked
clauses on its reachable states from the steps and the last version's certificate. Any trusted
clauses are assumed on reachable states. The gate proves that actions cannot throw under the
target's checked and trusted clauses.

**A simple problem needs no build.** If the problem looks simple, so that you expect to prove its
invariant directly within about half an hour, it is entirely fine to skip the build: call
`chain_ready` on version 0 at once, with no sweep and no notes, and go to
[Phase 2](#phase-2-the-heads-invariant). The rest of this skill is for problems where a rewrite
can pay.

The session has two phases.

**Build.** Build the refinement chain: version 0 is the target, and each step makes a new version
from the latest one (the head). These are the rewrites you can make:
- **Add ghost** (`add_ghost`): add fields that record information the protocol already has, such as
  a history of events or the value an action decided. The actions update them; nothing the original
  fields do changes.
- **Add coupling** (`edit_declarations`, then `chain_add_coupling`): state, and prove as an
  invariant of the head, how the ghost fields relate to the original ones ("the recorded decision is
  the value the votes chose").
- **Modify action** (`modify_action`): rewrite guards and updates, typically to read the ghost
  instead of the original fields, using a proved coupling (`coupled_by`).
- **Delete field** (`delete_field`): remove fields once nothing that stays reads them. An action
  that only wrote them becomes a stutter.
- **Abstract type** (`abstract_type`): replace a concrete type or operation by an abstract sort or
  function with only the laws the proof needs, proved once of the concrete one.

Each step comes with the obligation that the new version refines the old one. The tools split it
into small leaves, one per guard and per updated field on each path of each action, and tactics
close most of them automatically: a guard or update that is the old one, a field the action leaves
unchanged, a fact that follows from the path's conditions and the coupling by a short argument. This
is what keeps a step cheap. Do not make a rewrite so large at once that the tactics cannot close its
leaves: each leaf they leave open needs a hand proof, and the cost then rises quickly, often beyond
what the rewrite saves.

**Proof** ([Phase 2](#phase-2-the-heads-invariant)). `chain_ready` hands over the head, and you
find and prove its inductive invariant in the same session. With no step, the head is the target.

## The goal: easier to prove

A rewrite is worth making when it makes the invariant's proof automatic, or clearly simpler. The
cost of the proof phase sits in the goals the solver cannot close. They need hand proofs, and such a
proof often has to assemble a fact from several fields (an index in one, a flag in another, a search
through a third) to recover something the protocol knew at one point but no field keeps directly. The
real win is to turn such goals into ones the solver closes, or whose proof is short and direct,
typically by keeping that information in a field of its own.

Deleting state, merging actions or fields that carry the same information, and collapsing a local
multi-step sequence whose intermediate states no other action observes are ways to get there, not
goals in themselves. Deleting the original fields is usually the last step, once the readers use the
new representation. Shortening alone (fewer lines, fields or assumptions) does not count.

**When it pays.** A step whose leaves the tactics close costs a few minutes. It pays when it clearly
simplifies the proofs that follow. Let the size of the protocol set how much you rewrite:
- **A small protocol.** Its invariant is often clear, most of the proof is automatic, or there are
  few VCs to prove at all. Rewrite little, or not at all: an abstraction has little to save, and
  handing over version 0 with no step is often the right result.
- **A large protocol** (hundreds or thousands of VCs). Consider rewriting more carefully, and more of
  it. A small change can remove the hand proofs of dozens of VCs, because the same difficulty recurs
  across many actions and clauses; several such abstractions can be worth making.
- If the goals are full of `∃` (a witness to find in a history, a member of a set, an earlier
  message), and especially of alternating quantifiers (`∀ … ∃ …`), and an abstraction can remove
  them, it is likely worth it.
- A fact that a short lemma, a single `derive` or a pigeonhole argument closes is proof-phase work,
  not a reason for a step.

Judge this on a draft of the invariant, not only on the target's clauses: the clauses you still have
to add, and their proofs, are usually where an abstraction pays. Before each step, write in
`chain/notes.md` the difficulty it targets and which goals it should make automatic or simpler.

## A general recipe

A pattern that often works is to move the properties and the actions the proof needs from the
original fields onto ghost fields, through a coupling. For example, when the original fields have to
be combined in various ways to recover what happened earlier (whether a message was sent, which
process wrote first), add a history field that records the events, and rewrite the actions to
read the history directly.

It takes four steps:
1. **Add the ghost** (`add_ghost`) that records the needed fact where the protocol establishes it.
2. **Add the coupling** (`chain_add_coupling`): the facts that tie the ghost to the original fields,
   as the readers need them. For a guard, the old guard implying the new one under the coupling can
   suffice.
3. **Rewrite the actions** that read the original fields to read the ghost (`modify_action` with
   `coupled_by`), one action at a time.
4. **Delete the original fields** (`delete_field`) once no guard or retained update reads them.
   Rewrite checked clauses that read them over the ghost; the step proves that the new clauses imply
   the old ones.

In the [two-vote example](STEPS.md#replace-an-agreement-sub-protocol), recording the decision
in `Decide` lets readers use it directly. Once the votes are deleted, actions that wrote
only those fields can stutter.

## When and how to abstract

This section says when to abstract, which techniques usually help, and how to weigh what a rewrite
costs against what it saves.

**The rule: the tactics must close almost all of what a rewrite adds.** Every step, coupling and
ghost brings goals of its own. When the tactics close nearly all of them, the rewrite is cheap and any
simplification of the proof is a gain. When many stay open, each needs a hand proof, and the rewrite
can cost more than it saves. For example:
- **A coupling full of `∃`.** If the coupling clauses themselves have many existentials, or
  alternating quantifiers, both proving the coupling (step 2 of the recipe) and rewriting the readers
  with it (step 3) will be expensive: the solver cannot decide them, and every action that changes
  the fields involved needs a hand proof. Before adding such a coupling, reconsider the ghost: it
  usually means the ghost does not record the right thing. Prefer a ghost that records the witness
  itself (the position of an event, the member that was chosen), so that the coupling needs only `∀`.
  If you name an existential as a relation instead (`hasEvent h e ↔ ∃ i, …`), also state, for each
  update of its argument, a law without `∃` (`hasEvent (append h x) e ↔ hasEvent h e ∨ x = e`) and
  prove it once. Without such laws, every goal unfolds the `∃` again.
- **A ghost that does not simplify.** A ghost makes the actions larger: each must say how it updates
  the ghost, and the ghost's relation to the original fields becomes clauses to prove on every action.
  If the ghost does not substantially simplify the original proof, the result is only more and larger
  goals. When you are not sure whether a ghost helps, add it with the clauses you intend over it, run
  a full solver check of the draft on that head, and compare the goals still open with those before.
- **A small protocol.** If most of the proof is automatic already, or there are few VCs, rewriting
  little or not at all is fine. On a large protocol, the same small rewrite may save far more.

### Techniques

Choose a technique by the fact the proof needs across the costly goals.

- **History variables** record past events the current state can forget. On send, add the
  message to `everSent`. On receive, consuming the message preserves the record. A coupling
  such as “every message in the network has been sent” connects current reads to the history.
<!-- premise-selection: ghost-witness -->
- **Witness variables** pay when the sweep shows that the same existential defeats the solver
  across many actions or clauses and a short lemma cannot close those goals. Record a suitable
  witness when an action has it, then check that the solver can prove the body with that witness.
  See [When a ghost pays](#when-a-ghost-pays).
<!-- /premise-selection -->
- **Quorum intersection** helps when repeated majority arithmetic serves only to obtain a
  common member. Expose membership and the intersection law the proof uses. Prove the law
  once for the concrete quorums, including the relevant configuration pairs if they change.
- **Monotonicity** helps carry an established fact through later actions. For a growing sent
  set, show that each update preserves old members. For a nondecreasing term, show that each
  update preserves its lower bounds. Use the preservation fact across the affected goals.
- **Derived relations** can replace repeated queries over concrete state. If several guards
  search vote records for a candidate and voter, maintain a relation `hasVote(candidate, voter)`
  at the actions that change the query result. Prove the coupling each reader needs, then
  rewrite those guards to use membership directly.
- **Ghost counter or rank**: counting ("at most one", "the number of pending requests equals …").
  A ghost counter the actions update, or a rank, and clauses over it. Pays when the counting
  argument recurs across many goals. A single pigeonhole fact is a proof-phase lemma.
- **Abstract operations with laws**: sequence take, drop, concatenation or merge, and max/min
  arithmetic that makes the solver time out. An abstract sort or function with the laws the proof
  needs (`abstract_type`), proved once of the concrete operations. For example, terms used only
  in comparisons can be represented by a totally ordered sort. Pays only when those laws are
  needed across many goals. A few facts about a helper function (modular arithmetic, min/max, a
  sequence filter) are proof-phase lemmas: write them as clauses derived from `[]` with a hand proof,
  not as a step.
- **Deleting irrelevant state or actions** (`delete_field`). Map a removed action explicitly to
  `stutter` if all its writes are deleted.
- **Merging actions or fields, or collapsing local steps.** In a simulation step each concrete action
  maps to one abstract action or to `stutter`: two concrete actions can map to one abstract action
  only if one of them maps to a stutter.

### When a ghost pays

A ghost field is more state. Every action's update of it, and every coupling clause about it, adds
goals. **A ghost must help the proof go through automatically.** It has to turn goals the solver
cannot decide into goals it can, or make their hand proofs clearly simpler. A ghost that only adds
new goals about itself, while the hard goals stay as hard, makes the proof more expensive.

A ghost brings goals of its own: its update in every action, and every clause that ties it to a
field that stays. N such clauses over K actions add about N×K goals. Goals a person finds trivial can
still defeat the solver. Typical cases: "the ghost agrees with f(field)" where the field changes
through axiomatized operations, an `↔` with an `∃` on one side, and a clause that needs an `∃`
witness (a parent, a quorum member).

A ghost removes no goal about a field that stays in the safety argument. If the target's clauses
must still be derived back to functions defined over that field (recursively, for example), those
derivation goals remain. Before the step, ask which goals it removes, by replacing or deleting such
fields, or which it makes clearly easier. When the facts it would carry need induction over a
recursive structure, compare with stating them as single-state `derive` clauses over the original
fields: each is then proved once, not once per action. The ghost pays only if it beats that.

<!-- premise-selection: ghost-goals -->
Before adding one, name the open goals in the sweep that it should make decidable, and say why it
does. Write in the draft the clauses you intend over the ghost and also the clauses that maintain
it (those tying it to fields that stay). Check that they are ground, or at least free of alternating
quantifiers, and judge whether the solver can close them on every action. After adding the
ghost and proving its coupling, sweep the head with the draft clauses over the ghost before
rewriting any reader. Inspect both the clauses meant to simplify the hard goals and the
maintenance goals on every action. If the solver leaves the intended clauses open, revise
and recheck them or undo the ghost. Weigh any open maintenance goals against the savings.
After rewriting the readers, undo the rewrite if the targeted goals are still just as hard.
<!-- /premise-selection -->

### Existentials

<!-- premise-selection: existential -->
Use a ghost witness when the sweep shows an existential causing failures across many goals, and a
short lemma would not close them ([When a ghost pays](#when-a-ghost-pays)).
<!-- /premise-selection -->
- When the body is ground, record the witness in a ghost field (`add_ghost`) and state the clause
  over the field. Keep the original name when rewriting a target clause. The step proves that the
  new clause gives a witness for the old existential.
- When its body has nested quantifiers, try both forms (keep the `∃`; a ghost witness), check the
  clause's goals both ways, and keep the better one for each clause.
- When it mixes the two, split it: a ground part over a ghost field, and an `∃` rest.
- A ghost witness removes only the `∃`. If the goals stay open with the witness named, the body is
  the hard part and the step gains nothing: undo it.
- State such a clause as "this one is a witness", never "the witness": uniqueness is a different
  fact, and usually the property being proved.
- When the action picks the witness only through an `∃` (no term to assign it), record the data
  the `∃` quantifies over (a set, an index, values) as ghost fields. The coupling keeps one `∃`
  over that data, and the clauses read it.

### Rewrite or lemma

Prefer a rewrite step when a difficulty makes the solver fail across many actions: the law is then
available to the solver everywhere. Use a lemma in the proof phase when the difficulty shows up in
one or two proofs, including a local existential.

### What stepwise rewriting cannot do

- If a coupling needs the safety property for preservation, keep the original alongside the ghost.
- A sequence with intermediate states other actions observe and no single point where the value
  is fixed needs a reduction argument.
- **Restrict behaviours** (no message loss, no crash, a fixed size): unsound, and refused.
- **Change a field the safety property reads** other than by a ghost or a representation it can be
  recovered from (a coupling).

## The flow

<!-- premise-selection: diagnosis -->
1. If available, read `chain/work/structure.md` for field writes, guard and clause reads, and
   constructs that often make SMT goals difficult. If the scan failed, use the sweep's action counts
   to find where the proof is hard.
2. Budget about 10–15% of build time for diagnosis, including reading, drafting, and waiting for
   the sweep. Keep preparation short so the sweep gets most of that time. Write at least three
   supporting clauses over the target's fields in `chain/work/draft-invariants.lean`. Run
   `check_premises` with these arguments.

   ```json
   {"chain_draft":"target","sweep":{"goals":"all","related":true,"fmf":"off"},"seconds":10}
   ```

   Select the model assumptions the goals need with `sweep.assumptions`. The sweep runs one
   selection of premises per action-preservation goal. If it returns a running job, use
   `continue_check` until it finishes. The first step requires a completed sweep of the current draft.
3. Use the ranked actions and groups in the sweep reply. The report has the remaining rows. Use elapsed wall time
   to plan the rest of the build. A counterexample from selected premises points to a missing
   clause or premise. On a draft with only a few supporting clauses, most unknowns and timeouts
   are missing clauses: add the clauses those goals need and sweep them again. Judge a
   representation difficulty, one that may need hand proofs or an abstraction, only from goals
   that stay open after the clauses they need are in the draft. The checker retries goals the default solver left INCOMPLETE or SAT_WITH_MONO
   with the smgmt backend, each from its target clause alone. The reply's `smgmt_retry` says what
   closed. Before sending goals to provers, check the reply's `smgmt_candidates`, the goals still
   open, and try an smgmt sweep with premises on them, as its `smgmt_note` says. A translation
   error can flag a difficult representation.
4. Use [When and how to abstract](#when-and-how-to-abstract) to decide whether a rewrite pays.
   The action table ranks undecided work by solver time, using automatic attempt wall time
   where the solver trace is missing. The shared-fields table names the clauses to inspect.
   For each costly group that stays open with its supporting
   clauses in the draft, say what makes the solver fail on it and whether a technique
   removes it. Take the step when you can name the difficulty, how the step removes it and
   which goals it should make decidable or simpler, and write that in the notes first. If no group
   has such an account, call `chain_ready` on version 0 at once and go to the proof: no notes, no
   difficulty list and no second sweep. The proof phase reuses this sweep's results.
5. Keep the draft current as you rewrite. Rewrite clauses that read deleted fields over their
   replacement and keep the target's checked clause names. For a focused follow-up, call
   `check_premises` on `chain_draft: "target"` or, for a later version, `"head"`. Use
   `sweep.actions` or `sweep.clauses` to filter the sweep, or pass `goals` with named
   actions, clauses, and premises. For repeated assumption lists, define `assumption_groups`
   once in the request and use the group name as each goal's `assumptions`. Raise `seconds` within the usual per-attempt limit if
   needed. The first-step gate always requires the full target sweep of the current draft.
<!-- /premise-selection -->
<!-- premise-selection: handoff -->
6. After a rewrite, before `chain_ready`, sweep the draft invariant on the head, with the clauses
   you expect the proof to need. With no step, the target sweep is the head's: skip this item. If a group of goals that will need hand proofs shares one difficulty that a step
   could remove, take the step now: after the hand-off the step tools refuse. Then record the
   difficulty list: each costly group, whether a step removed it, and why any remaining difficulty
   stays. Leave enough of the run's total time to prove the head's invariant and pass
   certification.
<!-- /premise-selection -->

`chain_status` lists the versions, the head, and the proved and pending coupling sets. The proof
phase keeps the coupling clauses declared in the head and starts its clause file from the seeds
and the draft clauses whose fields survive.

## Where things are

All paths are under the run's `inference/` directory. You do not need to read the tool's source to
use any of them.

| Path | Who writes it | What it is for |
|---|---|---|
| `chain/work/Model.lean` | you, or `chain_step` `edits` | The working copy. Each `chain_step` snapshots it as the next version. |
| `chain/store/v<k>/` | the tools | Every version, its step file and its record (`record.json`). Read-only. `chain_undo` returns to one. |
| `chain/work/structure.md` | the driver | The structural scan of the target: field writes, reads, SMT-sensitive constructs. |
<!-- premise-selection: draft-files -->
| `chain/work/draft-invariants.lean` | you | The draft invariant. The draft sweep checks it, and at hand-off its clauses whose fields survive start the head's clause file. |
| `chain/work/draft-sweep-v<k>.md` | the tools | The sweep report for version `k`. |
<!-- /premise-selection -->
| `chain/work/residuals/` and `chain/work/couplings/` | the tools, then you | Goal files of pending steps and coupling sets. Shared helper lemmas go at the top; tactics go in `#chain_prove` blocks. |
| `chain/seeds.lean` | you | Clauses a step needed that only the head's whole invariant can prove. They are in the head's clause set from the start. |
| `chain/lemmas/<Name>.lean` | you | Generic lemma modules. After hand-off they are the head's lemma library. Step and coupling goal files do not import them (see [Proving a coupling set](COUPLING.md#proving-a-coupling-set)). |
| `chain/invariants.lean` | the driver at hand-off, then you | The head's clause file in the proof phase (layer `sketch:chain`). |
| `chain/notes.md` | you | Your notes: difficulty list, decisions, what each step removed. |

## Couplings and declarations

For coupling clauses over v0's existing fields, declare them in the next version with a
`edit_declarations` step. Prove them with
`chain_add_coupling`, in batches when some need others, then cite the clauses in `coupled_by` on the
step that uses them. That step can
drop the auxiliary declarations from its target. Its property transport uses the proved
source coupling. Keep the original checked clause names in every version. [COUPLING.md](COUPLING.md)
says how to prove a set, and [STEPS.md](STEPS.md) how to make the step.

Use `edit_declarations` also when a version only adds or drops theory laws. Each new law
needs a proof from the previous assumptions.

## What ends the build

The proof is the expensive part, and it runs on the head. Make only the rewrites whose notes name
an expensive group they remove, then call `chain_ready`. After a rewrite, the head is ready when:
<!-- premise-selection: build-complete -->
- every costly group from the sweep is either removed or kept with a reason in your notes. A group
  that short hand proofs will close is a fine reason to keep it;
<!-- /premise-selection -->
- every coupling a step needed is closed (proved as a coupling set, or a seed).

Do not add a ghost witness, a counter or a law only to remove an `∃`, a count or an arithmetic fact
that a short lemma would prove (see [When it pays](#the-goal-easier-to-prove)).

When no rewrite would make the proof clearly easier, call `chain_ready` on version 0 at once: the
target itself is handed over, and the proof runs on it. Write no notes for it: nothing was
rewritten. On a small protocol, or one whose goals are mostly automatic, this is the usual end of
the build: decide from how many goals stay open and where, not by reading each open goal, which is
the proof phase's work. The build has
a share of the run's time; when it ends, the steps are refused and the driver hands over the head
as it stands (closed by construction; with no step, the target itself). After the hand-off the step
tools refuse. The only way back is a model concern: if you find evidence that the head or the
protocol is wrong (a trace, or a failing check that shows it) and the judge finds it plausible, the
step tools open again with that evidence.

## Phase 2: the head's invariant

The head is registered as layer `sketch:chain`: its model is the version file under
`chain/store/`, its clauses go in `chain/invariants.lean`. Every check and proof tool takes
`layer=sketch:chain`.

For Veil clauses, `derive`, checks, open goals and hand proofs, read these sections of
`../veil-invariant-direct/SKILL.md`: `## The loop`, `## Reading a CTI`, `## Open obligations:
classify, then close`, `## Writing clauses`, and `## Goal-driven checking and manual proofs` with
its subsections (joint proofs, `derive`). Read only these sections: the rest of that file is
about the direct stage's own run and outputs, and the chain does not need it. Where those sections
say `baseline-log.md`, write `chain/notes.md`. The provers read `PROOFS.md` themselves. Give the
goals the solver leaves open, per action, to prover subagents. Run any SMT checks yourself before
delegating and ask provers only for hand proofs. What follows is only what differs here.

- Start from your difficulty list: each removed difficulty says which ghost field, rank or lemma
  carries the argument; each kept one is where the hard clauses and proofs will be.
- `chain/seeds.lean` holds the clauses your steps needed that need the head's invariant as a whole.
  They are in the clause set from the start: do not drop them. `chain/lemmas/` holds your generic
  lemmas (the layer's lemma library); hand proofs instantiate them rather than derive their facts
  again.
- A seed that needs the main property gets it, in its VC's proof, from the clause that states that
  property (`unveil_named` gives it by name), and the generic lemma takes it as a hypothesis. The
  property's own clause is proved with the rest of the invariant.
- A head VC differs from a step's leaf:
  - it is on the model's own types (list reads, `++`, finite-set membership), not the abstract
    operations the lemmas are stated over;
  - laws simp can prove arrive as `True`: prove those directly. Some arrive arithmetically
    normalised (`1 < a + b`): bridge them with `omega`;
  - the guards are premises (`intros`, `rename_i`);
  - a branching action is one VC of nested `if`s. `split` and `split_ifs` split the innermost
    first, including inside conditions and post-state expressions, so split the outermost with a
    case lemma (`(c → A) → (¬c → B) → ite c A B`) or `by_cases` on its condition;
  - the post-state relation may come in another propositional form (`new ∨ old` for
    `¬new → old`), so state lemmas over a relation argument with only the implications they need.
- The head has ghost fields: they are part of the model you prove, like any other field.
- If the gate refuses the chain, the session resumes with a note pointing to `chain/feedback.md`,
  which holds the reasons: they are about the certificate, the head's clauses and hand proofs.
<!-- premise-selection: certificate -->
  The gate gives valid hand proofs precedence. For SMT it replays the valid
  entry that proved fastest; of entries about as fast, the one with the fewest
  clause premises, then the newest. Derived goals use their derivation and
  source proofs.
<!-- /premise-selection -->
- The phase ends when a whole check of layer `sketch:chain` holds: every goal with an entry, then
  `check` with kind=invariants and that layer.

When a counterexample needs an unbounded sort or an infinite carrier, call
`refute_target` with the Lean tactics proving the negation of the original
target. The checker supplies version zero, the target statement, and the axiom
audit. Put any helper lemmas inside the proof body. End your turn on
`disproved` and explain whether the package may omit an upstream assumption.

## This skill's other files

Each is for one situation. Open it when that situation comes up, with your file-reading tool rather
than `cat` (shell output is cut off at about 30,000 characters):

- [STEPS.md](STEPS.md): making a step (`chain_step`, the step kinds and their overrides, how the
  tactics close a step's leaves, choosing a prover, what every version keeps, read laws, and the
  recipes for replacing a field or an agreement sub-protocol by a ghost). Read it before your first
  `chain_step`.
- [COUPLING.md](COUPLING.md): stating and proving a coupling set for `coupled_by`
  (`chain_add_coupling`). Read it before your first coupling.
- [RESIDUALS.md](RESIDUALS.md): closing a pending step's open leaves by hand, `chain_prepare`, and
  frame residuals. Read it when a step stays pending, or before you work in a coupling set's goal
  file.
