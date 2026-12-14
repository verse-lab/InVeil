# Coupling clauses

How to state and prove a coupling set (`chain_add_coupling`, `check_coupling_leaf`, `submit_coupling_proof`) that a step cites in `coupled_by`, and where its helper lemmas go. When a step is worth taking at all is in [SKILL.md](SKILL.md).

## What a coupling is for

A coupling is a set of facts about the head that a later step relies on: typically how a ghost field
relates to the original fields ("the recorded decision is the value the votes chose"), or a fact a
strengthened guard needs ("every message in the network has been sent"). `chain_add_coupling` proves
a batch of clauses inductive, on top of the batches already proved on the head, one leaf per clause
and action, with the same tactics as a step
([How leaves close](STEPS.md#how-leaves-close)). A `modify_action` step that cites it in
`coupled_by` then has those facts on every path.

**State it so that the tactics can prove it, and use it.** A coupling is paid for twice: once when
it is proved, on every action, and again in every step that uses it. Clauses with only `∀`, over the
fields and relations the guards read, mostly close automatically. Clauses with `∃`, alternating
quantifiers, or an `↔` with an `∃` on one side do not: each action that changes the fields involved
then needs a hand proof, both here and in the steps that use the coupling. When a coupling you need
has that shape, the ghost usually records the wrong thing: record the witness itself (a position,
the chosen member) so that the coupling can say `∀`. If a coupling leaves many leaves open, change
the clauses or the ghost before proving them by hand.

## Stating a coupling

In `coupled_by`, list the clauses the step needs. They may come from several proved batches of the
head: the step uses the batches that hold them and the batches those are on top of, not every proved
batch. A clause only a pending batch holds is refused until that batch is proved. Write coupling clauses using the
fields and relations the guards read, so the solver matches them without unfolding. If a guard
tests membership through a predicate (`contains x s`), use that predicate in the coupling.

Write a coupling as a named single-state invariant of the current head. The tested
[`net_sent` clause](examples/NetC.lean) says that every message in the network
has been sent. [The step fixture](examples/modify.lean) proves its inductiveness
via `#chain_invariant` and uses it to justify a changed receive guard.

- A ghost write to a key (`(k₁, k₂) ↦ v`) is safe only if no existing witness already points at
  that key. If no guard gives that, add a freshness clause (the key was unset before the action)
  and the facts it needs (for example, a persisted copy equals the live value, when a restart
  restores from the copy). These are state facts, proved in the same batch or an earlier one.
- If a coupling needs a range (`i ≥ 0`) that the model does not enforce but the consuming action's
  guard does, put the range in the coupling as a premise (`i ≥ 0 → …`). Do not weaken the model.

## Declaring and proving it

`chain_add_coupling` proves clauses already declared in the current head and keeps that version.
If a clause exists only in `chain/work/draft-invariants.lean`, put its declaration in the model
of the step that introduces the relevant fields or facts before asking the tool to prove it.
For a standalone declaration on existing fields, use `chain_step(kind="edit_declarations")`.
<!-- premise-selection: snapshot -->
During the build, the sweep checks the draft on a snapshot of the selected model version.
<!-- /premise-selection -->
At hand-off, proved couplings travel in the head model. The driver builds
`chain/invariants.lean` from `chain/seeds.lean` and the draft declarations that survive on the
head. It filters declarations that refer to removed fields or definitions and skips clause names
already declared in the head or seeds.

1. Call `chain_add_coupling(name, clauses)` with the clause names. If every leaf closes, or the
   prover ([Choosing a prover](STEPS.md#choosing-a-prover)) closes the rest, the set is ready for `coupled_by`.
2. For a set still pending, open the returned Lean goal file under `chain/work/couplings/`. Each
   entry shows what the leaf must prove, the closers' answers, and its local hypotheses and target
   after `chain_prepare`. Include the declarations from the shared context header. Uncomment its `#chain_prove` block and replace the placeholder with
   your tactics. Put shared helper lemmas at the top of the file and refer to them by their
   unqualified names so the tactics carry over when the set is renamed.
3. Call `check_coupling_leaf(name, leaf, proof=...)` to check and save one tactic. The closing
   reply gives the shared file path and a proof preview. Use `inspect=true` for a draft prefix.
4. Call `submit_coupling_proof(name)` to replay the saved set. A subagent that finishes the set
   can call this tool directly and tell the author the verdict. If leaves remain, the file gets
   their latest diagnostics and keeps your tactics and helpers. Use `new_name` on submission
   to rename the set while carrying over the same proofs. Each tactic uses the relative
   `action/path/clause` name. Use the set in `coupled_by` once the submission reports it proved.

## Proving a coupling set

Prove couplings in batches. The leaves of a batch have, at the pre-state, its own clauses and those
of every batch already proved on the head; never a pending batch, the safety property or the head's
invariant. So prove the stable supporting facts first (coordinator uniqueness, vote agreement,
monotonicity), as a batch of their own, and put the clauses that need them in a later batch. A change
to a later batch then re-proves only that batch. Clauses that need each other go in the same batch.
A failed attempt leaves the head and its model as they were, with a goal file for any open leaves.
A pending batch belongs to its version: once a step or an undo moves the head, it is superseded and
cannot be proved or used; add its clauses again on the head. Adding a batch again after a step or an
undo reuses what still holds: each leaf whose clause, path and action are unchanged re-checks its
earlier result first (the closer that closed it, or your proof as written), so only the leaves the
change touched run again. A carried proof that fails is left in the goal file as a draft.

If preserving the coupling needs the safety property itself, keep the ghost and put that coupling
in `chain/seeds.lean` for the head's whole invariant to prove. A coupling proved on the current
head is already a checked clause of that model, including on a ghost-extended head.

- Write a generic lemma when the same argument recurs across leaves or actions, or needs reasoning
  the solver does not do (counting, pigeonhole, index arithmetic over sequence reads, a merge's
  prefix agreement). State it over abstract operations with their laws as hypotheses, or as a
  `structure … : Prop` bundle, so that it instantiates both at a step's leaves and at the head's
  concrete types (lists, finite sets). Prove it once; each leaf only instantiates it.
- **During the build, helper lemmas go at the top of the goal file.** A step goal file imports only
  its two versions, `VeilChain` and Mathlib; a coupling goal file imports only the head version and
  `VeilChain`. Neither imports `chain/lemmas/`. So a lemma that a step or coupling leaf uses must be written, with its proof,
  in the goal file's helper section. All leaves of that file can use it, and `new_name` carries it
  over. To check a leaf against helpers you have not saved yet, pass the edited file text as
  `proofs` to `check_step_leaf` / `check_coupling_leaf`.
- **For the proof phase, put the generic lemmas one module a file in `chain/lemmas/<Name>.lean`.**
  At hand-off they become the head's lemma library, and the head's VC proofs instantiate them. A
  module may bundle laws as a `structure … : Prop`, define (`def`, `abbrev`), use a `namespace` it
  closes, and `import` another module of `chain/lemmas/` by its name. It may not use attributes,
  instances, macros, axioms or `sorry`. If the same argument serves both a step leaf and the head's
  VCs, keep it in `chain/lemmas/` and copy its statement and proof into the goal file's helper
  section. A step's leaf proof itself does not carry over: the head's VCs are per action, on the
  model's own types, with the invariant as hypothesis.
- A lemma module states facts over the model's own definitions, or over abstract operations with
  their laws as hypotheses. It never names a clause's simplified core (`<clause>.core_simplified`
  or its `_eq`: it does not exist when the library is built) and never calls `unveil_named` (which
  only takes a VC goal apart). The VC proof calls `unveil_named` and instantiates the lemma with the
  `h_<clause>` hypotheses it gives.
- A step that deletes or changes something (`delete_field`, `modify_action`, `abstract_type`) can
  only use couplings provable on the version it starts from. Do not delete a field whose coupling
  needs the safety property for preservation.
