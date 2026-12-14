# Closing a residual by hand

How to close a pending step's open leaves yourself (`chain_residuals`, `check_step_leaf`, `submit_step_proof`), how `chain_prepare` builds a leaf's context (also in a coupling set's goal file), and frame residuals. When a step is worth taking at all is in [SKILL.md](SKILL.md).

## Before you prove residuals

A residual is a leaf the tactics could not close ([How leaves close](STEPS.md#how-leaves-close)). It
is the expensive part of a step: each one needs a prover's or your own hand proof. First ask why it
is open:
- **Many residuals across actions** usually mean the step is too large or lacks a coupling. Undo it
  and split it by action, or prove the missing fact as a coupling and cite it in `coupled_by`, so
  that the tactics close the leaves again.
- **Residuals that need an `∃` witness** or a chain of facts about several fields often mean the
  representation is not the one the step needs: see the coupling's shape in
  [COUPLING.md](COUPLING.md#what-a-coupling-is-for).
- **A residual at an action that writes nothing the leaf reads** is a gap in the tactics, not a
  proof to write ([Frames](#frames)).

Prove residuals by hand, or give them to a prover, when there are few of them and the step itself is
the one you want.

## Closing a residual by hand

Open the goal file returned for the pending step under `chain/work/residuals/`.
`chain_residuals(version, leaf)` returns a digest and points to that same file. Each entry shows the
prepared Lean context, what the leaf needs to prove, and the closers' answers. The shared context
header lists declarations present in every displayed leaf. Read it together with the leaf's own
hypotheses and target. Uncomment the `#chain_prove` block and start with `chain_prepare`. Put shared
helpers at the top of the file. They elaborate in the version's step namespace.

Use `check_step_leaf(version, leaf, proof=...)` to check and save a tactic in the shared goal file.
A closing reply gives `saved=true`, the `goal_file` path and a bounded `proof_block` preview.
For a draft prefix, use `inspect=true` to see its remaining Lean goals.
The author and its subagents share these saved proofs. When `unattached_leaf_count` reaches
zero, the subagent that finishes can call `submit_step_proof(version)` directly and tell the author
the verdict. The tool replays the saved step and map. With `new_name` it carries the proofs
over to the renamed step. Diagnostics refresh on failure and the proofs stay in the file.
The head moves only after Lean checks the entire step and its axiom audit passes.

A tactic that runs out of heartbeats is not caught by `try` (Lean's `try` catches errors, not
resource limits): the leaf fails at that point. Avoid a bare `simp_all` over all of a leaf's
hypotheses (it rewrites with every law). Name the facts you need (`simp only [h₁, h₂]`). Before a
tactic that uses all hypotheses, use `chain_clear h₁ h₂` to clear unwanted ones. It skips names already removed by pruning.

If elaboration gets stuck on an argument the goal determines (an entry, an instance), pass it
explicitly.

Assignments in an action run in order: a later assignment that reads a field updated earlier sees
the new value. To make a ghost copy of a field's new value, write `ghost := field` after the
field's update; repeating the update's expression applies it twice. The symptom is a
`ghost = field` coupling that fails at exactly that action.

`chain_prepare` unfolds the step's definitions and uses the first solver query's premises. It
follows shared local symbols for two rounds and keeps facts about the target's own named
constants. For example, a target about `x` keeps `hxy : x = y` and then `hyz : y = z`.
Use `chain_prepare keep [law, hguard0]` to keep specific locals through pruning. Use
`chain_prepare transitive` to follow longer chains of symbols and keep facts without local symbols.
The forms combine as `chain_prepare transitive keep [law]`. The goal file reports
how many hypotheses the first query dropped. If that query fails, SMT uses its remaining time
for one retry with the unpruned premises. When a solver reaches its limit without finding a
countermodel, the report records that the retry was skipped.

Theory symbols and state fields use their model names, with suffixes for clashes. Source guards,
pick conditions and branches use names such as `hguard0`, `hpick0` and `hcond0`. The context names
assumption laws and coupling hypotheses after their clauses. A split conjunction gets indexed
parts. To work in the unpruned context with those same field and hypothesis names, omit
`chain_prepare`. Definitions and projections in that context can still be folded.


## Frames

A residual at an action that writes none of the fields its clause reads (directly or through a
definition) is a frame the closers missed, not a logical problem. Check that the action really
does not write them. If it does not, do not re-encode the model or prove the leaf by hand: report
it with `report_tool_problem`. Many such residuals at once usually mean one gap in the closers.
