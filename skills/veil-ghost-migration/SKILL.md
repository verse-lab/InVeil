---
name: veil-ghost-migration
description: Carry an inductive invariant from one level of a ghost refinement chain to the next and close the level's goals. For the migration stage of `--pipeline ghost`.
---

# Migrating a level

A ghost refinement run builds the proof on a chain of models, levels 0..n, in
`levels/<k>/` of the package; `../veil-ghost-refinement/SKILL.md` describes the
chain and the files of a level. A level's model is written by the model stage.
You carry the clauses of the level before over to it and close its goals. At
level 0 there is nothing to carry: find the invariant from scratch.

For Veil clauses, `derive`, checks, open goals and hand proofs, read these
sections of `../veil-invariant-direct/SKILL.md`: `## The loop`, `## Reading a
CTI`, `## Open obligations: classify, then close`, `## Writing clauses`, and
`## Goal-driven checking and manual proofs` with its subsections (joint proofs,
`derive`). Its other sections are about the direct stage's own run and
outputs. The provers read `PROOFS.md` themselves. This guide says only what is
different here.

You see two levels: the one before and this one. Do not read other levels, or
the original model on an abstract level.

## Clauses

Above level 0 the level's clause file starts as a copy of the level before,
except for a `derive` that names something this level does not have: it is
dropped, or follows the safety property to its new name when the formula is the
same (`carry.json`'s `seeded` says which).
Change it as the argument needs: keep a clause, rewrite it, split it, drop it,
add new ones for the new state. Nothing has to be accounted for. A clause of
the level before that has the same name here is the same clause; one that is
not here is gone.

When you rename or split a clause, say so in `mapping.json`, so that
`restore_certificate` can carry the level before's entries over through it:

```json
"clauses": {"unique_vote": ["unique_vote_inbox"], "decided_safe": ["decided_a", "decided_b", "decided_c"]}
```

(`unique_vote` became `unique_vote_inbox`; `decided_safe` was split into three.)
The map is a help, never a requirement: leaving it out is not an error, and a
map that cannot be read only gets a warning from `check_level`.

If you still want a replaced clause A as a fact, for example because hand
proofs use it as a premise, you may keep A and add `derive [A] from [A1, A2]`:
A's own goals are then the derivation's, and `unveil_named [A]` still gives
`h_A`. That is your choice, not something the map asks for.

## Goals and provers

Check the level's layer through the `veil_checker` tools. Every level, abstract
ones too, takes hand proofs and lemmas and has a `certificate`.

<!-- premise-selection: restore -->
**Restoring the level before's certificate.** Before your session the driver
called `restore_certificate(level=k)` once, with the clauses as they were
seeded. It takes each entry of the level before's certificate (a goal proven
from picked premises, or a hand proof) and tries it again on this level, under
this level's model: the same goal of each action that refines the earlier one
(`carry.json`'s action map), solver entries with `check_premises`, proofs with
`try_proof`, after adding to this level's lemma library the earlier lemma
modules those proofs use (compiled again here). `carry.json`'s `restored_by_driver` says what each entry gave: restored,
failed (and why), or no counterpart here (an action nothing refines, a clause
that is gone). Nothing is taken from the level before without running again.

Call `restore_certificate(level=k)` yourself after you rename or split clauses
and record it in the map: each earlier entry is then tried through your map
(a premise E split into F, G, H is tried as F, G, H). An attempt that already
failed with the same model, clause texts and premises (or proof) is not run
again, so calling it after each round of edits costs only the new attempts.
<!-- /premise-selection -->

Give each action whose goals are still open to a prover subagent of its own,
and use `export_goal(…, joint=true)` when several need hand proofs. Tell the
prover which situation it is in, from `carry.json`:

- **the earlier proof was tried here and failed** (`restored_by_driver`, or your own call's entry in
  `restored_by_agent`, with why): give
  the earlier proof's file and the failure;
- **the action only gained assignments or guards** (`actions.<name>.change` is
  "added assignments and guards", or "same branches, other edits"): give the
  earlier proof and the action's diff between the two levels, and ask it to
  edit the earlier proof;
- **the action's structure changed** ("structure changed", the default when
  unsure, or a new action): give the earlier proof as a reference and the diff,
  and ask it to write the proof anew, carrying each case's argument over.

`change` is a cheap textual comparison, a hint only: read the diff yourself
when it matters.

<!-- premise-selection: resourceout -->
A goal whose attempt from every clause and whose attempts from narrower
premises (the check's own premise ladder; `smt_results(detail=true)` shows them) all ended
in RESOURCEOUT will not close with another `check_premises`: hand it to a
prover with the case split written down instead. Always pass the job and failure ids of the action's open
goals, and your clause map if you wrote one. The provers of this stage know how
to write proofs that the next level can restore (next section).
<!-- /premise-selection -->

## Writing proofs that survive the next level

Every level is proven completely before the next one starts, abstract levels
included: no goal is left for a later level. So a hand proof written here is
paid for again at every later level unless it carries over. A level's hand
proofs are carried by `restore_certificate`: the same proof text, tried on the
next level's goal, with the lemma modules it uses. Write them in the style
below, with most of the reasoning in lemmas; how a proof is organised decides
whether it carries over, or whether the next level pays for it again.

- **Put the core reasoning where it does not change between levels:**
  state-only lemmas (facts about the ghost and abstract fields, pure `Nat`,
  `Int` or sequence facts) in the lemma library (`add_lemma`), and `derive`
  goals. These carry over word for word; an action's text does not.
- **Keep each action's proof thin:** unfold the action and feed the facts of
  its post-state to those lemmas. When the action changes at the next level,
  only this thin part changes, and the solver often closes it then.
- **In a joint proof, state once what several goals share:** prove the shared
  post-state facts in one place (the first case, or a lemma), and have the
  other cases use them, so that a migration repairs one place.
- **Name everything the proof uses.** `unveil_named [A, B]` binds the proof to
  A and B only (`h_A`, `h_B`): it stays valid when other clauses change, and
  `restore_certificate` compares only those. Never rely on generated names
  (`h_1`, `case refine_1`) or on how many branches a case split makes.
- **Reuse library lemmas before adding new ones.** If `design.md` says an
  action changes again at a later level, keep its own proof minimal.
- **An earlier proof of the same action, when given:** edit it when the
  action's branch structure is unchanged (it only gained assignments or
  guards); when the structure changed, write the proof anew, carrying each
  case's argument over.

## Ending

Call `check_level(level=k)` before ending: it shows what the driver will
refuse, and warnings about what the guide asks. Then:

- **an abstract level:** end your turn once a whole check of the level's
  layer (`check` with kind=invariants and the level's layer, no action) holds;
- **the last level, the original with ghost fields** (`kind: ghost`): submit
  the model with `submit_ghost_protocol`, and end your turn once every goal has
  an entry (`certificate` says complete); the driver runs the full check;
- **level 0 as the original model itself** (`kind: original`, a chain of one
  level): there is no ghost model and nothing to submit. Work on layer
  `baseline`, and end your turn once its `certificate` says complete; the
  driver's baseline check is the end of the run.

The level's model, `design.md` and `model-notes.md` are the model stage's:
you may read them, not change them (a change is put back when your turn
ends). If the level's model is wrong (a clause of the level before fails on a
trace the model should not allow, an action cannot refine the one it maps to,
a field cannot be classified, a ghost update is missing), write
`model-problem.md`: what to change, why, and the evidence (job ids, failure
ids, a `run_model` trace). Record what you tried in `inference-notes.md`, then
end your turn: the stage ends there, and a new model session at this level
starts from your report.
