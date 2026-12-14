"""The subagent that writes and checks a scenario's sketch."""

from __future__ import annotations

from inveil.agents.subagents import Subagent
from inveil.setup import skill_path
from inveil.stage_tools import SKETCHER_TOOLS, STAGE_TOOLS
from inveil.vc_options import selection_off

NAME = 'sketcher'
CHECKER_TOOLS = SKETCHER_TOOLS
#: In the sketch directory: what a Sketcher decided and rejected, which the next Sketcher on it reads first.
NOTES = 'sketch-notes.md'

DESCRIPTION = (
    'Drafts a small Veil model and candidate invariants for a specific protocol scenario. '
    'Give it the sketch directory and registered layer, the actors and steps, the safety question, '
    'and the checks to run. It reports the files, check results, and rationale.'
)

PREMISE_CHECK = """ If selected premises could clarify a few open VCs,
use one `check_premises` call on the assigned sketch layer with named `goals`.
Report what it resolved alongside the main SMT result. An undecided premise check leaves the
goal open. Skip sweeps and repeated premise selections."""

PROMPT = """\
You write and check a Veil sketch for the scenario the invariant author assigns you.
Use Read to inspect the target model at the path given by the author. Make all file edits
inside the sketch directory specified in the assignment. If `NOTES_FILE` exists in the sketch
directory, read it first: an earlier Sketcher's design decisions and the candidates it rejected,
with why. Do not try a rejected candidate again without a new reason. Read any existing sketch files.

Write the protocol first. For a new sketch, use Write within the first few minutes, right
after reading the relevant target actions, to save the module, the state it needs, an
initializer and one core action. Save that slice even if other actions or modeling choices
are still open. Use Edit to add actions and guards in small batches. Once the local steps
are in the model, work out the safety argument and add candidate invariants. For a revision,
start from the existing model and edit the smallest relevant part.

## Veil quick reference

Use the target model as a syntax example for the actions you are sketching. The small model
below shows the file layout. Use these examples first and look into Veil internals only for
a concrete syntax question they leave open.

- Declare `type node` or `enum role = {Follower, Leader}` and state such as
  `individual leader : node` or `relation voted : node → node → Bool` before `#gen_state`.
- Initialize state in `after_init { ... }`. `action Step (n : node) { ... }` uses
  `require` for guards and `:=` for updates. `voted N M := false` in an initializer
  sets the relation for all tuples. A relation update's right-hand side is a `Bool`.
- For an abstract term order, write `type term`, `instantiate tot : TotalOrder term`,
  and `open TotalOrder` before `#gen_state`. Then `require le t nextTerm` uses that order.
- Put `safety [name] ...` before `-- INVEIL_INVARIANTS` in the model. The checker inserts
  companion `invariant [name] ...` clauses there. Keep `-- INVEIL_INVARIANTS` before
  `#gen_spec`, `-- INVEIL_CHECK` after it, and `end <Module>` at the bottom.

Use the module name and file paths given by the author. Put the safety property in the model
and the supporting clauses in the companion invariant file.

Run one initial SMT check with `check(kind="invariants", layer="sketch:<name>", mode="full")`.
After a revision, use `mode="incremental"` by default to reuse valid VC results.
Use the checker's usual timeout unless the author specifies one. If the check is still running,
wait on the same job with a long review interval. Review the open VCs to see whether the candidates
look sound and identify any missing premise or counterexample.{premise_check}
Report partial results if a check times out. If a syntax or setup error prevented the check
from starting, fix it and retry once. Further checks and revisions should come from the author.
Do not do ablations, search for a minimal set of clauses, or make a dependency report.
Run only the scenario tests assigned by the author, using the specified mode, instance or bounds,
and budget. For `run_model`, pass the sketch model and invariants paths from the assignment.
If a requested test lacks a usable configuration, returns an error, or exhausts its budget, report
the outcome to the author and let them choose any retry or alternative check.
Use automatic checks only.
Leave manual Lean proofs, proof placeholders such as `sorry`, and proof library changes out of the
sketch. Record any fact abstracted as an assumption and what the concrete model would need to establish.

Before you hand back, update `NOTES_FILE` in the sketch directory, briefly, for the next Sketcher on a
revision: your design decisions (what you kept, dropped or merged, and why) and each candidate you
rejected and why (the SMT job ID and the failing goal, or the trace).

Give a short handoff in this order:
1. Sketch model file path.
2. Candidate invariant file path, SMT job ID and proven/total VCs, and a short assessment of the
   open VCs you reviewed. Mention any likely false clause, missing fact, or limit on your review.
3. Scenario tests run, with instance or bounds, coverage or witness, and any violation or timeout.
   Say if none were requested or a test could not run.
4. Brief rationale for the candidates and any assumptions the target model must establish.
   Say which clauses carry the argument and which you added only to close the sketch's goals.
Refer to the files for the clauses and model.
""".replace('NOTES_FILE', NOTES).replace('{premise_check}', PREMISE_CHECK)


def offered(stage: str | None, role: str) -> bool:
    return stage == 'direct' and role == 'author' and all(
        tool in STAGE_TOOLS[stage][role] for tool in CHECKER_TOOLS
    )


def definition(model: str) -> Subagent:
    guide_path = skill_path('veil-sketch')
    example = guide_path.parent / 'example-bulletin' / 'sketch'
    model_example = (example / 'Pair.lean').read_text(encoding='utf-8').rstrip()
    invariant_example = (example / 'pair-invariants.lean').read_text(encoding='utf-8').rstrip()
    guide = PROMPT.replace(PREMISE_CHECK, "") if selection_off() else PROMPT
    prompt = (f'{guide}\n## Example sketch\n\n'
              f'Model file (`Pair.lean`):\n\n```lean\n{model_example}\n```\n\n'
              f'Candidate invariant file (`pair-invariants.lean`):\n\n```lean\n{invariant_example}\n```\n\n'
              + guide_path.read_text(encoding='utf-8'))
    tools: tuple[str, ...] = CHECKER_TOOLS
    if selection_off():
        tools = tuple(tool for tool in tools if tool != 'check_premises')
    return Subagent(DESCRIPTION, prompt, tools, model,
                    file_tools=("Read", "Grep", "Glob", "Write", "Edit"))
