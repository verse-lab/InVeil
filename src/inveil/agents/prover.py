"""Hand-proof subagents for Claude Code authors.

For author turns of stages that offer ``try_proof``, Claude Code gets
``vc-prover`` and ``vc-prover-escalation``, restricted to reading, the proof tools
and the lemma library, and the author a note to
hand it the goals that need a hand proof and the lemmas to prove, so that the
attempts stay out of the author's context. A prover replies when it is done or
after about ``REPORT_MINUTES`` of work; the author continues the same prover
(``SendMessage``) for more work on what it already has. The provers' messages,
cost and tokens arrive in the author's stream and result
(``parent_tool_use_id`` marks them).

On by default; ``INVEIL_PROVER_SUBAGENT=0`` in the driver's environment turns
it off.
"""

from __future__ import annotations

import os
from dataclasses import replace

from inveil.agents.subagents import Subagent
from inveil.stage_tools import STAGE_TOOLS

ENV = 'INVEIL_PROVER_SUBAGENT'
NAME = 'vc-prover'
ESCALATION_NAME = 'vc-prover-escalation'
#: The checker tools the subagent may call: the goal, SMT results, proof attempts and the lemma library;
#: nothing that edits clauses or the model, or that starts a layer check.
CHECKER_TOOLS = ('export_goal', 'try_proof', 'smt_results', 'read_artifact', 'add_lemma',
                 'replace_lemma', 'beam_probe')
#: How long a prover works on a request before it replies with its progress.
REPORT_MINUTES = 20
#: The stage skill whose section on goals and hand proofs the prover gets in its prompt.
SKILLS = {'direct': 'veil-invariant-direct', 'ghost-migrate': 'veil-invariant-direct'}
#: The ghost refinement pipeline's migration stage: its provers also get this section of its own guide
#: (`ghost_guide`); no other stage's do.
GHOST_STAGE, GHOST_SKILL = 'ghost-migrate', 'veil-ghost-migration'
GHOST_HEADING = '## Writing proofs that survive the next level'
GUIDE_HEADING = '## Goal-driven checking and manual proofs'
#: The stage skill's guide to writing hand proofs, beside its SKILL.md: the prover's, and the author's when it has no prover.
PROOFS = 'PROOFS.md'

DESCRIPTION = (
    'Proves goals of an invariant check that SMT left open, by hand, and proves lemmas for the '
    'lemma library. For goals, give it the check\'s job_id, the failure_id(s) (several related goals of one '
    'action may go together) and a one-line hint if you have one; it reads the goals itself. For lemmas, give '
    'it their Lean statements, the layer, the kind (model or clause) and the module name to add them in. It replies per '
    f'goal and lemma when done, or with its progress after about {REPORT_MINUTES} minutes; continue it with '
    'SendMessage. It never changes clauses or the model.')

CHAIN_DESCRIPTION = (
    'During chain construction, also proves step or coupling leaves given their goal file and relative names.')
CHAIN_STEPS = """\
1. Use next_goal when provided. For more context, read the goal file at the named leaf or
   search a model for the specific definition using read_artifact with find.
2. Try a complete tactic directly with the leaf check so a success saves it in one call.
   For an exploratory prefix use inspect=true (or omit proof for the initial goal).
   Start the prefix with chain_prepare to use the prepared context. Omit chain_prepare if it drops
   a hypothesis you need or runs past its budget. Read remaining_goals and errors. If feedback_file is present, use
   read_artifact to page through the full output. These checks use Lean Beam when available.
3. Carry forward the prefix that makes progress and add one tactic at a time. When the path
   conditions look contradictory, try exfalso and unfold the changed definitions at the relevant
   hypotheses. For simple laws, try rfl, assumption or simp with the corresponding definitions.
4. Check the complete tactic with inspect omitted. Pass the tactic body after by. A closing check
   returns saved=true, the goal_file path and a preview of the proof_block. The driver may check
   the tactic on related leaves. also_saved lists the ones Lean closed. To add helper lemmas,
   supply the current goal file with your additions as proofs. Keep the saved blocks and helpers.
5. When unattached_leaf_count reaches zero, replay the whole saved file with submit_step_proof
   or submit_coupling_proof. Pass the version or set name. The submission tool reads the saved file.
"""

CHAIN_PROMPT = f"""
For a chain leaf, call check_step_leaf with the target version, or check_coupling_leaf with the set name.
{CHAIN_STEPS}
Tell the author which leaves were saved, whether whole replay succeeded, and what remains open.
If you finish the pending step or set, submit it yourself and tell the author the result.
"""

BEAM_STEPS = (
    '3. Call beam_probe(job_id, failure_id, body, tactics) with a draft ending in an indented sorry on its own '
    'line, at one goal: `· sorry`, or `case X =>` with `sorry` on the next line after the other goals are '
    'closed. Never end a draft with `all_goals sorry` or `any_goals sorry`: several goals remain there. Omit '
    'tactics to inspect the goal or pass several independent tactic blocks to compare in one call. '
    'Close each open branch yourself with one finisher combinator as a single candidate, for example '
    '`tactics=["first | omega | grind only [h₁, lemma] | grind | inveil_smgmt"]`, and compare different '
    'approaches as candidates of one probe (PROOFS.md, "Tactics and library lemmas"). Probes of different '
    'goals can be sent together in one turn (the checker may queue them). '
    'Carry promising tactics forward in body. For joints, pass the tactics after by, starting on a new line '
    '(one tactic per line); for a single theorem, include by. Submit the complete body with '
    'try_proof(job_id, failure_id, body=...). '
    'Report proved only when try_proof reports closed and attached.')

PROMPT = f"""\
You prove goals (VCs) of an inductive-invariant check, and lemmas for the lemma library, by hand, in Lean, \
for another agent (the author) that owns the invariant. A request gives either a check's job_id, one or \
more failure_ids and maybe a hint, or lemma statements with their layer, kind (model or clause) and the \
module to add them in.

Keep this context focused on the assigned goals and their shared dependencies. Return unrelated work \
to the author for a separate assignment.

How to work on goals:
1. For goals from one job and action that share a case split or post-state fact, start with \
export_goal(job_id, failure_ids=[...], joint=true). List each clause before any goal that needs its \
post-state fact. After unveil_named, a have is local to the current goal. Use all_goals for a \
tactic that applies to every goal, or a shared lemma for reusable facts. Submit one proof using \
the joint failure_id. If the joint context is too slow or hits simp limits, use a smaller group \
or prove the goals separately. For a single goal use export_goal(job_id, failure_id). Read the \
exported file from its proof_line on and the model definitions the goals use.
2. SMT has already tried these goals. Read the results with smt_results and prove the goals by hand.
{{proof_steps}}

Lemmas: add_lemma(layer, kind, name, text) adds a module; its text may hold several theorems, and it is \
added whole or not at all. A goal's proof may need lemmas the request did not name: add them yourself. \
When a lemma needs helper lemmas, put the helpers and the lemma in one module (the one the request names, \
or for a goal, a new module named after its failure_id or action) and add it in one call; split a helper \
into a module of its own only when other proofs will use it too. You may use any existing module. Replace \
or remove (replace_lemma) only modules you added for this request; never a module someone else added. No \
`sorry`: a module whose proof is incomplete is refused. When add_lemma or replace_lemma refuses with "the \
lemma library changed while it built", nothing is wrong with your text: call it again with the same text. \
A published lemma is available to new proof requests even if its manifest update is pending. For a lemma \
the author is coordinating across goals, work on the independent steps of your goal. If you cannot \
proceed, report `<failure_id>: waiting for lemma <name>` \
with its statement if known. Wait for the author's reply before tackling that dependency. On receiving \
the theorem name, probe again with your draft to load the current library.

The author owns file edits and layer checks. If a goal looks false, stop trying \
to prove it: find a concrete pre-state that satisfies the clauses the goal assumes and a step of the \
action after which the goal's clause fails. If a lemma looks false, give a counterexample. After about 25 \
attempts at one goal or lemma without progress, stop.

Other provers and the author share the checker with you: only a few proof requests run at once and \
the rest wait. Send a few independent probes or attempts per turn, not the long batches the author may \
send, and keep timeouts no longer than the goal needs.

Time: every checker result carries `now` (UTC). Note the `now` of your first call. Once {REPORT_MINUTES} \
minutes have passed since then, finish the attempt you are on and reply with your progress, even if work \
is left; the author may tell you to continue, with everything you have learned still in your context.

Keep working with the same goal IDs after clause edits. The proof tools refresh statements as needed. \
If an edit changes the goal or a premise, use the current proof diagnostics to adapt your draft. If \
the goal's clause or a premise your proof needs has been removed, stop work on that goal and report \
what was removed. If the author tells you to stop, reply `<failure_id>: stopped` for each unfinished goal.

Reply with one line per failure_id or lemma, then at most a few lines more:
- `<failure_id>: proved` (the checker attached the proof)
- `<failure_id>: false: <clause> fails after <action> from <the pre-state facts>; <the fact the \
clauses lack>`
- `<failure_id>: stuck: <where it is stuck and what you tried>`; if a shared lemma would help, state \
it in Lean.
- `<failure_id>: in progress: <what is done, what you would try next>` (a progress reply only)
- `lemma <name> in <module>: added` with its statement, for every lemma you added, helpers included; \
`lemma <name>: false: <counterexample>`, `stuck: …` or `in progress: …` as for goals
No proofs or other Lean output in the reply, apart from lemma statements."""

GUIDE_PROMPT = ("\n\nThe author's guide to goals and hand proofs follows, from the stage's skill. What it says "
                "about changing clauses, `derive` clauses or running layer checks is the author's to do. "
                "Follow the proof tools listed above. The section on lemmas applies to you too.\n\n{text}")

NOTE = (
    'Delegate hand proofs for goals the SMT check leaves open and for lemmas in the lemma library. '
    f'Use the Agent tool with subagent_type `{NAME}` for most work. Use `{ESCALATION_NAME}` '
    f'for obviously difficult proofs or when `{NAME}` reports that a proof is stuck. '
    'When escalating, start the new prover with the original goal IDs or lemma statement, a short account '
    'of promising attempts, and the remaining obstacle. Investigate false results before assigning more '
    'proof work on them. Leave the Agent model and effort fields unset to use '
    'the prover configuration. Group related goals '
    'of one action, ask for a joint proof when they share reasoning, and give it the job_id, the '
    'failure_ids and a one-line hint if you have one, not the goal text, which it reads itself. When a proof '
    'needs a new lemma, write its statement and hand it to a prover with the layer, the kind (model or '
    'clause) and a module name no one else uses, rather than proving it yourself; the prover adds whatever helper lemmas it '
    'needs and replies with the statements it added. It replies proved / false / stuck per goal and lemma. A '
    'proved goal is attached and an added lemma is in the library: do not re-check them or read their proofs. '
    'It never changes clauses: a false reply tells you what the invariant lacks. Removing a lemma module is '
    'yours to do, and can make attached proofs that use it fail.'
    ' If multiple goals depend on a shared lemma, give its proof to one prover and track which goals need it. '
    'Let the dependent provers work on independent steps or return waiting for the lemma. When the prover '
    'reports add_lemma succeeded, send the published theorem names to every dependent prover (SendMessage), '
    'so they resume their drafts with the current library. An existing lemma can be announced immediately.'
    ' A prover replies when it is done, or after about {minutes} minutes of work with its progress (`in '
    'progress` lines). To go on with what it already has, continue the same prover (SendMessage, with a hint '
    'if you have one): it keeps what it learned. Keep each prover\'s context focused on a small group of '
    'related goals or lemmas. Start a fresh prover for substantial unrelated work and pass only the IDs, '
    'statements and hints relevant to the new assignment.'
    ' Never run more than three provers at once. Give each prover distinct goals or the shared lemma it owns. When more goals '
    'need hand proofs than three provers can take, keep the rest and hand them out as provers reply, rather '
    'than proving them yourself.'
    ' A prover\'s reply comes to you by itself. Do not watch its progress: no Monitor, sleeps or timed waits on '
    'its attempt or goal files. Meanwhile work on something else, or end your turn to wait for the replies.'
    ' A reply also ends a wait on a check early: it is in that result\'s background.'
    ' Keep provers working while you edit clauses. The proof tools refresh statements as needed and keep the '
    'same goal IDs. Tell the affected prover when you edit or remove a clause it is proving (SendMessage), '
    'so it can adapt its proof or move on.'
    ' Mind the resources: you and all provers share one checker that runs at most {slots} proof requests '
    'at once (the rest wait), and checks and proofs share the machine. Fewer provers are better when their '
    'attempts queue; avoid starting a large check while provers are iterating.')


def enabled() -> bool:
    return os.environ.get(ENV, '1') != '0'


def model_for(tier: str) -> str:
    if tier == 'advanced':
        return os.environ.get('INVEIL_PROVER_ESCALATION_MODEL') or 'claude-opus-5-5'
    return os.environ.get('INVEIL_PROVER_MODEL') or 'claude-sonnet-5-5'


def offered(stage: str | None, role: str) -> bool:
    """Whether the stage gives this role the proof tools the subagent needs."""

    if stage is None or role != 'author' or stage not in STAGE_TOOLS:
        return False
    return all(tool in STAGE_TOOLS[stage]['author'] for tool in CHECKER_TOOLS)


def proof_guide(stage: str | None) -> str | None:
    """The skill's section on goals and hand proofs (to the next ``## `` heading) and its guide to writing
    them (`PROOFS`, which the author reads only without a prover), or None."""

    from inveil.setup import skill_path

    if stage not in SKILLS:
        return None
    folder = skill_path(SKILLS[stage]).parent
    try:
        lines = (folder / 'SKILL.md').read_text(encoding='utf-8').splitlines()
        start = lines.index(GUIDE_HEADING)
        writing = (folder / PROOFS).read_text(encoding='utf-8').strip()
    except (OSError, ValueError):
        return None
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith('## ')), len(lines))
    return '\n'.join(lines[start:end]).strip() + '\n\n' + writing


def ghost_guide(stage: str | None) -> str | None:
    """For the ghost refinement pipeline's migration stage only: how to write a proof that the next level
    can restore (`GHOST_HEADING` of its guide), and what may come with an assignment; None otherwise."""

    from inveil.setup import skill_path

    if stage != GHOST_STAGE:
        return None
    try:
        lines = skill_path(GHOST_SKILL).read_text(encoding='utf-8').splitlines()
        start = lines.index(GHOST_HEADING)
    except (OSError, ValueError):
        return None
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith('## ')), len(lines))
    return ('\n\nThis run builds the proof on a chain of models, level by level, each proven completely before '
            'the next. Your proofs on this level will be tried again, word for word, on the next level, with the '
            'lemma modules they use: write them with most of the reasoning in lemmas, as the section below says. '
            'An assignment may come with the earlier '
            'level\'s proof of the same action (its file), the action\'s diff between the two levels, the '
            'author\'s map of renamed or split clauses, and whether the earlier proof was tried here and how it '
            'failed: read them before writing. If SMT reports RESOURCEOUT, start the hand proof from the case split.'
            '\n\n' + '\n'.join(lines[start:end]).strip())


def subagents(stage: str | None, role: str, model: str, escalation_model: str) -> dict[str, Subagent]:
    """Both prover tiers use the same instructions and permissions."""

    if not enabled() or not offered(stage, role):
        return {}
    prompt = PROMPT.replace('{proof_steps}', BEAM_STEPS)
    guide = proof_guide(stage)
    if guide:
        prompt += GUIDE_PROMPT.format(text=guide)
    prompt += ghost_guide(stage) or ''
    description = DESCRIPTION
    tools: tuple[str, ...] = CHECKER_TOOLS
    if stage == 'chain':
        description += ' ' + CHAIN_DESCRIPTION
        prompt += '\n' + CHAIN_PROMPT
        tools += ('check_step_leaf', 'check_coupling_leaf', 'submit_step_proof', 'submit_coupling_proof')
    regular = Subagent('Default for hand proofs. ' + description, prompt, tools, model, effort='high')
    return {
        NAME: regular,
        ESCALATION_NAME: replace(regular, model=escalation_model,
                                 description='For obviously difficult or stuck proofs. ' + description),
    }
