# Proving a given invariant

Start from the supplied baseline clauses. Preserve every inductive clause and its formula.
Keep the model and manifest fixed. Use the checker's proof and lemma tools for attachments.

Prove each model safety goal from the fixed invariant with a single-state derive goal.
Temporal goals in `concrete.temporal` are proved as in a normal run, with the given clauses available through `hInv`.
Additional clauses need a checked derive from the supplied clauses, directly or transitively.
That includes a helper invariant the temporal proofs use through `hInv`: it goes in the baseline
clause file as a derived clause.
Use the normal baseline full check. Treat SMT counterexamples as leads. The SMT
encoding can abstract operators or omit hypotheses. Check whether each candidate
counterexample satisfies the original Lean premises and falsifies the conclusion.
For a confirmed failure of the original fixed clauses, write `given-counterexample.json`
in the package, with three nonempty strings named `action`, `clause`, and
`evidence`. Give enough detail to reconstruct the state and transition (or
initial state) and show which Lean premises hold and which conclusion fails.
Then end the turn. The run records this as an author-confirmed counterexample. For an artifact of SMT translation, prove the Lean goal by hand.
When several given clauses need hand proofs for one action, use `export_goal(…, joint=true)`.
Establish a shared post-state clause in the first case and use it in later cases.
See PROOFS.md for the proof tools.

Of [SKILL.md](SKILL.md), read only these sections: `## The loop`, `## Open obligations: classify,
then close`, `## The certificate, and component tags`, `## When to stop, and the run's time`,
`## Required artifacts`, `## Delegating hand proofs`, `## Goal-driven checking and manual proofs`
with its subsections (joint proofs, `derive`), `## If the model is wrong` and `## If a tool is
broken`. The sections on finding clauses (`## Reading a CTI`, `## Working a concrete model
directly`, `## Writing clauses`, `## When the loop does not converge`) are not needed: the
invariant is given. Where the sections you read say to add or strengthen a clause, this run may
add only clauses derived (a checked `derive`) from the given ones; an obligation that the given
clauses, and what follows from them, do not imply is a candidate counterexample, handled as above.

Open skill files with your file-reading tool, not a shell command such as `cat`: shell output is
cut off at about 30,000 characters.
