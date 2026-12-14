<!-- diagnosis -->
1. Read `chain/work/structure.md` when available. Inspect the actions, field writes and invariant reads to identify hard goals.
2. Write at least three supporting clauses over the target’s fields in `chain/work/draft-invariants.lean`. Keep this draft current as you rewrite. With only a few supporting clauses, most open goals are missing clauses. Judge a representation difficulty only from goals that stay open after the clauses they need are added.
3. Use [When and how to abstract](#when-and-how-to-abstract) to decide whether a rewrite pays. For each costly group that stays open, say what makes the solver fail on it and whether a technique removes it. Take the step when you can name the difficulty, how the step removes it and which goals it should make decidable or simpler, and write that in the notes first. If no group has such an account, call `chain_ready` on version 0 and go to the proof.

<!-- handoff -->
4. Before `chain_ready`, check the draft invariant on the head, with the clauses you expect the proof to need. If a group of goals that will need hand proofs shares one difficulty that a step could remove, take the step now: after the hand-off the step tools refuse. Then record the difficulty list: each costly group, whether a step removed it, and why any remaining difficulty stays. Leave time to prove the head’s invariant and certify it.

<!-- draft-files -->
| `chain/work/draft-invariants.lean` | you | At hand-off its surviving clauses start the head's clause file. |

<!-- ghost-witness -->
- **Witness variables** pay when the same existential defeats the solver across many actions or
  clauses and a short lemma cannot close those goals. Record a suitable witness when an action
  has it, then check that the solver can prove the body with that witness.
  See [When a ghost pays](#when-a-ghost-pays).

<!-- ghost-goals -->
Name the goals that the new ghost should simplify. Write its clauses in the draft, including those that maintain it (tying it to fields that stay), and check that they are ground or free of alternating quantifiers. After adding the ghost and proving its coupling, check the draft clauses over the ghost on the current head before rewriting any reader. If the solver leaves the intended clauses open, revise and recheck them or undo the ghost. Weigh any open maintenance goals on each action against the savings. After rewriting the readers, undo the rewrite if the targeted goals are still just as hard.

<!-- snapshot -->


<!-- existential -->
Use a ghost witness when an existential causes failures across many goals and a short lemma would not close them ([When a ghost pays](#when-a-ghost-pays)).

<!-- build-complete -->
- Every costly group you identified is either removed or kept with a reason in your notes. A group of goals that short hand proofs can close is a reason to keep it.

<!-- certificate -->
  The gate gives valid hand proofs precedence and replays a current SMT entry for other goals. Derived goals use their derivation and source proofs.
