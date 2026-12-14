---
name: veil-theorem-goal
description: Prove a concrete.theorem_goal over the module theory using the module assumptions.
---

Read the named `theorem_goal` in the concrete model. For a goal named `G`,
Lean generates `G.ProofObligation`. Unfold that definition, then introduce the theory parameters, theory
and assembled assumptions. Unfold `G.Predicate` to see the conclusion.
Explicit quantifiers over states range over arbitrary states.

Put a Lean tactic body under the goal name in the JSON file named in the
stage prompt. Call `check_theorem_goal` with `goal` while editing. Use
`trace_state` to inspect the hypotheses. The driver replays all bodies on
the protected model and audits their axioms.

[Example model with a required assumption](example/Configured.lean)

If a declared safety property is false, call `refute_target(proof=...)` with
Lean tactics proving the negation of the original model's reachable-state
safety statement. For a false `concrete.theorem_goal`, pass its name as
`goal` and refute its registered `ProofObligation`, including the model
assumptions. Use local `let` definitions and `have` lemmas inside the tactic
body. The checker audits the resulting theorem and ends the run on `disproved`.
