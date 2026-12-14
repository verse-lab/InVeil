<!-- open-goals -->
For an implied goal that remains open, give the prover the argument and the job and failure IDs. See “Delegating hand proofs” below.

<!-- certificate-title -->
## The certificate

<!-- certificate-entries -->
The certificate records the goals proved on this layer. Use `certificate(layer="baseline")` to inspect coverage and entries invalidated by edits. Valid hand proofs take precedence. Derived goals use their derivation and source proofs.

<!-- replay-failure -->
The full check replays each current entry using its recorded solver settings and replay budget, or its hand proof. Uncovered goals run at the normal limits. An entry that fails replay is listed under `entry_failures`. Run the incremental check again or give the goal to a prover. Report a suspected tool failure with `report_tool_problem`.

<!-- clause-edits -->
An SMT entry proved from the whole invariant requires the same clauses, in the same order, with the same texts. After adding a clause, check the affected preservation goals again.

<!-- incremental -->
- Add clauses in small batches and use incremental checks. To retry an unchanged unknown, set `mode="incremental", rerun_unknown=true`.

<!-- delegation -->
Use `check(action=...)` to diagnose a failing action. Once the argument for an open goal is understood, the assigned prover uses the following steps. An author working without a prover uses the same steps.

<!-- derivation -->

<!-- heavy-jobs -->
Run one heavy job at a time: a check of any kind or its `continue_check`, a model run or search. Light calls can be sent together: independent `beam_probe` candidates, `try_proof` on different goals (or one call with up to 32 `attempts`), and file reads go in one turn. The checker may queue them, which costs wall time, not turns.
