---
name: veil-tla-invariant-import
description: Translate a given TLA+ inductive invariant into clauses over an existing validated Veil model for a proof-only run.
---

Read the package model and PORTING_NOTES.md. Trace each conjunct through the package's encoding, preserving guards, parameter regimes and quantifier scope. Preserve the formula without strengthening or weakening it.

Split every conjunct into clauses as small as possible. Write it as guards, quantifiers and implications over a conjunction, `R → ∀ x, G → (P₁ ∧ … ∧ Pₙ)`, with the conjunctions inside the helper definitions it uses unfolded, and emit one clause `R → ∀ x, G → Pᵢ` for each `Pᵢ`; repeat inside each `Pᵢ`. Split `A ↔ B` into its two implications. Never split a disjunction, and keep a disjunctive premise (such as a set of program counters) whole. Name each clause after its source conjunct with a suffix. Translate each source conjunct whole as well, and prove in Lean that it is equivalent to the conjunction of its clauses, with the model's symbols as variables (`grind` usually closes these); a dropped guard or a misread parenthesis fails there. Drop a conjunct only when the Veil sort guarantees it, such as total function typing, enum membership or sequence typing. Check the actual sort, especially for naturals encoded as integers.

Translate helper operators into definitions or state-reading ghost relations with the same meaning. Reuse the model's theory function and law for each CHOOSE. Stop and identify the missing choice if the model does not fix it. Report any encoding mismatch that prevents a faithful import.

Use the model's instances of TLA.FinSet for sets, TLA.TSeq for sequences, TLA.FinMap for finite functions with changing domains, Bags for bags and Order for orders. Cardinality uses FinSet.card. Use TSeq.len and TSeq.nth with one-based indices. Translate a universal range over 1..Len(s) as ∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → … . Use sorts or membership guards for constant-set ranges. Avoid TSet instantiations and List-valued state or clauses. Use laws from the model's assumptions or establish them through prove_on_instantiation. Consult the [deployed TLA vocabulary and laws](../veil-invariant-direct/TLA-LAWS.md).

Elaborate the clauses against the model. Run #model_check on its finite instance with the imported clauses as invariants. Investigate every reachable violation as a translation or model mismatch. Supply a review table with one row per source conjunct, its clause names and encoding steps, or “dropped: free by sort X”. Have the reviewer compare the table against the source before a proof run. Record translation cost separately.

The [worked example](example/translation.md) maps a registry invariant to its checked clauses.
