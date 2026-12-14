<!-- restore -->
The driver runs `restore_certificate(level=k)` on the seeded clauses. It checks the current layer incrementally and retries earlier hand proofs and their lemmas against this model. Read `carry.json` for outcomes. Call the tool again after updating the clause map.

<!-- resourceout -->
For a goal that reaches RESOURCEOUT, give the prover the case split, job and failure IDs, and your clause map. The next section explains how to write proofs a later level can restore.
