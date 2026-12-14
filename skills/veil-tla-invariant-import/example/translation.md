[Registry.tla](Registry.tla) records each Boolean key at most once. Its journal
can have up to two entries. [Registry.lean](Registry.lean) defines the helper
`seen` by expanding the source range `1..2`. Its existing theory function
`position` returns the unique matching position for a key that occurs in the
journal. It checks position 1 first and uses position 2 otherwise.

| TLA+ conjunct | Veil clause | Encoding |
|---|---|---|
| registered ⊆ BOOLEAN | Dropped | Free by the element sort Bool of the FinSet |
| journal ∈ Seq(BOOLEAN) | Dropped | Free by the element sort Bool of the TSeq |
| lastPosition ∈ Nat | last_position_natural | Retain nonnegativity because lastPosition has sort Int |
| Every registered key is seen | registered_seen | Use FinSet.mem and the model's seen definition |
| The chosen position is in the journal domain | chosen_position_lo, chosen_position_hi | Use the model's position function; one clause per bound, 1 and TSeq.len |

The e2e test splices [the translated clauses](clauses.lean) into the model and
runs [the finite profile](Check.lean). The profile interprets the abstract
carriers through the standard FinSet and TSeq instances. The checker explores
the empty state, each one-entry journal, and both orders of the two-entry journal.
