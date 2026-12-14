InVeilFiniteSets == INSTANCE FiniteSets
InVeilCardinality(S) == InVeilFiniteSets!Cardinality(S)

\* Every subset of the configured finite Value set is finite.
InVeilInv == chosen \subseteq Value /\ InVeilCardinality(chosen) <= 1
