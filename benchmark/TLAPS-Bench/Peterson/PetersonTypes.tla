------------------------------ MODULE PetersonTypes ------------------------------
EXTENDS PetersonDefs

TypeOK ==
  /\ flag \in [ProcSet -> BOOLEAN]
  /\ turn \in ProcSet
  /\ pc \in [ProcSet -> {"a0", "a1", "a2", "a3a", "a3b", "cs", "a4"}]
=============================================================================
