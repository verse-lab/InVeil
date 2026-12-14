---- MODULE SimpleRegularSmt ----
EXTENDS SimpleRegular_proofDefs, Integers

PortStateTypes ==
  /\ x \in [ProcSet -> SUBSET Int]
  /\ y \in [ProcSet -> Int]
  /\ pc \in [ProcSet -> {"a1", "a2", "b", "Done"}]
====
