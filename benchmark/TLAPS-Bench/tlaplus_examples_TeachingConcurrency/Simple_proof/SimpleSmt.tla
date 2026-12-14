---- MODULE SimpleSmt ----
EXTENDS Simple_proofDefs, Integers

PortStateTypes ==
  /\ x \in [ProcSet -> Int]
  /\ y \in [ProcSet -> Int]
  /\ pc \in [ProcSet -> {"a", "b", "Done"}]
====
