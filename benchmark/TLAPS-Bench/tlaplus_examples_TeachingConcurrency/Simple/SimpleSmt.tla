---- MODULE SimpleSmt ----
EXTENDS SimpleDefs, Integers

PortStateTypes ==
  /\ x \in [ProcSet -> Int]
  /\ y \in [ProcSet -> Int]
  /\ pc \in [ProcSet -> {"a", "b", "Done"}]
====
