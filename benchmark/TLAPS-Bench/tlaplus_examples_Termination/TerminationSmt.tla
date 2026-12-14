---- MODULE TerminationSmt ----
EXTENDS Termination_proofDefs
PortStateTypes ==
  /\ s \in [P \X P -> Int]
  /\ r \in [P \X P -> Int]
  /\ ds \in [P \X P -> Int]
  /\ dr \in [P \X P -> Int]
  /\ visited \subseteq P
  /\ terminated \in BOOLEAN
====
