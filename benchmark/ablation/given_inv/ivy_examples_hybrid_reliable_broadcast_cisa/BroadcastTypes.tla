---- MODULE BroadcastTypes ----
EXTENDS ivy_examples_hybrid_reliable_broadcast_cisaDefs

TypeOK ==
  /\ accept \in [Node -> BOOLEAN]
  /\ sentMsg \in [Node -> [Node -> BOOLEAN]]
  /\ rcvMsg \in [Node -> [Node -> BOOLEAN]]
====
