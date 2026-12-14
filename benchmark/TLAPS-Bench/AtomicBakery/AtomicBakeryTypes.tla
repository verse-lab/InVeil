---- MODULE AtomicBakeryTypes ----
EXTENDS AtomicBakeryDefs
TypeOK ==
  /\ num \in [P -> Nat]
  /\ flag \in [P -> BOOLEAN]
  /\ pc \in [P -> {"p1", "p2", "p3", "p4", "p5", "p6", "cs", "p7"}]
  /\ unread \in [P -> SUBSET P]
  /\ max \in [P -> Nat]
  /\ nxt \in [P -> P]
====
