---- MODULE DisruptorStateTypes ----
EXTENDS Disruptor_SPMCDefs

ASSUME NullOutsideValues == NULL \notin Int

StateShape ==
  /\ Buffer!TypeOk
  /\ read \in [Readers -> Int]
  /\ consumed \in [Readers -> Seq(Int \cup {NULL})]
  /\ pc \in [Writers \union Readers -> {Access, Advance}]
  /\ published \in Int
====
