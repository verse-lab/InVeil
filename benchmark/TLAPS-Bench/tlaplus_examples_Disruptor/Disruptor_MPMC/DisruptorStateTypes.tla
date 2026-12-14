---- MODULE DisruptorStateTypes ----
EXTENDS Disruptor_MPMCDefs

ASSUME NullOutsideValues == NULL \notin Int

StateShape ==
  /\ Buffer!TypeOk
  /\ read \in [Readers -> Int]
  /\ consumed \in [Readers -> Seq(Int \cup {NULL})]
  /\ pc \in [Writers \union Readers -> {Access, Advance}]
  /\ next_sequence \in Int
  /\ claimed_sequence \in [Writers -> Int]
  /\ published \in [0..Buffer!LastIndex -> BOOLEAN]
====
