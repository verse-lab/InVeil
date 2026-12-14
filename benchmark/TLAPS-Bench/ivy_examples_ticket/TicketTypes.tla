---- MODULE TicketTypes ----
EXTENDS ivy_examples_ticketDefs

TypeOK ==
  /\ pc \in [Thread -> {"Idle", "Waiting", "Critical"}]
  /\ service \in Nat
  /\ next_ticket \in Nat
  /\ m \in [Thread -> Nat]
====
