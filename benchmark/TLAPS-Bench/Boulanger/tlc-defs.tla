CONSTANT MaxTicket

\* Bound the initial maxima and the arbitrary ticket writes.
TicketValues == 0..MaxTicket

\* An increment can leave the ticket domain even with bounded choices.
FiniteNext == Next /\ \A i \in Procs : num'[i] \in TicketValues
