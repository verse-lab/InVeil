---- MODULE MC_trace ----
\* A scripted behavior of upstream MC_safety (verbatim Tenderbake.tla, MC_safety.tla, Hash.java).
\* Step s fires at pc = s - 1 and is one disjunct of Next, as written, for one process, conjoined
\* with a pin on which event it handles or which phase it moves to. Every step is therefore a
\* Next step, and the behavior is a behavior of MC_safety's Spec.
EXTENDS MC_safety
VARIABLE pc
TVars == <<vars, pc>>

\* the event p handles in this step is a NewMessage of type T from q
Handles(p, T, q) == \E ev \in events[p] :
    /\ ev.kind = "NewMessage" /\ ev.data.type = T /\ ev.data.from = q
    /\ events'[p] = events[p] \ {ev}

TInit == Init /\ pc = 0

Step(s) ==
    CASE s = 1 -> Propose(2)
      [] s \in 2..4 -> LET p == s \* 2,3,4
                       IN Propose_handle(p) /\ Handles(p, "Propose", 2) /\ phase'[p] = "PE"
      [] s \in 5..7 -> Preendorse(s - 3)
      [] s \in 8..16 -> LET p == 2 + (s - 8) \div 3
                            q == 2 + ((s - 8) % 3)
                        IN Preendorse_handle(p) /\ Handles(p, "Preendorse", q)
                           /\ phase'[p] = IF q = 4 THEN "E" ELSE "PE_"
      [] s \in 17..19 -> Endorse(s - 15)
      [] s = 20 -> ObserveP_handle(1) /\ Handles(1, "Propose", 2)
      [] s \in 21..23 -> ObserveP_handle(1) /\ Handles(1, "Endorse", s - 19)
      [] s = 24 -> ObserveP_PE(1)
      [] s = 25 -> ObservePE_E(1)
      [] s = 26 -> ObserveE_advance(1)

TNext == pc < 26 /\ Step(pc + 1) /\ pc' = pc + 1

NotDone == pc < 26
====
