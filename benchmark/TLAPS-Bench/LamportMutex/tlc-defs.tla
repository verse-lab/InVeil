\* The executable clock carrier contains exactly 0..maxClock.
FiniteNext == Next /\ \A p \in Proc : clock'[p] <= maxClock
