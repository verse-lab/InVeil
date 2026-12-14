---- MODULE MC_tb ----
\* A small instance of the unmodified Tenderbake.tla: NCorrect correct and NFaulty faulty
\* processes, every process in every committee, Hash the identity (so exactly injective), and
\* levels and rounds bounded by the state constraint Bound.
EXTENDS Tenderbake
CONSTANTS MaxLevel, MaxRound, NCorrect, NFaulty
Correct_procs == 1..NCorrect
Faulty_procs == IF NFaulty = 0 THEN {} ELSE (NCorrect+1)..(NCorrect+NFaulty)
Committee_size == NCorrect + NFaulty
Committee[ l \in Levels ] == Procs
Proposer[ l \in Levels ] == [ r \in Rounds |-> ((l + r) % (NCorrect + NFaulty)) + 1 ]
IdHash(val) == val
Bound == \A p \in Procs : level[p] <= MaxLevel /\ round[p] <= MaxRound
====
