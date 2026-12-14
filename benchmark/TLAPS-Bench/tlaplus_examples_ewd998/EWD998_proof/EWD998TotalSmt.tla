---- MODULE EWD998TotalSmt ----
EXTENDS EWD998_proofDefs, Integers

\* Over the finite interval Node these equations uniquely specify the sum.
CONSTANT Total(_)
ASSUME TotalZero == Total([i \in Node |-> 0]) = 0
ASSUME TotalSet ==
    \A array \in [Node -> Int], i \in Node, v \in Int:
        Total([array EXCEPT ![i] = v]) = Total(array) + v - array[i]

TerminationDetectionSmt ==
    terminationDetected => (\A i \in Node: ~active[i]) /\ Total(pending) = 0

====
