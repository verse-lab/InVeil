FiniteSortedInputs ==
    UNION { {ss \in [1..k -> Values] :
               \A i, j \in 1..k : (i < j) => (ss[i] =< ss[j])} :
            k \in 0..3 }

FiniteInit ==
    /\ seq \in FiniteSortedInputs
    /\ val \in Values
    /\ low = 1
    /\ high = Len(seq)
    /\ result = 0
    /\ pc = "a"
