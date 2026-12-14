FiniteValues == {-1, 1}

FiniteInputs == UNION { [1..k -> Values] : k \in 0..3 }

FiniteInit ==
    /\ seq \in FiniteInputs
    /\ sum = 0
    /\ n = 1
    /\ pc = "a"
