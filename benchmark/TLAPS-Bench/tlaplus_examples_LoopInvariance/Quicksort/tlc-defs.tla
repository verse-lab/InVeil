FiniteValues == {0, 1}

FiniteInputs == UNION {[1..n -> Values] : n \in 1..3}

FiniteInit ==
  /\ seq \in FiniteInputs
  /\ seq0 = seq
  /\ U = {1..Len(seq)}
  /\ pc = "a"
