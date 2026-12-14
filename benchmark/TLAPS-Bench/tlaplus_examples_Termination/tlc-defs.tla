\* Generate exactly the integer-valued functions admitted by Init.
InVeilInit ==
    /\ \E sent \in P \times P :
         s = [pair \in P \times P |-> IF pair = sent THEN 1 ELSE 0]
    /\ r = [pair \in P \times P |-> 0]
    /\ ds = [pair \in P \times P |-> 0]
    /\ dr = [pair \in P \times P |-> 0]
    /\ visited = {}
    /\ terminated = FALSE
