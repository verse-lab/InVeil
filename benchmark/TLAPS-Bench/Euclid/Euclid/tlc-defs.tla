FiniteGCD(m,n) ==
  LET common == {d \in 1..m : (m % d = 0) /\ (n % d = 0)}
  IN CHOOSE d \in common : \A k \in common : k <= d
