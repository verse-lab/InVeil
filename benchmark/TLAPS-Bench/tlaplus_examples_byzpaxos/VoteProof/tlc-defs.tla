InVeilBallot == 0..1
InVeilQuorum == {Acceptor}
InVeilVT3 == C!Spec

\* Along Spec, each acceptor's promise starts at -1 and is set to the
\* selected ballot on every nonstuttering action. The state bound below
\* is equivalent to LiveAssumption's prohibition of higher-ballot actions.
InVeilLiveAssumption ==
  \E Q \in Quorum, b \in Ballot:
    /\ \A a \in Q : WF_vars(BallotAction(a, b))
    /\ [](\A a \in Q : maxBal[a] <= b)

\* With VT3, abstract weak fairness holds iff a value is eventually chosen.
InVeilLiveness == InVeilLiveAssumption => <>(chosen # {})
