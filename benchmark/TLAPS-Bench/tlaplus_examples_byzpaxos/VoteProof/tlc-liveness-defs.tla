InVeilBallot == {0}
InVeilQuorum == {Acceptor}
InVeilVT3 == C!Spec

\* Ballot 0 is the only ballot. The higher-ballot prohibition in
\* LiveAssumption holds on every transition of this instance.
InVeilFairness == \A a \in Acceptor : WF_vars(BallotAction(a, 0))

\* Given C!Spec, its weak fairness under Choose is equivalent to eventually
\* choosing a value. Check the refinement and the progress condition separately.
InVeilLiveness == InVeilFairness => <>(chosen # {})
