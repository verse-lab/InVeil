InVeilBallots == 0..1
InVeilNone == CHOOSE v \in {-1} : v \notin InVeilBallots
InVeilQuorum == {Acceptor}
InVeilFiniteSets == INSTANCE FiniteSets
InVeilCardinality(S) == InVeilFiniteSets!Cardinality(S)
InVeilPaxosNextRefines == [][((Next /\ Inv) => (V!Next \/ UNCHANGED <<votes, maxBal>>))]_vars
