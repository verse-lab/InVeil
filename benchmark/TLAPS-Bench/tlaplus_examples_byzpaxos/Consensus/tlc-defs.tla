InVeil_Liveness == WF_vars(Next) => Success

\* TLC checks the two implications of LiveSpecEquals separately under Spec.
InVeil_LiveSpecForward ==
    WF_vars(Next) => ([]<><<Next>>_vars \/ []<>(chosen # {}))

InVeil_LiveSpecBackward ==
    ([]<><<Next>>_vars \/ []<>(chosen # {})) => WF_vars(Next)
