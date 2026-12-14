\* The theorem checks PCTypeOK at the initial state.
NoStep == UNCHANGED <<rmState, aState, msgs>> /\ rmState' # rmState
