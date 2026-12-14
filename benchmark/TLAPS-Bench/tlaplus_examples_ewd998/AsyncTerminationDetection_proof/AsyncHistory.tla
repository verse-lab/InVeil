---- MODULE AsyncHistory ----
EXTENDS AsyncTerminationDetection_proofDefs
VARIABLES prev_active, prev_pending
HistoryInit == Init /\ prev_active = active /\ prev_pending = pending
SaveHistory == prev_active' = active /\ prev_pending' = pending
HistoryNext == (Next \/ UNCHANGED vars) /\ SaveHistory
BoundedHistoryNext == HistoryNext /\ (\A i \in Node : pending'[i] <= 2)
StableStep == (\A i \in Node : ~prev_active[i] /\ prev_pending[i] = 0) => terminated
====
