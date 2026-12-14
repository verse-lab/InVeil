---- MODULE AsyncTemporalValidation ----
EXTENDS AsyncTerminationDetection
BoundedNext == Next /\ (\A i \in Node : pending'[i] <= 2)
BoundedSpec == Init /\ [][BoundedNext]_vars /\ WF_vars(DetectTermination)
====
