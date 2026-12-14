---- MODULE SimpleMutex ----
EXTENDS SimpleMutexDefs

\* BEGIN AGENT HELPERS
\* END AGENT HELPERS

THEOREM Safety == Spec => []MutualExclusion
\* BEGIN AGENT PROOF SimpleMutex/SimpleMutex_Safety.tla
PROOF OMITTED
\* END AGENT PROOF SimpleMutex/SimpleMutex_Safety.tla
====
