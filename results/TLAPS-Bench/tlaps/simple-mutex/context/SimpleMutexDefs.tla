----------------------------- MODULE SimpleMutexDefs -----------------------------
EXTENDS SimpleMutexModel

MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")

=============================================================================
