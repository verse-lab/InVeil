---------------------------- MODULE MC_vnext ----------------------------
(* Not upstream. MC_cm's constants with the spec's own Next, the explicit UNCHANGED of the    *)
(* leader-consensus variables (MCKeepAdd, MCKeepRatify) added before each action.    *)
EXTENDS MC_cm
VNext == \E p \in Proc, v \in VertexSet, A \in SUBSET(VertexSet):
     \/ UNCHANGED <<commitWithRef, decidedWave, leaderReachablity, leaderSeq>> /\ ProcessFailureTn(p)
     \/ MCKeepAdd(p, v) /\ AddVertexTn(p, v)
     \/ MCKeepRatify(p, v) /\ RatifyVertexTn(p, v, A)
=============================================================================
