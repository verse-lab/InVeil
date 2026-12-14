---- MODULE ReachabilityTypes ----
EXTENDS ReachableProofsDefs, Naturals

CONSTANT MisraDistance
ASSUME DistanceType == MisraDistance \in [Nodes -> Nat]
ASSUME RootReachable == Root \in Reachable
ASSUME ReachabilityClosed ==
  \A x, y \in Nodes : (x \in Reachable /\ y \in Succ[x]) => y \in Reachable
ASSUME ReachableFromPredecessor ==
  \A y \in Reachable : y /= Root =>
    \E x \in Reachable : y \in Succ[x] /\ MisraDistance[x] < MisraDistance[y]

TypeOK ==
  /\ marked \subseteq Nodes
  /\ vroot \subseteq Nodes
  /\ pc \in {"a", "Done"}

DoneMarkedReachable == (pc = "Done") => marked = Reachable
====
