---- MODULE Resilience ----
EXTENDS tendermint_single_indinv

ASSUME DisjointRoles == Corr \cap Faulty = {}
ASSUME FiniteRoles == IsFiniteSet(Corr) /\ IsFiniteSet(Faulty)
ASSUME ReplicaCount == Cardinality(Corr \union Faulty) = N
ASSUME FaultLimit == Cardinality(Faulty) <= T
ASSUME ReplicaLimit == N <= 3 * T + 1
ASSUME NilIsDistinct == -1 \notin ValidValues /\ -1 \notin InvalidValues

====
