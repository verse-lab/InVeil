---- MODULE MLDR_Live4 ----
\* BFS from Init of I3DP's MongoLoglessDynamicRaft.tla (7ce4948) with 4 servers, checking each conjunct
\* of the invariant found by our live I3DP run (IndAuto-live.tla), quoted verbatim, as its own invariant.
EXTENDS MongoLoglessDynamicRaft
CONSTANTS n1, n2, n3, n4
NatBig == 0..100
L1  == \A s \in Server : configVersion[s] >= 1
L2  == \A s \in Server : state[s] = Primary => s \in config[s]
L3  == \A s, t \in Server : (CV(s) = CV(t)) => (config[s] = config[t])
L4  == \A s, t \in Server : ConfigIsCommitted(s) => NewerOrEqualConfig(CV(s), CV(t))
L5  == \A s, t \in Server : (configTerm[s] = configTerm[t]) => ((config[s] \cap config[t]) # {})
L6  == \A s \in Server : \A Q \in Quorums(config[s]) : \E n \in Q : currentTerm[n] >= configTerm[s]
L7  == \A p, s \in Server : (state[p] = Primary /\ configTerm[s] = currentTerm[p]) => p \in config[s]
L8  == \A s, t \in Server : (~ConfigDisabled(s) /\ ~ConfigDisabled(t)) => QuorumsOverlap(config[s], config[t])
L9  == \A p, s \in Server : (state[p] = Primary /\ configTerm[s] = currentTerm[p]) => configVersion[s] <= configVersion[p]
L10 == \A s \in Server : \A t \in Server : ~ConfigDisabled(t) => \A Q \in Quorums(config[t]) : \E n \in Q : currentTerm[n] >= currentTerm[s]
====
