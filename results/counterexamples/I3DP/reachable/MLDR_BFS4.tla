---- MODULE MLDR_BFS4 ----
\* BFS from Init of I3DP's MongoLoglessDynamicRaft.tla (7ce4948), checking each clause of I3DP's
\* .out invariant (A) (MLDR_IndCheck.tla, verbatim) as a separate invariant.
EXTENDS MLDR_IndCheck
CONSTANTS n1, n2, n3, n4
\* TypeOK's Nat, replaced for TLC (the spec's NatFinite == 0..3 would be too small at MaxTerm = 3).
NatBig == 0..100
\* TypeOKRandom's lower bounds (out-lb.lean's TypeOKRandom_lower).
LB == \A s \in Server : currentTerm[s] >= InitTerm /\ configTerm[s] >= InitTerm
\* The CTI pre-state of tlc-cti/MLDR_CTI4.tla, up to renaming servers: one primary p and one
\* secondary q at term 1 (current and config), the other two at term 2, every configVersion 1,
\* every config the whole Server set.
CTIPre == \E p, q \in Server :
  /\ p # q
  /\ \A s \in Server :
       /\ config[s] = Server /\ configVersion[s] = 1
       /\ state[s] = (IF s = p THEN Primary ELSE Secondary)
       /\ currentTerm[s] = (IF s \in {p, q} THEN 1 ELSE 2)
       /\ configTerm[s] = (IF s \in {p, q} THEN 1 ELSE 2)
NotCTIPre == ~CTIPre
====
