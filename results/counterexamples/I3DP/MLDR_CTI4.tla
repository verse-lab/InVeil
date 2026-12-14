---- MODULE MLDR_CTI4 ----
\* A 4-server state that satisfies I3DP's .out invariant (A) (with TypeOKRandom's lower bounds),
\* from which SendConfig(n3, n2) violates StrConj_12. Server = {n1, n2, n3, n4}; n1 is the primary.
EXTENDS MLDR_IndCheck

CONSTANTS n1, n2, n3, n4

CTIInit ==
  /\ currentTerm   = (n1 :> 1 @@ n2 :> 1 @@ n3 :> 2 @@ n4 :> 2)
  /\ state         = (n1 :> Primary @@ n2 :> Secondary @@ n3 :> Secondary @@ n4 :> Secondary)
  /\ configTerm    = (n1 :> 1 @@ n2 :> 1 @@ n3 :> 2 @@ n4 :> 2)
  /\ configVersion = (n1 :> 1 @@ n2 :> 1 @@ n3 :> 1 @@ n4 :> 1)
  /\ config        = [s \in Server |-> Server]

\* The state satisfies (A): checked as an ASSUME-free invariant of the initial state.
CTIStep == SendConfig(n3, n2)
CTINext == CTIStep
\* (A) without StrConj_12: holds after the step too, so StrConj_12 is the clause that fails.
OutLBWithout12 ==
  /\ TypeOK /\ Safety /\ I3DP_StrConj_1 /\ I3DP_StrConj_0 /\ I3DP_StrConj_17 /\ I3DP_StrConj_15
  /\ I3DP_StrConj_3 /\ I3DP_StrConj_6 /\ I3DP_StrConj_2 /\ I3DP_StrConj_14 /\ I3DP_StrConj_7
  /\ I3DP_StrConj_9 /\ I3DP_StrConj_11 /\ I3DP_StrConj_10 /\ I3DP_StrConj_4 /\ I3DP_StrConj_5
  /\ \A s \in Server : currentTerm[s] >= InitTerm /\ configTerm[s] >= InitTerm
====
