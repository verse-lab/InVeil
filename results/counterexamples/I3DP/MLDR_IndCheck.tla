---- MODULE MLDR_IndCheck ----
\* One-step inductiveness check of Endive's IndAuto (MongoLoglessDynamicRaft_IndProofs.tla,
\* will62794/endive 8b6f2ab): every state satisfying IndAuto within small bounds is an initial
\* state; TLC checks IndAuto on all their successors. The constraint keeps only init states and
\* their direct successors in the model.
EXTENDS MongoLoglessDynamicRaft

\* Copied verbatim from MongoLoglessDynamicRaft_IndProofs.tla.
Inv2973_1_1_def == \A i,j \in Server : (QuorumsOverlap(config[i], config[j])) \/ ((ConfigDisabled(i)) \/ ((ConfigDisabled(j)) /\ (TRUE)))
Inv1758_1_0_def == \A i,j \in Server : ((config[i] = config[j])) \/ ((IsNewerConfig(j, i)) \/ ((IsNewerConfig(i, j)) /\ (TRUE)))
Inv3915_1_1_def == \A i,j \in Server : ~((configTerm[i] = configTerm[j])) \/ (~((state[i] = Primary)) \/ (~(IsNewerConfig(j, i)) /\ (TRUE)))
Inv3246_1_2_def == \A i,j \in Server : \A Q \in Quorums(config[j]) : \E n \in Q : ((currentTerm[n] >= configTerm[i])) \/ ((ConfigDisabled(j)))
Inv866_1_0_def == \A i,j \in Server : ((configTerm[j] = currentTerm[j])) \/ (~((state[j] = Primary)) /\ (TRUE))

IndAuto ==
  /\ TypeOK
  /\ Safety
  /\ Inv2973_1_1_def
  /\ Inv1758_1_0_def
  /\ Inv3915_1_1_def
  /\ Inv3246_1_2_def
  /\ Inv866_1_0_def

CONSTANTS TermBound, VersionBound

BoundedTypeOK ==
  /\ currentTerm \in [Server -> 0..TermBound]
  /\ state \in [Server -> {Secondary, Primary}]
  /\ config \in [Server -> SUBSET Server]
  /\ configVersion \in [Server -> 0..VersionBound]
  /\ configTerm \in [Server -> 0..TermBound]

IndInit == BoundedTypeOK /\ IndAuto
\* Sanity variant: only TypeOK and Safety, which Veil found not inductive (BecomeLeader).
SafetyInit == BoundedTypeOK /\ Safety
TypeSafety == TypeOK /\ Safety

\* I3DP (Cao et al., SOSP 2026), the quoted clauses.
I3DP_1 == \A s \in Server : configVersion[s] >= 1
I3DP_2 == \A s \in Server : state[s] = Primary => configTerm[s] = currentTerm[s]
I3DP_3 == \A s, t \in Server : configVersion[s] = configVersion[t] /\ configTerm[s] = configTerm[t] => config[s] = config[t]
I3DP_4 == \A s, t \in Server : QuorumsOverlap(config[s], config[t]) \/ ConfigDisabled(s) \/ ConfigDisabled(t)
I3DP_5 == \A s, t \in Server : \A Q \in QuorumsAt(s) : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)

\* Each clause with the model's safety property, alone.
Alone3Init == BoundedTypeOK /\ Safety /\ I3DP_3
Alone4Init == BoundedTypeOK /\ Safety /\ I3DP_4
Alone5Init == BoundedTypeOK /\ Safety /\ I3DP_5
\* Clause 5 relative to IndAuto.
Rel5Init == BoundedTypeOK /\ IndAuto /\ I3DP_5

\* I3DP's discovered invariant (MongoLoglessDynamicRaft.out, SoftWiser-group/I3DP 7ce4948), verbatim;
\* TypeOK in place of TypeOKRandom, as in I3DP's proof.
I3DP_StrConj_1 == \A s \in Server : configVersion[s] >= 1
I3DP_StrConj_0 == \A s \in Server : state[s] = Primary => s \in config[s]
I3DP_StrConj_17 == \A s \in Server : state[s] = Primary => configTerm[s] > InitTerm
I3DP_StrConj_15 == \A s \in Server : configVersion[s] > 1 => configTerm[s] > InitTerm
I3DP_StrConj_3 == \A s \in Server : \E t \in Server : currentTerm[t] >= configTerm[s]
I3DP_StrConj_6 == \A s \in Server : \E t \in config[s] : currentTerm[t] >= configTerm[s]
I3DP_StrConj_2 == \A s \in Server : state[s] = Primary => configTerm[s] = currentTerm[s]
I3DP_StrConj_14 == \A s \in Server : s \in config[s] \/ (\E t \in config[s] : IsNewerOrEqualConfig(t, s))
I3DP_StrConj_7 == \A s, t \in Server : QuorumsOverlap(config[s], config[t]) \/ ConfigDisabled(s) \/ ConfigDisabled(t)
I3DP_StrConj_9 == \A s \in Server : state[s] = Primary => \A Q \in QuorumsAt(s) : \E t \in Q : currentTerm[t] >= currentTerm[s]
I3DP_StrConj_11 == \A s, t \in Server : \A Q \in QuorumsAt(s) : \E n \in Q : currentTerm[n] >= currentTerm[t] \/ IsNewerConfig(n, s)
I3DP_StrConj_10 == \A s, t \in Server : (configTerm[s] = configTerm[t] /\ configVersion[s] = configVersion[t]) => config[s] = config[t]
I3DP_StrConj_12 == \A s \in Server : state[s] = Primary => \A t \in config[s] : IsNewerOrEqualConfig(s, t) \/ currentTerm[t] > currentTerm[s]
I3DP_StrConj_4 == \A s \in Server : state[s] = Primary => \A t \in Server : configTerm[t] # configTerm[s] \/ configVersion[t] <= configVersion[s]
I3DP_StrConj_5 == \A s, t \in Server : (state[s] = Primary /\ state[t] = Primary /\ currentTerm[s] < currentTerm[t]) => \A Q \in Quorums(config[s]) : \E n \in Q : currentTerm[n] > currentTerm[s]
I3DPOut ==
  /\ TypeOK
  /\ Safety
  /\ I3DP_StrConj_1
  /\ I3DP_StrConj_0
  /\ I3DP_StrConj_17
  /\ I3DP_StrConj_15
  /\ I3DP_StrConj_3
  /\ I3DP_StrConj_6
  /\ I3DP_StrConj_2
  /\ I3DP_StrConj_14
  /\ I3DP_StrConj_7
  /\ I3DP_StrConj_9
  /\ I3DP_StrConj_11
  /\ I3DP_StrConj_10
  /\ I3DP_StrConj_12
  /\ I3DP_StrConj_4
  /\ I3DP_StrConj_5
I3DPOutInit == BoundedTypeOK /\ I3DPOut

\* The IndAuto of I3DP's MongoLoglessDynamicRaft_IndProofs.tla: its StrConj_{0,5,6,8,10,11,13}
\* are the .out run's StrConj_{1,6,2,7,11,10,4}.
I3DPProof ==
  /\ TypeOK
  /\ Safety
  /\ I3DP_StrConj_1
  /\ I3DP_StrConj_6
  /\ I3DP_StrConj_2
  /\ I3DP_StrConj_7
  /\ I3DP_StrConj_11
  /\ I3DP_StrConj_10
  /\ I3DP_StrConj_4
I3DPProofInit == BoundedTypeOK /\ I3DPProof

\* With TypeOKRandom's lower bounds (terms >= InitTerm), which TypeOK drops.
I3DPOutLB == I3DPOut /\ \A s \in Server : currentTerm[s] >= InitTerm /\ configTerm[s] >= InitTerm
I3DPOutLBInit == BoundedTypeOK /\ I3DPOutLB

InitOnly == TLCGet("level") <= 1
OneStep == TLCGet("level") <= 2
====
