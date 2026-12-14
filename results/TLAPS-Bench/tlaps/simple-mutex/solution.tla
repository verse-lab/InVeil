---- MODULE SimpleMutex ----
EXTENDS SimpleMutexDefs

\* BEGIN AGENT HELPERS
MtxTypeOK == /\ trying \in [{0,1} -> BOOLEAN]
             /\ pc \in [{0,1} -> {"a", "b", "cs", "Done"}]

\* Inductive invariant, spelled out for the two processes 0 and 1 so that
\* every proof obligation below is quantifier-free.
MtxInv == /\ MtxTypeOK
          /\ pc[0] # "a" => trying[0] = TRUE
          /\ pc[1] # "a" => trying[1] = TRUE
          /\ pc[0] \in {"cs", "Done"} => pc[1] \in {"a", "b"}
          /\ pc[1] \in {"cs", "Done"} => pc[0] \in {"a", "b"}

LEMMA MtxInitHolds == Init => MtxInv
  BY SMTT("r20") DEF Init, MtxInv, MtxTypeOK, ProcSet

LEMMA MtxStepA0 == MtxInv /\ a(0) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, a

LEMMA MtxStepA1 == MtxInv /\ a(1) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, a

LEMMA MtxStepB0 == MtxInv /\ b(0) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, b

LEMMA MtxStepB1 == MtxInv /\ b(1) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, b

LEMMA MtxStepCs0 == MtxInv /\ cs(0) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, cs

LEMMA MtxStepCs1 == MtxInv /\ cs(1) => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, cs

LEMMA MtxStepUnch == MtxInv /\ UNCHANGED vars => MtxInv'
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, vars

LEMMA MtxStepHolds == MtxInv /\ [Next]_vars => MtxInv'
<1>1. [Next]_vars => \/ a(0) \/ a(1)
                     \/ b(0) \/ b(1)
                     \/ cs(0) \/ cs(1)
                     \/ UNCHANGED vars
  BY Zenon DEF Next, p
<1>2. QED
  BY <1>1, MtxStepA0, MtxStepA1, MtxStepB0, MtxStepB1,
     MtxStepCs0, MtxStepCs1, MtxStepUnch, Zenon
\* END AGENT HELPERS

THEOREM Safety == Spec => []MutualExclusion
\* BEGIN AGENT PROOF SimpleMutex/SimpleMutex_Safety.tla
<1>1. MtxInv => MutualExclusion
  BY SMTT("r20") DEF MtxInv, MtxTypeOK, MutualExclusion
<1>2. QED
  BY MtxInitHolds, MtxStepHolds, <1>1, PTL DEF Spec
\* END AGENT PROOF SimpleMutex/SimpleMutex_Safety.tla
====
