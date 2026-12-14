---- MODULE TwoPhase ----
EXTENDS TwoPhaseDefs

\* BEGIN AGENT HELPERS
TPTypeInv == /\ p \in {0, 1}
             /\ c \in {0, 1}

LEMMA TPTypeInvInit == Init => TPTypeInv
  BY DEF Init, TPTypeInv

LEMMA TPTypeInvStep == TPTypeInv /\ [Next]_<<p, c, x>> => TPTypeInv'
  BY SMTT("r30") DEF TPTypeInv, Next, ProducerStep, ConsumerStep

LEMMA TPRefInit == Init => A!Init
  BY SMTT("r30") DEF Init, A!Init, vBar

LEMMA TPRefStep == TPTypeInv /\ [Next]_<<p, c, x>> => [A!Next]_<<vBar, x>>
  BY SMTT("r30") DEF TPTypeInv, Next, ProducerStep, ConsumerStep, A!Next, vBar
\* END AGENT HELPERS

THEOREM Implementation == Spec => A!Spec
\* BEGIN AGENT PROOF tlaplus_examples_TwoPhase/TwoPhase_Implementation.tla
<1>1. Spec => []TPTypeInv
  BY TPTypeInvInit, TPTypeInvStep, PTL DEF Spec
<1>2. QED
  BY <1>1, TPRefInit, TPRefStep, PTL DEF Spec, A!Spec
\* END AGENT PROOF tlaplus_examples_TwoPhase/TwoPhase_Implementation.tla
====
