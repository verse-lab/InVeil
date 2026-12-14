---- MODULE TwoPhase_proof ----
EXTENDS TwoPhase_proofDefs

\* BEGIN AGENT HELPERS
TPPhaseInv == (p \in {0, 1}) /\ (c \in {0, 1})

LEMMA TPPhaseInvariance == Spec => []TPPhaseInv
<1>1. Init => TPPhaseInv
  BY SMTT("r10") DEF Init, TPPhaseInv
<1>2. TPPhaseInv /\ [Next]_<<p, c, x>> => TPPhaseInv'
  BY SMTT("r10") DEF TPPhaseInv, Next, ProducerStep, ConsumerStep
<1>3. QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM Spec => A!Spec
\* BEGIN AGENT PROOF tlaplus_examples_TwoPhase/TwoPhase_proof_line17.tla
<1>1. Init => A!Init
  BY SMTT("r10") DEF Init, A!Init, vBar
<1>2. TPPhaseInv /\ [Next]_<<p, c, x>> => [A!Next]_<<vBar, x>>
  <2> SUFFICES ASSUME TPPhaseInv, [Next]_<<p, c, x>>
               PROVE  [A!Next]_<<vBar, x>>
    BY Zenon
  <2>1. CASE ProducerStep
    BY <2>1, SMTT("r10") DEF TPPhaseInv, ProducerStep, A!Next, vBar
  <2>2. CASE ConsumerStep
    BY <2>2, SMTT("r10") DEF TPPhaseInv, ConsumerStep, A!Next, vBar
  <2>3. CASE UNCHANGED <<p, c, x>>
    BY <2>3, SMTT("r10") DEF vBar
  <2>4. QED
    BY <2>1, <2>2, <2>3, Zenon DEF Next
<1>3. QED
  BY <1>1, <1>2, TPPhaseInvariance, PTL DEF Spec, A!Spec
\* END AGENT PROOF tlaplus_examples_TwoPhase/TwoPhase_proof_line17.tla
====
