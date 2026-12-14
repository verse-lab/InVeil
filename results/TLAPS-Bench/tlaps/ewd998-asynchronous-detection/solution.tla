---- MODULE AsyncTerminationDetection_proof ----
EXTENDS AsyncTerminationDetection_proofDefs

\* BEGIN AGENT HELPERS
\* Type invariant: every reachable state has Boolean activity flags,
\* natural-number message counters, and a Boolean detection flag.
ATDTypeOK ==
  /\ active \in [Node -> BOOLEAN]
  /\ pending \in [Node -> Nat]
  /\ terminationDetected \in BOOLEAN

LEMMA ATDTypeInit == Init => ATDTypeOK
  BY SMTT("r10") DEF Init, ATDTypeOK, terminated

LEMMA ATDTypeStep == ATDTypeOK /\ [Next]_vars => ATDTypeOK'
<1> SUFFICES ASSUME ATDTypeOK, [Next]_vars
             PROVE  ATDTypeOK'
  BY SMTT("r10")
<1>1. ASSUME NEW i \in Node, RcvMsg(i)
      PROVE  ATDTypeOK'
  BY <1>1, SMTT("r10") DEF ATDTypeOK, RcvMsg
<1>2. ASSUME NEW i \in Node, Terminate(i)
      PROVE  ATDTypeOK'
  BY <1>2, SMTT("r10") DEF ATDTypeOK, Terminate, terminated
<1>3. ASSUME NEW i \in Node, NEW j \in Node, SendMsg(i, j)
      PROVE  ATDTypeOK'
  BY <1>3, SMTT("r10") DEF ATDTypeOK, SendMsg
<1>4. CASE DetectTermination
  BY <1>4, SMTT("r10") DEF ATDTypeOK, DetectTermination
<1>5. CASE UNCHANGED vars
  BY <1>5, SMTT("r10") DEF ATDTypeOK, vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF Next

LEMMA ATDTypeInvariant == Init /\ [][Next]_vars => []ATDTypeOK
  BY ATDTypeInit, ATDTypeStep, PTL

\* Once the system has terminated, no action can make it active again:
\* every action other than DetectTermination is disabled, and
\* DetectTermination leaves active and pending unchanged.
LEMMA ATDTerminatedStep == terminated /\ [Next]_vars => terminated'
<1> SUFFICES ASSUME terminated, [Next]_vars
             PROVE  terminated'
  BY SMTT("r10")
<1>1. ASSUME NEW i \in Node, RcvMsg(i)
      PROVE  FALSE
  BY <1>1, SMTT("r10") DEF terminated, RcvMsg
<1>2. ASSUME NEW i \in Node, Terminate(i)
      PROVE  FALSE
  BY <1>2, SMTT("r10") DEF terminated, Terminate
<1>3. ASSUME NEW i \in Node, NEW j \in Node, SendMsg(i, j)
      PROVE  FALSE
  BY <1>3, SMTT("r10") DEF terminated, SendMsg
<1>4. CASE DetectTermination
  BY <1>4, SMTT("r10") DEF terminated, DetectTermination
<1>5. CASE UNCHANGED vars
  BY <1>5, SMTT("r10") DEF terminated, vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF Next

\* Safe is inductive on its own: while terminationDetected holds, the
\* system is terminated, so only DetectTermination (or stuttering) can
\* occur, and Terminate can only set the flag to terminated'.
LEMMA ATDSafeStep == Safe /\ [Next]_vars => Safe'
<1> SUFFICES ASSUME Safe, [Next]_vars
             PROVE  Safe'
  BY SMTT("r10")
<1>1. ASSUME NEW i \in Node, RcvMsg(i)
      PROVE  Safe'
  BY <1>1, SMTT("r10") DEF Safe, terminated, RcvMsg
<1>2. ASSUME NEW i \in Node, Terminate(i)
      PROVE  Safe'
  BY <1>2, SMTT("r10") DEF Safe, terminated, Terminate
<1>3. ASSUME NEW i \in Node, NEW j \in Node, SendMsg(i, j)
      PROVE  Safe'
  BY <1>3, SMTT("r10") DEF Safe, terminated, SendMsg
<1>4. CASE DetectTermination
  BY <1>4, SMTT("r10") DEF Safe, terminated, DetectTermination
<1>5. CASE UNCHANGED vars
  BY <1>5, SMTT("r10") DEF Safe, terminated, vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF Next
\* END AGENT HELPERS

THEOREM Safety == Init /\ [][Next]_vars => []Safe
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Safety.tla
<1>1. Init => Safe
  BY SMTT("r10") DEF Init, Safe
<1>2. Safe /\ [Next]_vars => Safe'
  BY ATDSafeStep, SMTT("r10")
<1>. QED BY <1>1, <1>2, PTL
\* END AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Safety.tla

THEOREM Stability == Init /\ [][Next]_vars => Quiescence
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Stability.tla
<1>1. terminated /\ [Next]_vars => terminated'
  BY ATDTerminatedStep, SMTT("r10")
<1>. QED BY <1>1, PTL DEF Quiescence
\* END AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Stability.tla

THEOREM Liveness == Spec => Live
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Liveness.tla
\* WF1 with P == ATDP (terminated but not yet detected), Q == terminationDetected.
<1>. DEFINE ATDP == terminated /\ ~terminationDetected
<1>1. ATDTypeOK /\ ATDP /\ [Next]_vars => ATDP' \/ terminationDetected'
  BY ATDTerminatedStep, SMTT("r10") DEF ATDP
<1>2. ATDTypeOK /\ ATDP /\ <<DetectTermination>>_vars => terminationDetected'
  BY SMTT("r10") DEF DetectTermination
<1>3. ATDTypeOK /\ ATDP => ENABLED <<DetectTermination>>_vars
  BY ExpandENABLED, SMTT("r10") DEF DetectTermination, vars, ATDP, ATDTypeOK
<1>4. Spec => []ATDTypeOK
  BY ATDTypeInvariant, PTL DEF Spec
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF Spec, Live, ATDP
\* END AGENT PROOF tlaplus_examples_ewd998/AsyncTerminationDetection_proof_Liveness.tla
====
