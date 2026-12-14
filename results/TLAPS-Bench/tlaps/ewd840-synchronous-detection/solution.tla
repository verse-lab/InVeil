---- MODULE SyncTerminationDetection_proof ----
EXTENDS SyncTerminationDetection_proofDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Type invariant of the specification.                                    *)
(***************************************************************************)
STDTypeOK ==
  /\ active \in [Node -> BOOLEAN]
  /\ terminationDetected \in BOOLEAN

LEMMA STDTypeCorrect == Spec => []STDTypeOK
<1>1. Init => STDTypeOK
  BY SMTT("r10") DEF Init, STDTypeOK, terminated
<1>2. STDTypeOK /\ [Next]_vars => STDTypeOK'
  <2> SUFFICES ASSUME STDTypeOK, [Next]_vars PROVE STDTypeOK'
    BY SMTT("r10")
  <2>1. ASSUME NEW i \in Node, Terminate(i) PROVE STDTypeOK'
    BY <2>1, SMTT("r10") DEF STDTypeOK, Terminate, terminated
  <2>2. ASSUME NEW i \in Node, NEW j \in Node, Wakeup(i,j) PROVE STDTypeOK'
    BY <2>2, SMTT("r10") DEF STDTypeOK, Wakeup
  <2>3. CASE DetectTermination
    BY <2>3, SMTT("r10") DEF STDTypeOK, DetectTermination
  <2>4. CASE UNCHANGED vars
    BY <2>4, SMTT("r10") DEF STDTypeOK, vars
  <2>. QED  BY <2>1, <2>2, <2>3, <2>4, SMTT("r10") DEF Next
<1>. QED  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* Once all nodes are inactive, no node can become active again: both      *)
(* Terminate(i) and Wakeup(i,j) require an active node i, and the other    *)
(* steps leave active unchanged.                                           *)
(***************************************************************************)
LEMMA STDTerminatedStable == terminated /\ [Next]_vars => terminated'
<1> SUFFICES ASSUME terminated, [Next]_vars PROVE terminated'
  BY SMTT("r10")
<1>1. ASSUME NEW i \in Node, Terminate(i) PROVE FALSE
  BY <1>1, SMTT("r10") DEF Terminate, terminated
<1>2. ASSUME NEW i \in Node, NEW j \in Node, Wakeup(i,j) PROVE FALSE
  BY <1>2, SMTT("r10") DEF Wakeup, terminated
<1>3. CASE DetectTermination
  BY <1>3, SMTT("r10") DEF DetectTermination, terminated
<1>4. CASE UNCHANGED vars
  BY <1>4, SMTT("r10") DEF vars, terminated
<1>. QED  BY <1>1, <1>2, <1>3, <1>4, SMTT("r10") DEF Next
\* END AGENT HELPERS

THEOREM CorrectDetection == Spec => TDCorrect
\* BEGIN AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_CorrectDetection.tla
<1>1. Init => TDCorrect
  BY SMTT("r10") DEF Init, TDCorrect
<1>. QED  BY <1>1, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_CorrectDetection.tla

THEOREM Quiescent == Spec => Quiescence
\* BEGIN AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_Quiescent.tla
BY STDTerminatedStable, PTL DEF Spec, Quiescence
\* END AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_Quiescent.tla

THEOREM Live == Spec => Liveness
\* BEGIN AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_Live.tla
(***************************************************************************)
(* WF1-style argument for the fairness of DetectTermination: from a state  *)
(* where all nodes are inactive but termination has not been detected,     *)
(* DetectTermination remains enabled until it is taken, and taking it      *)
(* sets terminationDetected.                                               *)
(***************************************************************************)
<1>1. terminated /\ <<DetectTermination>>_vars => terminationDetected'
  BY SMTT("r10") DEF DetectTermination
<1>2. STDTypeOK /\ terminated /\ ~terminationDetected
        => ENABLED <<DetectTermination>>_vars
  BY ExpandENABLED, SMTT("r10") DEF DetectTermination, vars, STDTypeOK
<1>. QED  BY <1>1, <1>2, STDTerminatedStable, STDTypeCorrect, PTL
          DEF Spec, Liveness
\* END AGENT PROOF tlaplus_examples_ewd840/SyncTerminationDetection_proof_Live.tla
====
