---- MODULE EWD840 ----
EXTENDS EWD840Defs

\* BEGIN AGENT HELPERS
EwdTypeOK ==
  /\ active \in [Nodes -> BOOLEAN]
  /\ color \in [Nodes -> Color]
  /\ tpos \in Nodes
  /\ tcolor \in Color

EwdInv ==
  \/ \A i \in Nodes : tpos < i => ~ active[i]
  \/ \E j \in 0 .. tpos : color[j] = "black"
  \/ tcolor = "black"

LEMMA EwdTypeCorrect == Spec => []EwdTypeOK
<1>1. Init => EwdTypeOK
  BY NAssumption, SMTT("r10") DEF Init, EwdTypeOK, Nodes, Color
<1>2. EwdTypeOK /\ [Next]_vars => EwdTypeOK'
  <2> SUFFICES ASSUME EwdTypeOK, [Next]_vars PROVE EwdTypeOK'
    BY SMTT("r10")
  <2> USE NAssumption DEF EwdTypeOK, Nodes, Color
  <2>1. CASE InitiateProbe
    BY <2>1, SMTT("r10") DEF InitiateProbe
  <2>2. ASSUME NEW i \in Nodes \ {0}, PassToken(i)
        PROVE EwdTypeOK'
    BY <2>2, SMTT("r10") DEF PassToken
  <2>3. ASSUME NEW i \in Nodes, SendMsg(i)
        PROVE EwdTypeOK'
    BY <2>3, SMTT("r10") DEF SendMsg
  <2>4. ASSUME NEW i \in Nodes, Deactivate(i)
        PROVE EwdTypeOK'
    BY <2>4, SMTT("r10") DEF Deactivate
  <2>5. CASE UNCHANGED vars
    BY <2>5, SMTT("r10") DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r10") DEF Next, Controlled, Environment
<1> QED
  BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM Spec => []TerminationDetection
\* BEGIN AGENT PROOF EWD840/EWD840_TerminationDetection.tla
<1>1. Init => EwdInv
  BY SMTT("r10") DEF Init, EwdInv
<1>2. EwdTypeOK /\ EwdInv /\ [Next]_vars => EwdInv'
  <2> SUFFICES ASSUME EwdTypeOK, EwdInv, [Next]_vars PROVE EwdInv'
    BY SMTT("r10")
  <2> USE NAssumption DEF EwdTypeOK, Nodes, Color
  <2>1. CASE InitiateProbe
    BY <2>1, SMTT("r10") DEF InitiateProbe, EwdInv
  <2>2. ASSUME NEW i \in Nodes \ {0}, PassToken(i)
        PROVE EwdInv'
    BY <2>2, SMTT("r10") DEF PassToken, EwdInv
  <2>3. ASSUME NEW i \in Nodes, SendMsg(i)
        PROVE EwdInv'
    BY <2>3, SMTT("r10") DEF SendMsg, EwdInv
  <2>4. ASSUME NEW i \in Nodes, Deactivate(i)
        PROVE EwdInv'
    BY <2>4, SMTT("r10") DEF Deactivate, EwdInv
  <2>5. CASE UNCHANGED vars
    BY <2>5, SMTT("r10") DEF vars, EwdInv
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r10") DEF Next, Controlled, Environment
<1>3. EwdTypeOK /\ EwdInv => TerminationDetection
  BY NAssumption, SMTT("r10") DEF EwdTypeOK, EwdInv, TerminationDetection, terminationDetected, Nodes
<1> QED
  BY <1>1, <1>2, <1>3, EwdTypeCorrect, PTL DEF Spec
\* END AGENT PROOF EWD840/EWD840_TerminationDetection.tla
====
