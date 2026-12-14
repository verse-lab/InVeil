---- MODULE EWD840_proof ----
EXTENDS EWD840_proofDefs

\* BEGIN AGENT HELPERS
TypeOK ==
  /\ active \in [Node -> BOOLEAN]
  /\ color \in [Node -> Color]
  /\ tpos \in Node
  /\ tcolor \in Color

Inv ==
  \/ \A i \in Node : tpos < i => ~ active[i]
  \/ \E j \in 0 .. tpos : color[j] = "black"
  \/ tcolor = "black"

LEMMA TypeStep == TypeOK /\ [Next]_vars => TypeOK'
<1>. SUFFICES ASSUME TypeOK, [Next]_vars PROVE TypeOK'
  OBVIOUS
<1>. USE NAssumption DEF TypeOK, Node, Color
<1>1. CASE InitiateProbe
  BY <1>1 DEF InitiateProbe
<1>2. ASSUME NEW i \in Node \ {0}, PassToken(i)
      PROVE  TypeOK'
  BY <1>2 DEF PassToken
<1>3. ASSUME NEW i \in Node, SendMsg(i)
      PROVE  TypeOK'
  BY <1>3 DEF SendMsg
<1>4. ASSUME NEW i \in Node, Deactivate(i)
      PROVE  TypeOK'
  BY <1>4 DEF Deactivate
<1>5. CASE UNCHANGED vars
  BY <1>5 DEF vars
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next, System, Environment

LEMMA TypeCorrect == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK, Color
<1>. QED  BY <1>1, TypeStep, PTL DEF Spec

LEMMA InvInit == Init => Inv
BY DEF Init, Inv

LEMMA InvStep == TypeOK /\ Inv /\ [Next]_vars => Inv'
<1>. SUFFICES ASSUME TypeOK, Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1>. USE NAssumption DEF TypeOK, Node, Color
<1>1. CASE InitiateProbe
  BY <1>1 DEF InitiateProbe, Inv
<1>2. ASSUME NEW i \in Node \ {0}, PassToken(i)
      PROVE  Inv'
  BY <1>2 DEF PassToken, Inv
<1>3. ASSUME NEW i \in Node, SendMsg(i)
      PROVE  Inv'
  BY <1>3 DEF SendMsg, Inv
<1>4. ASSUME NEW i \in Node, Deactivate(i)
      PROVE  Inv'
  BY <1>4 DEF Deactivate, Inv
<1>5. CASE UNCHANGED vars
  BY <1>5 DEF vars, Inv
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next, System, Environment

LEMMA InvCorrect == Inv => TerminationDetection
BY NAssumption DEF Inv, TerminationDetection, terminationDetected, terminated, Node

LEMMA InvInvariant == Spec => []Inv
BY InvInit, InvStep, TypeCorrect, PTL DEF Spec

(***************************************************************************)
(* Liveness: once all nodes are passive, termination is eventually         *)
(* detected.  The measure Mu decreases with every token step.              *)
(***************************************************************************)
TokClean == tcolor = "white" /\ \A j \in 0 .. tpos : color[j] = "white"
RestClean == \A j \in Node : tpos < j => color[j] = "white"
Mu == IF TokClean THEN tpos ELSE IF RestClean THEN tpos + N ELSE tpos + 2 * N

LiveC(n) == TypeOK /\ terminated /\ Mu <= n
LiveP(n) == TypeOK /\ terminated /\ ~ terminationDetected /\ Mu = n
LSpec == []TypeOK /\ [][Next]_vars /\ WF_vars(System)
LiveIndHyp(n) == LSpec => (LiveC(n) ~> terminationDetected)

LEMMA MuBound == TypeOK => Mu \in Nat /\ Mu <= 3 * N
BY NAssumption DEF TypeOK, Node, Mu

LEMMA SysDecrease == TypeOK /\ System => Mu' \in Nat /\ Mu' < Mu
<1>. SUFFICES ASSUME TypeOK, System PROVE Mu' \in Nat /\ Mu' < Mu
  OBVIOUS
<1>0. TypeOK'
  BY TypeStep DEF Next
<1>. USE NAssumption DEF TypeOK, Node, Color
<1>1. Mu' \in Nat
  BY <1>0 DEF Mu
<1>2. CASE InitiateProbe
  <2>. USE <1>2 DEF InitiateProbe
  <2>1. ~ TokClean
    BY DEF TokClean
  <2>2. RestClean'
    BY DEF RestClean
  <2>3. CASE RestClean
    <3>1. TokClean'
      BY <2>3 DEF TokClean, RestClean
    <3>. QED  BY <1>1, <2>1, <2>3, <3>1 DEF Mu
  <2>4. CASE ~ RestClean
    BY <1>1, <2>1, <2>2, <2>4 DEF Mu
  <2>. QED  BY <2>3, <2>4
<1>3. ASSUME NEW i \in Node \ {0}, PassToken(i)
      PROVE  Mu' < Mu
  <2>. USE <1>3 DEF PassToken
  <2>1. TokClean => TokClean'
    BY DEF TokClean
  <2>2. RestClean => RestClean'
    BY DEF RestClean
  <2>. QED  BY <1>1, <2>1, <2>2 DEF Mu
<1>. QED  BY <1>1, <1>2, <1>3 DEF System

LEMMA StepSys ==
  ASSUME NEW n \in Nat
  PROVE  LiveP(n+1) /\ System => LiveC(n)'
<1>. SUFFICES ASSUME LiveP(n+1), System PROVE LiveC(n)'
  OBVIOUS
<1>1. Mu' \in Nat /\ Mu' < Mu
  BY SysDecrease DEF LiveP
<1>2. terminated'
  BY DEF LiveP, System, InitiateProbe, PassToken, terminated
<1>3. TypeOK'
  BY TypeStep DEF LiveP, Next
<1>. QED  BY <1>1, <1>2, <1>3 DEF LiveC, LiveP

LEMMA StepNext ==
  ASSUME NEW n \in Nat
  PROVE  LiveP(n+1) /\ [Next]_vars => LiveP(n+1)' \/ (terminationDetected \/ LiveC(n))'
<1>. SUFFICES ASSUME LiveP(n+1), [Next]_vars
              PROVE  LiveP(n+1)' \/ (terminationDetected \/ LiveC(n))'
  OBVIOUS
<1>1. CASE System
  BY <1>1, StepSys
<1>2. CASE Environment
  BY <1>2 DEF Environment, SendMsg, Deactivate, LiveP, terminated
<1>3. CASE UNCHANGED vars
  BY <1>3 DEF vars, LiveP, TypeOK, terminated, terminationDetected, Mu, TokClean, RestClean
<1>. QED  BY <1>1, <1>2, <1>3 DEF Next

LEMMA SystemEnabled ==
  TypeOK /\ terminated /\ ~ terminationDetected => ENABLED <<System>>_vars
<1>. SUFFICES ASSUME TypeOK, terminated, ~ terminationDetected
              PROVE  ENABLED <<System>>_vars
  OBVIOUS
<1>. USE NAssumption DEF TypeOK, Node, Color
<1>1. CASE tpos = 0
  <2>1. tcolor = "black" \/ color[0] = "black"
    BY <1>1 DEF terminationDetected, terminated
  <2>. QED  BY <1>1, <2>1, ExpandENABLED DEF System, InitiateProbe, PassToken, vars
<1>2. CASE tpos # 0
  <2>1. ~ active[tpos]
    BY DEF terminated
  <2>. QED  BY <1>2, <2>1, ExpandENABLED DEF System, InitiateProbe, PassToken, vars
<1>. QED  BY <1>1, <1>2

LEMMA LiveC0 == LiveC(0) => terminationDetected
<1>. SUFFICES ASSUME TypeOK, terminated, Mu <= 0 PROVE terminationDetected
  BY DEF LiveC
<1>. USE NAssumption DEF TypeOK, Node
<1>1. TokClean /\ tpos = 0
  BY DEF Mu
<1>2. ~ active[0]
  BY DEF terminated
<1>. QED  BY <1>1, <1>2 DEF TokClean, terminationDetected

LEMMA LiveDecomp ==
  ASSUME NEW n \in Nat
  PROVE  LiveC(n+1) => LiveC(n) \/ terminationDetected \/ LiveP(n+1)
BY MuBound DEF LiveC, LiveP

LEMMA WF1Inst ==
  ASSUME NEW n \in Nat
  PROVE  LSpec => (LiveP(n+1) ~> (terminationDetected \/ LiveC(n)))
<1>1. LiveP(n+1) /\ [Next]_vars => LiveP(n+1)' \/ (terminationDetected \/ LiveC(n))'
  BY StepNext
<1>2. LiveP(n+1) /\ <<System>>_vars => (terminationDetected \/ LiveC(n))'
  BY StepSys
<1>3. LiveP(n+1) => ENABLED <<System>>_vars
  BY SystemEnabled DEF LiveP
<1>. QED  BY <1>1, <1>2, <1>3, PTL DEF LSpec

LEMMA LiveInd == \A n \in Nat : LiveIndHyp(n)
<1>1. LiveIndHyp(0)
  <2>1. LiveC(0) => terminationDetected
    BY LiveC0
  <2>. QED  BY <2>1, PTL DEF LiveIndHyp
<1>2. ASSUME NEW n \in Nat
      PROVE  LiveIndHyp(n) => LiveIndHyp(n+1)
  <2>1. LSpec => (LiveP(n+1) ~> (terminationDetected \/ LiveC(n)))
    BY WF1Inst
  <2>2. LiveC(n+1) => LiveC(n) \/ terminationDetected \/ LiveP(n+1)
    BY LiveDecomp
  <2>. QED  BY <2>1, <2>2, PTL DEF LiveIndHyp
<1>. QED  BY <1>1, <1>2, NatInduction

LEMMA Liveness == Spec => (terminated ~> terminationDetected)
<1>1. Spec => LSpec
  BY TypeCorrect, PTL DEF Spec, LSpec
<1>2. LiveIndHyp(3 * N)
  BY LiveInd, NAssumption
<1>3. TypeOK /\ terminated => LiveC(3 * N)
  BY MuBound DEF LiveC
<1>. QED  BY <1>1, <1>2, <1>3, PTL DEF LSpec, LiveIndHyp
\* END AGENT HELPERS

THEOREM Safety == Spec => []TerminationDetection
\* BEGIN AGENT PROOF tlaplus_examples_ewd840/EWD840_proof_Safety.tla
BY InvInvariant, InvCorrect, PTL
\* END AGENT PROOF tlaplus_examples_ewd840/EWD840_proof_Safety.tla

THEOREM Spec => TD!Spec
\* BEGIN AGENT PROOF tlaplus_examples_ewd840/EWD840_proof_TD_Spec.tla
<1>. USE NAssumption
<1>1. Init => TD!Init
  BY DEF Init, TD!Init, terminationDetected, TD!terminated, TD!Node, Node
<1>2. TypeOK /\ Inv /\ Inv' /\ [Next]_vars => [TD!Next]_TD!vars
  <2>. SUFFICES ASSUME TypeOK, Inv, Inv', [Next]_vars
                PROVE  [TD!Next]_TD!vars
    OBVIOUS
  <2>0. /\ terminationDetected => terminated
        /\ terminationDetected' => terminated'
    BY InvCorrect DEF Inv, TerminationDetection, terminationDetected, terminated, Node
  <2>. USE DEF TypeOK, Node, TD!Node, Color
  <2>1. CASE InitiateProbe
    <3>1. ~ terminationDetected
      BY <2>1 DEF InitiateProbe, terminationDetected
    <3>2. CASE terminationDetected'
      <4>1. TD!terminated
        BY <2>0, <2>1, <3>2 DEF InitiateProbe, terminated, TD!terminated
      <4>. QED  BY <2>1, <3>2, <4>1 DEF InitiateProbe, TD!Next, TD!DetectTermination, terminationDetected
    <3>3. CASE ~ terminationDetected'
      BY <2>1, <3>1, <3>3 DEF InitiateProbe, TD!vars, terminationDetected
    <3>. QED  BY <3>2, <3>3
  <2>2. ASSUME NEW i \in Node \ {0}, PassToken(i)
        PROVE  [TD!Next]_TD!vars
    <3>1. ~ terminationDetected
      BY <2>2 DEF PassToken, terminationDetected
    <3>2. CASE terminationDetected'
      <4>1. TD!terminated
        BY <2>0, <2>2, <3>2 DEF PassToken, terminated, TD!terminated
      <4>. QED  BY <2>2, <3>2, <4>1 DEF PassToken, TD!Next, TD!DetectTermination, terminationDetected
    <3>3. CASE ~ terminationDetected'
      BY <2>2, <3>1, <3>3 DEF PassToken, TD!vars, terminationDetected
    <3>. QED  BY <3>2, <3>3
  <2>3. ASSUME NEW i \in Node, SendMsg(i)
        PROVE  [TD!Next]_TD!vars
    <3>1. PICK j \in Node \ {i} :
             /\ active' = [active EXCEPT ![j] = TRUE]
             /\ color' = [color EXCEPT ![i] = IF j>i THEN "black" ELSE @]
      BY <2>3 DEF SendMsg
    <3>2. ~ terminationDetected
      BY <2>0, <2>3 DEF SendMsg, terminated
    <3>3. ~ terminationDetected'
      BY <2>0, <3>1 DEF terminated
    <3>4. TD!Wakeup(i, j)
      BY <2>3, <3>1, <3>2, <3>3 DEF SendMsg, TD!Wakeup, terminationDetected
    <3>. QED  BY <3>4 DEF TD!Next
  <2>4. ASSUME NEW i \in Node, Deactivate(i)
        PROVE  [TD!Next]_TD!vars
    <3>1. ~ terminationDetected
      BY <2>0, <2>4 DEF Deactivate, terminated
    <3>2. terminationDetected' \in {terminationDetected, TD!terminated'}
      BY <2>0, <3>1 DEF terminated, TD!terminated, terminationDetected
    <3>3. TD!Terminate(i)
      BY <2>4, <3>2 DEF Deactivate, TD!Terminate
    <3>. QED  BY <3>3 DEF TD!Next
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars, TD!vars, terminationDetected
  <2>. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next, System, Environment
<1>3. ENABLED <<TD!DetectTermination>>_TD!vars => terminated /\ ~ terminationDetected
  BY ExpandENABLED DEF TD!DetectTermination, TD!vars, TD!terminated, TD!Node,
                       terminated, Node, terminationDetected
<1>. QED
  BY <1>1, <1>2, <1>3, Liveness, TypeCorrect, InvInvariant, PTL DEF Spec, TD!Spec
\* END AGENT PROOF tlaplus_examples_ewd840/EWD840_proof_TD_Spec.tla
====
