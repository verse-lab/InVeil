---- MODULE ParReachProofs ----
EXTENDS ParReachProofsDefs

\* BEGIN AGENT HELPERS
PRTypeOK == /\ marked \in SUBSET Nodes
            /\ vroot \in SUBSET Nodes
            /\ u \in [Procs -> Nodes]
            /\ toVroot \in [Procs -> SUBSET Nodes]
            /\ pc \in [Procs -> {"a", "b", "c", "Done"}]

PRInv == /\ PRTypeOK
         /\ \A q \in Procs : pc[q] # "c" => toVroot[q] = {}
         /\ \A q \in Procs : pc[q] = "b" => u[q] \in vroot \cup marked

LEMMA PRInitInv == Init => PRInv
  BY RootAssump DEF Init, PRInv, PRTypeOK, ProcSet

LEMMA PRInitRef == Init => R!Init
  <1> SUFFICES ASSUME Init PROVE R!Init
    OBVIOUS
  <1>1. marked = {}
    BY DEF Init
  <1>2. vrootBar = {Root}
    <2>1. UNION {toVroot[i] : i \in Procs} = {}
      BY DEF Init
    <2>2. QED
      BY <2>1 DEF Init, vrootBar
  <1>3. pcBar = "a"
    BY ProcsAssump DEF Init, pcBar, ProcSet
  <1>4. QED
    BY <1>1, <1>2, <1>3 DEF R!Init

LEMMA PRNextInv == PRInv /\ [Next]_vars => PRInv'
  <1> SUFFICES ASSUME PRInv, [Next]_vars PROVE PRInv'
    OBVIOUS
  <1> USE DEF PRInv, PRTypeOK
  <1>1. ASSUME NEW self \in Procs, a(self) PROVE PRInv'
    BY <1>1 DEF a
  <1>2. ASSUME NEW self \in Procs, b(self) PROVE PRInv'
    BY <1>2, SuccAssump DEF b
  <1>3. ASSUME NEW self \in Procs, c(self) PROVE PRInv'
    BY <1>3 DEF c
  <1>4. CASE Terminating
    BY <1>4 DEF Terminating, vars
  <1>5. CASE UNCHANGED vars
    BY <1>5 DEF vars
  <1>6. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next, p

LEMMA PRNextRef == PRInv /\ [Next]_vars => [R!Next]_R!vars
  <1> SUFFICES ASSUME PRInv, [Next]_vars PROVE [R!Next]_R!vars
    OBVIOUS
  <1> USE DEF PRInv, PRTypeOK
  <1>1. ASSUME NEW self \in Procs, a(self) PROVE [R!Next]_R!vars
    <2>1. CASE vroot # {}
      <3>1. vrootBar' = vrootBar
        BY <1>1 DEF a, vrootBar
      <3>2. pcBar' = pcBar
        BY <1>1, <2>1 DEF a, pcBar
      <3>3. QED
        BY <1>1, <3>1, <3>2 DEF a, R!vars
    <2>2. CASE vroot = {}
      <3>1. CASE \A q \in Procs \ {self} : pc[q] = "Done"
        <4>1. vrootBar = {}
          BY <1>1, <2>2, <3>1 DEF a, vrootBar
        <4>2. vrootBar' = vrootBar
          BY <1>1 DEF a, vrootBar
        <4>3. pcBar = "a"
          BY <1>1 DEF a, pcBar
        <4>4. pcBar' = "Done"
          BY <1>1, <2>2, <3>1 DEF a, pcBar
        <4>5. R!a
          BY <1>1, <4>1, <4>2, <4>3, <4>4 DEF a, R!a
        <4>6. QED
          BY <4>5 DEF R!Next
      <3>2. CASE ~ \A q \in Procs \ {self} : pc[q] = "Done"
        <4>2. vrootBar' = vrootBar
          BY <1>1 DEF a, vrootBar
        <4>3. pcBar = "a"
          BY <1>1 DEF a, pcBar
        <4>4. pcBar' = "a"
          BY <1>1, <2>2, <3>2 DEF a, pcBar
        <4>5. QED
          BY <1>1, <4>2, <4>3, <4>4 DEF a, R!vars
      <3>3. QED
        BY <3>1, <3>2
    <2>3. QED
      BY <2>1, <2>2
  <1>2. ASSUME NEW self \in Procs, b(self) PROVE [R!Next]_R!vars
    <2>0. pcBar = "a" /\ pcBar' = "a"
      BY <1>2 DEF b, pcBar
    <2>1. CASE u[self] \notin marked
      <3>1. u[self] \in vrootBar
        BY <1>2, <2>1 DEF b, vrootBar
      <3>2. vrootBar' = vrootBar \cup Succ[u[self]]
        BY <1>2, <2>1 DEF b, vrootBar
      <3>3. marked' = marked \cup {u[self]}
        BY <1>2, <2>1 DEF b
      <3>4. R!a
        BY <2>0, <2>1, <3>1, <3>2, <3>3 DEF R!a
      <3>5. QED
        BY <3>4 DEF R!Next
    <2>2. CASE u[self] \in marked
      <3>1. CASE u[self] \in vroot /\ \A i \in Procs : u[self] \notin toVroot[i]
        <4>1. u[self] \in vrootBar
          BY <1>2, <3>1 DEF vrootBar
        <4>2. vrootBar' = vrootBar \ {u[self]}
          BY <1>2, <2>2, <3>1 DEF b, vrootBar
        <4>3. marked' = marked
          BY <1>2, <2>2 DEF b
        <4>4. R!a
          BY <2>0, <2>2, <4>1, <4>2, <4>3 DEF R!a
        <4>5. QED
          BY <4>4 DEF R!Next
      <3>2. CASE ~(u[self] \in vroot /\ \A i \in Procs : u[self] \notin toVroot[i])
        <4>1. vrootBar' = vrootBar
          BY <1>2, <2>2, <3>2 DEF b, vrootBar
        <4>2. marked' = marked
          BY <1>2, <2>2 DEF b
        <4>3. QED
          BY <2>0, <4>1, <4>2 DEF R!vars
      <3>3. QED
        BY <3>1, <3>2
    <2>3. QED
      BY <2>1, <2>2
  <1>3. ASSUME NEW self \in Procs, c(self) PROVE [R!Next]_R!vars
    <2>0. pcBar = "a" /\ pcBar' = "a"
      BY <1>3 DEF c, pcBar
    <2>1. vrootBar' = vrootBar
      BY <1>3 DEF c, vrootBar
    <2>2. QED
      BY <1>3, <2>0, <2>1 DEF c, R!vars
  <1>4. CASE Terminating
    BY <1>4 DEF Terminating, vars, R!vars, vrootBar, pcBar
  <1>5. CASE UNCHANGED vars
    BY <1>5 DEF vars, R!vars, vrootBar, pcBar
  <1>6. QED
    BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Next, p
\* END AGENT HELPERS

THEOREM Spec => R!Init /\ [][R!Next]_R!vars
\* BEGIN AGENT PROOF tlaplus_examples_MisraReachability/ParReachProofs_line18.tla
<1>1. Init /\ [][Next]_vars => R!Init /\ [][R!Next]_R!vars
  BY PRInitInv, PRInitRef, PRNextInv, PRNextRef, PTL
<1>2. QED
  BY <1>1 DEF Spec
\* END AGENT PROOF tlaplus_examples_MisraReachability/ParReachProofs_line18.tla
====
