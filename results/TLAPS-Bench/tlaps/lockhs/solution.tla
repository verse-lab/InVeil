---- MODULE LockHS ----
EXTENDS LockHSDefs

\* BEGIN AGENT HELPERS
LHSA_RecSet == [id : {"l1"}, ctxt : ProcSet, val : {1, 2}]

LHSA_Inv ==
  /\ pc \in [ProcSet -> {"l0", "l1", "cs", "l2"}]
  /\ lock \in {0, 1}
  /\ s \in {top} \cup LHSA_RecSet
  /\ s # top => pc[s.ctxt] = "cs"
  /\ lock = 1 => \A p \in ProcSet : pc[p] \in {"l0", "l1"}
  /\ \A p, q \in ProcSet : p # q => ~(pc[p] \in {"cs", "l2"} /\ pc[q] \in {"cs", "l2"})

LHSA_pcBar == [p \in ProcSet |-> pc_translation(p, pc[p], s)]
LHSA_cBar == [p \in ProcSet |-> c_translation(pc_translation(p, pc[p], s))]

LEMMA LHSA_TopNotRec == \A r \in LHSA_RecSet : r # top
<1> SUFFICES ASSUME NEW r \in LHSA_RecSet, r = top PROVE FALSE
  BY SMTT("r30")
<1>1. DOMAIN r = {"id", "ctxt", "val"} BY SMTT("r30") DEF LHSA_RecSet
<1>2. DOMAIN top = {"top"} BY SMTT("r30") DEF top
<1>3. "id" \in DOMAIN top BY <1>1, SMTT("r30")
<1> QED BY <1>2, <1>3, SMTT("r30")

LEMMA LHSA_InitInv == InitHS => LHSA_Inv
BY SMTT("r30") DEF InitHS, Init, LHSA_Inv, LHSA_RecSet, ProcSet

LEMMA LHSA_NextInv == LHSA_Inv /\ [NextHS]_<<vars, h_turn, s>> => LHSA_Inv'
<1> SUFFICES ASSUME LHSA_Inv, [NextHS]_<<vars, h_turn, s>> PROVE LHSA_Inv'
  BY SMTT("r30")
<1>1. CASE UNCHANGED <<vars, h_turn, s>>
  BY <1>1, SMTT("r30") DEF LHSA_Inv, vars, LHSA_RecSet
<1>2. CASE NextHS
  <2>1. PICK self \in 1..2 : procHS(self) BY <1>2, SMTT("r30") DEF NextHS
  <2>2. CASE NoStutter(NoHistoryChange(l0(self)))
    BY <2>2, SMTT("r30") DEF NoStutter, NoHistoryChange, l0, LHSA_Inv, ProcSet, LHSA_RecSet
  <2>3. CASE l1HS(self)
    <3>1. CASE s = top
      <4>1. l1(self) /\ s' = [id |-> "l1", ctxt |-> self, val |-> 2]
        BY <2>3, <3>1, SMTT("r30") DEF l1HS, PostStutter
      <4>2. s' \in LHSA_RecSet BY <4>1, SMTT("r30") DEF LHSA_RecSet, ProcSet
      <4>3. s' # top BY <4>2, LHSA_TopNotRec, SMTT("r30")
      <4> QED BY <4>1, <4>2, <4>3, SMTT("r30") DEF l1, LHSA_Inv, ProcSet
    <3>2. CASE s # top
      <4>1. s \in LHSA_RecSet BY <3>2, SMTT("r30") DEF LHSA_Inv
      <4>2. /\ s.ctxt = self
            /\ pc' = pc
            /\ lock' = lock
            /\ s' = IF s.val = 1 THEN top ELSE [s EXCEPT !.val = s.val - 1]
        BY <2>3, <3>2, SMTT("r30") DEF l1HS, PostStutter, vars
      <4>3. CASE s.val = 1
        BY <4>2, <4>3, SMTT("r30") DEF LHSA_Inv
      <4>4. CASE s.val # 1
        <5>1. s.val = 2 BY <4>1, <4>4, SMTT("r30") DEF LHSA_RecSet
        <5>2. s' = [s EXCEPT !.val = 1] BY <4>2, <4>4, <5>1, SMTT("r30")
        <5>3. s' \in LHSA_RecSet BY <4>1, <5>2, SMTT("r30") DEF LHSA_RecSet
        <5>4. s' # top BY <5>3, LHSA_TopNotRec, SMTT("r30")
        <5>5. s'.ctxt = s.ctxt BY <5>2, <4>1, SMTT("r30") DEF LHSA_RecSet
        <5> QED BY <4>2, <5>3, <5>4, <5>5, <3>2, SMTT("r30") DEF LHSA_Inv
      <4> QED BY <4>3, <4>4, SMTT("r30")
    <3> QED BY <3>1, <3>2, SMTT("r30")
  <2>4. CASE NoStutter(NoHistoryChange(cs(self)))
    BY <2>4, SMTT("r30") DEF NoStutter, NoHistoryChange, cs, LHSA_Inv, ProcSet, LHSA_RecSet
  <2>5. CASE NoStutter(NoHistoryChange(l2(self)))
    BY <2>5, SMTT("r30") DEF NoStutter, NoHistoryChange, l2, LHSA_Inv, ProcSet, LHSA_RecSet
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r30") DEF procHS
<1> QED BY <1>1, <1>2, SMTT("r30")

LEMMA LHSA_SpecInv == SpecHS => []LHSA_Inv
BY LHSA_InitInv, LHSA_NextInv, PTL DEF SpecHS

LEMMA LHSA_InitRef == InitHS => P!Init
BY SMTT("r30") DEF InitHS, Init, P!Init, ProcSet, P!ProcSet, pc_translation, c_translation

LEMMA LHSA_NextRef == LHSA_Inv /\ [NextHS]_<<vars, h_turn, s>> => [P!Next]_P!vars
<1> SUFFICES ASSUME LHSA_Inv, [NextHS]_<<vars, h_turn, s>> PROVE [P!Next]_P!vars
  BY SMTT("r30")
<1>1. CASE UNCHANGED <<vars, h_turn, s>>
  <2>1. pc' = pc /\ s' = s /\ h_turn' = h_turn BY <1>1, SMTT("r30") DEF vars
  <2>2. LHSA_pcBar' = LHSA_pcBar /\ LHSA_cBar' = LHSA_cBar
    BY <2>1, SMTT("r30") DEF LHSA_pcBar, LHSA_cBar
  <2> QED BY <2>1, <2>2, SMTT("r30") DEF P!vars, LHSA_pcBar, LHSA_cBar
<1>2. CASE NextHS
  <2>1. PICK self \in 1..2 : procHS(self) BY <1>2, SMTT("r30") DEF NextHS
  <2>2. CASE NoStutter(NoHistoryChange(l0(self)))
    <3>0. s = top /\ s' = s /\ h_turn' = h_turn /\ pc[self] = "l0"
          /\ pc' = [pc EXCEPT ![self] = "l1"]
      BY <2>2, SMTT("r30") DEF NoStutter, NoHistoryChange, l0
    <3>1. LHSA_pcBar[self] = "a0"
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>2. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "a1"]
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>3. LHSA_cBar' = LHSA_cBar
      BY <3>0, SMTT("r30") DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet
    <3>4. P!a0(self) BY <3>0, <3>1, <3>2, <3>3, SMTT("r30") DEF P!a0, LHSA_pcBar, LHSA_cBar
    <3> QED BY <3>4, SMTT("r30") DEF P!Next, P!proc
  <2>3. CASE l1HS(self)
    <3>1. CASE s = top
      <4>1. l1(self) /\ s' = [id |-> "l1", ctxt |-> self, val |-> 2]
        BY <2>3, <3>1, SMTT("r30") DEF l1HS, PostStutter
      <4>2. s' \in LHSA_RecSet BY <4>1, SMTT("r30") DEF LHSA_RecSet, ProcSet
      <4>3. s' # top BY <4>2, LHSA_TopNotRec, SMTT("r30")
      <4>4. h_turn' = h_turn BY <2>3, <4>1, SMTT("r30") DEF l1HS
      <4>5. pc[self] = "l1" /\ pc' = [pc EXCEPT ![self] = "cs"] BY <4>1, SMTT("r30") DEF l1
      <4>6. LHSA_pcBar[self] = "a1"
        BY <4>5, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
      <4>7. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "a2"]
        BY <3>1, <4>1, <4>3, <4>5, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
      <4>8. LHSA_cBar' = [LHSA_cBar EXCEPT ![self] = TRUE]
        BY <3>1, <4>1, <4>3, <4>5, SMTT("r30") DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet
      <4>9. P!a1(self) BY <4>4, <4>6, <4>7, <4>8, SMTT("r30") DEF P!a1, LHSA_pcBar, LHSA_cBar
      <4> QED BY <4>9, SMTT("r30") DEF P!Next, P!proc
    <3>2. CASE s # top
      <4>1. s \in LHSA_RecSet BY <3>2, SMTT("r30") DEF LHSA_Inv
      <4>2. /\ s.ctxt = self
            /\ pc' = pc
            /\ lock' = lock
            /\ s' = IF s.val = 1 THEN top ELSE [s EXCEPT !.val = s.val - 1]
        BY <2>3, <3>2, SMTT("r30") DEF l1HS, PostStutter, vars
      <4>3. pc[self] = "cs" BY <3>2, <4>2, SMTT("r30") DEF LHSA_Inv
      <4>4. CASE s.val = 2
        <5>1. s' = [s EXCEPT !.val = 1] BY <4>2, <4>4, SMTT("r30")
        <5>2. s' \in LHSA_RecSet BY <4>1, <5>1, SMTT("r30") DEF LHSA_RecSet
        <5>3. s' # top BY <5>2, LHSA_TopNotRec, SMTT("r30")
        <5>4. s'.ctxt = self /\ s'.val = 1 BY <5>1, <4>1, <4>2, SMTT("r30") DEF LHSA_RecSet
        <5>5. h_turn' = Other(self) BY <2>3, <5>3, <5>4, SMTT("r30") DEF l1HS
        <5>6. LHSA_pcBar[self] = "a2"
          BY <3>2, <4>2, <4>3, <4>4, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
        <5>7. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "a3"]
          BY <3>2, <4>1, <4>2, <4>3, <5>3, <5>4, SMTT("r30")
          DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet, LHSA_RecSet
        <5>8. LHSA_cBar' = LHSA_cBar
          BY <3>2, <4>1, <4>2, <4>3, <4>4, <5>3, <5>4, SMTT("r30")
          DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet, LHSA_RecSet
        <5>9. P!a2(self) BY <5>5, <5>6, <5>7, <5>8, SMTT("r30") DEF P!a2, LHSA_pcBar, LHSA_cBar, Other, P!Other
        <5> QED BY <5>9, SMTT("r30") DEF P!Next, P!proc
      <4>5. CASE s.val = 1
        <5>1. s' = top BY <4>2, <4>5, SMTT("r30")
        <5>2. h_turn' = h_turn BY <2>3, <5>1, SMTT("r30") DEF l1HS
        <5>3. LHSA_pcBar[self] = "a3"
          BY <3>2, <4>2, <4>3, <4>5, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
        <5>4. pc[P!Other(self)] \in {"l0", "l1"}
          BY <4>3, SMTT("r30") DEF LHSA_Inv, P!Other, ProcSet
        <5>5. ~LHSA_cBar[P!Other(self)]
          BY <5>4, SMTT("r30") DEF LHSA_cBar, pc_translation, c_translation, P!Other, ProcSet
        <5>6. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "cs"]
          BY <3>2, <4>1, <4>2, <4>3, <5>1, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet, LHSA_RecSet
        <5>7. LHSA_cBar' = LHSA_cBar
          BY <3>2, <4>1, <4>2, <4>3, <4>5, <5>1, SMTT("r30")
          DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet, LHSA_RecSet
        <5>8. P!a3(self) BY <5>2, <5>3, <5>5, <5>6, <5>7, SMTT("r30") DEF P!a3, LHSA_pcBar, LHSA_cBar
        <5> QED BY <5>8, SMTT("r30") DEF P!Next, P!proc
      <4> QED BY <4>1, <4>4, <4>5, SMTT("r30") DEF LHSA_RecSet
    <3> QED BY <3>1, <3>2, SMTT("r30")
  <2>4. CASE NoStutter(NoHistoryChange(cs(self)))
    <3>0. s = top /\ s' = s /\ h_turn' = h_turn /\ pc[self] = "cs"
          /\ pc' = [pc EXCEPT ![self] = "l2"]
      BY <2>4, SMTT("r30") DEF NoStutter, NoHistoryChange, cs
    <3>1. LHSA_pcBar[self] = "cs"
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>2. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "a4"]
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>3. LHSA_cBar' = LHSA_cBar
      BY <3>0, SMTT("r30") DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet
    <3>4. P!cs(self) BY <3>0, <3>1, <3>2, <3>3, SMTT("r30") DEF P!cs, LHSA_pcBar, LHSA_cBar
    <3> QED BY <3>4, SMTT("r30") DEF P!Next, P!proc
  <2>5. CASE NoStutter(NoHistoryChange(l2(self)))
    <3>0. s = top /\ s' = s /\ h_turn' = h_turn /\ pc[self] = "l2"
          /\ pc' = [pc EXCEPT ![self] = "l0"]
      BY <2>5, SMTT("r30") DEF NoStutter, NoHistoryChange, l2
    <3>1. LHSA_pcBar[self] = "a4"
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>2. LHSA_pcBar' = [LHSA_pcBar EXCEPT ![self] = "a0"]
      BY <3>0, SMTT("r30") DEF LHSA_pcBar, LHSA_Inv, pc_translation, ProcSet
    <3>3. LHSA_cBar' = [LHSA_cBar EXCEPT ![self] = FALSE]
      BY <3>0, SMTT("r30") DEF LHSA_cBar, LHSA_Inv, pc_translation, c_translation, ProcSet
    <3>4. P!a4(self) BY <3>0, <3>1, <3>2, <3>3, SMTT("r30") DEF P!a4, LHSA_pcBar, LHSA_cBar
    <3> QED BY <3>4, SMTT("r30") DEF P!Next, P!proc
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, SMTT("r30") DEF procHS
<1> QED BY <1>1, <1>2, SMTT("r30")
\* END AGENT HELPERS

THEOREM StutterConstantCondition(1..2, 1, LAMBDA j : j-1)
\* BEGIN AGENT PROOF tlaplus_examples_locks_auxiliary_vars/LockHS_line31.tla
<1> DEFINE LHSA_IDec(S) == {sig \in (1..2) \ S : sig - 1 \in S}
           LHSA_Df(f, n) == IF n = 0 THEN {1} ELSE f[n-1] \cup LHSA_IDec(f[n-1])
           LHSA_RR[n \in Nat] == LHSA_Df(LHSA_RR, n)
<1>1. LHSA_RR = [n \in Nat |-> LHSA_Df(LHSA_RR, n)]
  <2>1. ASSUME NEW n \in Nat, NEW g, NEW h, \A i \in 0..(n-1) : g[i] = h[i]
        PROVE LHSA_Df(g, n) = LHSA_Df(h, n)
    <3>1. CASE n = 0 BY <3>1, SMTT("r30")
    <3>2. CASE n # 0
       <4>1. n - 1 \in 0..(n-1) BY <3>2, SMTT("r30")
       <4>2. g[n-1] = h[n-1] BY <2>1, <4>1, SMTT("r30")
       <4> QED BY <4>2, <3>2, Zenon
    <3> QED BY <3>1, <3>2, SMTT("r30")
  <2> HIDE DEF LHSA_Df
  <2> QED BY <2>1, RecursiveFcnOfNat, Isa
<1> HIDE DEF LHSA_RR
<1>2. \A n \in Nat : LHSA_RR[n] = IF n = 0 THEN {1}
                                 ELSE LHSA_RR[n-1] \cup LHSA_IDec(LHSA_RR[n-1])
  BY <1>1, SMTT("r30")
<1> HIDE DEF LHSA_Df, LHSA_IDec
<1>3. LHSA_RR[0] = {1} BY <1>2, Zenon
<1>4. LHSA_IDec({1}) = {2} BY SMTT("r30") DEF LHSA_IDec
<1>5. LHSA_RR[1] = {1, 2}
  <2>1. LHSA_RR[1] = LHSA_RR[0] \cup LHSA_IDec(LHSA_RR[0]) BY <1>2, SMTT("r30")
  <2> QED BY <2>1, <1>3, <1>4, SMTT("r30")
<1>6. \A S \in SUBSET (1..2) : S \cup LHSA_IDec(S) \subseteq 1..2 BY SMTT("r30") DEF LHSA_IDec
<1>7. \A n \in Nat : LHSA_RR[n] \subseteq 1..2
  <2> DEFINE LHSA_Q(n) == LHSA_RR[n] \subseteq 1..2
  <2>1. LHSA_Q(0) BY <1>3, SMTT("r30")
  <2>2. ASSUME NEW n \in Nat, LHSA_Q(n) PROVE LHSA_Q(n+1)
     <3>1. LHSA_RR[n+1] = LHSA_RR[n] \cup LHSA_IDec(LHSA_RR[n]) BY <1>2, SMTT("r30")
     <3> QED BY <3>1, <2>2, <1>6, SMTT("r30")
  <2>3. \A n \in Nat : LHSA_Q(n)
    <3> HIDE DEF LHSA_Q
    <3> QED BY <2>1, <2>2, NatInduction, Isa
  <2> QED BY <2>3, SMTT("r30")
<1>8. 1..2 = UNION {LHSA_RR[n] : n \in Nat}
  <2>1. 1 \in LHSA_RR[0] BY <1>3, SMTT("r30")
  <2>2. 2 \in LHSA_RR[1] BY <1>5, SMTT("r30")
  <2> QED BY <2>1, <2>2, <1>7, SMTT("r30")
<1> QED BY <1>8, Zenon DEF StutterConstantCondition, LHSA_RR, LHSA_Df, LHSA_IDec
\* END AGENT PROOF tlaplus_examples_locks_auxiliary_vars/LockHS_line31.tla

THEOREM SpecHS => P!Spec
\* BEGIN AGENT PROOF tlaplus_examples_locks_auxiliary_vars/LockHS_P_Spec.tla
<1>1. InitHS => P!Init BY LHSA_InitRef, SMTT("r30")
<1>2. LHSA_Inv /\ [NextHS]_<<vars, h_turn, s>> => [P!Next]_P!vars BY LHSA_NextRef, SMTT("r30")
<1>3. SpecHS => []LHSA_Inv BY LHSA_SpecInv, SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, PTL DEF SpecHS, P!Spec
\* END AGENT PROOF tlaplus_examples_locks_auxiliary_vars/LockHS_P_Spec.tla
====
