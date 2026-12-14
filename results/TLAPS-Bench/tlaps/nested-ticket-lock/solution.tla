---- MODULE ivy_examples_ticket_nested ----
EXTENDS ivy_examples_ticket_nestedDefs

\* BEGIN AGENT HELPERS
TkTypeOK ==
  /\ pc \in [Thread -> {"Idle", "Waiting", "Critical"}]
  /\ service \in Nat
  /\ next_ticket \in Nat
  /\ m \in [Thread -> Nat]
  /\ c \in [Thread -> Nat]

TkInv ==
  /\ TkTypeOK
  /\ service <= next_ticket
  /\ \A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket)
  /\ \A u \in Thread : pc[u] = "Critical" => m[u] = service
  /\ \A u1, u2 \in Thread :
        (pc[u1] # "Idle" /\ pc[u2] # "Idle" /\ m[u1] = m[u2]) => u1 = u2
  /\ \A k \in Nat : (service <= k /\ k < next_ticket) =>
        \E u \in Thread : pc[u] # "Idle" /\ m[u] = k

LEMMA TkInitInv == Init => TkInv
  BY SMTT("r10") DEF Init, TkInv, TkTypeOK

LEMMA TkNextInv == TkInv /\ [Next]_vars => TkInv'
<1> SUFFICES ASSUME TkInv, [Next]_vars PROVE TkInv'
  BY SMTT("r10")
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r10") DEF TkInv, TkTypeOK, vars
<1>2. ASSUME NEW t \in Thread, TakeTicket(t) PROVE TkInv'
  <2> USE <1>2 DEF TakeTicket
  <2>1. TkTypeOK' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>2. (service <= next_ticket)' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>5. (\A u1, u2 \in Thread :
          (pc[u1] # "Idle" /\ pc[u2] # "Idle" /\ m[u1] = m[u2]) => u1 = u2)'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>6. (\A k \in Nat : (service <= k /\ k < next_ticket) =>
           \E u \in Thread : pc[u] # "Idle" /\ m[u] = k)'
    <3> SUFFICES ASSUME NEW k \in Nat, service <= k, k < next_ticket + 1
                 PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = k
      BY SMTT("r10") DEF TkInv, TkTypeOK
    <3>1. CASE k = next_ticket
      BY <3>1, SMTT("r10") DEF TkInv, TkTypeOK
    <3>2. CASE k < next_ticket
      <4>1. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = k
        BY <3>2, SMTT("r10") DEF TkInv
      <4>2. u # t BY <4>1, SMTT("r10")
      <4> QED BY <4>1, <4>2, SMTT("r10") DEF TkInv, TkTypeOK
    <3> QED BY <3>1, <3>2, SMTT("r10") DEF TkInv, TkTypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10") DEF TkInv
<1>3. ASSUME NEW t \in Thread, NEW k \in Nat, EnterCritical(t, k) PROVE TkInv'
  <2> USE <1>3 DEF EnterCritical
  <2>0. m[t] = service BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>1. TkTypeOK' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>2. (service <= next_ticket)' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY <2>0, SMTT("r10") DEF TkInv, TkTypeOK
  <2>5. (\A u1, u2 \in Thread :
          (pc[u1] # "Idle" /\ pc[u2] # "Idle" /\ m[u1] = m[u2]) => u1 = u2)'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>6. (\A k2 \in Nat : (service <= k2 /\ k2 < next_ticket) =>
           \E u \in Thread : pc[u] # "Idle" /\ m[u] = k2)'
    <3> SUFFICES ASSUME NEW k2 \in Nat, service <= k2, k2 < next_ticket
                 PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = k2
      BY SMTT("r10") DEF TkInv, TkTypeOK
    <3>1. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = k2
      BY SMTT("r10") DEF TkInv
    <3> QED BY <3>1, SMTT("r10") DEF TkInv, TkTypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10") DEF TkInv
<1>4. ASSUME NEW t \in Thread, NEW k \in Nat, RunNestedTask(t, k) PROVE TkInv'
  <2> USE <1>4 DEF RunNestedTask
  <2>1. TkTypeOK' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2> QED BY <2>1, SMTT("r10") DEF TkInv
<1>5. ASSUME NEW t \in Thread, LeaveCritical(t) PROVE TkInv'
  <2> USE <1>5 DEF LeaveCritical
  <2>0. m[t] = service /\ m[t] < next_ticket BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>a. \A u \in Thread : u # t /\ pc[u] # "Idle" => m[u] # service
    BY <2>0, SMTT("r10") DEF TkInv, TkTypeOK
  <2>1. TkTypeOK' BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>2. (service <= next_ticket)' BY <2>0, SMTT("r10") DEF TkInv, TkTypeOK
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY <2>a, SMTT("r10") DEF TkInv, TkTypeOK
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY <2>a, SMTT("r10") DEF TkInv, TkTypeOK
  <2>5. (\A u1, u2 \in Thread :
          (pc[u1] # "Idle" /\ pc[u2] # "Idle" /\ m[u1] = m[u2]) => u1 = u2)'
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>6. (\A k2 \in Nat : (service <= k2 /\ k2 < next_ticket) =>
           \E u \in Thread : pc[u] # "Idle" /\ m[u] = k2)'
    <3> SUFFICES ASSUME NEW k2 \in Nat, service + 1 <= k2, k2 < next_ticket
                 PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = k2
      BY SMTT("r10") DEF TkInv, TkTypeOK
    <3>1. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = k2
      BY SMTT("r10") DEF TkInv, TkTypeOK
    <3>2. u # t BY <3>1, <2>0, SMTT("r10")
    <3> QED BY <3>1, <3>2, SMTT("r10") DEF TkInv, TkTypeOK
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10") DEF TkInv
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, SMTT("r10") DEF Next, Step

LEMMA TkInvMutex == TkInv => MutualExclusion
  BY SMTT("r10") DEF TkInv, TkTypeOK, MutualExclusion

LOCAL TkNI == INSTANCE NaturalsInduction

TkWF(u) == WF_vars(Step(u))

TkHold(u, k) == pc[u] # "Idle" /\ m[u] = k
TkHW(u, k) == pc[u] = "Waiting" /\ m[u] = k /\ service = k
TkHCany(u, k) == pc[u] = "Critical" /\ m[u] = k /\ service = k
TkHC(u, k, n) == TkHCany(u, k) /\ c[u] = n
TkD(u, d) == pc[u] = "Waiting" /\ m[u] = service + d

TkLHW(u, k) == TkHW(u, k) ~> TkHCany(u, k)
TkLHC(u, k, n) == TkHC(u, k, n) ~> (service = k + 1)
TkLHCStep(u, k, n) == TkHC(u, k, n + 1) ~> TkHC(u, k, n)
TkLHold(u, k) == (TkHold(u, k) /\ service = k) ~> (service = k + 1)
TkLDStep(u, d, k) == (TkD(u, d + 1) /\ service = k) ~> TkD(u, d)
TkLDStepAll(u, d) == TkD(u, d + 1) ~> TkD(u, d)
TkLD(u, d) == TkD(u, d) ~> (pc[u] = "Critical")
TkLT(t) == (pc[t] = "Waiting") ~> (pc[t] = "Critical")

LEMMA TkOther ==
  ASSUME TkInv, NEW u \in Thread, NEW h \in Thread, u # h, Step(u)
  PROVE  /\ pc'[h] = pc[h]
         /\ m'[h] = m[h]
         /\ c'[h] = c[h]
         /\ service' = service \/ service' = service + 1
         /\ (pc[h] # "Idle" /\ m[h] = service) => service' = service
<1>1. CASE TakeTicket(u)
  BY <1>1, SMTT("r10") DEF TakeTicket, TkInv, TkTypeOK
<1>2. CASE \E k \in Nat : EnterCritical(u, k)
  BY <1>2, SMTT("r10") DEF EnterCritical, TkInv, TkTypeOK
<1>3. CASE \E k \in Nat : RunNestedTask(u, k)
  BY <1>3, SMTT("r10") DEF RunNestedTask, TkInv, TkTypeOK
<1>4. CASE LeaveCritical(u)
  BY <1>4, SMTT("r10") DEF LeaveCritical, TkInv, TkTypeOK
<1> QED BY <1>1, <1>2, <1>3, <1>4, SMTT("r10") DEF Step

LEMMA TkWF1Wait ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW h \in Thread, NEW s \in Nat
  PROVE  TkLHW(h, s)
<1>a. ASSUME TkInv, TkHW(h, s), Step(h) PROVE TkHCany(h, s)'
  BY <1>a, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
              TkInv, TkTypeOK, TkHW, TkHCany
<1>1. TkInv /\ TkHW(h, s) /\ [Next]_vars => TkHW(h, s)' \/ TkHCany(h, s)'
  <2> SUFFICES ASSUME TkInv, TkHW(h, s), [Next]_vars
               PROVE  TkHW(h, s)' \/ TkHCany(h, s)'
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, TkHW
  <2>2. CASE Next
    <3>1. PICK u \in Thread : Step(u)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE u = h
      BY <3>1, <3>2, <1>a, SMTT("r10")
    <3>3. CASE u # h
      <4>1. pc'[h] = pc[h] /\ m'[h] = m[h] /\ service' = service
        BY <3>1, <3>3, TkOther, SMTT("r10") DEF TkHW
      <4> QED BY <4>1, SMTT("r10") DEF TkHW
    <3> QED BY <3>2, <3>3, SMTT("r10")
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>2. TkInv /\ TkHW(h, s) /\ <<Step(h)>>_vars => TkHCany(h, s)'
  BY <1>a, SMTT("r10")
<1>3. TkInv /\ TkHW(h, s) => ENABLED <<Step(h)>>_vars
  BY ExpandENABLED, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
                       vars, TkInv, TkTypeOK, TkHW
<1>4. WF_vars(Step(h))
  <2>1. \A u \in Thread : TkWF(u)
    BY PTL
  <2>2. TkWF(h)
    BY <2>1, SMTT("r10")
  <2> QED BY <2>2, Isa DEF TkWF
<1>5. TkHW(h, s) ~> TkHCany(h, s)
  BY <1>1, <1>2, <1>3, <1>4, PTL
<1> QED BY <1>5, SMTT("r10") DEF TkLHW

LEMMA TkWF1CritZero ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW h \in Thread, NEW s \in Nat
  PROVE  TkLHC(h, s, 0)
<1>a. ASSUME TkInv, TkHC(h, s, 0), Step(h) PROVE (service = s + 1)'
  BY <1>a, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
              TkInv, TkTypeOK, TkHC, TkHCany
<1>1. TkInv /\ TkHC(h, s, 0) /\ [Next]_vars => TkHC(h, s, 0)' \/ (service = s + 1)'
  <2> SUFFICES ASSUME TkInv, TkHC(h, s, 0), [Next]_vars
               PROVE  TkHC(h, s, 0)' \/ (service = s + 1)'
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, TkHC, TkHCany
  <2>2. CASE Next
    <3>1. PICK u \in Thread : Step(u)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE u = h
      BY <3>1, <3>2, <1>a, SMTT("r10")
    <3>3. CASE u # h
      <4>1. pc'[h] = pc[h] /\ m'[h] = m[h] /\ c'[h] = c[h] /\ service' = service
        BY <3>1, <3>3, TkOther, SMTT("r10") DEF TkHC, TkHCany
      <4> QED BY <4>1, SMTT("r10") DEF TkHC, TkHCany
    <3> QED BY <3>2, <3>3, SMTT("r10")
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>2. TkInv /\ TkHC(h, s, 0) /\ <<Step(h)>>_vars => (service = s + 1)'
  BY <1>a, SMTT("r10")
<1>3. TkInv /\ TkHC(h, s, 0) => ENABLED <<Step(h)>>_vars
  <2>1. TkInv /\ TkHC(h, s, 0) => ENABLED <<LeaveCritical(h)>>_vars
    BY ExpandENABLED, SMTT("r10") DEF LeaveCritical, vars, TkInv, TkTypeOK, TkHC, TkHCany
  <2>2. ENABLED <<LeaveCritical(h)>>_vars => ENABLED <<Step(h)>>_vars
    BY ExpandENABLED, SMTT("r30") DEF Step, TakeTicket, EnterCritical, RunNestedTask,
                                      LeaveCritical, vars
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>4. WF_vars(Step(h))
  <2>1. \A u \in Thread : TkWF(u)
    BY PTL
  <2>2. TkWF(h)
    BY <2>1, SMTT("r10")
  <2> QED BY <2>2, Isa DEF TkWF
<1>5. TkHC(h, s, 0) ~> (service = s + 1)
  BY <1>1, <1>2, <1>3, <1>4, PTL
<1> QED BY <1>5, SMTT("r10") DEF TkLHC

LEMMA TkWF1CritStep ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW h \in Thread, NEW s \in Nat, NEW n \in Nat
  PROVE  TkLHCStep(h, s, n)
<1>a. ASSUME TkInv, TkHC(h, s, n + 1), Step(h) PROVE TkHC(h, s, n)'
  BY <1>a, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
              TkInv, TkTypeOK, TkHC, TkHCany
<1>1. TkInv /\ TkHC(h, s, n + 1) /\ [Next]_vars => TkHC(h, s, n + 1)' \/ TkHC(h, s, n)'
  <2> SUFFICES ASSUME TkInv, TkHC(h, s, n + 1), [Next]_vars
               PROVE  TkHC(h, s, n + 1)' \/ TkHC(h, s, n)'
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, TkHC, TkHCany
  <2>2. CASE Next
    <3>1. PICK u \in Thread : Step(u)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE u = h
      BY <3>1, <3>2, <1>a, SMTT("r10")
    <3>3. CASE u # h
      <4>1. pc'[h] = pc[h] /\ m'[h] = m[h] /\ c'[h] = c[h] /\ service' = service
        BY <3>1, <3>3, TkOther, SMTT("r10") DEF TkHC, TkHCany
      <4> QED BY <4>1, SMTT("r10") DEF TkHC, TkHCany
    <3> QED BY <3>2, <3>3, SMTT("r10")
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>2. TkInv /\ TkHC(h, s, n + 1) /\ <<Step(h)>>_vars => TkHC(h, s, n)'
  BY <1>a, SMTT("r10")
<1>3. TkInv /\ TkHC(h, s, n + 1) => ENABLED <<Step(h)>>_vars
  <2>1. TkInv /\ TkHC(h, s, n + 1) => ENABLED <<RunNestedTask(h, n)>>_vars
    BY ExpandENABLED, SMTT("r10") DEF RunNestedTask, vars, TkInv, TkTypeOK, TkHC, TkHCany
  <2>2. ENABLED <<RunNestedTask(h, n)>>_vars => ENABLED <<Step(h)>>_vars
    BY ExpandENABLED, SMTT("r30") DEF Step, TakeTicket, EnterCritical, RunNestedTask,
                                      LeaveCritical, vars
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>4. WF_vars(Step(h))
  <2>1. \A u \in Thread : TkWF(u)
    BY PTL
  <2>2. TkWF(h)
    BY <2>1, SMTT("r10")
  <2> QED BY <2>2, Isa DEF TkWF
<1>5. TkHC(h, s, n + 1) ~> TkHC(h, s, n)
  BY <1>1, <1>2, <1>3, <1>4, PTL
<1> QED BY <1>5, SMTT("r10") DEF TkLHCStep

LEMMA TkCritAll ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW h \in Thread, NEW s \in Nat
  PROVE  \A n \in Nat : TkLHC(h, s, n)
<1> DEFINE Pr(n) == TkLHC(h, s, n)
<1>1. Pr(0)
  BY TkWF1CritZero, SMTT("r10")
<1>2. \A n \in Nat : Pr(n) => Pr(n + 1)
  <2> SUFFICES ASSUME NEW n \in Nat, Pr(n) PROVE Pr(n + 1)
    BY SMTT("r10")
  <2>1. TkLHCStep(h, s, n)
    BY TkWF1CritStep, SMTT("r10")
  <2>2. TkLHC(h, s, n)
    BY SMTT("r10")
  <2> QED BY <2>1, <2>2, PTL DEF TkLHCStep, TkLHC
<1> HIDE DEF Pr
<1>3. \A n \in Nat : Pr(n)
  BY <1>1, <1>2, TkNI!NatInduction, Isa
<1> QED BY <1>3, SMTT("r10") DEF Pr

LEMMA TkHolder ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW h \in Thread, NEW s \in Nat
  PROVE  TkLHold(h, s)
<1>1. TkLHW(h, s)
  BY TkWF1Wait, SMTT("r10")
<1>2. \A n \in Nat : TkLHC(h, s, n)
  BY TkCritAll, SMTT("r10")
<1>3. ASSUME TkHCany(h, s) PROVE <>(service = s + 1)
  <2>1. TkInv
    BY PTL
  <2>2. PICK n \in Nat : TkHC(h, s, n)
    BY <2>1, <1>3, SMTT("r10") DEF TkInv, TkTypeOK, TkHC, TkHCany
  <2>3. TkLHC(h, s, n)
    BY <1>2, SMTT("r10")
  <2> QED BY <2>2, <2>3, PTL DEF TkLHC
<1>4. TkInv => ((TkHold(h, s) /\ service = s) => (TkHW(h, s) \/ TkHCany(h, s)))
  BY SMTT("r10") DEF TkInv, TkTypeOK, TkHold, TkHW, TkHCany
<1>5. (TkHold(h, s) /\ service = s) ~> (service = s + 1)
  BY <1>1, <1>3, <1>4, PTL DEF TkLHW
<1> QED BY <1>5, SMTT("r10") DEF TkLHold

LEMMA TkWF1Target ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW t \in Thread
  PROVE  TkLD(t, 0)
<1>a. ASSUME TkInv, TkD(t, 0), Step(t) PROVE (pc[t] = "Critical")'
  BY <1>a, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
              TkInv, TkTypeOK, TkD
<1>1. TkInv /\ TkD(t, 0) /\ [Next]_vars => TkD(t, 0)' \/ (pc[t] = "Critical")'
  <2> SUFFICES ASSUME TkInv, TkD(t, 0), [Next]_vars
               PROVE  TkD(t, 0)' \/ (pc[t] = "Critical")'
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, TkD
  <2>2. CASE Next
    <3>1. PICK u \in Thread : Step(u)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE u = t
      BY <3>1, <3>2, <1>a, SMTT("r10")
    <3>3. CASE u # t
      <4>0. pc[t] # "Idle" /\ m[t] = service
        BY SMTT("r10") DEF TkD, TkInv, TkTypeOK
      <4>1. pc'[t] = pc[t] /\ m'[t] = m[t] /\ service' = service
        BY <3>1, <3>3, <4>0, TkOther, SMTT("r10")
      <4> QED BY <4>1, SMTT("r10") DEF TkD
    <3> QED BY <3>2, <3>3, SMTT("r10")
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>2. TkInv /\ TkD(t, 0) /\ <<Step(t)>>_vars => (pc[t] = "Critical")'
  BY <1>a, SMTT("r10")
<1>3. TkInv /\ TkD(t, 0) => ENABLED <<Step(t)>>_vars
  <2>1. TkInv /\ TkD(t, 0) => ENABLED <<EnterCritical(t, m[t])>>_vars
    BY ExpandENABLED, SMTT("r10") DEF EnterCritical, vars, TkInv, TkTypeOK, TkD
  <2>2. TkInv => m[t] \in Nat
    BY SMTT("r10") DEF TkInv, TkTypeOK
  <2>3. m[t] \in Nat => (ENABLED <<EnterCritical(t, m[t])>>_vars => ENABLED <<Step(t)>>_vars)
    BY ExpandENABLED, SMTT("r30") DEF Step, TakeTicket, EnterCritical, RunNestedTask,
                                      LeaveCritical, vars
  <2> QED BY <2>1, <2>2, <2>3, SMTT("r10")
<1>4. WF_vars(Step(t))
  <2>1. \A u \in Thread : TkWF(u)
    BY PTL
  <2>2. TkWF(t)
    BY <2>1, SMTT("r10")
  <2> QED BY <2>2, Isa DEF TkWF
<1>5. TkD(t, 0) ~> (pc[t] = "Critical")
  BY <1>1, <1>2, <1>3, <1>4, PTL
<1> QED BY <1>5, SMTT("r10") DEF TkLD

LEMMA TkTargetStep ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW t \in Thread, NEW d \in Nat, NEW s \in Nat
  PROVE  TkLDStep(t, d, s)
<1>1. ASSUME TkD(t, d + 1), service = s PROVE <>(service = s + 1)
  <2>1. TkInv
    BY PTL
  <2>2. PICK h \in Thread : TkHold(h, s)
    BY <2>1, <1>1, SMTT("r10") DEF TkInv, TkTypeOK, TkD, TkHold
  <2>3. TkLHold(h, s)
    BY TkHolder, SMTT("r10")
  <2> QED BY <2>2, <2>3, <1>1, PTL DEF TkLHold
<1>2. TkInv /\ (TkD(t, d + 1) /\ service = s) /\ [Next]_vars
        => (TkD(t, d + 1) /\ service = s)' \/ (TkD(t, d) /\ service = s + 1)'
  <2> SUFFICES ASSUME TkInv, TkD(t, d + 1), service = s, [Next]_vars
               PROVE  (TkD(t, d + 1) /\ service = s)' \/ (TkD(t, d) /\ service = s + 1)'
    BY SMTT("r10")
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, TkD
  <2>2. CASE Next
    <3>1. PICK u \in Thread : Step(u)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. CASE u = t
      BY <3>1, <3>2, SMTT("r10") DEF Step, TakeTicket, EnterCritical, RunNestedTask, LeaveCritical,
                        TkD, TkInv, TkTypeOK
    <3>3. CASE u # t
      <4>1. pc'[t] = pc[t] /\ m'[t] = m[t] /\ (service' = service \/ service' = service + 1)
        BY <3>1, <3>3, TkOther, SMTT("r10")
      <4> QED BY <4>1, SMTT("r10") DEF TkD, TkInv, TkTypeOK
    <3> QED BY <3>2, <3>3, SMTT("r10")
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1>3. service = s => ~(service = s + 1)
  BY SMTT("r10")
<1>4. (TkD(t, d + 1) /\ service = s) ~> TkD(t, d)
  BY <1>1, <1>2, <1>3, PTL
<1> QED BY <1>4, SMTT("r10") DEF TkLDStep

LEMMA TkTargetAll ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW t \in Thread
  PROVE  \A d \in Nat : TkLD(t, d)
<1>1. ASSUME NEW d \in Nat PROVE TkLDStepAll(t, d)
  <2>1. ASSUME TkD(t, d + 1) PROVE <>TkD(t, d)
    <3>1. TkInv
      BY PTL
    <3>2. PICK s \in Nat : service = s
      BY <3>1, SMTT("r10") DEF TkInv, TkTypeOK
    <3>3. TkLDStep(t, d, s)
      BY TkTargetStep, SMTT("r10")
    <3> QED BY <3>2, <3>3, <2>1, PTL DEF TkLDStep
  <2> QED BY <2>1, PTL DEF TkLDStepAll
<1> DEFINE Pr(d) == TkLD(t, d)
<1>2. Pr(0)
  BY TkWF1Target, SMTT("r10")
<1>3. \A d \in Nat : Pr(d) => Pr(d + 1)
  <2> SUFFICES ASSUME NEW d \in Nat, Pr(d) PROVE Pr(d + 1)
    BY SMTT("r10")
  <2>1. TkLDStepAll(t, d)
    BY <1>1, SMTT("r10")
  <2>2. TkLD(t, d)
    BY SMTT("r10")
  <2> QED BY <2>1, <2>2, PTL DEF TkLDStepAll, TkLD
<1> HIDE DEF Pr
<1>4. \A d \in Nat : Pr(d)
  BY <1>2, <1>3, TkNI!NatInduction, Isa
<1> QED BY <1>4, SMTT("r10") DEF Pr

LEMMA TkTargetLeads ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u)),
         NEW t \in Thread
  PROVE  TkLT(t)
<1>1. \A d \in Nat : TkLD(t, d)
  BY TkTargetAll, SMTT("r10")
<1>2. ASSUME pc[t] = "Waiting" PROVE <>(pc[t] = "Critical")
  <2>1. TkInv
    BY PTL
  <2>2. m[t] - service \in Nat /\ TkD(t, m[t] - service)
    BY <2>1, <1>2, SMTT("r10") DEF TkInv, TkTypeOK, TkD
  <2>3. PICK d \in Nat : TkD(t, d)
    BY <2>2, SMTT("r10")
  <2>4. TkLD(t, d)
    BY <1>1, SMTT("r10")
  <2> QED BY <2>3, <2>4, PTL DEF TkLD
<1>3. (pc[t] = "Waiting") ~> (pc[t] = "Critical")
  BY <1>2, PTL
<1> QED BY <1>3, SMTT("r10") DEF TkLT

LEMMA TkLiveCore ==
  ASSUME []TkInv, [][Next]_vars, [](\A u \in Thread : TkWF(u))
  PROVE  NonStarvation
<1>1. \A t \in Thread : TkLT(t)
  BY TkTargetLeads, SMTT("r10")
<1> QED BY <1>1, SMTT("r10") DEF NonStarvation, TkLT
\* END AGENT HELPERS

THEOREM Safety == SafetySpec => []MutualExclusion
\* BEGIN AGENT PROOF ivy_examples_ticket_nested/ivy_examples_ticket_nested_Safety.tla
<1>1. Init => TkInv BY TkInitInv, SMTT("r10")
<1>2. TkInv /\ [Next]_vars => TkInv' BY TkNextInv, SMTT("r10")
<1>3. TkInv => MutualExclusion BY TkInvMutex, SMTT("r10")
<1> QED BY <1>1, <1>2, <1>3, PTL DEF SafetySpec
\* END AGENT PROOF ivy_examples_ticket_nested/ivy_examples_ticket_nested_Safety.tla

THEOREM Liveness == Spec => NonStarvation
\* BEGIN AGENT PROOF ivy_examples_ticket_nested/ivy_examples_ticket_nested_Liveness.tla
<1>1. Spec => []TkInv
  BY TkInitInv, TkNextInv, PTL DEF Spec, SafetySpec
<1>2. Spec => [](\A u \in Thread : TkWF(u))
  <2>1. \A u \in Thread : TkWF(u) => []TkWF(u)
    <3> SUFFICES ASSUME NEW u \in Thread PROVE TkWF(u) => []TkWF(u)
      BY SMTT("r10")
    <3> QED BY PTL DEF TkWF
  <2>2. Spec => \A u \in Thread : TkWF(u)
    BY Isa DEF Spec, TkWF
  <2> QED BY <2>1, <2>2, SMTT("r10")
<1> QED BY <1>1, <1>2, TkLiveCore, Isa DEF Spec, SafetySpec
\* END AGENT PROOF ivy_examples_ticket_nested/ivy_examples_ticket_nested_Liveness.tla
====
