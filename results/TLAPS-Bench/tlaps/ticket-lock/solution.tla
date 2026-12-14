---- MODULE ivy_examples_ticket ----
EXTENDS ivy_examples_ticketDefs

\* BEGIN AGENT HELPERS
LOCAL TkNatInd == INSTANCE NaturalsInduction

(***************************************************************************)
(* Inductive invariant.  Every non-idle thread holds a distinct ticket in  *)
(* service..next_ticket-1, a critical thread holds ticket service, and     *)
(* every ticket in that range is held by some non-idle thread.             *)
(***************************************************************************)
TkTypeOK ==
  /\ pc \in [Thread -> {"Idle", "Waiting", "Critical"}]
  /\ service \in Nat
  /\ next_ticket \in Nat
  /\ m \in [Thread -> Nat]

TkInv ==
  /\ TkTypeOK
  /\ service <= next_ticket
  /\ \A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket)
  /\ \A u \in Thread : pc[u] = "Critical" => m[u] = service
  /\ \A u, v \in Thread : (pc[u] # "Idle" /\ pc[v] # "Idle" /\ m[u] = m[v]) => u = v
  /\ \A k \in Nat : (service <= k /\ k < next_ticket) =>
                      \E u \in Thread : pc[u] # "Idle" /\ m[u] = k

LEMMA TkInvInit == Init => TkInv
  BY SMTT("r10") DEF Init, TkInv, TkTypeOK

LEMMA TkInvStep == TkInv /\ [Next]_vars => TkInv'
<1>. SUFFICES ASSUME TkInv, [Next]_vars PROVE TkInv'
  BY SMTT("r10")
<1>. USE DEF TkInv, TkTypeOK
<1>1. CASE \E t \in Thread : TakeTicket(t)
  <2>. PICK t \in Thread : TakeTicket(t)
    BY <1>1, SMTT("r10")
  <2>. USE DEF TakeTicket
  <2>1. TkTypeOK'
    BY SMTT("r10")
  <2>2. (service <= next_ticket)'
    BY SMTT("r10")
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY SMTT("r10")
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY SMTT("r10")
  <2>5. (\A u, v \in Thread : (pc[u] # "Idle" /\ pc[v] # "Idle" /\ m[u] = m[v]) => u = v)'
    BY SMTT("r10")
  <2>6. (\A k \in Nat : (service <= k /\ k < next_ticket) =>
                      \E u \in Thread : pc[u] # "Idle" /\ m[u] = k)'
    <3>. SUFFICES ASSUME NEW k \in Nat, service' <= k, k < next_ticket'
                  PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = k
      BY SMTT("r10")
    <3>1. CASE k = next_ticket
      BY <3>1, SMTT("r10")
    <3>2. CASE k # next_ticket
      <4>. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = k
        BY <3>2, SMTT("r10")
      <4>. QED BY SMTT("r10")
    <3>. QED BY <3>1, <3>2, SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10")
<1>2. CASE \E t \in Thread : \E k \in Nat : EnterCritical(t, k)
  <2>. PICK t \in Thread, k \in Nat : EnterCritical(t, k)
    BY <1>2, SMTT("r10")
  <2>. USE DEF EnterCritical
  <2>1. TkTypeOK'
    BY SMTT("r10")
  <2>2. (service <= next_ticket)'
    BY SMTT("r10")
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY SMTT("r10")
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY SMTT("r10")
  <2>5. (\A u, v \in Thread : (pc[u] # "Idle" /\ pc[v] # "Idle" /\ m[u] = m[v]) => u = v)'
    BY SMTT("r10")
  <2>6. (\A j \in Nat : (service <= j /\ j < next_ticket) =>
                      \E u \in Thread : pc[u] # "Idle" /\ m[u] = j)'
    <3>. SUFFICES ASSUME NEW j \in Nat, service' <= j, j < next_ticket'
                  PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = j
      BY SMTT("r10")
    <3>. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = j
      BY SMTT("r10")
    <3>. QED BY SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10")
<1>3. CASE \E t \in Thread : LeaveCritical(t)
  <2>. PICK t \in Thread : LeaveCritical(t)
    BY <1>3, SMTT("r10")
  <2>. USE DEF LeaveCritical
  <2>1. TkTypeOK'
    BY SMTT("r10")
  <2>2. (service <= next_ticket)'
    BY SMTT("r10")
  <2>3. (\A u \in Thread : pc[u] # "Idle" => (service <= m[u] /\ m[u] < next_ticket))'
    BY SMTT("r10")
  <2>4. (\A u \in Thread : pc[u] = "Critical" => m[u] = service)'
    BY SMTT("r10")
  <2>5. (\A u, v \in Thread : (pc[u] # "Idle" /\ pc[v] # "Idle" /\ m[u] = m[v]) => u = v)'
    BY SMTT("r10")
  <2>6. (\A j \in Nat : (service <= j /\ j < next_ticket) =>
                      \E u \in Thread : pc[u] # "Idle" /\ m[u] = j)'
    <3>. SUFFICES ASSUME NEW j \in Nat, service' <= j, j < next_ticket'
                  PROVE \E u \in Thread : pc'[u] # "Idle" /\ m'[u] = j
      BY SMTT("r10")
    <3>. PICK u \in Thread : pc[u] # "Idle" /\ m[u] = j
      BY SMTT("r10")
    <3>. QED BY SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, SMTT("r10")
<1>4. CASE UNCHANGED vars
  BY <1>4, SMTT("r10") DEF vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, SMTT("r10") DEF Next, Step

LEMMA TkInvMutex == TkInv => MutualExclusion
  BY SMTT("r10") DEF TkInv, TkTypeOK, MutualExclusion

(***************************************************************************)
(* Liveness.  Fix a waiting thread t.  TkR(t, n) says that t waits and is *)
(* n tickets away from being served.  The thread holding ticket service   *)
(* (a "helper" u) eventually enters and then leaves the critical section, *)
(* which decreases n.  Per-thread fairness is hidden behind TkFair so     *)
(* that first-order backends never see a raw WF_ formula.                 *)
(***************************************************************************)
TkW(t) == pc[t] = "Waiting"
TkC(t) == pc[t] = "Critical"
TkR(t, n) == pc[t] = "Waiting" /\ m[t] = service + n
TkH(t, u, n) == TkR(t, n + 1) /\ pc[u] # "Idle" /\ m[u] = service
TkHw(t, u, n) == TkR(t, n + 1) /\ pc[u] = "Waiting" /\ m[u] = service
TkHc(t, u, n) == TkR(t, n + 1) /\ pc[u] = "Critical" /\ m[u] = service
TkFair(t) == WF_vars(Step(t))
TkAllFair == \A t \in Thread : TkFair(t)
TkLSpec == []TkInv /\ [][Next]_vars /\ TkAllFair

LEMMA TkSelfLT ==
  ASSUME NEW t \in Thread
  PROVE  ([]TkInv /\ [][Next]_vars /\ TkFair(t)) => (TkR(t, 0) ~> TkC(t))
<1>1. TkInv /\ TkR(t, 0) /\ [Next]_vars => TkR(t, 0)' \/ TkC(t)'
  <2>. SUFFICES ASSUME TkInv, TkR(t, 0), [Next]_vars
               PROVE  TkR(t, 0)' \/ TkC(t)'
    BY SMTT("r10")
  <2>. USE DEF TkInv, TkTypeOK, TkR, TkC
  <2>1. CASE \E v \in Thread : TakeTicket(v)
    BY <2>1, SMTT("r20") DEF TakeTicket
  <2>2. CASE \E v \in Thread : \E k \in Nat : EnterCritical(v, k)
    BY <2>2, SMTT("r20") DEF EnterCritical
  <2>3. CASE \E v \in Thread : LeaveCritical(v)
    BY <2>3, SMTT("r20") DEF LeaveCritical
  <2>4. CASE UNCHANGED vars
    BY <2>4, SMTT("r20") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, SMTT("r10") DEF Next, Step
<1>2. TkInv /\ TkR(t, 0) /\ <<Step(t)>>_vars => TkC(t)'
  BY SMTT("r20") DEF TkInv, TkTypeOK, TkR, TkC, Step, TakeTicket, EnterCritical, LeaveCritical, vars
<1>3. TkInv /\ TkR(t, 0) => ENABLED <<Step(t)>>_vars
  <2>. SUFFICES ASSUME TkInv, TkR(t, 0) PROVE ENABLED <<Step(t)>>_vars
    BY SMTT("r10")
  <2>1. pc \in [Thread -> {"Idle", "Waiting", "Critical"}] /\ m[t] \in Nat
        /\ m[t] = service /\ pc[t] = "Waiting"
    BY SMTT("r10") DEF TkInv, TkTypeOK, TkR
  <2>2. ENABLED <<EnterCritical(t, m[t])>>_vars
    BY <2>1, ExpandENABLED, SMTT("r20") DEF EnterCritical, vars
  <2>. QED BY <2>2, ExpandENABLED, SMTT("r20") DEF Step, EnterCritical, TakeTicket, LeaveCritical, vars
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TkFair

LEMMA TkEnterLT ==
  ASSUME NEW t \in Thread, NEW u \in Thread, NEW n \in Nat
  PROVE  ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => (TkHw(t, u, n) ~> TkHc(t, u, n))
<1>1. TkInv /\ TkHw(t, u, n) /\ [Next]_vars => TkHw(t, u, n)' \/ TkHc(t, u, n)'
  <2>. SUFFICES ASSUME TkInv, TkHw(t, u, n), [Next]_vars
               PROVE  TkHw(t, u, n)' \/ TkHc(t, u, n)'
    BY SMTT("r10")
  <2>. USE DEF TkInv, TkTypeOK, TkHw, TkHc, TkR
  <2>1. CASE \E v \in Thread : TakeTicket(v)
    BY <2>1, SMTT("r20") DEF TakeTicket
  <2>2. CASE \E v \in Thread : \E k \in Nat : EnterCritical(v, k)
    BY <2>2, SMTT("r20") DEF EnterCritical
  <2>3. CASE \E v \in Thread : LeaveCritical(v)
    BY <2>3, SMTT("r20") DEF LeaveCritical
  <2>4. CASE UNCHANGED vars
    BY <2>4, SMTT("r20") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, SMTT("r10") DEF Next, Step
<1>2. TkInv /\ TkHw(t, u, n) /\ <<Step(u)>>_vars => TkHc(t, u, n)'
  BY SMTT("r20") DEF TkInv, TkTypeOK, TkHw, TkHc, TkR, Step, TakeTicket, EnterCritical, LeaveCritical, vars
<1>3. TkInv /\ TkHw(t, u, n) => ENABLED <<Step(u)>>_vars
  <2>. SUFFICES ASSUME TkInv, TkHw(t, u, n) PROVE ENABLED <<Step(u)>>_vars
    BY SMTT("r10")
  <2>1. pc \in [Thread -> {"Idle", "Waiting", "Critical"}] /\ m[u] \in Nat
        /\ m[u] = service /\ pc[u] = "Waiting"
    BY SMTT("r10") DEF TkInv, TkTypeOK, TkHw
  <2>2. ENABLED <<EnterCritical(u, m[u])>>_vars
    BY <2>1, ExpandENABLED, SMTT("r20") DEF EnterCritical, vars
  <2>. QED BY <2>2, ExpandENABLED, SMTT("r20") DEF Step, EnterCritical, TakeTicket, LeaveCritical, vars
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TkFair

LEMMA TkLeaveLT ==
  ASSUME NEW t \in Thread, NEW u \in Thread, NEW n \in Nat
  PROVE  ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => (TkHc(t, u, n) ~> TkR(t, n))
<1>1. TkInv /\ TkHc(t, u, n) /\ [Next]_vars => TkHc(t, u, n)' \/ TkR(t, n)'
  <2>. SUFFICES ASSUME TkInv, TkHc(t, u, n), [Next]_vars
               PROVE  TkHc(t, u, n)' \/ TkR(t, n)'
    BY SMTT("r10")
  <2>. USE DEF TkInv, TkTypeOK, TkHc, TkR
  <2>1. CASE \E v \in Thread : TakeTicket(v)
    BY <2>1, SMTT("r20") DEF TakeTicket
  <2>2. CASE \E v \in Thread : \E k \in Nat : EnterCritical(v, k)
    BY <2>2, SMTT("r20") DEF EnterCritical
  <2>3. CASE \E v \in Thread : LeaveCritical(v)
    BY <2>3, SMTT("r20") DEF LeaveCritical
  <2>4. CASE UNCHANGED vars
    BY <2>4, SMTT("r20") DEF vars
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, SMTT("r10") DEF Next, Step
<1>2. TkInv /\ TkHc(t, u, n) /\ <<Step(u)>>_vars => TkR(t, n)'
  BY SMTT("r20") DEF TkInv, TkTypeOK, TkHc, TkR, Step, TakeTicket, EnterCritical, LeaveCritical, vars
<1>3. TkInv /\ TkHc(t, u, n) => ENABLED <<Step(u)>>_vars
  <2>. SUFFICES ASSUME TkInv, TkHc(t, u, n) PROVE ENABLED <<Step(u)>>_vars
    BY SMTT("r10")
  <2>1. pc \in [Thread -> {"Idle", "Waiting", "Critical"}] /\ service \in Nat
        /\ pc[u] = "Critical"
    BY SMTT("r10") DEF TkInv, TkTypeOK, TkHc
  <2>2. ENABLED <<LeaveCritical(u)>>_vars
    BY <2>1, ExpandENABLED, SMTT("r20") DEF LeaveCritical, vars
  <2>. QED BY <2>2, ExpandENABLED, SMTT("r20") DEF Step, EnterCritical, TakeTicket, LeaveCritical, vars
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TkFair

LEMMA TkHelperLT ==
  ASSUME NEW t \in Thread, NEW u \in Thread, NEW n \in Nat
  PROVE  ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => [](TkH(t, u, n) => <>TkR(t, n))
<1>1. ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => (TkHc(t, u, n) ~> TkR(t, n))
  BY TkLeaveLT, SMTT("r10")
<1>2. ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => (TkHw(t, u, n) ~> TkHc(t, u, n))
  BY TkEnterLT, SMTT("r10")
<1>3. TkInv /\ TkH(t, u, n) => TkHw(t, u, n) \/ TkHc(t, u, n)
  BY SMTT("r10") DEF TkInv, TkTypeOK, TkH, TkHw, TkHc
<1>. QED BY <1>1, <1>2, <1>3, PTL

(***************************************************************************)
(* The helper is chosen in the current state, so we need the (valid) TLA  *)
(* commutation of a rigid \A with [] (TLAPM normalizes [](\A u \in S : F) *)
(* into \A u \in S : []F, which Zenon then discharges).                   *)
(***************************************************************************)
LEMMA TkStepLT ==
  ASSUME NEW t \in Thread, NEW n \in Nat
  PROVE  TkLSpec => [](TkR(t, n + 1) => <>TkR(t, n))
<1>1. ASSUME NEW u \in Thread
      PROVE  TkLSpec => [](TkH(t, u, n) => <>TkR(t, n))
  <2>1. TkLSpec => ([]TkInv /\ [][Next]_vars /\ TkFair(u))
    BY Zenon DEF TkLSpec, TkAllFair
  <2>2. ([]TkInv /\ [][Next]_vars /\ TkFair(u)) => [](TkH(t, u, n) => <>TkR(t, n))
    BY TkHelperLT, SMTT("r10")
  <2>. QED BY <2>1, <2>2, Zenon
<1>2. TkLSpec => \A u \in Thread : [](TkH(t, u, n) => <>TkR(t, n))
  BY <1>1, Zenon
<1>3. (\A u \in Thread : [](TkH(t, u, n) => <>TkR(t, n)))
        => [](\A u \in Thread : (TkH(t, u, n) => <>TkR(t, n)))
  BY Zenon
<1>4. (\A u \in Thread : (TkH(t, u, n) => <>TkR(t, n)))
        => ((\E u \in Thread : TkH(t, u, n)) => <>TkR(t, n))
  BY Zenon
<1>5. TkInv => (TkR(t, n + 1) => \E u \in Thread : TkH(t, u, n))
  BY SMTT("r20") DEF TkInv, TkTypeOK, TkR, TkH
<1>. QED BY <1>2, <1>3, <1>4, <1>5, PTL DEF TkLSpec

LEMMA TkDistLT ==
  ASSUME NEW t \in Thread
  PROVE  \A n \in Nat : TkLSpec => [](TkR(t, n) => <>TkC(t))
<1>. DEFINE TkQ(n) == TkLSpec => [](TkR(t, n) => <>TkC(t))
<1>1. TkQ(0)
  <2>1. TkLSpec => ([]TkInv /\ [][Next]_vars /\ TkFair(t))
    BY Zenon DEF TkLSpec, TkAllFair
  <2>2. ([]TkInv /\ [][Next]_vars /\ TkFair(t)) => (TkR(t, 0) ~> TkC(t))
    BY TkSelfLT, SMTT("r10")
  <2>. QED BY <2>1, <2>2, PTL
<1>2. ASSUME NEW n \in Nat, TkQ(n) PROVE TkQ(n + 1)
  <2>1. TkLSpec => [](TkR(t, n + 1) => <>TkR(t, n))
    BY TkStepLT, SMTT("r10")
  <2>. QED BY <2>1, <1>2, PTL
<1>. HIDE DEF TkQ
<1>3. \A n \in Nat : TkQ(n)
  BY <1>1, <1>2, TkNatInd!NatInduction, Isa
<1>. QED BY <1>3, SMTT("r10") DEF TkQ

LEMMA TkWaitLT ==
  ASSUME NEW t \in Thread
  PROVE  TkLSpec => (TkW(t) ~> TkC(t))
<1>1. TkLSpec => \A n \in Nat : [](TkR(t, n) => <>TkC(t))
  BY TkDistLT, Zenon
<1>2. (\A n \in Nat : [](TkR(t, n) => <>TkC(t)))
        => [](\A n \in Nat : (TkR(t, n) => <>TkC(t)))
  BY Zenon
<1>3. (\A n \in Nat : (TkR(t, n) => <>TkC(t)))
        => ((\E n \in Nat : TkR(t, n)) => <>TkC(t))
  BY Zenon
<1>4. TkInv => (TkW(t) => \E n \in Nat : TkR(t, n))
  <2>. SUFFICES ASSUME TkInv, TkW(t) PROVE \E n \in Nat : TkR(t, n)
    BY SMTT("r10")
  <2>1. m[t] - service \in Nat /\ m[t] = service + (m[t] - service)
    BY SMTT("r10") DEF TkInv, TkTypeOK, TkW
  <2>. QED BY <2>1, SMTT("r10") DEF TkW, TkR
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TkLSpec
\* END AGENT HELPERS

THEOREM Safety == SafetySpec => []MutualExclusion
\* BEGIN AGENT PROOF ivy_examples_ticket/ivy_examples_ticket_Safety.tla
<1>1. Init => TkInv
  BY TkInvInit, SMTT("r10")
<1>2. TkInv /\ [Next]_vars => TkInv'
  BY TkInvStep, SMTT("r10")
<1>3. TkInv => MutualExclusion
  BY TkInvMutex, SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF SafetySpec
\* END AGENT PROOF ivy_examples_ticket/ivy_examples_ticket_Safety.tla

THEOREM Liveness == Spec => NonStarvation
\* BEGIN AGENT PROOF ivy_examples_ticket/ivy_examples_ticket_Liveness.tla
<1>1. Spec => []TkInv
  <2>1. Init => TkInv
    BY TkInvInit, SMTT("r10")
  <2>2. TkInv /\ [Next]_vars => TkInv'
    BY TkInvStep, SMTT("r10")
  <2>. QED BY <2>1, <2>2, PTL DEF Spec, SafetySpec
<1>2. Spec => TkLSpec
  BY <1>1, PTL DEF Spec, SafetySpec, TkLSpec, TkAllFair, TkFair
<1>3. \A t \in Thread : TkLSpec => (TkW(t) ~> TkC(t))
  BY TkWaitLT, SMTT("r10")
<1>. QED BY <1>2, <1>3, Zenon DEF NonStarvation, TkW, TkC
\* END AGENT PROOF ivy_examples_ticket/ivy_examples_ticket_Liveness.tla
====
