---- MODULE two_thread_mutex ----
EXTENDS two_thread_mutexDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Every behavior of Spec walks through the reachable states below, one   *)
(* Acquire or Release step at a time.  TTMSt(a, b, l) is the state where  *)
(* thread "A" is in phase a, thread "B" is in phase b and lock = l.        *)
(***************************************************************************)
TTMSt(a, b, l) ==
  /\ threads \in [Tid -> {"Waiting", "Holding", "Terminated"}]
  /\ threads["A"] = a
  /\ threads["B"] = b
  /\ lock = l

TTMS0  == TTMSt("Waiting", "Waiting", FALSE)
TTMS1A == TTMSt("Holding", "Waiting", TRUE)
TTMS1B == TTMSt("Waiting", "Holding", TRUE)
TTMS2A == TTMSt("Terminated", "Waiting", FALSE)
TTMS2B == TTMSt("Waiting", "Terminated", FALSE)
TTMS3A == TTMSt("Terminated", "Holding", TRUE)
TTMS3B == TTMSt("Holding", "Terminated", TRUE)
TTMS4  == TTMSt("Terminated", "Terminated", FALSE)

LEMMA TTMInitS0 == Init => TTMS0
  BY SMTT("r10") DEF Init, TTMS0, TTMSt, Tid

LEMMA TTMS4Done == TTMS4 => BothThreadsTerminated
  BY SMTT("r10") DEF TTMS4, TTMSt, BothThreadsTerminated, Tid

(* Instantiate the per-thread fairness conjuncts of Spec. *)
LEMMA TTMFair ==
  Spec => /\ Init
          /\ [][Next]_vars
          /\ WF_vars(Acquire("A"))
          /\ WF_vars(Acquire("B"))
          /\ WF_vars(Release("A"))
          /\ WF_vars(Release("B"))
  BY Isa DEF Spec, Tid

(***************************************************************************)
(* One weak-fairness (WF1-style) step per transition: the source state is *)
(* kept or left only for the target, the fair action reaches the target, *)
(* and the fair action is enabled in the source state.                    *)
(***************************************************************************)
LEMMA TTMLeads0 ==
  [][Next]_vars /\ WF_vars(Acquire("A")) => (TTMS0 ~> (TTMS1A \/ TTMS1B))
<1>1. TTMS0 /\ [Next]_vars => TTMS0' \/ (TTMS1A \/ TTMS1B)'
  BY SMTT("r10") DEF TTMS0, TTMS1A, TTMS1B, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS0 /\ [Next]_vars /\ <<Acquire("A")>>_vars => (TTMS1A \/ TTMS1B)'
  BY SMTT("r10") DEF TTMS0, TTMS1A, TTMS1B, TTMSt, Acquire, vars, Tid
<1>3. TTMS0 => ENABLED <<Acquire("A")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS0, TTMSt, Acquire, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads1A ==
  [][Next]_vars /\ WF_vars(Release("A")) => (TTMS1A ~> TTMS2A)
<1>1. TTMS1A /\ [Next]_vars => TTMS1A' \/ TTMS2A'
  BY SMTT("r10") DEF TTMS1A, TTMS2A, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS1A /\ [Next]_vars /\ <<Release("A")>>_vars => TTMS2A'
  BY SMTT("r10") DEF TTMS1A, TTMS2A, TTMSt, Release, vars, Tid
<1>3. TTMS1A => ENABLED <<Release("A")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS1A, TTMSt, Release, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads1B ==
  [][Next]_vars /\ WF_vars(Release("B")) => (TTMS1B ~> TTMS2B)
<1>1. TTMS1B /\ [Next]_vars => TTMS1B' \/ TTMS2B'
  BY SMTT("r10") DEF TTMS1B, TTMS2B, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS1B /\ [Next]_vars /\ <<Release("B")>>_vars => TTMS2B'
  BY SMTT("r10") DEF TTMS1B, TTMS2B, TTMSt, Release, vars, Tid
<1>3. TTMS1B => ENABLED <<Release("B")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS1B, TTMSt, Release, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads2A ==
  [][Next]_vars /\ WF_vars(Acquire("B")) => (TTMS2A ~> TTMS3A)
<1>1. TTMS2A /\ [Next]_vars => TTMS2A' \/ TTMS3A'
  BY SMTT("r10") DEF TTMS2A, TTMS3A, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS2A /\ [Next]_vars /\ <<Acquire("B")>>_vars => TTMS3A'
  BY SMTT("r10") DEF TTMS2A, TTMS3A, TTMSt, Acquire, vars, Tid
<1>3. TTMS2A => ENABLED <<Acquire("B")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS2A, TTMSt, Acquire, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads2B ==
  [][Next]_vars /\ WF_vars(Acquire("A")) => (TTMS2B ~> TTMS3B)
<1>1. TTMS2B /\ [Next]_vars => TTMS2B' \/ TTMS3B'
  BY SMTT("r10") DEF TTMS2B, TTMS3B, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS2B /\ [Next]_vars /\ <<Acquire("A")>>_vars => TTMS3B'
  BY SMTT("r10") DEF TTMS2B, TTMS3B, TTMSt, Acquire, vars, Tid
<1>3. TTMS2B => ENABLED <<Acquire("A")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS2B, TTMSt, Acquire, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads3A ==
  [][Next]_vars /\ WF_vars(Release("B")) => (TTMS3A ~> TTMS4)
<1>1. TTMS3A /\ [Next]_vars => TTMS3A' \/ TTMS4'
  BY SMTT("r10") DEF TTMS3A, TTMS4, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS3A /\ [Next]_vars /\ <<Release("B")>>_vars => TTMS4'
  BY SMTT("r10") DEF TTMS3A, TTMS4, TTMSt, Release, vars, Tid
<1>3. TTMS3A => ENABLED <<Release("B")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS3A, TTMSt, Release, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL

LEMMA TTMLeads3B ==
  [][Next]_vars /\ WF_vars(Release("A")) => (TTMS3B ~> TTMS4)
<1>1. TTMS3B /\ [Next]_vars => TTMS3B' \/ TTMS4'
  BY SMTT("r10") DEF TTMS3B, TTMS4, TTMSt, Next, Acquire, Release, vars, Tid
<1>2. TTMS3B /\ [Next]_vars /\ <<Release("A")>>_vars => TTMS4'
  BY SMTT("r10") DEF TTMS3B, TTMS4, TTMSt, Release, vars, Tid
<1>3. TTMS3B => ENABLED <<Release("A")>>_vars
  BY ExpandENABLED, SMTT("r10") DEF TTMS3B, TTMSt, Release, vars, Tid
<1> QED
  BY <1>1, <1>2, <1>3, PTL
\* END AGENT HELPERS

THEOREM Liveness == Spec => Termination
\* BEGIN AGENT PROOF two_thread_mutex/two_thread_mutex_Liveness.tla
<1>1. Spec => <>TTMS4
  BY TTMInitS0, TTMFair, TTMLeads0, TTMLeads1A, TTMLeads1B, TTMLeads2A,
     TTMLeads2B, TTMLeads3A, TTMLeads3B, PTL
<1> QED
  BY <1>1, TTMS4Done, PTL DEF Termination
\* END AGENT PROOF two_thread_mutex/two_thread_mutex_Liveness.tla
====
