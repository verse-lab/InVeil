---- MODULE AtomicBakery ----
EXTENDS AtomicBakeryDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Inductive invariant Inv == TypeOK /\ \A i \in P : IInv(i).             *)
(*                                                                         *)
(* After(j, i): process i holds a ticket (num[i] > 0) and process j cannot *)
(* enter the critical section ahead of i: j is idle (p1), will still read  *)
(* num[i] or already has max[j] >= num[i] (p2, p3), or has a ticket larger *)
(* than i's in the LL order and has not yet passed i (p4, p5, p6).         *)
(*                                                                         *)
(* IInv(i): flag[i] is set exactly at p2..p4; once i is checking (p5, p6), *)
(* every process it has already passed is After i, and in the critical    *)
(* section (cs, p7) every other process is After i; while i waits at p6 on *)
(* nxt[i], that process, if it is choosing a ticket and has already read   *)
(* num[i], has max >= num[i].  Mutual exclusion follows because After(j,i) *)
(* forces pc[j] # "cs".                                                    *)
(***************************************************************************)
TypeOK == /\ num \in [P -> Nat]
          /\ flag \in [P -> BOOLEAN]
          /\ unread \in [P -> SUBSET P]
          /\ \A i \in P : pc[i] \in {"p2", "p5", "p6"} => i \notin unread[i]
          /\ max \in [P -> Nat]
          /\ nxt \in [P -> P]
          /\ \A i \in P : (pc[i] = "p6") => nxt[i] # i
          /\ pc \in [P -> {"p1", "p2", "p3", "p4", "p5", "p6", "cs", "p7"}]
          /\ \A i \in P : (pc[i] \in {"p1", "p2", "p3"}) => (num[i] = 0)
          /\ \A i \in P : (pc[i] \in {"p4", "p5", "p6", "cs", "p7"}) => (num[i] > 0)

After(j, i) == /\ num[i] > 0
               /\ \/ pc[j] = "p1"
                  \/ /\ pc[j] = "p2"
                     /\ \/ i \in unread[j]
                        \/ max[j] >= num[i]
                  \/ /\ pc[j] = "p3"
                     /\ max[j] >= num[i]
                  \/ /\ pc[j] \in {"p4", "p5", "p6"}
                     /\ LL(i, j)
                     /\ (pc[j] \in {"p5", "p6"}) => i \in unread[j]

IInv(i) == /\ flag[i] <=> (pc[i] \in {"p2", "p3", "p4"})
           /\ (pc[i] \in {"p5", "p6"}) =>
                 \A j \in (P \ unread[i]) \ {i} : After(j, i)
           /\ (/\ pc[i] = "p6"
               /\ \/ (pc[nxt[i]] = "p2") /\ (i \notin unread[nxt[i]])
                  \/ pc[nxt[i]] = "p3")
              => max[nxt[i]] >= num[i]
           /\ (pc[i] \in {"cs", "p7"}) => \A j \in P \ {i} : After(j, i)

Inv == TypeOK /\ \A i \in P : IInv(i)

LEMMA InvInit == Init => Inv
  BY SMTT("r30") DEF Init, Inv, TypeOK, IInv, After, ProcSet

LEMMA InvMutex == Inv => MutualExclusion
  BY SMTT("r30") DEF Inv, TypeOK, IInv, After, MutualExclusion

LEMMA StepP1 == ASSUME Inv, NEW self \in P, p1(self) PROVE Inv'
<1> USE DEF Inv
<1>1. TypeOK'
  BY SMTT("r30") DEF TypeOK, p1
<1>2. ASSUME NEW i \in P PROVE IInv(i)'
  <2>1. CASE i = self
    BY <2>1, SMTT("r30") DEF TypeOK, IInv, p1
  <2>2. CASE i # self
    <3>1. ASSUME NEW j \in P \ {i}, After(j, i) PROVE After(j, i)'
      BY <2>2, <3>1, SMTT("r30") DEF TypeOK, After, LL, p1
    <3>2. QED
      BY <2>2, <3>1, SMTT("r30") DEF TypeOK, IInv, p1
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepP2 == ASSUME Inv, NEW self \in P, p2(self) PROVE Inv'
<1> USE DEF Inv
<1>0. /\ pc[self] = "p2"
      /\ num' = num /\ flag' = flag /\ nxt' = nxt
  BY SMTT("r30") DEF p2
<1>1. CASE unread[self] # {}
  <2>1. PICK k \in unread[self] :
           /\ unread' = [unread EXCEPT ![self] = unread[self] \ {k}]
           /\ IF num[k] > max[self]
                 THEN max' = [max EXCEPT ![self] = num[k]]
                 ELSE /\ TRUE
                      /\ max' = max
    BY <1>1, SMTT("r30") DEF p2
  <2>2. pc' = [pc EXCEPT ![self] = "p2"]
    BY <1>1, SMTT("r30") DEF p2
  <2>3. /\ max' \in [P -> Nat]
        /\ \A j \in P \ {self} : max'[j] = max[j]
        /\ max'[self] >= max[self]
        /\ max'[self] >= num[k]
    BY <2>1, SMTT("r30") DEF TypeOK
  <2>4. TypeOK'
    BY <1>0, <2>1, <2>2, <2>3, SMTT("r30") DEF TypeOK
  <2>5. ASSUME NEW i \in P PROVE IInv(i)'
    <3>1. CASE i = self
      BY <1>0, <2>1, <2>2, <3>1, SMTT("r30") DEF TypeOK, IInv
    <3>2. CASE i # self
      <4>1. After(self, i) => After(self, i)'
        BY <1>0, <2>1, <2>2, <2>3, <3>2, SMTT("r30") DEF TypeOK, After, LL
      <4>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
        BY <1>0, <2>1, <2>2, <2>3, <3>2, <4>2, SMTT("r30") DEF TypeOK, After, LL
      <4>3. QED
        BY <1>0, <2>1, <2>2, <2>3, <3>2, <4>1, <4>2, SMTT("r30") DEF TypeOK, IInv
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>6. QED
    BY <2>4, <2>5, SMTT("r30")
<1>2. CASE unread[self] = {}
  <2>1. pc' = [pc EXCEPT ![self] = "p3"] /\ unread' = unread /\ max' = max
    BY <1>2, SMTT("r30") DEF p2
  <2>2. TypeOK'
    BY <1>0, <2>1, SMTT("r30") DEF TypeOK
  <2>3. ASSUME NEW i \in P PROVE IInv(i)'
    <3>1. CASE i = self
      BY <1>0, <2>1, <3>1, SMTT("r30") DEF TypeOK, IInv
    <3>2. CASE i # self
      <4>1. After(self, i) => After(self, i)'
        BY <1>0, <1>2, <2>1, <3>2, SMTT("r30") DEF TypeOK, After, LL
      <4>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
        BY <1>0, <2>1, <3>2, <4>2, SMTT("r30") DEF TypeOK, After, LL
      <4>3. QED
        BY <1>0, <1>2, <2>1, <3>2, <4>1, <4>2, SMTT("r30") DEF TypeOK, IInv
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepP3 == ASSUME Inv, NEW self \in P, p3(self) PROVE Inv'
<1> USE DEF Inv
<1>0. /\ pc[self] = "p3"
      /\ num' = [num EXCEPT ![self] = max[self] + 1]
      /\ pc' = [pc EXCEPT ![self] = "p4"]
      /\ flag' = flag /\ unread' = unread /\ max' = max /\ nxt' = nxt
  BY SMTT("r30") DEF p3
<1>1. TypeOK'
  BY <1>0, SMTT("r30") DEF TypeOK
<1>2. ASSUME NEW i \in P PROVE IInv(i)'
  <2>1. CASE i = self
    BY <1>0, <2>1, SMTT("r30") DEF TypeOK, IInv
  <2>2. CASE i # self
    <3>1. After(self, i) => After(self, i)'
      BY <1>0, <2>2, SMTT("r30") DEF TypeOK, After, LL
    <3>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
      BY <1>0, <2>2, <3>2, SMTT("r30") DEF TypeOK, After, LL
    <3>3. QED
      BY <1>0, <2>2, <3>1, <3>2, SMTT("r30") DEF TypeOK, IInv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepP4 == ASSUME Inv, NEW self \in P, p4(self) PROVE Inv'
<1> USE DEF Inv
<1>0. /\ pc[self] = "p4"
      /\ flag' = [flag EXCEPT ![self] = FALSE]
      /\ unread' = [unread EXCEPT ![self] = P \ {self}]
      /\ pc' = [pc EXCEPT ![self] = "p5"]
      /\ num' = num /\ max' = max /\ nxt' = nxt
  BY SMTT("r30") DEF p4
<1>1. TypeOK'
  BY <1>0, SMTT("r30") DEF TypeOK
<1>2. ASSUME NEW i \in P PROVE IInv(i)'
  <2>1. CASE i = self
    BY <1>0, <2>1, SMTT("r30") DEF TypeOK, IInv
  <2>2. CASE i # self
    <3>1. After(self, i) => After(self, i)'
      BY <1>0, <2>2, SMTT("r30") DEF TypeOK, After, LL
    <3>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
      BY <1>0, <2>2, <3>2, SMTT("r30") DEF TypeOK, After, LL
    <3>3. QED
      BY <1>0, <2>2, <3>1, <3>2, SMTT("r30") DEF TypeOK, IInv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepP5 == ASSUME Inv, NEW self \in P, p5(self) PROVE Inv'
<1> USE DEF Inv
<1>0. /\ pc[self] = "p5"
      /\ num' = num /\ flag' = flag /\ unread' = unread /\ max' = max
  BY SMTT("r30") DEF p5
<1>1. CASE unread[self] # {}
  <2>1. PICK k \in unread[self] : nxt' = [nxt EXCEPT ![self] = k]
    BY <1>1, SMTT("r30") DEF p5
  <2>2. ~flag[k] /\ pc' = [pc EXCEPT ![self] = "p6"]
    BY <1>1, <2>1, SMTT("r30") DEF p5, TypeOK
  <2>3. TypeOK'
    BY <1>0, <2>1, <2>2, SMTT("r30") DEF TypeOK
  <2>4. ASSUME NEW i \in P PROVE IInv(i)'
    <3>1. CASE i = self
      BY <1>0, <2>1, <2>2, <3>1, SMTT("r30") DEF TypeOK, IInv, After, LL
    <3>2. CASE i # self
      <4>1. ASSUME NEW j \in P \ {i}, After(j, i) PROVE After(j, i)'
        BY <1>0, <2>1, <2>2, <3>2, <4>1, SMTT("r30") DEF TypeOK, After, LL
      <4>2. QED
        BY <1>0, <2>1, <2>2, <3>2, <4>1, SMTT("r30") DEF TypeOK, IInv
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>5. QED
    BY <2>3, <2>4, SMTT("r30")
<1>2. CASE unread[self] = {}
  <2>1. nxt' = nxt /\ pc' = [pc EXCEPT ![self] = "cs"]
    BY <1>2, SMTT("r30") DEF p5
  <2>2. TypeOK'
    BY <1>0, <2>1, SMTT("r30") DEF TypeOK
  <2>3. ASSUME NEW i \in P PROVE IInv(i)'
    <3>1. CASE i = self
      <4>1. ASSUME NEW j \in P \ {self}, After(j, self) PROVE After(j, self)'
        BY <1>0, <2>1, <4>1, SMTT("r30") DEF TypeOK, After, LL
      <4>2. QED
        BY <1>0, <1>2, <2>1, <3>1, <4>1, SMTT("r30") DEF TypeOK, IInv
    <3>2. CASE i # self
      <4>1. ~After(self, i)
        BY <1>0, <1>2, SMTT("r30") DEF After
      <4>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
        BY <1>0, <2>1, <3>2, <4>2, SMTT("r30") DEF TypeOK, After, LL
      <4>3. QED
        BY <1>0, <2>1, <3>2, <4>1, <4>2, SMTT("r30") DEF TypeOK, IInv
    <3>3. QED
      BY <3>1, <3>2, SMTT("r30")
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepP6 == ASSUME Inv, NEW self \in P, p6(self) PROVE Inv'
<1> USE DEF Inv
<1> DEFINE k == nxt[self]
<1>0. /\ pc[self] = "p6"
      /\ num[k] = 0 \/ LL(self, k)
      /\ unread' = [unread EXCEPT ![self] = unread[self] \ {k}]
      /\ pc' = [pc EXCEPT ![self] = "p5"]
      /\ num' = num /\ flag' = flag /\ max' = max /\ nxt' = nxt
  BY SMTT("r30") DEF p6
<1>1. k \in P /\ k # self /\ num[self] > 0
  BY <1>0, SMTT("r30") DEF TypeOK
<1>2. After(k, self)
  <2>1. CASE pc[k] \in {"p1", "p2", "p3"}
    BY <1>0, <1>1, <2>1, SMTT("r30") DEF TypeOK, IInv, After
  <2>2. CASE pc[k] = "p4"
    BY <1>0, <1>1, <2>2, SMTT("r30") DEF TypeOK, After, LL
  <2>3. CASE pc[k] \in {"p5", "p6"}
    <3>1. LL(self, k)
      BY <1>0, <1>1, <2>3, SMTT("r30") DEF TypeOK
    <3>2. self \in unread[k]
      <4>1. SUFFICES ASSUME self \notin unread[k] PROVE FALSE
        BY SMTT("r30")
      <4>2. After(self, k)
        BY <1>1, <2>3, <4>1, SMTT("r30") DEF TypeOK, IInv
      <4>3. LL(k, self)
        BY <1>0, <4>2, SMTT("r30") DEF After
      <4>4. QED
        BY <1>1, <3>1, <4>3, SMTT("r30") DEF TypeOK, LL, P
    <3>3. QED
      BY <1>1, <2>3, <3>1, <3>2, SMTT("r30") DEF After
  <2>4. CASE pc[k] \in {"cs", "p7"}
    <3>1. LL(self, k)
      BY <1>0, <1>1, <2>4, SMTT("r30") DEF TypeOK
    <3>2. After(self, k)
      BY <1>1, <2>4, SMTT("r30") DEF TypeOK, IInv
    <3>3. LL(k, self)
      BY <1>0, <3>2, SMTT("r30") DEF After
    <3>4. QED
      BY <1>1, <3>1, <3>3, SMTT("r30") DEF TypeOK, LL, P
  <2>5. QED
    BY <1>1, <2>1, <2>2, <2>3, <2>4, SMTT("r30") DEF TypeOK
<1>3. TypeOK'
  BY <1>0, <1>1, SMTT("r30") DEF TypeOK
<1>4. ASSUME NEW i \in P PROVE IInv(i)'
  <2>1. CASE i = self
    <3>1. ASSUME NEW j \in P \ {self}, After(j, self) PROVE After(j, self)'
      BY <1>0, <3>1, SMTT("r30") DEF TypeOK, After, LL
    <3>2. QED
      BY <1>0, <1>1, <1>2, <2>1, <3>1, SMTT("r30") DEF TypeOK, IInv
  <2>2. CASE i # self
    <3>1. After(self, i) => After(self, i)'
      <4>1. SUFFICES ASSUME After(self, i) PROVE After(self, i)'
        BY SMTT("r30")
      <4>2. i # k
        BY <1>0, <1>1, <2>2, <4>1, SMTT("r30") DEF TypeOK, After, LL, P
      <4>3. QED
        BY <1>0, <2>2, <4>1, <4>2, SMTT("r30") DEF TypeOK, After, LL
    <3>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
      BY <1>0, <2>2, <3>2, SMTT("r30") DEF TypeOK, After, LL
    <3>3. QED
      BY <1>0, <2>2, <3>1, <3>2, SMTT("r30") DEF TypeOK, IInv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>5. QED
  BY <1>3, <1>4, SMTT("r30")

LEMMA StepCS == ASSUME Inv, NEW self \in P, cs(self) PROVE Inv'
  BY SMTT("r30") DEF Inv, TypeOK, IInv, After, LL, cs

LEMMA StepP7 == ASSUME Inv, NEW self \in P, p7(self) PROVE Inv'
<1> USE DEF Inv
<1>0. /\ pc[self] = "p7"
      /\ num' = [num EXCEPT ![self] = 0]
      /\ pc' = [pc EXCEPT ![self] = "p1"]
      /\ flag' = flag /\ unread' = unread /\ max' = max /\ nxt' = nxt
  BY SMTT("r30") DEF p7
<1>1. TypeOK'
  BY <1>0, SMTT("r30") DEF TypeOK
<1>2. ASSUME NEW i \in P PROVE IInv(i)'
  <2>1. CASE i = self
    BY <1>0, <2>1, SMTT("r30") DEF TypeOK, IInv
  <2>2. CASE i # self
    <3>1. ~After(self, i)
      BY <1>0, SMTT("r30") DEF After
    <3>2. ASSUME NEW j \in P \ {i, self}, After(j, i) PROVE After(j, i)'
      BY <1>0, <2>2, <3>2, SMTT("r30") DEF TypeOK, After, LL
    <3>3. QED
      BY <1>0, <2>2, <3>1, <3>2, SMTT("r30") DEF TypeOK, IInv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA StepStutter == ASSUME Inv, UNCHANGED vars PROVE Inv'
  BY SMTT("r30") DEF Inv, TypeOK, IInv, After, LL, vars
\* END AGENT HELPERS

THEOREM Spec => []MutualExclusion
\* BEGIN AGENT PROOF AtomicBakery/AtomicBakery_MutualExclusion.tla
<1>1. Init => Inv
  BY InvInit, SMTT("r30")
<1>2. Inv /\ [Next]_vars => Inv'
  BY StepP1, StepP2, StepP3, StepP4, StepP5, StepP6, StepCS, StepP7,
     StepStutter, SMTT("r30") DEF Next, p
<1>3. Inv => MutualExclusion
  BY InvMutex, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF AtomicBakery/AtomicBakery_MutualExclusion.tla
====
