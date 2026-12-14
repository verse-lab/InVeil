---- MODULE AtomicBakeryWithoutSMT ----
EXTENDS AtomicBakeryWithoutSMTDefs

\* BEGIN AGENT HELPERS
TypeOK == /\ num \in [P -> Nat]
          /\ flag \in [P -> BOOLEAN]
          /\ unread \in [P -> SUBSET P]
          /\ max \in [P -> Nat]
          /\ nxt \in [P -> P]
          /\ pc \in [P -> {"p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8"}]

Before(i,j) == /\ num[i] > 0
               /\ \/ pc[j] = "p1"
                  \/ /\ pc[j] = "p2"
                     /\ \/ i \in unread[j]
                        \/ max[j] >= num[i]
                  \/ /\ pc[j] = "p3"
                     /\ max[j] >= num[i]
                  \/ /\ pc[j] \in {"p4", "p5", "p6"}
                     /\ \/ num[i] < num[j]
                        \/ /\ num[i] = num[j]
                           /\ i < j
                     /\ (pc[j] \in {"p5", "p6"}) => i \in unread[j]

InvI(i) ==
         /\ (pc[i] \in {"p1", "p2", "p3"}) => (num[i] = 0)
         /\ (pc[i] \in {"p4", "p5", "p6", "p7", "p8"}) => (num[i] # 0)
         /\ (pc[i] \in {"p2", "p3"}) => flag[i]
         /\ (pc[i] \in {"p5", "p6"}) => i \notin unread[i]
         /\ (pc[i] = "p6") => nxt[i] # i
         /\ (pc[i] \in {"p5", "p6"}) =>
               \A j \in (P \ unread[i]) \ {i} : Before(i, j)
         /\ /\ pc[i] = "p6"
            /\ \/ (pc[nxt[i]] = "p2") /\ (i \notin unread[nxt[i]])
               \/ pc[nxt[i]] = "p3"
            => max[nxt[i]] >= num[i]
         /\ (pc[i] \in {"p7", "p8"}) => \A j \in P \ {i} : Before(i, j)

Inv == \A i \in P : InvI(i)

IInv == TypeOK /\ Inv

LEMMA InitIInv == Init => IInv
  BY SMTT("r10") DEF Init, IInv, TypeOK, Inv, InvI, Before

LEMMA IInvMutex == IInv => MutualExclusion
  BY SMTT("r10") DEF IInv, TypeOK, Inv, InvI, Before, MutualExclusion

LEMMA NextIInv == IInv /\ [Next]_vars => IInv'
<1> SUFFICES ASSUME IInv, [Next]_vars PROVE IInv'
  BY SMTT("r10")
<1> USE PsubsetNat
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r10") DEF vars, IInv, TypeOK, Inv, InvI, Before
<1>2. ASSUME NEW self \in P, p1(self) PROVE IInv'
  BY <1>2, SMTT("r30") DEF p1, IInv, TypeOK, Inv, InvI, Before
<1>3. ASSUME NEW self \in P, p2(self) PROVE IInv'
  <2>1. CASE unread[self] # {}
    <3>1. PICK k \in unread[self] :
             /\ unread' = [unread EXCEPT ![self] = unread[self] \ {k}]
             /\ IF num[k] > max[self]
                   THEN max' = [max EXCEPT ![self] = num[k]]
                   ELSE max' = max
      BY <1>3, <2>1, SMTT("r10") DEF p2
    <3>2. /\ pc[self] = "p2"
          /\ pc' = [pc EXCEPT ![self] = "p2"]
          /\ UNCHANGED << num, flag, nxt >>
      BY <1>3, <2>1, SMTT("r10") DEF p2
    <3>3. /\ max' \in [P -> Nat]
          /\ max'[self] >= max[self]
          /\ max'[self] >= num[k]
          /\ \A q \in P \ {self} : max'[q] = max[q]
      BY <3>1, SMTT("r10") DEF IInv, TypeOK
    <3>4. TypeOK'
      BY <3>1, <3>2, <3>3, SMTT("r10") DEF IInv, TypeOK
    <3>5. ASSUME NEW i \in P, NEW j \in P, i # j, i # self, Before(i, j)
          PROVE  Before(i, j)'
      BY <3>1, <3>2, <3>3, <3>5, SMTT("r30") DEF Before, IInv, TypeOK
    <3>6. ASSUME NEW i \in P PROVE InvI(i)'
      <4>1. CASE i = self
        BY <3>1, <3>2, <3>3, <4>1, SMTT("r30") DEF IInv, TypeOK, Inv, InvI
      <4>2. CASE i # self
        <5>1. InvI(i)
          BY SMTT("r10") DEF IInv, Inv
        <5>2. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ unread'[i] = unread[i]
              /\ nxt'[i] = nxt[i]
              /\ flag'[i] = flag[i]
          BY <3>1, <3>2, <4>2, SMTT("r10") DEF IInv, TypeOK
        <5>3. (pc[i] = "p6"
               /\ \/ (pc'[nxt[i]] = "p2") /\ (i \notin unread'[nxt[i]])
                  \/ pc'[nxt[i]] = "p3")
              => max'[nxt[i]] >= num[i]
          BY <3>1, <3>2, <3>3, <4>2, <5>1, SMTT("r30") DEF IInv, TypeOK, InvI
        <5>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
          BY <3>5, <4>2, <5>4, SMTT("r10")
        <5>5. QED
          BY <5>1, <5>2, <5>3, <5>4, SMTT("r30") DEF InvI, IInv, TypeOK
      <4>3. QED
        BY <4>1, <4>2, SMTT("r10")
    <3>7. QED
      BY <3>4, <3>6, SMTT("r10") DEF IInv, Inv
  <2>2. CASE unread[self] = {}
    <3>1. /\ pc[self] = "p2"
          /\ pc' = [pc EXCEPT ![self] = "p3"]
          /\ UNCHANGED << num, flag, nxt, unread, max >>
      BY <1>3, <2>2, SMTT("r10") DEF p2
    <3>2. TypeOK'
      BY <3>1, SMTT("r10") DEF IInv, TypeOK
    <3>3. ASSUME NEW i \in P, NEW j \in P, i # j, i # self, Before(i, j)
          PROVE  Before(i, j)'
      BY <2>2, <3>1, <3>3, SMTT("r30") DEF Before, IInv, TypeOK
    <3>4. ASSUME NEW i \in P PROVE InvI(i)'
      <4>1. CASE i = self
        BY <3>1, <4>1, SMTT("r30") DEF IInv, TypeOK, Inv, InvI
      <4>2. CASE i # self
        <5>1. InvI(i)
          BY SMTT("r10") DEF IInv, Inv
        <5>2. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ unread'[i] = unread[i]
              /\ nxt'[i] = nxt[i]
              /\ flag'[i] = flag[i]
          BY <3>1, <4>2, SMTT("r10") DEF IInv, TypeOK
        <5>3. (pc[i] = "p6"
               /\ \/ (pc'[nxt[i]] = "p2") /\ (i \notin unread'[nxt[i]])
                  \/ pc'[nxt[i]] = "p3")
              => max'[nxt[i]] >= num[i]
          BY <2>2, <3>1, <4>2, <5>1, SMTT("r30") DEF IInv, TypeOK, InvI
        <5>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
          BY <3>3, <4>2, <5>4, SMTT("r10")
        <5>5. QED
          BY <5>1, <5>2, <5>3, <5>4, SMTT("r30") DEF InvI, IInv, TypeOK
      <4>3. QED
        BY <4>1, <4>2, SMTT("r10")
    <3>5. QED
      BY <3>2, <3>4, SMTT("r10") DEF IInv, Inv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r10")
<1>4. ASSUME NEW self \in P, p3(self) PROVE IInv'
  <2>1. /\ pc[self] = "p3"
        /\ num' = [num EXCEPT ![self] = max[self] + 1]
        /\ pc' = [pc EXCEPT ![self] = "p4"]
        /\ UNCHANGED << flag, unread, max, nxt >>
    BY <1>4, SMTT("r10") DEF p3
  <2>2. TypeOK'
    BY <2>1, SMTT("r10") DEF IInv, TypeOK
  <2>3. ASSUME NEW i \in P, NEW j \in P, i # j, i # self, Before(i, j)
        PROVE  Before(i, j)'
    BY <2>1, <2>3, SMTT("r30") DEF Before, IInv, TypeOK
  <2>4. ASSUME NEW i \in P PROVE InvI(i)'
    <3>1. CASE i = self
      BY <2>1, <3>1, SMTT("r30") DEF IInv, TypeOK, Inv, InvI
    <3>2. CASE i # self
      <4>1. InvI(i)
        BY SMTT("r10") DEF IInv, Inv
      <4>2. /\ pc'[i] = pc[i]
            /\ num'[i] = num[i]
            /\ unread'[i] = unread[i]
            /\ nxt'[i] = nxt[i]
            /\ flag'[i] = flag[i]
        BY <2>1, <3>2, SMTT("r10") DEF IInv, TypeOK
      <4>3. (pc[i] = "p6"
             /\ \/ (pc'[nxt[i]] = "p2") /\ (i \notin unread'[nxt[i]])
                \/ pc'[nxt[i]] = "p3")
            => max'[nxt[i]] >= num[i]
        BY <2>1, <3>2, <4>1, SMTT("r30") DEF IInv, TypeOK, InvI
      <4>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
        BY <2>3, <3>2, <4>4, SMTT("r10")
      <4>5. QED
        BY <4>1, <4>2, <4>3, <4>4, SMTT("r30") DEF InvI, IInv, TypeOK
    <3>3. QED
      BY <3>1, <3>2, SMTT("r10")
  <2>5. QED
    BY <2>2, <2>4, SMTT("r10") DEF IInv, Inv
<1>5. ASSUME NEW self \in P, p4(self) PROVE IInv'
  BY <1>5, SMTT("r30") DEF p4, IInv, TypeOK, Inv, InvI, Before
<1>6. ASSUME NEW self \in P, p5(self) PROVE IInv'
  <2>0. /\ pc[self] = "p5"
        /\ UNCHANGED << num, flag, unread, max >>
    BY <1>6, SMTT("r10") DEF p5
  <2>1. CASE unread[self] # {}
    <3>1. PICK k \in unread[self] : nxt' = [nxt EXCEPT ![self] = k]
      BY <1>6, <2>1, SMTT("r10") DEF p5
    <3>2. /\ ~flag[k]
          /\ pc' = [pc EXCEPT ![self] = "p6"]
      BY <1>6, <2>1, <3>1, SMTT("r10") DEF p5, IInv, TypeOK
    <3>3. TypeOK'
      BY <2>0, <3>1, <3>2, SMTT("r10") DEF IInv, TypeOK
    <3>4. ASSUME NEW i \in P, NEW j \in P, i # j, Before(i, j)
          PROVE  Before(i, j)'
      BY <2>0, <3>1, <3>2, <3>4, SMTT("r30") DEF Before, IInv, TypeOK
    <3>5. ASSUME NEW i \in P PROVE InvI(i)'
      <4>0. InvI(i)
        BY SMTT("r10") DEF IInv, Inv
      <4>1. CASE i = self
        <5>0. k \in P
          BY SMTT("r10") DEF IInv, TypeOK
        <5>1. InvI(k)
          BY <5>0, SMTT("r10") DEF IInv, Inv
        <5>2. k # self
          BY <2>0, <4>0, <4>1, SMTT("r10") DEF InvI
        <5>3. pc[k] \notin {"p2", "p3"}
          BY <3>2, <5>1, SMTT("r10") DEF InvI
        <5>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
          BY <3>4, <5>4, SMTT("r10")
        <5>5. QED
          BY <2>0, <3>1, <3>2, <4>0, <4>1, <5>2, <5>3, <5>4, SMTT("r30") DEF IInv, TypeOK, InvI
      <4>2. CASE i # self
        <5>2. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ unread'[i] = unread[i]
              /\ nxt'[i] = nxt[i]
              /\ flag'[i] = flag[i]
          BY <2>0, <3>1, <3>2, <4>2, SMTT("r10") DEF IInv, TypeOK
        <5>3. (pc[i] = "p6"
               /\ \/ (pc'[nxt[i]] = "p2") /\ (i \notin unread'[nxt[i]])
                  \/ pc'[nxt[i]] = "p3")
              => max'[nxt[i]] >= num[i]
          BY <2>0, <3>1, <3>2, <4>0, <4>2, SMTT("r30") DEF IInv, TypeOK, InvI
        <5>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
          BY <3>4, <5>4, SMTT("r10")
        <5>5. QED
          BY <4>0, <5>2, <5>3, <5>4, SMTT("r30") DEF InvI, IInv, TypeOK
      <4>3. QED
        BY <4>1, <4>2, SMTT("r10")
    <3>6. QED
      BY <3>3, <3>5, SMTT("r10") DEF IInv, Inv
  <2>2. CASE unread[self] = {}
    <3>1. /\ pc' = [pc EXCEPT ![self] = "p7"]
          /\ UNCHANGED nxt
      BY <1>6, <2>2, SMTT("r10") DEF p5
    <3>2. TypeOK'
      BY <2>0, <3>1, SMTT("r10") DEF IInv, TypeOK
    <3>3. ASSUME NEW i \in P, NEW j \in P, i # j, Before(i, j)
          PROVE  Before(i, j)'
      BY <2>0, <2>2, <3>1, <3>3, SMTT("r30") DEF Before, IInv, TypeOK
    <3>4. ASSUME NEW i \in P PROVE InvI(i)'
      <4>0. InvI(i)
        BY SMTT("r10") DEF IInv, Inv
      <4>1. CASE i = self
        <5>1. \A j \in P \ {i} : Before(i, j)
          BY <2>0, <2>2, <4>0, <4>1, SMTT("r10") DEF InvI
        <5>2. \A j \in P \ {i} : Before(i, j)'
          BY <3>3, <5>1, SMTT("r10")
        <5>3. QED
          BY <2>0, <3>1, <4>0, <4>1, <5>2, SMTT("r30") DEF IInv, TypeOK, InvI
      <4>2. CASE i # self
        <5>2. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ unread'[i] = unread[i]
              /\ nxt'[i] = nxt[i]
              /\ flag'[i] = flag[i]
          BY <2>0, <3>1, <4>2, SMTT("r10") DEF IInv, TypeOK
        <5>3. (pc[i] = "p6"
               /\ \/ (pc'[nxt[i]] = "p2") /\ (i \notin unread'[nxt[i]])
                  \/ pc'[nxt[i]] = "p3")
              => max'[nxt[i]] >= num[i]
          BY <2>0, <3>1, <4>0, <4>2, SMTT("r30") DEF IInv, TypeOK, InvI
        <5>4. ASSUME NEW j \in P, i # j, Before(i, j) PROVE Before(i, j)'
          BY <3>3, <5>4, SMTT("r10")
        <5>5. QED
          BY <4>0, <5>2, <5>3, <5>4, SMTT("r30") DEF InvI, IInv, TypeOK
      <4>3. QED
        BY <4>1, <4>2, SMTT("r10")
    <3>5. QED
      BY <3>2, <3>4, SMTT("r10") DEF IInv, Inv
  <2>3. QED
    BY <2>1, <2>2, SMTT("r10")
<1>7. ASSUME NEW self \in P, p6(self) PROVE IInv'
  BY <1>7, SMTT("r30") DEF p6, IInv, TypeOK, Inv, InvI, Before
<1>8. ASSUME NEW self \in P, p7(self) PROVE IInv'
  BY <1>8, SMTT("r30") DEF p7, IInv, TypeOK, Inv, InvI, Before
<1>9. ASSUME NEW self \in P, p8(self) PROVE IInv'
  BY <1>9, SMTT("r30") DEF p8, IInv, TypeOK, Inv, InvI, Before
<1>10. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF Next, p
\* END AGENT HELPERS

THEOREM Safety == Spec => [] MutualExclusion
\* BEGIN AGENT PROOF AtomicBakery/AtomicBakeryWithoutSMT_Safety.tla
<1>1. Init => IInv
  BY InitIInv, SMTT("r10")
<1>2. IInv /\ [Next]_vars => IInv'
  BY NextIInv, SMTT("r10")
<1>3. IInv => MutualExclusion
  BY IInvMutex, SMTT("r10")
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF AtomicBakery/AtomicBakeryWithoutSMT_Safety.tla
====
