---- MODULE Bakery ----
EXTENDS BakeryDefs

\* BEGIN AGENT HELPERS
BkStates == {"p1", "p2", "p3", "p4", "p5", "p6", "cs", "p7"}

BkTypeOK ==
  /\ num \in [P -> Nat]
  /\ flag \in [P -> BOOLEAN]
  /\ unread \in [P -> SUBSET P]
  /\ max \in [P -> Nat]
  /\ nxt \in [P -> P]
  /\ pc \in [P -> BkStates]

BkBefore(i, j) ==
  \/ pc[j] \in {"p1", "p7"}
  \/ pc[j] = "p2" /\ (i \in unread[j] \/ max[j] >= num[i])
  \/ pc[j] = "p3" /\ max[j] >= num[i]
  \/ pc[j] = "p4" /\ LL(i, j)
  \/ pc[j] \in {"p5", "p6"} /\ LL(i, j) /\ i \in unread[j]

BkProcInv(i) ==
  /\ pc[i] \in {"p2", "p5", "p6"} => i \notin unread[i]
  /\ pc[i] = "p6" => nxt[i] # i
  /\ pc[i] \in {"p4", "p5", "p6", "cs"} => num[i] > 0
  /\ pc[i] \in {"p2", "p3"} => flag[i]
  /\ (pc[i] = "p6" /\ pc[nxt[i]] = "p2") => (i \in unread[nxt[i]] \/ max[nxt[i]] >= num[i])
  /\ (pc[i] = "p6" /\ pc[nxt[i]] = "p3") => max[nxt[i]] >= num[i]

BkPairInv(i, j) ==
  (\/ pc[i] = "cs"
   \/ pc[i] \in {"p5", "p6"} /\ j \notin unread[i]) => BkBefore(i, j)

BkInv ==
  /\ BkTypeOK
  /\ \A i \in P : BkProcInv(i)
  /\ \A i \in P : \A j \in P : i # j => BkPairInv(i, j)

LEMMA BkInitLem == Init => BkInv
<1> SUFFICES ASSUME Init PROVE BkInv
  BY SMTT("r30")
<1>1. BkTypeOK
  BY SMTT("r30") DEF Init, BkTypeOK, BkStates, ProcSet
<1>2. \A i \in P : pc[i] = "p1"
  BY SMTT("r30") DEF Init, ProcSet
<1>3. \A i \in P : BkProcInv(i)
  BY <1>2, SMTT("r30") DEF BkProcInv
<1>4. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY <1>2, SMTT("r30") DEF BkPairInv
<1>5. QED
  BY <1>1, <1>3, <1>4, SMTT("r30") DEF BkInv

LEMMA BkMutexLem == BkInv => MutualExclusion
<1> SUFFICES ASSUME BkInv, NEW i \in P, NEW j \in P, i # j,
                    pc[i] = "cs", pc[j] = "cs"
             PROVE FALSE
  BY SMTT("r30") DEF MutualExclusion
<1>1. BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>2. BkBefore(i, j)
  BY <1>1, SMTT("r30") DEF BkPairInv
<1>3. QED
  BY <1>2, SMTT("r30") DEF BkBefore
LEMMA BkP1Lem ==
  ASSUME BkInv, NEW s \in P, p1(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p1"
      /\ unread' = [unread EXCEPT ![s] = P \ {s}]
      /\ max' = [max EXCEPT ![s] = 0]
      /\ \/ flag' = [flag EXCEPT ![s] = ~ flag[s]] /\ pc' = [pc EXCEPT ![s] = "p1"]
         \/ flag' = [flag EXCEPT ![s] = TRUE] /\ pc' = [pc EXCEPT ![s] = "p2"]
      /\ UNCHANGED << num, nxt >>
  BY SMTT("r30") DEF p1
<1>5. BkTypeOK'
  BY <1>1, <1>4, SMTT("r30") DEF BkTypeOK, BkStates
<1>6. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>7. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. BkPairInv(i, j)
    BY <1>7, <1>3, SMTT("r30")
  <2>2. QED
    BY <1>7, <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
<1>8. QED
  BY <1>5, <1>6, <1>7, SMTT("r30") DEF BkInv

LEMMA BkP2Lem ==
  ASSUME BkInv, NEW s \in P, p2(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p2"
      /\ UNCHANGED << num, flag, nxt >>
  BY SMTT("r30") DEF p2
<1>5. CASE unread[s] # {}
  <2>1. PICK k \in unread[s] :
           /\ unread' = [unread EXCEPT ![s] = unread[s] \ {k}]
           /\ IF num[k] > max[s] THEN max' = [max EXCEPT ![s] = num[k]]
                                 ELSE max' = max
    BY <1>5, SMTT("r30") DEF p2
  <2>2. pc' = [pc EXCEPT ![s] = "p2"]
    BY <1>5, SMTT("r30") DEF p2
  <2>3. /\ k \in P
        /\ max' \in [P -> Nat]
        /\ \A x \in P : x # s => max'[x] = max[x]
        /\ max'[s] >= max[s]
        /\ max'[s] >= num[k]
    BY <1>1, <2>1, SMTT("r30") DEF BkTypeOK
  <2>4. BkTypeOK'
    BY <1>1, <1>4, <2>1, <2>2, <2>3, SMTT("r30") DEF BkTypeOK, BkStates
  <2>5. ASSUME NEW i \in P PROVE BkProcInv(i)'
    <3>1. BkProcInv(i)
      BY <1>2, SMTT("r30")
    <3>2. QED
      BY <1>1, <1>4, <2>1, <2>2, <2>3, <3>1, SMTT("r30") DEF BkTypeOK, BkProcInv
  <2>6. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
    <3>1. BkPairInv(i, j)
      BY <2>6, <1>3, SMTT("r30")
    <3>2. QED
      BY <2>6, <1>1, <1>4, <2>1, <2>2, <2>3, <3>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>7. QED
    BY <2>4, <2>5, <2>6, SMTT("r30") DEF BkInv
<1>6. CASE unread[s] = {}
  <2>1. /\ pc' = [pc EXCEPT ![s] = "p3"]
        /\ UNCHANGED << unread, max >>
    BY <1>6, SMTT("r30") DEF p2
  <2>2. BkTypeOK'
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkStates
  <2>3. ASSUME NEW i \in P PROVE BkProcInv(i)'
    <3>1. BkProcInv(i)
      BY <1>2, SMTT("r30")
    <3>2. QED
      BY <1>1, <1>4, <1>6, <2>1, <3>1, SMTT("r30") DEF BkTypeOK, BkProcInv
  <2>4. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
    <3>1. BkPairInv(i, j)
      BY <2>4, <1>3, SMTT("r30")
    <3>2. QED
      BY <2>4, <1>1, <1>4, <1>6, <2>1, <3>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>5. QED
    BY <2>2, <2>3, <2>4, SMTT("r30") DEF BkInv
<1>7. QED
  BY <1>5, <1>6, SMTT("r30")

LEMMA BkP3Lem ==
  ASSUME BkInv, NEW s \in P, p3(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p3"
      /\ UNCHANGED << flag, unread, max, nxt >>
  BY SMTT("r30") DEF p3
<1>5. PICK v \in Nat :
         /\ num' = [num EXCEPT ![s] = v]
         /\ \/ pc' = [pc EXCEPT ![s] = "p3"]
            \/ pc' = [pc EXCEPT ![s] = "p4"] /\ v > max[s]
  <2>1. PICK rep \in BOOLEAN, k \in Nat :
           IF rep THEN /\ num' = [num EXCEPT ![s] = k]
                       /\ pc' = [pc EXCEPT ![s] = "p3"]
                  ELSE /\ \E w \in {x \in Nat : x > max[s]} :
                            num' = [num EXCEPT ![s] = w]
                       /\ pc' = [pc EXCEPT ![s] = "p4"]
    BY SMTT("r30") DEF p3
  <2>2. CASE rep
    BY <2>1, <2>2, SMTT("r30")
  <2>3. CASE ~rep
    <3>1. PICK w \in {x \in Nat : x > max[s]} : num' = [num EXCEPT ![s] = w]
      BY <2>1, <2>3, SMTT("r30")
    <3>2. QED
      BY <2>1, <2>3, <3>1, SMTT("r30")
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30")
<1>6. BkTypeOK'
  BY <1>1, <1>4, <1>5, SMTT("r30") DEF BkTypeOK, BkStates
<1>7. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <1>5, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>8. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. BkPairInv(i, j)
    BY <1>8, <1>3, SMTT("r30")
  <2>2. QED
    BY <1>8, <1>1, <1>4, <1>5, <2>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
<1>9. QED
  BY <1>6, <1>7, <1>8, SMTT("r30") DEF BkInv

LEMMA BkP4Lem ==
  ASSUME BkInv, NEW s \in P, p4(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p4"
      /\ unread' = [unread EXCEPT ![s] = P \ {s}]
      /\ \/ flag' = [flag EXCEPT ![s] = ~ flag[s]] /\ pc' = [pc EXCEPT ![s] = "p4"]
         \/ flag' = [flag EXCEPT ![s] = FALSE] /\ pc' = [pc EXCEPT ![s] = "p5"]
      /\ UNCHANGED << num, max, nxt >>
  BY SMTT("r30") DEF p4
<1>5. BkTypeOK'
  BY <1>1, <1>4, SMTT("r30") DEF BkTypeOK, BkStates
<1>6. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>7. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. BkPairInv(i, j)
    BY <1>7, <1>3, SMTT("r30")
  <2>2. QED
    BY <1>7, <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
<1>8. QED
  BY <1>5, <1>6, <1>7, SMTT("r30") DEF BkInv

LEMMA BkP5Lem ==
  ASSUME BkInv, NEW s \in P, p5(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p5"
      /\ UNCHANGED << num, flag, unread, max >>
  BY SMTT("r30") DEF p5
<1>0. BkProcInv(s)
  BY <1>2, SMTT("r30")
<1>5. CASE unread[s] # {}
  <2>1. PICK k \in unread[s] : nxt' = [nxt EXCEPT ![s] = k]
    BY <1>5, SMTT("r30") DEF p5
  <2>2. /\ pc' = [pc EXCEPT ![s] = "p6"]
        /\ ~ flag[nxt'[s]]
    BY <1>5, SMTT("r30") DEF p5
  <2>3. /\ k \in P
        /\ k # s
        /\ nxt'[s] = k
        /\ ~ flag[k]
    BY <1>0, <1>1, <1>4, <2>1, <2>2, SMTT("r30") DEF BkTypeOK, BkProcInv
  <2>4. BkProcInv(k)
    BY <1>2, <2>3, SMTT("r30")
  <2>5. BkTypeOK'
    BY <1>1, <1>4, <2>1, <2>2, <2>3, SMTT("r30") DEF BkTypeOK, BkStates
  <2>6. ASSUME NEW i \in P PROVE BkProcInv(i)'
    <3>1. BkProcInv(i)
      BY <1>2, SMTT("r30")
    <3>2. QED
      BY <1>0, <1>1, <1>4, <2>1, <2>2, <2>3, <2>4, <3>1, SMTT("r30") DEF BkTypeOK, BkProcInv
  <2>7. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
    <3>1. BkPairInv(i, j)
      BY <2>7, <1>3, SMTT("r30")
    <3>2. QED
      BY <2>7, <1>1, <1>4, <2>1, <2>2, <2>3, <3>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>8. QED
    BY <2>5, <2>6, <2>7, SMTT("r30") DEF BkInv
<1>6. CASE unread[s] = {}
  <2>1. /\ pc' = [pc EXCEPT ![s] = "cs"]
        /\ nxt' = nxt
    BY <1>6, SMTT("r30") DEF p5
  <2>2. BkTypeOK'
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkStates
  <2>3. ASSUME NEW i \in P PROVE BkProcInv(i)'
    <3>1. BkProcInv(i)
      BY <1>2, SMTT("r30")
    <3>2. QED
      BY <1>0, <1>1, <1>4, <1>6, <2>1, <3>1, SMTT("r30") DEF BkTypeOK, BkProcInv
  <2>4. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
    <3>1. BkPairInv(i, j)
      BY <2>4, <1>3, SMTT("r30")
    <3>2. QED
      BY <2>4, <1>1, <1>4, <1>6, <2>1, <3>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>5. QED
    BY <2>2, <2>3, <2>4, SMTT("r30") DEF BkInv
<1>7. QED
  BY <1>5, <1>6, SMTT("r30")

LEMMA BkP6Lem ==
  ASSUME BkInv, NEW s \in P, p6(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p6"
      /\ num[nxt[s]] = 0 \/ LL(s, nxt[s])
      /\ unread' = [unread EXCEPT ![s] = unread[s] \ {nxt[s]}]
      /\ pc' = [pc EXCEPT ![s] = "p5"]
      /\ UNCHANGED << num, flag, max, nxt >>
  BY SMTT("r30") DEF p6
<1>5. BkTypeOK'
  BY <1>1, <1>4, SMTT("r30") DEF BkTypeOK, BkStates
<1>6. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>7. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. /\ BkPairInv(i, j)
        /\ BkPairInv(j, i)
    BY <1>7, <1>3, SMTT("r30")
  <2>2. BkProcInv(i) /\ BkProcInv(j)
    BY <1>7, <1>2, SMTT("r30")
  <2>3. CASE i = s /\ j = nxt[s]
    <3>1. /\ j # s
          /\ num[s] > 0
          /\ pc[j] = "p2" => (s \in unread[j] \/ max[j] >= num[s])
          /\ pc[j] = "p3" => max[j] >= num[s]
          /\ pc[j] \in {"p4", "p5", "p6", "cs"} => num[j] > 0
      BY <1>4, <2>2, <2>3, SMTT("r30") DEF BkProcInv
    <3>2. pc[j] \in {"p4", "p5", "p6", "cs"} => LL(s, j)
      BY <1>4, <2>3, <3>1, SMTT("r30")
    <3>3. (pc[j] = "cs" \/ (pc[j] \in {"p5", "p6"} /\ s \notin unread[j])) => LL(j, s)
      BY <1>4, <2>1, <2>3, SMTT("r30") DEF BkPairInv, BkBefore
    <3>4. ~(LL(s, j) /\ LL(j, s))
      BY <1>1, <3>1, SMTT("r30") DEF LL, BkTypeOK, P
    <3>5. BkBefore(s, j)
      BY <1>1, <3>1, <3>2, <3>3, <3>4, SMTT("r30") DEF BkBefore, BkTypeOK, BkStates
    <3>6. QED
      BY <1>1, <1>4, <2>3, <3>1, <3>5, SMTT("r30") DEF BkPairInv, BkBefore, LL, BkTypeOK
  <2>4. CASE i = s /\ j # nxt[s]
    BY <1>7, <1>1, <1>4, <2>1, <2>4, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>5. CASE i # s /\ j = s
    <3>1. SUFFICES ASSUME pc[i] = "cs" \/ (pc[i] \in {"p5", "p6"} /\ s \notin unread[i])
                   PROVE  BkBefore(i, s)'
      BY <1>1, <1>4, <2>5, SMTT("r30") DEF BkPairInv, BkTypeOK
    <3>2. LL(i, s) /\ i \in unread[s]
      BY <1>4, <2>1, <2>5, <3>1, SMTT("r30") DEF BkPairInv, BkBefore
    <3>3. num[i] > 0
      BY <2>2, <3>1, SMTT("r30") DEF BkProcInv
    <3>4. i # nxt[s]
      <4>1. SUFFICES ASSUME i = nxt[s] PROVE FALSE
        BY SMTT("r30")
      <4>2. LL(s, i)
        BY <1>4, <3>3, <4>1, SMTT("r30")
      <4>3. QED
        BY <1>1, <2>5, <3>2, <4>2, <1>7, SMTT("r30") DEF LL, BkTypeOK, P
    <3>5. QED
      BY <1>1, <1>4, <2>5, <3>2, <3>4, SMTT("r30") DEF BkBefore, LL, BkTypeOK
  <2>6. CASE i # s /\ j # s
    BY <1>7, <1>1, <1>4, <2>1, <2>6, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
  <2>7. QED
    BY <2>3, <2>4, <2>5, <2>6, SMTT("r30")
<1>8. QED
  BY <1>5, <1>6, <1>7, SMTT("r30") DEF BkInv

LEMMA BkCsLem ==
  ASSUME BkInv, NEW s \in P, cs(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "cs"
      /\ pc' = [pc EXCEPT ![s] = "p7"]
      /\ UNCHANGED << num, flag, unread, max, nxt >>
  BY SMTT("r30") DEF cs
<1>5. BkTypeOK'
  BY <1>1, <1>4, SMTT("r30") DEF BkTypeOK, BkStates
<1>6. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>7. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. BkPairInv(i, j)
    BY <1>7, <1>3, SMTT("r30")
  <2>2. QED
    BY <1>7, <1>1, <1>4, <2>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
<1>8. QED
  BY <1>5, <1>6, <1>7, SMTT("r30") DEF BkInv

LEMMA BkP7Lem ==
  ASSUME BkInv, NEW s \in P, p7(s)
  PROVE  BkInv'
<1>1. BkTypeOK
  BY SMTT("r30") DEF BkInv
<1>2. \A i \in P : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>3. \A i \in P : \A j \in P : i # j => BkPairInv(i, j)
  BY SMTT("r30") DEF BkInv
<1>4. /\ pc[s] = "p7"
      /\ UNCHANGED << flag, unread, max, nxt >>
  BY SMTT("r30") DEF p7
<1>5. PICK v \in Nat :
         /\ num' = [num EXCEPT ![s] = v]
         /\ \/ pc' = [pc EXCEPT ![s] = "p7"]
            \/ pc' = [pc EXCEPT ![s] = "p1"]
  <2>1. PICK rep \in BOOLEAN, k \in Nat :
           IF rep THEN /\ num' = [num EXCEPT ![s] = k]
                       /\ pc' = [pc EXCEPT ![s] = "p7"]
                  ELSE /\ num' = [num EXCEPT ![s] = 0]
                       /\ pc' = [pc EXCEPT ![s] = "p1"]
    BY SMTT("r30") DEF p7
  <2>2. CASE rep
    BY <2>1, <2>2, SMTT("r30")
  <2>3. CASE ~rep
    BY <2>1, <2>3, SMTT("r30")
  <2>4. QED
    BY <2>2, <2>3, SMTT("r30")
<1>6. BkTypeOK'
  BY <1>1, <1>4, <1>5, SMTT("r30") DEF BkTypeOK, BkStates
<1>7. ASSUME NEW i \in P PROVE BkProcInv(i)'
  <2>1. BkProcInv(i)
    BY <1>2, SMTT("r30")
  <2>2. QED
    BY <1>1, <1>4, <1>5, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv
<1>8. ASSUME NEW i \in P, NEW j \in P, i # j PROVE BkPairInv(i, j)'
  <2>1. BkPairInv(i, j)
    BY <1>8, <1>3, SMTT("r30")
  <2>2. QED
    BY <1>8, <1>1, <1>4, <1>5, <2>1, SMTT("r30") DEF BkTypeOK, BkPairInv, BkBefore, LL
<1>9. QED
  BY <1>6, <1>7, <1>8, SMTT("r30") DEF BkInv

LEMMA BkStutterLem ==
  ASSUME BkInv, UNCHANGED vars
  PROVE  BkInv'
<1>1. /\ num' = num
      /\ flag' = flag
      /\ pc' = pc
      /\ unread' = unread
      /\ max' = max
      /\ nxt' = nxt
  BY SMTT("r30") DEF vars
<1>2. QED
  BY <1>1, SMTT("r30") DEF BkInv, BkTypeOK, BkProcInv, BkPairInv, BkBefore, LL

LEMMA BkStepLem == BkInv /\ [Next]_vars => BkInv'
<1> SUFFICES ASSUME BkInv, [Next]_vars PROVE BkInv'
  BY SMTT("r30")
<1>1. CASE Next
  <2>1. PICK s \in P : p(s)
    BY <1>1, SMTT("r30") DEF Next
  <2>2. CASE p1(s)
    BY <2>2, BkP1Lem, SMTT("r30")
  <2>3. CASE p2(s)
    BY <2>3, BkP2Lem, SMTT("r30")
  <2>4. CASE p3(s)
    BY <2>4, BkP3Lem, SMTT("r30")
  <2>5. CASE p4(s)
    BY <2>5, BkP4Lem, SMTT("r30")
  <2>6. CASE p5(s)
    BY <2>6, BkP5Lem, SMTT("r30")
  <2>7. CASE p6(s)
    BY <2>7, BkP6Lem, SMTT("r30")
  <2>8. CASE cs(s)
    BY <2>8, BkCsLem, SMTT("r30")
  <2>9. CASE p7(s)
    BY <2>9, BkP7Lem, SMTT("r30")
  <2>10. QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, SMTT("r30") DEF p
<1>2. CASE UNCHANGED vars
  BY <1>2, BkStutterLem, SMTT("r30")
<1>3. QED
  BY <1>1, <1>2, SMTT("r30")
\* END AGENT HELPERS

THEOREM Spec => []MutualExclusion
\* BEGIN AGENT PROOF Bakery/Bakery_MutualExclusion.tla
<1>1. Init => BkInv
  BY BkInitLem, SMTT("r30")
<1>2. BkInv /\ [Next]_vars => BkInv'
  BY BkStepLem, SMTT("r30")
<1>3. BkInv => MutualExclusion
  BY BkMutexLem, SMTT("r30")
<1>4. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF Bakery/Bakery_MutualExclusion.tla
====
