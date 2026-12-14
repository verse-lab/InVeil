---- MODULE Boulanger ----
EXTENDS BoulangerDefs

\* BEGIN AGENT HELPERS
BLex(a, b, c, d) == \/ a < c
                    \/ (a = c) /\ (b < d)

BPCs == {"ncs", "e1", "e2", "e3", "e4", "w1", "w2", "cs", "exit"}

BTypeOK == /\ num \in [Procs -> Nat]
           /\ flag \in [Procs -> BOOLEAN]
           /\ unchecked \in [Procs -> SUBSET Int]
           /\ max \in [Procs -> Nat]
           /\ nxt \in [Procs -> Int]
           /\ pc \in [Procs -> BPCs]
           /\ DOMAIN previous = Procs

BBef(i, j) ==
  /\ num[i] > 0
  /\ \/ pc[j] \in {"ncs", "e1", "exit"}
     \/ /\ pc[j] = "e2"
        /\ \/ i \in unchecked[j]
           \/ BLex(num[i], i, max[j] + 1, j)
     \/ /\ pc[j] = "e3"
        /\ BLex(num[i], i, max[j] + 1, j)
     \/ /\ pc[j] \in {"e4", "w1", "w2"}
        /\ BLex(num[i], i, num[j], j)
        /\ (pc[j] \in {"w1", "w2"}) => (i \in unchecked[j])

BPInv(i) ==
  /\ (pc[i] \in {"e4", "w1", "w2", "cs"}) => (num[i] # 0)
  /\ (pc[i] \in {"e2", "e3"}) => flag[i]
  /\ (pc[i] = "w2") => (nxt[i] # i)
  /\ (pc[i] \in {"e2", "w1", "w2"}) => (i \notin unchecked[i])
  /\ (pc[i] = "e2") => (unchecked[i] \subseteq Procs)

BPair(i, j) ==
  /\ (pc[i] \in {"w1", "w2"} /\ j \notin unchecked[i]) => BBef(i, j)
  /\ (pc[i] = "cs") => BBef(i, j)
  /\ (/\ pc[i] = "w2"
      /\ nxt[i] = j
      /\ \/ (pc[j] = "e2") /\ (i \notin unchecked[j])
         \/ pc[j] = "e3")
     => (max[j] >= num[i])
  /\ (/\ pc[i] = "w2"
      /\ nxt[i] = j
      /\ previous[i] # -1
      /\ previous[i] # num[j]
      /\ pc[j] \in {"e4", "w1", "w2", "cs"})
     => BBef(i, j)

BInv == /\ BTypeOK
        /\ \A i \in Procs : BPInv(i)
        /\ \A i, j \in Procs : (i # j) => BPair(i, j)

LEMMA BProcsInt == \A x \in Procs : x \in Int /\ 1 <= x
  BY SMTT("r5") DEF Procs

LEMMA BFrame ==
  ASSUME BTypeOK, NEW self \in Procs, p(self), NEW x \in Procs, x # self
  PROVE  /\ pc'[x] = pc[x]
         /\ num'[x] = num[x]
         /\ flag'[x] = flag[x]
         /\ unchecked'[x] = unchecked[x]
         /\ max'[x] = max[x]
         /\ nxt'[x] = nxt[x]
         /\ previous'[x] = previous[x]
<1> USE DEF BTypeOK
<1>1. CASE ncs(self) BY <1>1, SMTT("r10") DEF ncs
<1>2. CASE e1(self) BY <1>2, SMTT("r10") DEF e1
<1>3. CASE e2(self) BY <1>3, SMTT("r10") DEF e2
<1>4. CASE e3(self) BY <1>4, SMTT("r10") DEF e3
<1>5. CASE e4(self) BY <1>5, SMTT("r10") DEF e4
<1>6. CASE w1(self) BY <1>6, SMTT("r10") DEF w1
<1>7. CASE w2(self) BY <1>7, SMTT("r10") DEF w2
<1>8. CASE cs(self) BY <1>8, SMTT("r10") DEF cs
<1>9. CASE exit(self) BY <1>9, SMTT("r10") DEF exit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF p

LEMMA BPairFrame ==
  ASSUME NEW i, NEW j,
         pc'[i] = pc[i], num'[i] = num[i], unchecked'[i] = unchecked[i],
         nxt'[i] = nxt[i], previous'[i] = previous[i],
         pc'[j] = pc[j], num'[j] = num[j], unchecked'[j] = unchecked[j],
         max'[j] = max[j],
         BPair(i, j)
  PROVE  BPair(i, j)'
  BY SMTT("r10") DEF BPair, BBef, BLex

LEMMA BPInvFrame ==
  ASSUME NEW i,
         pc'[i] = pc[i], num'[i] = num[i], flag'[i] = flag[i],
         unchecked'[i] = unchecked[i], nxt'[i] = nxt[i],
         BPInv(i)
  PROVE  BPInv(i)'
  BY SMTT("r10") DEF BPInv

LEMMA BTypeStep ==
  ASSUME BTypeOK, NEW self \in Procs, BPInv(self), p(self)
  PROVE  BTypeOK'
<1> USE DEF BTypeOK, BPCs
<1>1. CASE ncs(self) BY <1>1, SMTT("r10") DEF ncs
<1>2. CASE e1(self) BY <1>2, BProcsInt, SMTT("r10") DEF e1
<1>3. CASE e2(self) BY <1>3, SMTT("r10") DEF e2, BPInv
<1>4. CASE e3(self) BY <1>4, SMTT("r10") DEF e3
<1>5. CASE e4(self) BY <1>5, BProcsInt, SMTT("r10") DEF e4
<1>6. CASE w1(self) BY <1>6, SMTT("r10") DEF w1
<1>7. CASE w2(self) BY <1>7, SMTT("r10") DEF w2
<1>8. CASE cs(self) BY <1>8, SMTT("r10") DEF cs
<1>9. CASE exit(self) BY <1>9, SMTT("r10") DEF exit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF p

LEMMA BPInvSelf ==
  ASSUME BTypeOK, NEW i \in Procs, BPInv(i), p(i)
  PROVE  BPInv(i)'
<1> USE DEF BTypeOK, BPCs, BPInv
<1>1. CASE ncs(i) BY <1>1, SMTT("r10") DEF ncs
<1>2. CASE e1(i) BY <1>2, SMTT("r10") DEF e1
<1>3. CASE e2(i) BY <1>3, SMTT("r10") DEF e2
<1>4. CASE e3(i) BY <1>4, SMTT("r10") DEF e3
<1>5. CASE e4(i) BY <1>5, SMTT("r10") DEF e4
<1>6. CASE w1(i) BY <1>6, SMTT("r10") DEF w1
<1>7. CASE w2(i) BY <1>7, SMTT("r10") DEF w2
<1>8. CASE cs(i) BY <1>8, SMTT("r10") DEF cs
<1>9. CASE exit(i) BY <1>9, SMTT("r10") DEF exit
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF p

LEMMA BStepI ==
  ASSUME BTypeOK, NEW i \in Procs, NEW j \in Procs, i # j,
         BPInv(i), BPInv(j), BPair(i, j), BPair(j, i), p(i)
  PROVE  BPair(i, j)'
<1> USE DEF BTypeOK, BPCs
<1>1. CASE ncs(i) BY <1>1, SMTT("r10") DEF ncs, BPair
<1>2. CASE e1(i) BY <1>2, SMTT("r10") DEF e1, BPair
<1>3. CASE e2(i) BY <1>3, SMTT("r10") DEF e2, BPair
<1>4. CASE e3(i) BY <1>4, SMTT("r10") DEF e3, BPair
<1>5. CASE e4(i)
  <2>0. /\ pc[i] = "e4"
        /\ UNCHANGED << num, max, nxt, previous >>
    BY <1>5, SMTT("r10") DEF e4
  <2>1. CASE /\ flag' = [flag EXCEPT ![i] = ~ flag[i]]
             /\ pc' = [pc EXCEPT ![i] = "e4"]
             /\ UNCHANGED unchecked
    BY <2>0, <2>1, SMTT("r10") DEF BPair
  <2>2. CASE /\ flag' = [flag EXCEPT ![i] = FALSE]
             /\ unchecked' = [unchecked EXCEPT ![i] = IF num[i] = 1
                                                        THEN 1..(i-1)
                                                        ELSE Procs \ {i}]
             /\ pc' = [pc EXCEPT ![i] = "w1"]
    <3>1. SUFFICES ASSUME j \notin unchecked'[i]
                   PROVE  BBef(i, j)'
      BY <2>0, <2>2, SMTT("r10") DEF BPair
    <3>2. num[i] = 1 /\ i < j
      BY <2>2, <3>1, BProcsInt, SMTT("r10")
    <3>3. BBef(i, j)
      BY <2>0, <3>2, BProcsInt, SMTT("r10") DEF BBef, BLex, BPair, BPInv
    <3>. QED
      BY <2>0, <2>2, <3>3, SMTT("r10") DEF BBef, BLex
  <2>. QED BY <1>5, <2>1, <2>2, SMTT("r10") DEF e4
<1>6. CASE w1(i) BY <1>6, SMTT("r10") DEF w1, BPair, BBef, BLex, BPInv
<1>7. CASE w2(i)
  <2> DEFINE k == nxt[i]
  <2>0. /\ pc[i] = "w2"
        /\ UNCHANGED << num, flag, max, nxt >>
        /\ num[i] > 0
    BY <1>7, SMTT("r10") DEF w2, BPInv
  <2>1. CASE \/ num[k] = 0
             \/ <<num[i], i>> \prec <<num[k], k>>
             \/ /\ previous[i] # -1
                /\ num[k] # previous[i]
    <3>0. /\ unchecked' = [unchecked EXCEPT ![i] = unchecked[i] \ {k}]
          /\ pc' = [pc EXCEPT ![i] = IF unchecked'[i] = {} THEN "cs" ELSE "w1"]
          /\ UNCHANGED previous
      BY <1>7, <2>1, SMTT("r10") DEF w2
    <3>1. CASE j = k
      <4>1. BBef(i, j)
        BY <2>0, <2>1, <3>1, BProcsInt, SMTT("r20") DEF BBef, BLex, \prec, BPair, BPInv
      <4>. QED
        BY <2>0, <3>0, <4>1, SMTT("r10") DEF BPair, BBef, BLex
    <3>2. CASE j # k
      BY <2>0, <3>0, <3>2, SMTT("r10") DEF BPair, BBef, BLex
    <3>. QED BY <3>1, <3>2, SMTT("r10")
  <2>2. CASE ~ \/ num[k] = 0
               \/ <<num[i], i>> \prec <<num[k], k>>
               \/ /\ previous[i] # -1
                  /\ num[k] # previous[i]
    <3>0. /\ previous' = [previous EXCEPT ![i] = num[k]]
          /\ pc' = [pc EXCEPT ![i] = "w2"]
          /\ UNCHANGED unchecked
      BY <1>7, <2>2, SMTT("r10") DEF w2
    <3>. QED
      BY <2>0, <3>0, SMTT("r10") DEF BPair, BBef, BLex
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>8. CASE cs(i) BY <1>8, SMTT("r10") DEF cs, BPair
<1>9. CASE exit(i) BY <1>9, SMTT("r10") DEF exit, BPair
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF p

LEMMA BStepJ ==
  ASSUME BTypeOK, NEW i \in Procs, NEW j \in Procs, i # j,
         BPInv(i), BPInv(j), BPair(i, j), BPair(j, i), p(j)
  PROVE  BPair(i, j)'
<1> USE DEF BTypeOK, BPCs
<1>1. CASE ncs(j) BY <1>1, SMTT("r10") DEF ncs, BPair, BBef
<1>2. CASE e1(j) BY <1>2, SMTT("r10") DEF e1, BPair, BBef
<1>3. CASE e2(j) BY <1>3, SMTT("r20") DEF e2, BPair, BBef, BLex, BPInv
<1>4. CASE e3(j) BY <1>4, SMTT("r20") DEF e3, BPair, BBef, BLex, BPInv
<1>5. CASE e4(j) BY <1>5, BProcsInt, SMTT("r20") DEF e4, BPair, BBef, BLex
<1>6. CASE w1(j) BY <1>6, SMTT("r20") DEF w1, BPair, BBef, BLex
<1>7. CASE w2(j)
  <2> DEFINE k == nxt[j]
  <2>0. /\ pc[j] = "w2"
        /\ UNCHANGED << num, flag, max, nxt >>
    BY <1>7, SMTT("r10") DEF w2
  <2>1. CASE \/ num[k] = 0
             \/ <<num[j], j>> \prec <<num[k], k>>
             \/ /\ previous[j] # -1
                /\ num[k] # previous[j]
    <3>0. /\ unchecked' = [unchecked EXCEPT ![j] = unchecked[j] \ {k}]
          /\ pc' = [pc EXCEPT ![j] = IF unchecked'[j] = {} THEN "cs" ELSE "w1"]
          /\ UNCHANGED previous
      BY <1>7, <2>1, SMTT("r10") DEF w2
    <3>1. ASSUME pc[i] \in {"w1", "w2", "cs"}, BBef(i, j)
          PROVE  BBef(i, j)'
      <4>1. k # i
        BY <2>0, <2>1, <3>1, BProcsInt, SMTT("r20") DEF BBef, BLex, \prec, BPair, BPInv
      <4>. QED
        BY <2>0, <3>0, <3>1, <4>1, SMTT("r10") DEF BBef, BLex
    <3>. QED
      BY <2>0, <3>0, <3>1, SMTT("r10") DEF BPair
  <2>2. CASE ~ \/ num[k] = 0
               \/ <<num[j], j>> \prec <<num[k], k>>
               \/ /\ previous[j] # -1
                  /\ num[k] # previous[j]
    <3>0. /\ previous' = [previous EXCEPT ![j] = num[k]]
          /\ pc' = [pc EXCEPT ![j] = "w2"]
          /\ UNCHANGED unchecked
      BY <1>7, <2>2, SMTT("r10") DEF w2
    <3>. QED
      BY <2>0, <3>0, SMTT("r10") DEF BPair, BBef, BLex
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>8. CASE cs(j) BY <1>8, SMTT("r10") DEF cs, BPair, BBef, BPInv
<1>9. CASE exit(j) BY <1>9, SMTT("r10") DEF exit, BPair, BBef, BPInv
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r10") DEF p
\* END AGENT HELPERS

THEOREM Spec => []MutualExclusion
\* BEGIN AGENT PROOF tlaplus_examples_Bakery-Boulangerie/Boulanger_MutualExclusion.tla
<1>1. Init => BInv
  BY SMTT("r10") DEF Init, BInv, BTypeOK, BPCs, BPInv, BPair, ProcSet
<1>2. BInv /\ [Next]_vars => BInv'
  <2> SUFFICES ASSUME BInv, [Next]_vars PROVE BInv'
    BY SMTT("r10")
  <2>0. BTypeOK
    BY SMTT("r10") DEF BInv
  <2>1. CASE UNCHANGED vars
    BY <2>1, SMTT("r10") DEF vars, BInv, BTypeOK, BPCs, BPInv, BPair, BBef, BLex
  <2>2. CASE Next
    <3>1. PICK self \in Procs : p(self)
      BY <2>2, SMTT("r10") DEF Next
    <3>2. BPInv(self)
      BY SMTT("r10") DEF BInv
    <3>3. BTypeOK'
      BY <2>0, <3>1, <3>2, BTypeStep, SMTT("r10")
    <3>4. \A i \in Procs : BPInv(i)'
      <4> SUFFICES ASSUME NEW i \in Procs PROVE BPInv(i)'
        BY SMTT("r10")
      <4>1. BPInv(i)
        BY SMTT("r10") DEF BInv
      <4>2. CASE self = i
        BY <2>0, <3>1, <4>1, <4>2, BPInvSelf, SMTT("r10")
      <4>3. CASE self # i
        <5>1. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ flag'[i] = flag[i]
              /\ unchecked'[i] = unchecked[i]
              /\ max'[i] = max[i]
              /\ nxt'[i] = nxt[i]
              /\ previous'[i] = previous[i]
          BY <2>0, <3>1, <4>3, BFrame, SMTT("r10")
        <5>. QED BY <4>1, <5>1, BPInvFrame, SMTT("r10")
      <4>. QED BY <4>2, <4>3, SMTT("r10")
    <3>5. \A i, j \in Procs : (i # j) => BPair(i, j)'
      <4> SUFFICES ASSUME NEW i \in Procs, NEW j \in Procs, i # j
                   PROVE  BPair(i, j)'
        BY SMTT("r10")
      <4>1. /\ BPInv(i)
            /\ BPInv(j)
            /\ BPair(i, j)
            /\ BPair(j, i)
        BY SMTT("r10") DEF BInv
      <4>2. CASE self = i
        BY <2>0, <3>1, <4>1, <4>2, BStepI, SMTT("r10")
      <4>3. CASE self = j
        BY <2>0, <3>1, <4>1, <4>3, BStepJ, SMTT("r10")
      <4>4. CASE self # i /\ self # j
        <5>1. /\ pc'[i] = pc[i]
              /\ num'[i] = num[i]
              /\ flag'[i] = flag[i]
              /\ unchecked'[i] = unchecked[i]
              /\ max'[i] = max[i]
              /\ nxt'[i] = nxt[i]
              /\ previous'[i] = previous[i]
          BY <2>0, <3>1, <4>4, BFrame, SMTT("r10")
        <5>2. /\ pc'[j] = pc[j]
              /\ num'[j] = num[j]
              /\ flag'[j] = flag[j]
              /\ unchecked'[j] = unchecked[j]
              /\ max'[j] = max[j]
              /\ nxt'[j] = nxt[j]
              /\ previous'[j] = previous[j]
          BY <2>0, <3>1, <4>4, BFrame, SMTT("r10")
        <5>. QED BY <4>1, <5>1, <5>2, BPairFrame, SMTT("r10")
      <4>. QED BY <4>2, <4>3, <4>4, SMTT("r10")
    <3>. QED BY <3>3, <3>4, <3>5, SMTT("r10") DEF BInv
  <2>. QED BY <2>1, <2>2, SMTT("r10")
<1>3. BInv => MutualExclusion
  BY SMTT("r10") DEF BInv, MutualExclusion, BPair, BBef
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_Bakery-Boulangerie/Boulanger_MutualExclusion.tla
====
