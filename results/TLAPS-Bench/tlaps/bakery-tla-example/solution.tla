---- MODULE Bakery ----
EXTENDS BakeryDefs

\* BEGIN AGENT HELPERS
BkTypeOK == /\ num \in [Procs -> Nat]
            /\ flag \in [Procs -> BOOLEAN]
            /\ unchecked \in [Procs -> SUBSET Procs]
            /\ max \in [Procs -> Nat]
            /\ nxt \in [Procs -> Procs]
            /\ pc \in [Procs -> {"ncs", "e1", "e2", "e3", "e4", "w1", "w2", "cs", "exit"}]

BkLt(i, j) == \/ num[i] < num[j]
              \/ /\ num[i] = num[j]
                 /\ i < j

BkBefore(i, j) == /\ num[i] > 0
                  /\ \/ pc[j] \in {"ncs", "e1", "exit"}
                     \/ /\ pc[j] = "e2"
                        /\ \/ i \in unchecked[j]
                           \/ max[j] >= num[i]
                     \/ /\ pc[j] = "e3"
                        /\ max[j] >= num[i]
                     \/ /\ pc[j] \in {"e4", "w1", "w2"}
                        /\ BkLt(i, j)
                        /\ (pc[j] \in {"w1", "w2"}) => (i \in unchecked[j])

BkI1(i) == (pc[i] \in {"ncs", "e1", "e2"}) => (num[i] = 0)
BkI2(i) == (pc[i] \in {"e4", "w1", "w2", "cs"}) => (num[i] # 0)
BkI3(i) == (pc[i] \in {"e2", "e3"}) => flag[i]
BkI4(i) == (pc[i] = "w2") => (nxt[i] # i)
BkI5(i) == (pc[i] \in {"e2", "w1", "w2"}) => (i \notin unchecked[i])
BkI6(i) == (pc[i] \in {"w1", "w2"}) =>
              \A j \in Procs : (j \notin unchecked[i] /\ j # i) => BkBefore(i, j)
BkI7(i) == (/\ pc[i] = "w2"
            /\ \/ (pc[nxt[i]] = "e2") /\ (i \notin unchecked[nxt[i]])
               \/ pc[nxt[i]] = "e3")
           => (max[nxt[i]] >= num[i])
BkI8(i) == (pc[i] = "cs") => \A j \in Procs : (j # i) => BkBefore(i, j)

BkProcInv(i) == /\ BkI1(i) /\ BkI2(i) /\ BkI3(i) /\ BkI4(i)
                /\ BkI5(i) /\ BkI6(i) /\ BkI7(i) /\ BkI8(i)

BkInv == BkTypeOK /\ \A i \in Procs : BkProcInv(i)

BkFrame(self) == \A j \in Procs : j # self =>
                    /\ pc'[j] = pc[j]
                    /\ num'[j] = num[j]
                    /\ flag'[j] = flag[j]
                    /\ unchecked'[j] = unchecked[j]
                    /\ max'[j] = max[j]
                    /\ nxt'[j] = nxt[j]

LEMMA BkStepFromParts ==
  ASSUME NEW self \in Procs,
         BkInv,
         BkTypeOK',
         BkFrame(self),
         BkProcInv(self)',
         \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)'),
         \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
  PROVE  BkInv'
<1>0. BkTypeOK /\ \A i \in Procs : BkProcInv(i)
  BY SMTT("r30") DEF BkInv
<1>1. ASSUME NEW i \in Procs, i # self PROVE BkProcInv(i)'
  <2>0. BkProcInv(i)
    BY <1>0, SMTT("r30")
  <2>1. /\ pc'[i] = pc[i]
        /\ num'[i] = num[i]
        /\ flag'[i] = flag[i]
        /\ unchecked'[i] = unchecked[i]
        /\ max'[i] = max[i]
        /\ nxt'[i] = nxt[i]
    BY <1>1, SMTT("r30") DEF BkFrame
  <2>2. ASSUME NEW j \in Procs, j # self PROVE BkBefore(i, j)' <=> BkBefore(i, j)
    <3>1. /\ pc'[j] = pc[j]
          /\ num'[j] = num[j]
          /\ unchecked'[j] = unchecked[j]
          /\ max'[j] = max[j]
      BY <2>2, SMTT("r30") DEF BkFrame
    <3> QED
      BY <2>1, <3>1, SMTT("r30") DEF BkBefore, BkLt
  <2>3. BkI1(i)' /\ BkI2(i)' /\ BkI3(i)' /\ BkI4(i)' /\ BkI5(i)'
    BY <2>0, <2>1, SMTT("r30") DEF BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5
  <2>4. BkI6(i)'
    <3> SUFFICES ASSUME pc'[i] \in {"w1", "w2"},
                        NEW j \in Procs, j \notin unchecked'[i], j # i
                 PROVE  BkBefore(i, j)'
      BY SMTT("r30") DEF BkI6
    <3>1. BkBefore(i, j)
      BY <2>0, <2>1, SMTT("r30") DEF BkProcInv, BkI6
    <3>2. CASE j = self
      BY <3>1, <3>2, <1>1, SMTT("r30")
    <3>3. CASE j # self
      BY <3>1, <3>3, <2>2, SMTT("r30")
    <3> QED
      BY <3>2, <3>3, SMTT("r30")
  <2>5. BkI7(i)'
    <3>1. CASE pc[i] = "w2" /\ nxt[i] = self
      BY <3>1, <1>1, SMTT("r30")
    <3>2. CASE pc[i] # "w2"
      BY <3>2, <2>1, SMTT("r30") DEF BkI7
    <3>3. CASE pc[i] = "w2" /\ nxt[i] # self
      <4>1. nxt[i] \in Procs
        BY <1>0, SMTT("r30") DEF BkTypeOK
      <4>2. /\ pc'[nxt[i]] = pc[nxt[i]]
            /\ unchecked'[nxt[i]] = unchecked[nxt[i]]
            /\ max'[nxt[i]] = max[nxt[i]]
        BY <4>1, <3>3, SMTT("r30") DEF BkFrame
      <4> QED
        BY <2>0, <2>1, <4>2, SMTT("r30") DEF BkProcInv, BkI7
    <3> QED
      BY <3>1, <3>2, <3>3, SMTT("r30")
  <2>6. BkI8(i)'
    <3> SUFFICES ASSUME pc'[i] = "cs",
                        NEW j \in Procs, j # i
                 PROVE  BkBefore(i, j)'
      BY SMTT("r30") DEF BkI8
    <3>1. BkBefore(i, j)
      BY <2>0, <2>1, SMTT("r30") DEF BkProcInv, BkI8
    <3>2. CASE j = self
      BY <3>1, <3>2, <1>1, SMTT("r30")
    <3>3. CASE j # self
      BY <3>1, <3>3, <2>2, SMTT("r30")
    <3> QED
      BY <3>2, <3>3, SMTT("r30")
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, SMTT("r30") DEF BkProcInv
<1>2. \A i \in Procs : BkProcInv(i)'
  BY <1>1, SMTT("r30")
<1> QED
  BY <1>2, SMTT("r30") DEF BkInv

LEMMA BkInitLemma == Init => BkInv
<1> SUFFICES ASSUME Init PROVE BkInv
  BY SMTT("r30")
<1>1. BkTypeOK
  BY N \in Nat, SMTT("r30") DEF Init, BkTypeOK, Procs, ProcSet
<1>2. ASSUME NEW i \in Procs PROVE BkProcInv(i)
  BY SMTT("r30") DEF Init, ProcSet, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF BkInv

LEMMA BkMutexLemma == BkInv => MutualExclusion
<1> SUFFICES ASSUME BkInv,
                    NEW i \in Procs, NEW j \in Procs, i # j,
                    pc[i] = "cs", pc[j] = "cs"
             PROVE  FALSE
  BY SMTT("r30") DEF MutualExclusion
<1>1. BkBefore(i, j)
  BY SMTT("r30") DEF BkInv, BkProcInv, BkI8
<1> QED
  BY <1>1, SMTT("r30") DEF BkBefore

LEMMA BkNcsStep == ASSUME BkInv, NEW self \in Procs, ncs(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "ncs"
      /\ pc' = [pc EXCEPT ![self] = "e1"]
      /\ UNCHANGED << num, flag, unchecked, max, nxt >>
  BY SMTT("r30") DEF BkInv, ncs
<1>1. BkTypeOK'
  BY <1>0, SMTT("r30") DEF BkTypeOK
<1>2. BkFrame(self)
  BY <1>0, SMTT("r30") DEF BkFrame, BkTypeOK
<1>3. BkProcInv(self)'
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
<1>4. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
<1>5. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkI7
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, BkStepFromParts, SMTT("r30")

LEMMA BkE1Step == ASSUME BkInv, NEW self \in Procs, e1(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "e1"
      /\ UNCHANGED << num, nxt >>
  BY SMTT("r30") DEF BkInv, e1
<1>1. CASE /\ flag' = [flag EXCEPT ![self] = ~ flag[self]]
           /\ pc' = [pc EXCEPT ![self] = "e1"]
           /\ UNCHANGED <<unchecked, max>>
  <2>1. BkTypeOK'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK
  <2>2. BkFrame(self)
    BY <1>0, <1>1, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>3. BkProcInv(self)'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>4. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>5. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, BkStepFromParts, SMTT("r30")
<1>2. CASE /\ flag' = [flag EXCEPT ![self] = TRUE]
           /\ unchecked' = [unchecked EXCEPT ![self] = Procs \ {self}]
           /\ max' = [max EXCEPT ![self] = 0]
           /\ pc' = [pc EXCEPT ![self] = "e2"]
  <2>1. BkTypeOK'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK
  <2>2. BkFrame(self)
    BY <1>0, <1>2, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>3. BkProcInv(self)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>4. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>5. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF e1

LEMMA BkE2Step == ASSUME BkInv, NEW self \in Procs, e2(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "e2"
      /\ UNCHANGED << num, flag, nxt >>
  BY SMTT("r30") DEF BkInv, e2
<1>1. CASE unchecked[self] # {}
  <2>0. pc' = [pc EXCEPT ![self] = "e2"]
    BY <1>1, SMTT("r30") DEF e2
  <2>1. PICK m \in unchecked[self] :
           /\ unchecked' = [unchecked EXCEPT ![self] = unchecked[self] \ {m}]
           /\ IF num[m] > max[self]
                THEN max' = [max EXCEPT ![self] = num[m]]
                ELSE max' = max
    BY <1>1, SMTT("r30") DEF e2
  <2>2. /\ m \in Procs
        /\ max' \in [Procs -> Nat]
        /\ max'[self] >= num[m]
        /\ max'[self] >= max[self]
        /\ \A j \in Procs : j # self => max'[j] = max[j]
    BY <1>0, <2>1, SMTT("r30") DEF BkTypeOK
  <2>3. BkTypeOK'
    BY <1>0, <2>0, <2>1, <2>2, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <2>0, <2>1, <2>2, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <2>0, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <2>0, <2>1, <2>2, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    <3> SUFFICES ASSUME NEW i \in Procs, i # self, pc[i] = "w2", nxt[i] = self
                 PROVE  BkI7(i)'
      BY SMTT("r30")
    <3>1. BkI7(i)
      BY SMTT("r30") DEF BkInv, BkProcInv
    <3> QED
      BY <3>1, <1>0, <2>0, <2>1, <2>2, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1>2. CASE unchecked[self] = {}
  <2>0. /\ pc' = [pc EXCEPT ![self] = "e3"]
        /\ UNCHANGED << unchecked, max >>
    BY <1>2, SMTT("r30") DEF e2
  <2>3. BkTypeOK'
    BY <1>0, <2>0, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <2>0, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    <3> SUFFICES ASSUME NEW i \in Procs, i # self, pc[i] = "w2", nxt[i] = self
                 PROVE  BkI7(i)'
      BY SMTT("r30")
    <3>1. BkI7(i)
      BY SMTT("r30") DEF BkInv, BkProcInv
    <3> QED
      BY <3>1, <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30")

LEMMA BkE3Step == ASSUME BkInv, NEW self \in Procs, e3(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "e3"
      /\ UNCHANGED << flag, unchecked, max, nxt >>
  BY SMTT("r30") DEF BkInv, e3
<1>1. CASE /\ \E k \in Nat : num' = [num EXCEPT ![self] = k]
           /\ pc' = [pc EXCEPT ![self] = "e3"]
  <2>0. PICK v \in Nat : num' = [num EXCEPT ![self] = v]
    BY <1>1, SMTT("r30")
  <2>3. BkTypeOK'
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    <3> SUFFICES ASSUME NEW i \in Procs, i # self, pc[i] = "w2", nxt[i] = self
                 PROVE  BkI7(i)'
      BY SMTT("r30")
    <3>1. BkI7(i)
      BY SMTT("r30") DEF BkInv, BkProcInv
    <3> QED
      BY <3>1, <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1>2. CASE /\ \E i \in {j \in Nat : j > max[self]} : num' = [num EXCEPT ![self] = i]
           /\ pc' = [pc EXCEPT ![self] = "e4"]
  <2>0. PICK v \in Nat : v > max[self] /\ num' = [num EXCEPT ![self] = v]
    BY <1>2, SMTT("r30")
  <2>3. BkTypeOK'
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF e3

LEMMA BkE4Step == ASSUME BkInv, NEW self \in Procs, e4(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "e4"
      /\ UNCHANGED << num, max, nxt >>
  BY SMTT("r30") DEF BkInv, e4
<1>1. CASE /\ flag' = [flag EXCEPT ![self] = ~ flag[self]]
           /\ pc' = [pc EXCEPT ![self] = "e4"]
           /\ UNCHANGED unchecked
  <2>3. BkTypeOK'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>1, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1>2. CASE /\ flag' = [flag EXCEPT ![self] = FALSE]
           /\ unchecked' = [unchecked EXCEPT ![self] = Procs \ {self}]
           /\ pc' = [pc EXCEPT ![self] = "w1"]
  <2>3. BkTypeOK'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>2, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF e4

LEMMA BkW1Step == ASSUME BkInv, NEW self \in Procs, w1(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "w1"
      /\ UNCHANGED << num, flag, unchecked, max >>
  BY SMTT("r30") DEF BkInv, w1
<1>2. CASE unchecked[self] # {}
  <2>0. PICK m \in unchecked[self] : nxt' = [nxt EXCEPT ![self] = m]
    BY <1>2, SMTT("r30") DEF w1
  <2>1. /\ ~ flag[m]
        /\ pc' = [pc EXCEPT ![self] = "w2"]
        /\ m \in Procs
        /\ m # self
    BY <1>0, <1>2, <2>0, SMTT("r30") DEF w1, BkTypeOK, BkProcInv, BkI5
  <2>2. pc[m] # "e2" /\ pc[m] # "e3"
    <3>1. BkProcInv(m)
      BY <2>1, SMTT("r30") DEF BkInv
    <3> QED
      BY <3>1, <2>1, SMTT("r30") DEF BkProcInv, BkI3
  <2>8. \A j \in Procs : j # self => (BkBefore(self, j)' <=> BkBefore(self, j))
    BY <1>0, <2>1, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>3. BkTypeOK'
    BY <1>0, <2>0, <2>1, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <2>0, <2>1, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    <3>1. BkI6(self)'
      BY <1>0, <2>8, <2>1, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI6
    <3> QED
      BY <3>1, <1>0, <2>0, <2>1, <2>2, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <2>0, <2>1, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <2>0, <2>1, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1>3. CASE unchecked[self] = {}
  <2>0. pc' = [pc EXCEPT ![self] = "cs"] /\ nxt' = nxt
    BY <1>3, SMTT("r30") DEF w1
  <2>8. \A j \in Procs : j # self => (BkBefore(self, j)' <=> BkBefore(self, j))
    BY <1>0, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>3. BkTypeOK'
    BY <1>0, <2>0, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <2>0, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    <3>1. BkI8(self)'
      BY <1>0, <2>8, <1>3, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI6, BkI8
    <3> QED
      BY <3>1, <1>0, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>3, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <2>0, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>2, <1>3, SMTT("r30")

LEMMA BkW2Step == ASSUME BkInv, NEW self \in Procs, w2(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "w2"
      /\ \/ num[nxt[self]] = 0
         \/ <<num[self], self>> \prec <<num[nxt[self]], nxt[self]>>
      /\ unchecked' = [unchecked EXCEPT ![self] = unchecked[self] \ {nxt[self]}]
      /\ pc' = [pc EXCEPT ![self] = "w1"]
      /\ UNCHANGED << num, flag, max, nxt >>
  BY SMTT("r30") DEF BkInv, w2
<1>1. PICK k \in Procs : k = nxt[self]
  BY <1>0, SMTT("r30") DEF BkTypeOK
<1>2. /\ k # self
      /\ num[self] \in Nat
      /\ num[self] > 0
      /\ self \notin unchecked[self]
      /\ (num[k] = 0 \/ BkLt(self, k))
  BY <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI2, BkI4, BkI5, BkLt, \prec
<1>3. BkProcInv(k)
  BY <1>1, SMTT("r30") DEF BkInv
<1>4. ASSUME NEW i \in Procs, BkLt(i, self), BkLt(self, i) PROVE FALSE
  BY <1>0, <1>4, N \in Nat, SMTT("r30") DEF BkTypeOK, BkLt, Procs
<1>5. BkBefore(self, k)
  <2>1. CASE pc[k] \in {"ncs", "e1", "exit"}
    BY <1>2, <2>1, SMTT("r30") DEF BkBefore
  <2>2. CASE pc[k] = "e2"
    BY <1>0, <1>1, <1>2, <2>2, SMTT("r30") DEF BkBefore, BkProcInv, BkI7
  <2>3. CASE pc[k] = "e3"
    BY <1>0, <1>1, <1>2, <2>3, SMTT("r30") DEF BkBefore, BkProcInv, BkI7
  <2>4. CASE pc[k] \in {"e4", "w1", "w2"}
    <3>1. num[k] # 0
      BY <1>3, <2>4, SMTT("r30") DEF BkProcInv, BkI2
    <3>2. BkLt(self, k)
      BY <1>2, <3>1, SMTT("r30")
    <3>3. pc[k] \in {"w1", "w2"} => self \in unchecked[k]
      <4> SUFFICES ASSUME pc[k] \in {"w1", "w2"}, self \notin unchecked[k] PROVE FALSE
        BY SMTT("r30")
      <4>1. BkBefore(k, self)
        BY <1>2, <1>3, SMTT("r30") DEF BkProcInv, BkI6
      <4>2. BkLt(k, self)
        BY <4>1, <1>0, SMTT("r30") DEF BkBefore
      <4> QED
        BY <4>2, <3>2, <1>4, SMTT("r30")
    <3> QED
      BY <1>2, <2>4, <3>2, <3>3, SMTT("r30") DEF BkBefore
  <2>5. CASE pc[k] = "cs"
    <3>1. BkBefore(k, self)
      BY <1>2, <1>3, <2>5, SMTT("r30") DEF BkProcInv, BkI8
    <3>2. BkLt(k, self)
      BY <3>1, <1>0, SMTT("r30") DEF BkBefore
    <3>3. num[k] # 0
      BY <1>3, <2>5, SMTT("r30") DEF BkProcInv, BkI2
    <3>4. BkLt(self, k)
      BY <1>2, <3>3, SMTT("r30")
    <3> QED
      BY <3>2, <3>4, <1>4, SMTT("r30")
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <1>0, <1>1, SMTT("r30") DEF BkTypeOK
<1>6. \A j \in Procs : j # self => (BkBefore(self, j)' <=> BkBefore(self, j))
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
<1>7. BkTypeOK'
  BY <1>0, SMTT("r30") DEF BkTypeOK
<1>8. BkFrame(self)
  BY <1>0, SMTT("r30") DEF BkFrame, BkTypeOK
<1>9. BkProcInv(self)'
  <2>1. BkI6(self)'
    <3> SUFFICES ASSUME NEW j \in Procs, j \notin unchecked'[self], j # self
                 PROVE  BkBefore(self, j)'
      BY <1>0, SMTT("r30") DEF BkI6
    <3>1. BkBefore(self, j)
      <4>1. CASE j = k
        BY <4>1, <1>5, SMTT("r30")
      <4>2. CASE j # k
        <5>1. j \notin unchecked[self]
          BY <4>2, <1>0, <1>1, SMTT("r30") DEF BkTypeOK
        <5> QED
          BY <5>1, <1>0, SMTT("r30") DEF BkProcInv, BkI6
      <4> QED
        BY <4>1, <4>2, SMTT("r30")
    <3> QED
      BY <3>1, <1>6, SMTT("r30")
  <2> QED
    BY <2>1, <1>0, <1>1, <1>2, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI7, BkI8
<1>10. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
  <2> SUFFICES ASSUME NEW i \in Procs, i # self, BkBefore(i, self)
               PROVE  BkBefore(i, self)'
    BY SMTT("r30")
  <2>1. num[i] > 0 /\ BkLt(i, self) /\ i \in unchecked[self]
    BY <1>0, SMTT("r30") DEF BkBefore
  <2>2. i # k
    <3> SUFFICES ASSUME i = k PROVE FALSE
      BY SMTT("r30")
    <3>1. BkLt(self, i)
      BY <1>2, <2>1, SMTT("r30")
    <3> QED
      BY <3>1, <2>1, <1>4, SMTT("r30")
  <2> QED
    BY <2>1, <2>2, <1>0, <1>1, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
<1>11. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkI7
<1> QED
  BY <1>7, <1>8, <1>9, <1>10, <1>11, BkStepFromParts, SMTT("r30")

LEMMA BkCsStep == ASSUME BkInv, NEW self \in Procs, cs(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "cs"
      /\ pc' = [pc EXCEPT ![self] = "exit"]
      /\ UNCHANGED << num, flag, unchecked, max, nxt >>
  BY SMTT("r30") DEF BkInv, cs
<1>1. BkTypeOK'
  BY <1>0, SMTT("r30") DEF BkTypeOK
<1>2. BkFrame(self)
  BY <1>0, SMTT("r30") DEF BkFrame, BkTypeOK
<1>3. BkProcInv(self)'
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
<1>4. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
<1>5. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
  BY <1>0, SMTT("r30") DEF BkTypeOK, BkI7
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, BkStepFromParts, SMTT("r30")

LEMMA BkExitStep == ASSUME BkInv, NEW self \in Procs, exit(self) PROVE BkInv'
<1>0. /\ BkTypeOK
      /\ BkProcInv(self)
      /\ pc[self] = "exit"
      /\ UNCHANGED << flag, unchecked, max, nxt >>
  BY SMTT("r30") DEF BkInv, exit
<1>1. CASE /\ \E k \in Nat : num' = [num EXCEPT ![self] = k]
           /\ pc' = [pc EXCEPT ![self] = "exit"]
  <2>0. PICK v \in Nat : num' = [num EXCEPT ![self] = v]
    BY <1>1, SMTT("r30")
  <2>3. BkTypeOK'
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>1, <2>0, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1>2. CASE /\ num' = [num EXCEPT ![self] = 0]
           /\ pc' = [pc EXCEPT ![self] = "ncs"]
  <2>3. BkTypeOK'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK
  <2>4. BkFrame(self)
    BY <1>0, <1>2, SMTT("r30") DEF BkFrame, BkTypeOK
  <2>5. BkProcInv(self)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8
  <2>6. \A i \in Procs : i # self => (BkBefore(i, self) => BkBefore(i, self)')
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkBefore, BkLt
  <2>7. \A i \in Procs : (i # self /\ pc[i] = "w2" /\ nxt[i] = self) => BkI7(i)'
    BY <1>0, <1>2, SMTT("r30") DEF BkTypeOK, BkI7
  <2> QED
    BY <2>3, <2>4, <2>5, <2>6, <2>7, BkStepFromParts, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF exit

LEMMA BkStutterStep == ASSUME BkInv, UNCHANGED vars PROVE BkInv'
<1>0. /\ num' = num
      /\ flag' = flag
      /\ pc' = pc
      /\ unchecked' = unchecked
      /\ max' = max
      /\ nxt' = nxt
  BY SMTT("r30") DEF vars
<1>1. BkTypeOK'
  BY <1>0, SMTT("r30") DEF BkInv, BkTypeOK
<1>2. ASSUME NEW i \in Procs PROVE BkProcInv(i)'
  BY <1>0, SMTT("r30") DEF BkInv, BkProcInv, BkI1, BkI2, BkI3, BkI4, BkI5, BkI6, BkI7, BkI8, BkBefore, BkLt
<1> QED
  BY <1>1, <1>2, SMTT("r30") DEF BkInv

LEMMA BkNextLemma == BkInv /\ [Next]_vars => BkInv'
<1> SUFFICES ASSUME BkInv, [Next]_vars PROVE BkInv'
  BY SMTT("r30")
<1>1. CASE Next
  <2>1. PICK self \in Procs : p(self)
    BY <1>1, SMTT("r30") DEF Next
  <2>2. CASE ncs(self)
    BY <2>2, BkNcsStep, SMTT("r30")
  <2>3. CASE e1(self)
    BY <2>3, BkE1Step, SMTT("r30")
  <2>4. CASE e2(self)
    BY <2>4, BkE2Step, SMTT("r30")
  <2>5. CASE e3(self)
    BY <2>5, BkE3Step, SMTT("r30")
  <2>6. CASE e4(self)
    BY <2>6, BkE4Step, SMTT("r30")
  <2>7. CASE w1(self)
    BY <2>7, BkW1Step, SMTT("r30")
  <2>8. CASE w2(self)
    BY <2>8, BkW2Step, SMTT("r30")
  <2>9. CASE cs(self)
    BY <2>9, BkCsStep, SMTT("r30")
  <2>10. CASE exit(self)
    BY <2>10, BkExitStep, SMTT("r30")
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, SMTT("r30") DEF p
<1>2. CASE UNCHANGED vars
  BY <1>2, BkStutterStep, SMTT("r30")
<1> QED
  BY <1>1, <1>2, SMTT("r30")
\* END AGENT HELPERS

THEOREM Spec => []MutualExclusion
\* BEGIN AGENT PROOF tlaplus_examples_Bakery-Boulangerie/Bakery_MutualExclusion.tla
BY BkInitLemma, BkNextLemma, BkMutexLemma, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_Bakery-Boulangerie/Bakery_MutualExclusion.tla
====
