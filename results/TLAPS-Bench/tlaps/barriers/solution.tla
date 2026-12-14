---- MODULE Barriers ----
EXTENDS BarriersDefs

\* BEGIN AGENT HELPERS
BRH_CSLabels == {"a2", "a3", "a4", "a5", "a8", "a9", "a10", "a11"}

BRH_LockInv ==
  /\ lock = 1 => \A q \in ProcSet : pc[q] \notin BRH_CSLabels
  /\ \A p, q \in ProcSet : (pc[p] \in BRH_CSLabels /\ pc[q] \in BRH_CSLabels) => p = q

BRH_IndInv == TypeOK /\ Inv /\ BRH_LockInv /\ FlushInv

LEMMA BRH_SubsetFin ==
  ASSUME NEW S \in SUBSET ProcSet
  PROVE  /\ IsFiniteSet(S)
         /\ Cardinality(S) \in 0..N
         /\ Cardinality(S) = N => S = ProcSet
         /\ Cardinality(S) = 0 => S = {}
<1>1. IsFiniteSet(ProcSet) /\ Cardinality(ProcSet) = N
  BY N_Assumption, FS_Interval, SMTT("r30") DEF ProcSet
<1>2. IsFiniteSet(S) /\ Cardinality(S) <= N /\ (N = Cardinality(S) => ProcSet = S)
  BY <1>1, FS_Subset, SMTT("r30")
<1>3. Cardinality(S) \in Nat
  BY <1>2, FS_CardinalityType, SMTT("r30")
<1>4. Cardinality(S) = 0 => S = {}
  BY <1>2, FS_EmptySet, SMTT("r30")
<1> QED BY <1>2, <1>3, <1>4, SMTT("r30")

LEMMA BRH_ProcSetCard == Cardinality(ProcSet) = N
BY N_Assumption, FS_Interval, SMTT("r30") DEF ProcSet

LEMMA BRH_CardAdd ==
  ASSUME NEW S \in SUBSET ProcSet, NEW x \in ProcSet, x \notin S
  PROVE  Cardinality(S \cup {x}) = Cardinality(S) + 1
BY BRH_SubsetFin, FS_AddElement, SMTT("r30")

LEMMA BRH_CardRem ==
  ASSUME NEW S \in SUBSET ProcSet, NEW x \in S
  PROVE  Cardinality(S \ {x}) = Cardinality(S) - 1
BY BRH_SubsetFin, FS_RemoveElement, SMTT("r30")

LEMMA BRH_CardPos ==
  ASSUME NEW S \in SUBSET ProcSet, Cardinality(S) > 0
  PROVE  \E x \in S : TRUE
<1>1. Cardinality({}) = 0 BY FS_EmptySet, SMTT("r30")
<1>2. S # {} BY <1>1, SMTT("r30")
<1> QED BY <1>2, SMTT("r30")

LEMMA BRH_CardPos2 ==
  ASSUME NEW S \in SUBSET ProcSet, NEW x \in S
  PROVE  Cardinality(S) > 0
<1>1. Cardinality(S) \in 0..N /\ (Cardinality(S) = 0 => S = {}) BY BRH_SubsetFin, SMTT("r30")
<1> QED BY <1>1, SMTT("r30")

LEMMA BRH_SetsSub ==
  /\ ProcsInRdv \in SUBSET ProcSet
  /\ ProcsInB1 \in SUBSET ProcSet
  /\ ProcsInB2 \in SUBSET ProcSet
  /\ ProcsInRdv' \in SUBSET ProcSet
  /\ ProcsInB1' \in SUBSET ProcSet
  /\ ProcsInB2' \in SUBSET ProcSet
BY SMTT("r30") DEF ProcsInRdv, ProcsInB1, ProcsInB2

LEMMA BRH_CardsNat ==
  /\ Cardinality(ProcsInRdv) \in 0..N
  /\ Cardinality(ProcsInB1) \in 0..N
  /\ Cardinality(ProcsInB2) \in 0..N
  /\ Cardinality(ProcsInRdv') \in 0..N
  /\ Cardinality(ProcsInB1') \in 0..N
  /\ Cardinality(ProcsInB2') \in 0..N
<1>1. Cardinality(ProcsInRdv) \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1>2. Cardinality(ProcsInB1) \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1>3. Cardinality(ProcsInB2) \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1>4. Cardinality(ProcsInRdv') \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1>5. Cardinality(ProcsInB1') \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1>6. Cardinality(ProcsInB2') \in 0..N BY BRH_SetsSub, BRH_SubsetFin, SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, SMTT("r30")

LEMMA BRH_Init == Init => BRH_IndInv
<1> SUFFICES ASSUME Init PROVE BRH_IndInv BY SMTT("r30")
<1> USE N_Assumption
<1>1. ProcsInRdv = {} /\ ProcsInB2 = {} /\ ProcsInB1 = ProcSet
  BY SMTT("r30") DEF Init, ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
<1>2. Cardinality({}) = 0 BY FS_EmptySet, SMTT("r30")
<1>3. Cardinality(ProcSet) = N BY BRH_ProcSetCard, SMTT("r30")
<1>4. TypeOK BY SMTT("r30") DEF Init, TypeOK
<1>5. Inv BY <1>1, <1>2, <1>3, SMTT("r30") DEF Init, Inv
<1>6. BRH_LockInv BY SMTT("r30") DEF Init, BRH_LockInv, BRH_CSLabels
<1>7. FlushInv BY SMTT("r30") DEF Init, FlushInv
<1> QED BY <1>4, <1>5, <1>6, <1>7, SMTT("r30") DEF BRH_IndInv

LEMMA BRH_Next == BRH_IndInv /\ [Next]_vars => BRH_IndInv'
<1> SUFFICES ASSUME TypeOK, Inv, BRH_LockInv, FlushInv, [Next]_vars
             PROVE  BRH_IndInv'
  BY SMTT("r30") DEF BRH_IndInv
<1> USE N_Assumption, BRH_SetsSub, BRH_CardsNat
<1>1. ASSUME NEW self \in ProcSet, a0(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a0"
        /\ pc'[self] = "a1"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ UNCHANGED << lock, gate_1, gate_2, rdv >>
    BY <1>1, SMTT("r30") DEF a0, TypeOK
  <2>2. TypeOK' BY <1>1, SMTT("r30") DEF a0, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>4. Inv' BY <2>1, <2>3, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>2. ASSUME NEW self \in ProcSet, a1(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a1"
        /\ pc'[self] = "a2"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ lock = 1
        /\ lock' = 0
        /\ UNCHANGED << gate_1, gate_2, rdv >>
    BY <1>2, SMTT("r30") DEF a1, TypeOK
  <2>2. TypeOK' BY <1>2, SMTT("r30") DEF a1, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>4. Inv' BY <2>1, <2>3, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>3. ASSUME NEW self \in ProcSet, a2(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a2"
        /\ pc'[self] = "a3"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ rdv' = rdv + 1
        /\ UNCHANGED << lock, gate_1, gate_2 >>
    BY <1>3, SMTT("r30") DEF a2, TypeOK
  <2>2. TypeOK' BY <1>3, SMTT("r30") DEF a2, TypeOK
  <2>3. ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>7. ProcsInRdv' = ProcsInRdv \cup {self} /\ self \notin ProcsInRdv
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection
  <2>8. Cardinality(ProcsInRdv') = Cardinality(ProcsInRdv) + 1
    BY <2>7, BRH_CardAdd, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>8, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>4. ASSUME NEW self \in ProcSet, a3(self) PROVE BRH_IndInv'
  <2>0. /\ pc[self] = "a3"
        /\ UNCHANGED << lock, gate_1, gate_2, rdv >>
    BY <1>4, SMTT("r30") DEF a3
  <2>2. TypeOK' BY <1>4, SMTT("r30") DEF a3, TypeOK
  <2>a. CASE rdv = N
    <3>1. /\ pc'[self] = "a4"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
      BY <1>4, <2>a, SMTT("r30") DEF a3, TypeOK
    <3>2. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
      BY <2>0, <3>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
    <3>3. ProcsInRdv = ProcSet
      BY <2>a, BRH_SubsetFin, SMTT("r30") DEF Inv
    <3>4. \A q \in ProcSet : q # self => pc[q] = "a6"
      <4> SUFFICES ASSUME NEW q \in ProcSet, q # self PROVE pc[q] = "a6"
        BY SMTT("r30")
      <4>1. pc[q] \in {"a3", "a4", "a5", "a6", "a7", "a8"}
        BY <3>3, SMTT("r30") DEF ProcsInRdv, rdvsection
      <4>2. pc[q] \notin BRH_CSLabels
        BY <2>0, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
      <4>3. pc[q] \notin {"a7", "a8", "a9", "a10"}
        BY <2>0, SMTT("r30") DEF Inv
      <4> QED BY <4>1, <4>2, <4>3, SMTT("r30") DEF BRH_CSLabels
    <3>5. Inv' BY <2>0, <3>1, <3>2, <3>4, <2>a, SMTT("r30") DEF Inv
    <3>6. BRH_LockInv' BY <2>0, <3>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
    <3>7. FlushInv' BY <2>0, <3>2, SMTT("r30") DEF FlushInv
    <3> QED BY <2>2, <3>5, <3>6, <3>7, SMTT("r30") DEF BRH_IndInv
  <2>b. CASE rdv # N
    <3>1. /\ pc'[self] = "a5"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
      BY <1>4, <2>b, SMTT("r30") DEF a3, TypeOK
    <3>2. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
      BY <2>0, <3>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
    <3>5. Inv' BY <2>0, <3>1, <3>2, SMTT("r30") DEF Inv
    <3>6. BRH_LockInv' BY <2>0, <3>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
    <3>7. FlushInv' BY <2>0, <3>2, SMTT("r30") DEF FlushInv
    <3> QED BY <2>2, <3>5, <3>6, <3>7, SMTT("r30") DEF BRH_IndInv
  <2> QED BY <2>a, <2>b, SMTT("r30")
<1>5. ASSUME NEW self \in ProcSet, a4(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a4"
        /\ pc'[self] = "a5"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ gate_1' = gate_1 + N
        /\ UNCHANGED << lock, gate_2, rdv >>
    BY <1>5, SMTT("r30") DEF a4, TypeOK
  <2>2. TypeOK' BY <1>5, SMTT("r30") DEF a4, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>7. /\ gate_1 = 0
        /\ \A q \in ProcSet : q # self => pc[q] = "a6"
    BY <2>1, SMTT("r30") DEF Inv
  <2>8. gate_2 = 0
    BY <2>1, <2>7, SMTT("r30") DEF Inv
  <2>9. ProcsInB1 = ProcSet
    BY <2>1, <2>7, SMTT("r30") DEF ProcsInB1, barrier1
  <2>10. Cardinality(ProcsInB1') = N
    BY <2>3, <2>9, BRH_ProcSetCard, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>7, <2>8, <2>10, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, <2>7, <2>8, <2>10, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>6. ASSUME NEW self \in ProcSet, a5(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a5"
        /\ pc'[self] = "a6"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ lock' = 1
        /\ UNCHANGED << gate_1, gate_2, rdv >>
    BY <1>6, SMTT("r30") DEF a5, TypeOK
  <2>2. TypeOK' BY <1>6, SMTT("r30") DEF a5, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>4. Inv' BY <2>1, <2>3, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>7. ASSUME NEW self \in ProcSet, a6(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a6"
        /\ pc'[self] = "a7"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ gate_1 > 0
        /\ gate_1' = gate_1 - 1
        /\ UNCHANGED << lock, gate_2, rdv >>
    BY <1>7, SMTT("r30") DEF a6, TypeOK
  <2>2. TypeOK' BY <1>7, SMTT("r30") DEF a6, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection
  <2>7. ProcsInB1' = ProcsInB1 \ {self} /\ self \in ProcsInB1
    BY <2>1, SMTT("r30") DEF ProcsInB1, barrier1
  <2>8. ProcsInB2' = ProcsInB2 \cup {self} /\ self \notin ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInB2, barrier2
  <2>9. Cardinality(ProcsInB1') = Cardinality(ProcsInB1) - 1
    BY <2>7, BRH_CardRem, SMTT("r30")
  <2>10. Cardinality(ProcsInB2') = Cardinality(ProcsInB2) + 1
    BY <2>8, BRH_CardAdd, SMTT("r30")
  <2>11. gate_2 = 0 /\ \A q \in ProcSet : pc[q] \notin {"a0", "a1", "a2", "a3", "a4"}
    BY <2>1, SMTT("r30") DEF Inv
  <2>12. gate_1' > 0 => \E q \in ProcSet : pc'[q] \in {"a5", "a6"}
    <3> SUFFICES ASSUME gate_1' > 0 PROVE \E q \in ProcSet : pc'[q] \in {"a5", "a6"}
      BY SMTT("r30")
    <3>1. Cardinality(ProcsInB1') > 0 BY <2>1, <2>9, SMTT("r30") DEF Inv, TypeOK
    <3>2. PICK q \in ProcsInB1' : TRUE BY <3>1, BRH_CardPos, SMTT("r30")
    <3>3. q \in ProcSet /\ q # self /\ pc'[q] \in {"a0", "a1", "a2", "a3", "a4", "a5", "a6"}
      BY <3>2, <2>1, SMTT("r30") DEF ProcsInB1, barrier1
    <3> QED BY <3>3, <2>1, <2>11, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>9, <2>10, <2>11, <2>12, SMTT("r30") DEF Inv, TypeOK
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>9, <2>11, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>8. ASSUME NEW self \in ProcSet, a7(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a7"
        /\ pc'[self] = "a8"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ lock = 1
        /\ lock' = 0
        /\ UNCHANGED << gate_1, gate_2, rdv >>
    BY <1>8, SMTT("r30") DEF a7, TypeOK
  <2>2. TypeOK' BY <1>8, SMTT("r30") DEF a7, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>4. Inv' BY <2>1, <2>3, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>9. ASSUME NEW self \in ProcSet, a8(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a8"
        /\ pc'[self] = "a9"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ rdv' = rdv - 1
        /\ UNCHANGED << lock, gate_1, gate_2 >>
    BY <1>9, SMTT("r30") DEF a8, TypeOK
  <2>2. TypeOK' BY <1>9, SMTT("r30") DEF a8, TypeOK
  <2>3. ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>7. ProcsInRdv' = ProcsInRdv \ {self} /\ self \in ProcsInRdv
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection
  <2>8. Cardinality(ProcsInRdv') = Cardinality(ProcsInRdv) - 1
    BY <2>7, BRH_CardRem, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>8, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>10. ASSUME NEW self \in ProcSet, a9(self) PROVE BRH_IndInv'
  <2>0. /\ pc[self] = "a9"
        /\ UNCHANGED << lock, gate_1, gate_2, rdv >>
    BY <1>10, SMTT("r30") DEF a9
  <2>2. TypeOK' BY <1>10, SMTT("r30") DEF a9, TypeOK
  <2>a. CASE rdv = 0
    <3>1. /\ pc'[self] = "a10"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
      BY <1>10, <2>a, SMTT("r30") DEF a9, TypeOK
    <3>2. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
      BY <2>0, <3>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
    <3>3. ProcsInRdv = {}
      BY <2>a, BRH_SubsetFin, SMTT("r30") DEF Inv
    <3>4. \A q \in ProcSet : q # self => pc[q] = "a12"
      <4> SUFFICES ASSUME NEW q \in ProcSet, q # self PROVE pc[q] = "a12"
        BY SMTT("r30")
      <4>1. pc[q] \notin {"a3", "a4", "a5", "a6", "a7", "a8"}
        BY <3>3, SMTT("r30") DEF ProcsInRdv, rdvsection
      <4>2. pc[q] \notin BRH_CSLabels
        BY <2>0, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
      <4>3. pc[q] \notin {"a0", "a1", "a2", "a3", "a4"}
        BY <2>0, SMTT("r30") DEF Inv
      <4> QED BY <4>1, <4>2, <4>3, SMTT("r30") DEF BRH_CSLabels, TypeOK
    <3>5. Inv' BY <2>0, <3>1, <3>2, <3>4, <2>a, SMTT("r30") DEF Inv
    <3>6. BRH_LockInv' BY <2>0, <3>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
    <3>7. FlushInv' BY <2>0, <3>2, SMTT("r30") DEF FlushInv
    <3> QED BY <2>2, <3>5, <3>6, <3>7, SMTT("r30") DEF BRH_IndInv
  <2>b. CASE rdv # 0
    <3>1. /\ pc'[self] = "a11"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
      BY <1>10, <2>b, SMTT("r30") DEF a9, TypeOK
    <3>2. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
      BY <2>0, <3>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
    <3>3. gate_2 = 0
      BY <2>0, SMTT("r30") DEF Inv
    <3>5. Inv' BY <2>0, <3>1, <3>2, <3>3, SMTT("r30") DEF Inv
    <3>6. BRH_LockInv' BY <2>0, <3>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
    <3>7. FlushInv' BY <2>0, <3>2, <3>3, SMTT("r30") DEF FlushInv
    <3> QED BY <2>2, <3>5, <3>6, <3>7, SMTT("r30") DEF BRH_IndInv
  <2> QED BY <2>a, <2>b, SMTT("r30")
<1>11. ASSUME NEW self \in ProcSet, a10(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a10"
        /\ pc'[self] = "a11"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ gate_2' = gate_2 + N
        /\ UNCHANGED << lock, gate_1, rdv >>
    BY <1>11, SMTT("r30") DEF a10, TypeOK
  <2>2. TypeOK' BY <1>11, SMTT("r30") DEF a10, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>7. /\ gate_2 = 0
        /\ \A q \in ProcSet : q # self => pc[q] = "a12"
    BY <2>1, SMTT("r30") DEF Inv
  <2>8. gate_1 = 0
    BY <2>1, <2>7, SMTT("r30") DEF Inv
  <2>9. ProcsInB2 = ProcSet
    BY <2>1, <2>7, SMTT("r30") DEF ProcsInB2, barrier2
  <2>10. Cardinality(ProcsInB2') = N
    BY <2>3, <2>9, BRH_ProcSetCard, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>7, <2>8, <2>10, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, <2>7, <2>8, <2>10, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>12. ASSUME NEW self \in ProcSet, a11(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a11"
        /\ pc'[self] = "a12"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ lock' = 1
        /\ UNCHANGED << gate_1, gate_2, rdv >>
    BY <1>12, SMTT("r30") DEF a11, TypeOK
  <2>2. TypeOK' BY <1>12, SMTT("r30") DEF a11, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>4. Inv' BY <2>1, <2>3, SMTT("r30") DEF Inv
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>3, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>13. ASSUME NEW self \in ProcSet, a12(self) PROVE BRH_IndInv'
  <2>1. /\ pc[self] = "a12"
        /\ pc'[self] = "a0"
        /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
        /\ gate_2 > 0
        /\ gate_2' = gate_2 - 1
        /\ UNCHANGED << lock, gate_1, rdv >>
    BY <1>13, SMTT("r30") DEF a12, TypeOK
  <2>2. TypeOK' BY <1>13, SMTT("r30") DEF a12, TypeOK
  <2>3. ProcsInRdv' = ProcsInRdv
    BY <2>1, SMTT("r30") DEF ProcsInRdv, rdvsection
  <2>7. ProcsInB2' = ProcsInB2 \ {self} /\ self \in ProcsInB2
    BY <2>1, SMTT("r30") DEF ProcsInB2, barrier2
  <2>8. ProcsInB1' = ProcsInB1 \cup {self} /\ self \notin ProcsInB1
    BY <2>1, SMTT("r30") DEF ProcsInB1, barrier1
  <2>9. Cardinality(ProcsInB2') = Cardinality(ProcsInB2) - 1
    BY <2>7, BRH_CardRem, SMTT("r30")
  <2>10. Cardinality(ProcsInB1') = Cardinality(ProcsInB1) + 1
    BY <2>8, BRH_CardAdd, SMTT("r30")
  <2>11. gate_1 = 0 /\ \A q \in ProcSet : pc[q] \notin {"a7", "a8", "a9", "a10"}
    BY <2>1, SMTT("r30") DEF Inv
  <2>12. gate_2' > 0 => \E q \in ProcSet : pc'[q] \in {"a11", "a12"}
    <3> SUFFICES ASSUME gate_2' > 0 PROVE \E q \in ProcSet : pc'[q] \in {"a11", "a12"}
      BY SMTT("r30")
    <3>1. Cardinality(ProcsInB2') > 0 BY <2>1, <2>9, SMTT("r30") DEF Inv, TypeOK
    <3>2. PICK q \in ProcsInB2' : TRUE BY <3>1, BRH_CardPos, SMTT("r30")
    <3>3. q \in ProcSet /\ q # self /\ pc'[q] \in {"a7", "a8", "a9", "a10", "a11", "a12"}
      BY <3>2, <2>1, SMTT("r30") DEF ProcsInB2, barrier2
    <3> QED BY <3>3, <2>1, <2>11, SMTT("r30")
  <2>4. Inv' BY <2>1, <2>3, <2>9, <2>10, <2>11, <2>12, SMTT("r30") DEF Inv, TypeOK
  <2>5. BRH_LockInv' BY <2>1, SMTT("r30") DEF BRH_LockInv, BRH_CSLabels
  <2>6. FlushInv' BY <2>1, <2>9, <2>11, SMTT("r30") DEF FlushInv
  <2> QED BY <2>2, <2>4, <2>5, <2>6, SMTT("r30") DEF BRH_IndInv
<1>14. CASE UNCHANGED vars
  <2>1. ProcsInRdv' = ProcsInRdv /\ ProcsInB1' = ProcsInB1 /\ ProcsInB2' = ProcsInB2
    BY <1>14, SMTT("r30") DEF vars, ProcsInRdv, rdvsection, ProcsInB1, barrier1, ProcsInB2, barrier2
  <2>2. TypeOK' BY <1>14, SMTT("r30") DEF vars, TypeOK
  <2>3. Inv' BY <1>14, <2>1, SMTT("r30") DEF vars, Inv
  <2>4. BRH_LockInv' BY <1>14, SMTT("r30") DEF vars, BRH_LockInv
  <2>5. FlushInv' BY <1>14, <2>1, SMTT("r30") DEF vars, FlushInv
  <2> QED BY <2>2, <2>3, <2>4, <2>5, SMTT("r30") DEF BRH_IndInv
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10,
           <1>11, <1>12, <1>13, <1>14, SMTT("r30") DEF Next, proc, ProcSet

LEMMA BRH_Spec == Spec => []BRH_IndInv
<1>1. Init => BRH_IndInv BY BRH_Init, SMTT("r30")
<1>2. BRH_IndInv /\ [Next]_vars => BRH_IndInv' BY BRH_Next, SMTT("r30")
<1> QED BY <1>1, <1>2, PTL DEF Spec
\* END AGENT HELPERS

THEOREM Invariant == Spec => []Inv
\* BEGIN AGENT PROOF tlaplus_examples_barriers/Barriers_Invariant.tla
<1>1. BRH_IndInv => Inv BY SMTT("r30") DEF BRH_IndInv
<1> QED BY <1>1, BRH_Spec, PTL
\* END AGENT PROOF tlaplus_examples_barriers/Barriers_Invariant.tla

THEOREM BarrierExclusion ==
    Inv => \/ ~(\E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"})
           \/ ~(\E p \in ProcSet: pc[p] \in {"a7", "a8", "a9", "a10"})
\* BEGIN AGENT PROOF tlaplus_examples_barriers/Barriers_BarrierExclusion.tla
BY SMTT("r30") DEF Inv
\* END AGENT PROOF tlaplus_examples_barriers/Barriers_BarrierExclusion.tla

THEOREM BarrierExclusion2 ==
    TypeOK /\ Inv => 
      \/ (\A p \in ProcSet: pc[p] \in 
                    {"a5", "a6", "a7", "a8", "a9", "a10", "a11", "a12"})
      \/ (\A p \in ProcSet: pc[p] \in 
                    {"a11", "a12", "a0", "a1", "a2", "a3", "a4", "a5", "a6"})
\* BEGIN AGENT PROOF tlaplus_examples_barriers/Barriers_BarrierExclusion2.tla
<1> SUFFICES ASSUME TypeOK, Inv
             PROVE  \/ (\A p \in ProcSet: pc[p] \in
                          {"a5", "a6", "a7", "a8", "a9", "a10", "a11", "a12"})
                    \/ (\A p \in ProcSet: pc[p] \in
                          {"a11", "a12", "a0", "a1", "a2", "a3", "a4", "a5", "a6"})
  BY SMTT("r30")
<1>1. CASE \E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"}
  BY <1>1, SMTT("r30") DEF TypeOK, Inv
<1>2. CASE ~\E p \in ProcSet: pc[p] \in {"a0", "a1", "a2", "a3", "a4"}
  BY <1>2, SMTT("r30") DEF TypeOK
<1> QED BY <1>1, <1>2, SMTT("r30")
\* END AGENT PROOF tlaplus_examples_barriers/Barriers_BarrierExclusion2.tla

THEOREM FlushInvariant == Spec => []FlushInv
\* BEGIN AGENT PROOF tlaplus_examples_barriers/Barriers_FlushInvariant.tla
<1>1. BRH_IndInv => FlushInv BY SMTT("r30") DEF BRH_IndInv
<1> QED BY <1>1, BRH_Spec, PTL
\* END AGENT PROOF tlaplus_examples_barriers/Barriers_FlushInvariant.tla

THEOREM Spec => B!Spec
\* BEGIN AGENT PROOF tlaplus_examples_barriers/Barriers_B_Spec.tla
<1> USE N_Assumption
<1>1. Init => B!Init
  BY SMTT("r30") DEF Init, B!Init, pc_translation, ProcSet, B!ProcSet
<1>2. BRH_IndInv /\ BRH_IndInv' /\ [Next]_vars => [B!Next]_B!vars
  <2> SUFFICES ASSUME TypeOK, Inv, FlushInv, TypeOK', [Next]_vars
               PROVE  [B!Next]_B!vars
    BY SMTT("r30") DEF BRH_IndInv
  <2> USE BRH_SetsSub, BRH_CardsNat
  <2>1. ASSUME NEW self \in ProcSet, a0(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a0"
          /\ pc'[self] = "a1"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>1, SMTT("r30") DEF a0, TypeOK
    <3>2. B!b0(self)
      BY <3>1, SMTT("r30") DEF B!b0, pc_translation, TypeOK
    <3> QED BY <3>2, SMTT("r30") DEF B!Next, B!ProcSet, ProcSet
  <2>2. ASSUME NEW self \in ProcSet, a1(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a1"
          /\ pc'[self] = "a2"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>2, SMTT("r30") DEF a1, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>3. ASSUME NEW self \in ProcSet, a2(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a2"
          /\ pc'[self] = "a3"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>3, SMTT("r30") DEF a2, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>4. ASSUME NEW self \in ProcSet, a3(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a3"
          /\ pc'[self] \in {"a4", "a5"}
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>4, SMTT("r30") DEF a3, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>5. ASSUME NEW self \in ProcSet, a4(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a4"
          /\ pc'[self] = "a5"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>5, SMTT("r30") DEF a4, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>6. ASSUME NEW self \in ProcSet, a5(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a5"
          /\ pc'[self] = "a6"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>6, SMTT("r30") DEF a5, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>7. ASSUME NEW self \in ProcSet, a6(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a6"
          /\ pc'[self] = "a7"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>7, SMTT("r30") DEF a6, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>8. ASSUME NEW self \in ProcSet, a7(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a7"
          /\ pc'[self] = "a8"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>8, SMTT("r30") DEF a7, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>9. ASSUME NEW self \in ProcSet, a8(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a8"
          /\ pc'[self] = "a9"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>9, SMTT("r30") DEF a8, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>10. ASSUME NEW self \in ProcSet, a9(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a9"
          /\ pc'[self] \in {"a10", "a11"}
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>10, SMTT("r30") DEF a9, TypeOK
    <3>2. gate_2 = 0
      BY <3>1, SMTT("r30") DEF Inv
    <3>3. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, <3>2, SMTT("r30") DEF pc_translation
    <3> QED BY <3>3, SMTT("r30") DEF B!vars
  <2>11. ASSUME NEW self \in ProcSet, a10(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a10"
          /\ pc'[self] = "a11"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2 + N
      BY <2>11, SMTT("r30") DEF a10, TypeOK
    <3>2. gate_2 = 0 /\ \A q \in ProcSet : q # self => pc[q] = "a12"
      BY <3>1, SMTT("r30") DEF Inv
    <3>3. \A q \in ProcSet : pc_translation(q) = "b1"
      BY <3>1, <3>2, SMTT("r30") DEF pc_translation
    <3>4. \A q \in ProcSet : pc_translation(q)' = "b0"
      BY <3>1, <3>2, SMTT("r30") DEF pc_translation
    <3>5. B!b1
      BY <3>3, <3>4, SMTT("r30") DEF B!b1, B!ProcSet, ProcSet
    <3> QED BY <3>5, SMTT("r30") DEF B!Next
  <2>12. ASSUME NEW self \in ProcSet, a11(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a11"
          /\ pc'[self] = "a12"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2' = gate_2
      BY <2>12, SMTT("r30") DEF a11, TypeOK
    <3>2. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, SMTT("r30") DEF pc_translation
    <3> QED BY <3>2, SMTT("r30") DEF B!vars
  <2>13. ASSUME NEW self \in ProcSet, a12(self) PROVE [B!Next]_B!vars
    <3>1. /\ pc[self] = "a12"
          /\ pc'[self] = "a0"
          /\ \A q \in ProcSet : q # self => pc'[q] = pc[q]
          /\ gate_2 > 0
          /\ gate_2' = gate_2 - 1
      BY <2>13, SMTT("r30") DEF a12, TypeOK
    <3>2. gate_2 = Cardinality(ProcsInB2)
      BY <3>1, SMTT("r30") DEF FlushInv
    <3>3. \A q \in ProcSet : (q # self /\ pc[q] \in {"a11", "a12"}) => gate_2' > 0
      <4> SUFFICES ASSUME NEW q \in ProcSet, q # self, pc[q] \in {"a11", "a12"}
                   PROVE  gate_2' > 0
        BY SMTT("r30")
      <4>1. self \in ProcsInB2 /\ q \in ProcsInB2 \ {self}
        BY <3>1, SMTT("r30") DEF ProcsInB2, barrier2
      <4>2. Cardinality(ProcsInB2 \ {self}) = Cardinality(ProcsInB2) - 1
        BY <4>1, BRH_CardRem, SMTT("r30")
      <4>3. Cardinality(ProcsInB2 \ {self}) > 0
        BY <4>1, BRH_CardPos2, SMTT("r30")
      <4> QED BY <3>1, <3>2, <4>2, <4>3, SMTT("r30")
    <3>4. \A q \in ProcSet : pc_translation(q)' = pc_translation(q)
      BY <3>1, <3>3, SMTT("r30") DEF pc_translation, TypeOK
    <3> QED BY <3>4, SMTT("r30") DEF B!vars
  <2>14. CASE UNCHANGED vars
    BY <2>14, SMTT("r30") DEF vars, B!vars, pc_translation
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10,
             <2>11, <2>12, <2>13, <2>14, SMTT("r30") DEF Next, proc, ProcSet
<1>3. QED BY <1>1, <1>2, BRH_Spec, PTL DEF Spec, B!Spec
\* END AGENT PROOF tlaplus_examples_barriers/Barriers_B_Spec.tla
====
