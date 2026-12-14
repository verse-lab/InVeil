---- MODULE OpenAddressing ----
EXTENDS OpenAddressingDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS
LOCAL FST == INSTANCE FiniteSetTheorems
LOCAL FSE == INSTANCE FiniteSetsExtTheorems
LOCAL ST == INSTANCE SequenceTheorems

LEMMA OA_BrFin == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY TL!SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet
LEMMA OA_BrCard == \A S : FST!Cardinality(S) = Cardinality(S)
  BY TL!Zenon DEF FST!Cardinality, Cardinality
LEMMA OA_BrFin2 == \A S : FSE!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY TL!SMTT("r10") DEF FSE!IsFiniteSet, IsFiniteSet
LEMMA OA_BrMax == \A S : FSE!Max(S) = max(S)
  BY TL!Zenon DEF FSE!Max, max
LEMMA OA_BrMin == \A S : FSE!Min(S) = min(S)
  BY TL!Zenon DEF FSE!Min, min

LEMMA OA_TwoElems == \E a, b \in fps : a # b
<1>1. IsFiniteSet(fps) /\ Cardinality(fps) > 1 BY OAAssumption, TL!SMTT("r10")
<1>2. fps # {}
  <2>1. FST!IsFiniteSet(fps) BY <1>1, OA_BrFin, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>1, FST!FS_EmptySet, OA_BrCard, OA_BrFin, TL!SMTT("r10")
<1>. SUFFICES ASSUME \A a, b \in fps : a = b PROVE FALSE BY TL!SMTT("r10")
<1>3. PICK a \in fps : TRUE BY <1>2, TL!SMTT("r10")
<1>4. fps = {a} BY TL!SMTT("r10")
<1>5. Cardinality({a}) = 1 BY FST!FS_Singleton, OA_BrCard, TL!SMTT("r10")
<1>. QED BY <1>1, <1>4, <1>5, TL!SMTT("r10")

LEMMA OA_MaxMin ==
  /\ max(fps) \in fps /\ \A a \in fps: max(fps) >= a
  /\ min(fps) \in fps /\ \A a \in fps: min(fps) <= a
  /\ max(fps) > min(fps)
<1>1. fps \in SUBSET Int /\ fps # {} /\ FSE!IsFiniteSet(fps) BY OAAssumption, OA_BrFin2, OA_TwoElems, TL!SMTT("r10")
<1>2. FSE!Max(fps) \in fps /\ \A y \in fps : FSE!Max(fps) >= y BY <1>1, FSE!MaxIntFinite, TL!SMTT("r10")
<1>3. FSE!Min(fps) \in fps /\ \A y \in fps : FSE!Min(fps) <= y BY <1>1, FSE!MinIntFinite, TL!SMTT("r10")
<1>4. max(fps) \in fps /\ \A a \in fps: max(fps) >= a BY <1>2, OA_BrMax, TL!SMTT("r10")
<1>5. min(fps) \in fps /\ \A a \in fps: min(fps) <= a BY <1>3, OA_BrMin, TL!SMTT("r10")
<1>6. max(fps) > min(fps)
  <2>1. PICK a, b \in fps : a # b BY OA_TwoElems, TL!SMTT("r10")
  <2>. QED BY <1>4, <1>5, <2>1, OAAssumption, TL!SMTT("r10")
<1>. QED BY <1>4, <1>5, <1>6, TL!SMTT("r10")

OAFF == (K - 1) \div (max(fps) - min(fps))
OARegB == OAFF >= 1 /\ L >= 1
OARegC == OAFF = 0 \/ L = 0

LEMMA OA_FFNat == OAFF \in Nat
  BY OA_MaxMin, OAAssumption, TL!SMTT("r20") DEF OAFF

LEMMA OA_Regimes == OARegB \/ OARegC
  BY OA_FFNat, OAAssumption, TL!SMTT("r10") DEF OARegB, OARegC

LEMMA OA_ModRange == \A n \in Int : mod(n, K) \in 1..K
  BY OAAssumption, TL!SMTT("r10") DEF mod

LEMMA OA_IdxRange == \A g \in Int, k \in Int : idx(g, k) \in 1..K
  BY OA_ModRange, OA_MaxMin, OA_FFNat, OAAssumption, TL!SMTT("r20") DEF idx, rescale, OAFF

LEMMA OA_IdxC == OARegC => \A g \in Int, k \in 0..(L-1) : idx(g, k) = mod(k, K)
  BY OA_MaxMin, OAAssumption, TL!SMTT("r20") DEF idx, rescale, OARegC, OAFF

LEMMA OA_FFBound == OAFF * (max(fps) - min(fps)) <= K - 1
  BY OA_MaxMin, OAAssumption, TL!SMTT("r30") DEF OAFF

LEMMA OA_MulNonNeg == \A x, y \in Int : x >= 0 /\ y >= 0 => x * y >= 0
  BY TL!SMTT("r10")

LEMMA OA_MulMono == \A x, y, z \in Int : x >= 0 /\ y <= z => x * y <= x * z
<1>. SUFFICES ASSUME NEW x \in Int, NEW y \in Int, NEW z \in Int, x >= 0, y <= z PROVE x * y <= x * z
  BY TL!SMTT("r10")
<1>1. x * (z - y) >= 0 BY OA_MulNonNeg, TL!SMTT("r10")
<1>2. x * (z - y) = x * z - x * y BY TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_ModEq == \A a, b \in Int, n \in Nat \ {0} :
                 (a % n = b % n /\ -n < a - b /\ a - b < n) => a = b
<1>. SUFFICES ASSUME NEW a \in Int, NEW b \in Int, NEW n \in Nat \ {0},
                    a % n = b % n, -n < a - b, a - b < n
             PROVE a = b
  BY TL!SMTT("r10")
<1>1. a = n * (a \div n) + (a % n) /\ b = n * (b \div n) + (b % n) BY TL!SMTT("r10")
<1>2. ((a \div n) - (b \div n)) \in Int BY TL!SMTT("r10")
<1>3. a - b = n * ((a \div n) - (b \div n)) BY <1>1, TL!SMTT("r10")
<1>4. CASE ((a \div n) - (b \div n)) >= 1
  <2>1. n * 1 <= n * ((a \div n) - (b \div n)) BY <1>2, <1>4, OA_MulMono, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>3, TL!SMTT("r10")
<1>5. CASE ((a \div n) - (b \div n)) <= -1
  <2>1. n * ((a \div n) - (b \div n)) <= n * (-1) BY <1>2, <1>5, OA_MulMono, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>3, TL!SMTT("r10")
<1>6. ((a \div n) - (b \div n)) = 0 BY <1>4, <1>5, <1>2, TL!SMTT("r10")
<1>. QED BY <1>6, <1>3, TL!SMTT("r10")

LEMMA OA_HomeInj == OARegB => \A g, h \in fps : idx(g, 0) = idx(h, 0) => g = h
<1>. SUFFICES ASSUME OARegB, NEW g \in fps, NEW h \in fps, idx(g, 0) = idx(h, 0) PROVE g = h
  BY TL!SMTT("r10")
<1>1. OAFF \in Nat /\ OAFF >= 1 BY OA_FFNat, TL!SMTT("r10") DEF OARegB
<1>2. min(fps) <= g /\ g <= max(fps) /\ min(fps) <= h /\ h <= max(fps) /\ min(fps) \in Int /\ max(fps) \in Int
  BY OA_MaxMin, OAAssumption, TL!SMTT("r10")
<1>3. OAFF * (max(fps) - min(fps)) <= K - 1 BY OA_FFBound, TL!SMTT("r10")
<1>4. g \in Int /\ h \in Int /\ K \in Nat \ {0} BY OAAssumption, TL!SMTT("r10")
<1>5. idx(g, 0) = mod(OAFF * (g - min(fps) + 1) + 0, K) /\ idx(h, 0) = mod(OAFF * (h - min(fps) + 1) + 0, K)
  BY TL!SMTT("r10") DEF idx, rescale, OAFF
<1>6. OAFF * (g - min(fps) + 1) \in Int /\ OAFF * (h - min(fps) + 1) \in Int BY <1>1, <1>2, <1>4, TL!SMTT("r10")
<1>7. (OAFF * (g - min(fps) + 1)) % K = (OAFF * (h - min(fps) + 1)) % K
  BY <1>5, <1>6, <1>4, TL!SMTT("r20") DEF mod
<1>8. OAFF * (g - min(fps) + 1) - OAFF * (h - min(fps) + 1) = OAFF * (g - h)
  BY <1>1, <1>2, <1>4, TL!SMTT("r20")
<1>9. OAFF * (g - h) <= OAFF * (max(fps) - min(fps))
  BY <1>1, <1>2, <1>4, OA_MulMono, TL!SMTT("r10")
<1>10. OAFF * (h - g) <= OAFF * (max(fps) - min(fps))
  BY <1>1, <1>2, <1>4, OA_MulMono, TL!SMTT("r10")
<1>11. OAFF * (h - g) = - (OAFF * (g - h)) BY <1>1, <1>4, TL!SMTT("r20")
<1>12. OAFF * (g - h) \in Int BY <1>1, <1>4, TL!SMTT("r10")
<1>13. -K < OAFF * (g - h) /\ OAFF * (g - h) < K BY <1>3, <1>9, <1>10, <1>11, <1>12, <1>4, <1>1, <1>2, TL!SMTT("r10")
<1>14. OAFF * (g - min(fps) + 1) = OAFF * (h - min(fps) + 1)
  BY <1>6, <1>7, <1>8, <1>13, <1>4, OA_ModEq, TL!SMTT("r10")
<1>15. OAFF * (g - h) = 0 BY <1>14, <1>8, <1>6, TL!SMTT("r10")
<1>. QED BY <1>15, <1>1, <1>4, TL!SMTT("r20")


OARng(s) == {s[i] : i \in DOMAIN s}
OAInc(s) == \A i, j \in 1..Len(s) : i < j => s[i] < s[j]

LEMMA OA_RngAppend == ASSUME NEW S, NEW s \in Seq(S), NEW e \in S
                      PROVE OARng(Append(s, e)) = OARng(s) \cup {e}
<1>1. DOMAIN Append(s, e) = 1..(Len(s) + 1) BY TL!SMTT("r10")
<1>2. \A i \in 1..Len(s) : Append(s, e)[i] = s[i] BY TL!SMTT("r10")
<1>3. Append(s, e)[Len(s) + 1] = e BY TL!SMTT("r10")
<1>4. DOMAIN s = 1..Len(s) BY TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r20") DEF OARng

LEMMA OA_RngConcat == ASSUME NEW S, NEW s \in Seq(S), NEW t \in Seq(S)
                      PROVE OARng(s \o t) = OARng(s) \cup OARng(t)
<1>1. DOMAIN (s \o t) = 1..(Len(s) + Len(t)) BY TL!SMTT("r10")
<1>2. \A i \in 1..Len(s) : (s \o t)[i] = s[i] BY TL!SMTT("r10")
<1>3. \A i \in 1..Len(t) : (s \o t)[Len(s) + i] = t[i] BY TL!SMTT("r10")
<1>4. DOMAIN s = 1..Len(s) /\ DOMAIN t = 1..Len(t) BY TL!SMTT("r10")
<1>5. OARng(s \o t) \subseteq OARng(s) \cup OARng(t)
  <2>. SUFFICES ASSUME NEW i \in 1..(Len(s) + Len(t)) PROVE (s \o t)[i] \in OARng(s) \cup OARng(t)
    BY <1>1, TL!SMTT("r10") DEF OARng
  <2>1. CASE i <= Len(s) BY <2>1, <1>2, <1>4, TL!SMTT("r10") DEF OARng
  <2>2. CASE i > Len(s)
    <3>1. i - Len(s) \in 1..Len(t) BY <2>2, TL!SMTT("r10")
    <3>2. (s \o t)[i] = t[i - Len(s)] BY <3>1, <1>3, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, <1>4, TL!SMTT("r10") DEF OARng
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>6. OARng(s) \cup OARng(t) \subseteq OARng(s \o t)
  <2>1. \A i \in 1..Len(s) : s[i] \in OARng(s \o t) BY <1>1, <1>2, TL!SMTT("r10") DEF OARng
  <2>2. \A i \in 1..Len(t) : t[i] \in OARng(s \o t)
    <3>. SUFFICES ASSUME NEW i \in 1..Len(t) PROVE t[i] \in OARng(s \o t) BY TL!SMTT("r10")
    <3>1. Len(s) + i \in DOMAIN (s \o t) BY <1>1, TL!SMTT("r10")
    <3>. QED BY <3>1, <1>3, TL!SMTT("r10") DEF OARng
  <2>. QED BY <2>1, <2>2, <1>4, TL!SMTT("r10") DEF OARng
<1>. QED BY <1>5, <1>6, TL!SMTT("r10")

LEMMA OA_SelSeq ==
  ASSUME NEW S, NEW Test(_)
  PROVE \A s \in Seq(S) :
          /\ SelectSeq(s, Test) \in Seq(S)
          /\ OARng(SelectSeq(s, Test)) = {x \in OARng(s) : Test(x)}
<1>. DEFINE P(s) == /\ SelectSeq(s, Test) \in Seq(S)
                    /\ OARng(SelectSeq(s, Test)) = {x \in OARng(s) : Test(x)}
<1>1. P(<< >>)
  <2>1. SelectSeq(<< >>, Test) = << >> BY TL!SMTT("r10")
  <2>2. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>2. \A s \in Seq(S), e \in S : P(s) => P(Append(s, e))
  <2>. SUFFICES ASSUME NEW s \in Seq(S), NEW e \in S, P(s) PROVE P(Append(s, e)) BY TL!SMTT("r10")
  <2>1. SelectSeq(Append(s, e), Test) = IF Test(e) THEN Append(SelectSeq(s, Test), e) ELSE SelectSeq(s, Test)
    BY TL!SMTT("r10")
  <2>2. OARng(Append(s, e)) = OARng(s) \cup {e} BY OA_RngAppend, TL!SMTT("r10")
  <2>3. CASE Test(e)
    <3>1. OARng(Append(SelectSeq(s, Test), e)) = OARng(SelectSeq(s, Test)) \cup {e}
      BY OA_RngAppend, TL!SMTT("r10")
    <3>2. Append(SelectSeq(s, Test), e) \in Seq(S) BY TL!SMTT("r10")
    <3>. QED BY <2>1, <2>2, <2>3, <3>1, <3>2, TL!SMTT("r10")
  <2>4. CASE ~Test(e)
    BY <2>1, <2>2, <2>4, TL!SMTT("r10")
  <2>. QED BY <2>3, <2>4, TL!SMTT("r10")
<1>. HIDE DEF P
<1>3. \A s \in Seq(S) : P(s) BY <1>1, <1>2, ST!SequencesInductionAppend, TL!Isa
<1>. QED BY <1>3, TL!SMTT("r10") DEF P

LEMMA OA_IncAppend == ASSUME NEW s \in Seq(Int), NEW e \in Int
                      PROVE OAInc(Append(s, e)) <=> (OAInc(s) /\ \A x \in OARng(s) : x < e)
<1>. DEFINE A == Append(s, e)
<1>1. Len(A) = Len(s) + 1 /\ Len(s) \in Nat BY TL!SMTT("r10")
<1>2. \A i \in 1..Len(s) : A[i] = s[i] BY TL!SMTT("r10")
<1>3. A[Len(s) + 1] = e BY TL!SMTT("r10")
<1>4. DOMAIN s = 1..Len(s) BY TL!SMTT("r10")
<1>5. ASSUME OAInc(A) PROVE OAInc(s) /\ \A x \in OARng(s) : x < e
  <2>1. OAInc(s) BY <1>5, <1>1, <1>2, TL!SMTT("r20") DEF OAInc
  <2>2. \A x \in OARng(s) : x < e
    <3>. SUFFICES ASSUME NEW k \in 1..Len(s) PROVE s[k] < e BY <1>4, TL!SMTT("r10") DEF OARng
    <3>1. A[k] < A[Len(s) + 1] BY <1>5, <1>1, TL!SMTT("r20") DEF OAInc
    <3>. QED BY <3>1, <1>2, <1>3, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>6. ASSUME OAInc(s), \A x \in OARng(s) : x < e PROVE OAInc(A)
  <2>. SUFFICES ASSUME NEW i \in 1..Len(A), NEW j \in 1..Len(A), i < j PROVE A[i] < A[j]
    BY TL!SMTT("r10") DEF OAInc
  <2>1. CASE j <= Len(s)
    <3>1. i \in 1..Len(s) /\ j \in 1..Len(s) BY <2>1, <1>1, TL!SMTT("r10")
    <3>. QED BY <3>1, <1>2, <1>6, TL!SMTT("r10") DEF OAInc
  <2>2. CASE j = Len(s) + 1
    <3>1. i \in 1..Len(s) BY <2>2, <1>1, TL!SMTT("r10")
    <3>2. s[i] \in OARng(s) BY <3>1, <1>4, TL!SMTT("r10") DEF OARng
    <3>. QED BY <3>1, <3>2, <1>2, <1>3, <1>6, <2>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <1>1, TL!SMTT("r10")
<1>. QED BY <1>5, <1>6, TL!SMTT("r10")

LEMMA OA_SelSeqInc ==
  ASSUME NEW Test(_)
  PROVE \A s \in Seq(Int) : OAInc(s) => OAInc(SelectSeq(s, Test))
<1>. DEFINE P(s) == OAInc(s) => OAInc(SelectSeq(s, Test))
<1>1. P(<< >>)
  <2>1. SelectSeq(<< >>, Test) = << >> BY TL!SMTT("r10")
  <2>. QED BY <2>1, TL!SMTT("r10") DEF OAInc
<1>2. \A s \in Seq(Int), e \in Int : P(s) => P(Append(s, e))
  <2>. SUFFICES ASSUME NEW s \in Seq(Int), NEW e \in Int, P(s), OAInc(Append(s, e))
               PROVE OAInc(SelectSeq(Append(s, e), Test))
    BY TL!SMTT("r10") DEF P
  <2>1. SelectSeq(Append(s, e), Test) = IF Test(e) THEN Append(SelectSeq(s, Test), e) ELSE SelectSeq(s, Test)
    BY TL!SMTT("r10")
  <2>2. OAInc(s) /\ \A x \in OARng(s) : x < e BY OA_IncAppend, TL!SMTT("r10")
  <2>3. OAInc(SelectSeq(s, Test)) BY <2>2, TL!SMTT("r10") DEF P
  <2>4. SelectSeq(s, Test) \in Seq(Int) /\ OARng(SelectSeq(s, Test)) = {x \in OARng(s) : Test(x)}
    BY OA_SelSeq, TL!Isa
  <2>5. CASE Test(e)
    <3>1. \A x \in OARng(SelectSeq(s, Test)) : x < e BY <2>2, <2>4, TL!SMTT("r10")
    <3>. QED BY <2>1, <2>5, <2>3, <2>4, <3>1, OA_IncAppend, TL!SMTT("r10")
  <2>6. CASE ~Test(e) BY <2>1, <2>6, <2>3, TL!SMTT("r10")
  <2>. QED BY <2>5, <2>6, TL!SMTT("r10")
<1>. HIDE DEF P
<1>3. \A s \in Seq(Int) : P(s) BY <1>1, <1>2, ST!SequencesInductionAppend, TL!Isa
<1>. QED BY <1>3, TL!SMTT("r10") DEF P

LEMMA OA_SelEmptyId == \A s \in Seq(Int) : SelectSeq(s, LAMBDA e : e # empty) = s
<1>. DEFINE P(s) == SelectSeq(s, LAMBDA e : e # empty) = s
<1>1. P(<< >>) BY TL!SMTT("r10")
<1>2. \A s \in Seq(Int), e \in Int : P(s) => P(Append(s, e))
  <2>. SUFFICES ASSUME NEW s \in Seq(Int), NEW e \in Int, P(s) PROVE P(Append(s, e)) BY TL!SMTT("r10")
  <2>1. e # empty BY EmptyNotInt, TL!SMTT("r10")
  <2>2. SelectSeq(Append(s, e), LAMBDA x : x # empty) = Append(SelectSeq(s, LAMBDA x : x # empty), e)
    BY <2>1, TL!SMTT("r10")
  <2>. QED BY <2>2, TL!SMTT("r10")
<1>. HIDE DEF P
<1>3. \A s \in Seq(Int) : P(s) BY <1>1, <1>2, ST!SequencesInductionAppend, TL!Isa
<1>. QED BY <1>3, TL!SMTT("r10") DEF P

LEMMA OA_IsSorted == ASSUME NEW s \in Seq(Int), OAInc(s) PROVE isSorted(s)
<1>1. SelectSeq(s, LAMBDA e : e # empty) = s BY OA_SelEmptyId, TL!SMTT("r10")
<1>2. \A i \in 1..(Len(s) - 1) : s[i] < s[i+1]
  <2>. SUFFICES ASSUME NEW i \in 1..(Len(s) - 1) PROVE s[i] < s[i+1] BY TL!SMTT("r10")
  <2>1. i \in 1..Len(s) /\ i + 1 \in 1..Len(s) /\ i < i + 1 BY TL!SMTT("r10")
  <2>. QED BY <2>1, TL!SMTT("r10") DEF OAInc
<1>. QED BY <1>1, <1>2, TL!SMTT("r10") DEF isSorted

LEMMA OA_IncConcat == ASSUME NEW s \in Seq(Int), NEW t \in Seq(Int), OAInc(s), OAInc(t),
                             \A x \in OARng(s), y \in OARng(t) : x < y
                      PROVE OAInc(s \o t)
<1>1. Len(s \o t) = Len(s) + Len(t) /\ Len(s) \in Nat /\ Len(t) \in Nat BY TL!SMTT("r10")
<1>2. \A i \in 1..Len(s) : (s \o t)[i] = s[i] BY TL!SMTT("r10")
<1>3. \A i \in (Len(s)+1)..(Len(s)+Len(t)) : (s \o t)[i] = t[i - Len(s)] BY TL!SMTT("r10")
<1>4. DOMAIN s = 1..Len(s) /\ DOMAIN t = 1..Len(t) BY TL!SMTT("r10")
<1>. SUFFICES ASSUME NEW i \in 1..Len(s \o t), NEW j \in 1..Len(s \o t), i < j
             PROVE (s \o t)[i] < (s \o t)[j]
  BY TL!SMTT("r10") DEF OAInc
<1>5. CASE j <= Len(s)
  <2>1. i \in 1..Len(s) /\ j \in 1..Len(s) BY <1>5, <1>1, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>2, TL!SMTT("r10") DEF OAInc
<1>6. CASE i <= Len(s) /\ j > Len(s)
  <2>1. i \in 1..Len(s) /\ j \in (Len(s)+1)..(Len(s)+Len(t)) /\ j - Len(s) \in 1..Len(t)
    BY <1>6, <1>1, TL!SMTT("r10")
  <2>2. s[i] \in OARng(s) /\ t[j - Len(s)] \in OARng(t) BY <2>1, <1>4, TL!SMTT("r10") DEF OARng
  <2>. QED BY <2>1, <2>2, <1>2, <1>3, TL!SMTT("r10")
<1>7. CASE i > Len(s)
  <2>1. i \in (Len(s)+1)..(Len(s)+Len(t)) /\ j \in (Len(s)+1)..(Len(s)+Len(t))
        /\ i - Len(s) \in 1..Len(t) /\ j - Len(s) \in 1..Len(t) /\ i - Len(s) < j - Len(s)
    BY <1>7, <1>1, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>3, TL!SMTT("r10") DEF OAInc
<1>. QED BY <1>5, <1>6, <1>7, <1>1, TL!SMTT("r10")

LEMMA OA_Largest == ASSUME NEW s \in Seq(Int), OAInc(s)
                    PROVE /\ \A x \in OARng(s) : x <= largestElem(s)
                          /\ s # << >> => largestElem(s) \in OARng(s)
                          /\ s = << >> => largestElem(s) = 0
  BY TL!SMTT("r20") DEF OAInc, OARng, largestElem, last

LEMMA OA_LargestAppend == ASSUME NEW s \in Seq(Int), NEW e \in Int PROVE largestElem(Append(s, e)) = e
  BY TL!SMTT("r10") DEF largestElem, last

LEMMA OA_RngInt == ASSUME NEW s \in Seq(Int) PROVE OARng(s) \subseteq Int /\ largestElem(s) \in Int
<1>1. OARng(s) \subseteq Int BY TL!SMTT("r10") DEF OARng
<1>2. largestElem(s) \in Int BY TL!SMTT("r10") DEF largestElem, last
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_SmallerProps ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), NEW v, OAInc(ext)
  PROVE /\ subSeqSmaller(ext, nx, v) \in Seq(Int)
        /\ OARng(subSeqSmaller(ext, nx, v)) = {x \in OARng(ext) : x < v /\ x > largestElem(nx)}
        /\ OAInc(subSeqSmaller(ext, nx, v))
<1>. DEFINE T(q) == q < v /\ q > largestElem(nx)
<1>1. subSeqSmaller(ext, nx, v) = SelectSeq(ext, T) BY TL!SMTT("r10") DEF subSeqSmaller
<1>2. \A s \in Seq(Int) : /\ SelectSeq(s, T) \in Seq(Int)
                          /\ OARng(SelectSeq(s, T)) = {x \in OARng(s) : T(x)}
  BY OA_SelSeq, TL!Isa
<1>3. \A s \in Seq(Int) : OAInc(s) => OAInc(SelectSeq(s, T)) BY OA_SelSeqInc, TL!Isa
<1>. HIDE DEF T
<1>4. SelectSeq(ext, T) \in Seq(Int) /\ OARng(SelectSeq(ext, T)) = {x \in OARng(ext) : T(x)}
  BY <1>2, TL!SMTT("r10")
<1>5. OAInc(SelectSeq(ext, T)) BY <1>3, TL!SMTT("r10")
<1>6. {x \in OARng(ext) : T(x)} = {x \in OARng(ext) : x < v /\ x > largestElem(nx)} BY TL!SMTT("r10") DEF T
<1>. QED BY <1>1, <1>4, <1>5, <1>6, TL!SMTT("r10")

LEMMA OA_LargerProps ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), OAInc(ext), nx # << >>
  PROVE /\ subSeqLarger(ext, nx) \in Seq(Int)
        /\ OARng(subSeqLarger(ext, nx)) = {x \in OARng(ext) : x > largestElem(nx)}
        /\ OAInc(subSeqLarger(ext, nx))
<1>. DEFINE T(q) == q > largestElem(nx)
<1>1. subSeqLarger(ext, nx) = SelectSeq(ext, T) BY TL!SMTT("r10") DEF subSeqLarger
<1>2. \A s \in Seq(Int) : /\ SelectSeq(s, T) \in Seq(Int)
                          /\ OARng(SelectSeq(s, T)) = {x \in OARng(s) : T(x)}
  BY OA_SelSeq, TL!Isa
<1>3. \A s \in Seq(Int) : OAInc(s) => OAInc(SelectSeq(s, T)) BY OA_SelSeqInc, TL!Isa
<1>. HIDE DEF T
<1>4. SelectSeq(ext, T) \in Seq(Int) /\ OARng(SelectSeq(ext, T)) = {x \in OARng(ext) : T(x)}
  BY <1>2, TL!SMTT("r10")
<1>5. OAInc(SelectSeq(ext, T)) BY <1>3, TL!SMTT("r10")
<1>6. {x \in OARng(ext) : T(x)} = {x \in OARng(ext) : x > largestElem(nx)} BY TL!SMTT("r10") DEF T
<1>. QED BY <1>1, <1>4, <1>5, <1>6, TL!SMTT("r10")

LEMMA OA_FlushSeq ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), OAInc(ext), OAInc(nx),
         NEW v \in Int, v > largestElem(nx)
  PROVE /\ Append(nx \o subSeqSmaller(ext, nx, v), v) \in Seq(Int)
        /\ OAInc(Append(nx \o subSeqSmaller(ext, nx, v), v))
<1>. DEFINE Sel == subSeqSmaller(ext, nx, v)
<1>2. Sel \in Seq(Int) /\ OARng(Sel) = {x \in OARng(ext) : x < v /\ x > largestElem(nx)} /\ OAInc(Sel)
  BY OA_SmallerProps, TL!SMTT("r10")
<1>4. \A x \in OARng(nx) : x <= largestElem(nx) BY OA_Largest, TL!SMTT("r10")
<1>. HIDE DEF Sel
<1>40. OARng(nx) \subseteq Int /\ OARng(Sel) \subseteq Int /\ largestElem(nx) \in Int BY <1>2, OA_RngInt, TL!SMTT("r10")
<1>41. \A x \in OARng(nx), y \in OARng(Sel) : x < y BY <1>2, <1>4, <1>40, TL!SMTT("r10")
<1>5. OAInc(nx \o Sel) BY <1>2, <1>41, OA_IncConcat, TL!SMTT("r10")
<1>6. nx \o Sel \in Seq(Int) BY <1>2, TL!SMTT("r10")
<1>7. OARng(nx \o Sel) = OARng(nx) \cup OARng(Sel) BY <1>2, OA_RngConcat, TL!SMTT("r10")
<1>8. \A x \in OARng(nx \o Sel) : x < v BY <1>7, <1>4, <1>2, <1>40, TL!SMTT("r10")
<1>9. OAInc(Append(nx \o Sel, v)) BY <1>5, <1>6, <1>8, OA_IncAppend, TL!SMTT("r10")
<1>. QED BY <1>6, <1>9, TL!SMTT("r10") DEF Sel

LEMMA OA_FlushEndSeq ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), OAInc(ext), OAInc(nx)
  PROVE /\ nx \o subSeqLarger(ext, nx) \in Seq(Int)
        /\ OAInc(nx \o subSeqLarger(ext, nx))
<1>1. CASE nx = << >>
  <2>1. subSeqLarger(ext, nx) = ext BY <1>1, TL!SMTT("r10") DEF subSeqLarger
  <2>2. nx \o ext = ext BY <1>1, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>2. CASE nx # << >>
  <2>. DEFINE Sel == subSeqLarger(ext, nx)
  <2>2. Sel \in Seq(Int) /\ OARng(Sel) = {x \in OARng(ext) : x > largestElem(nx)} /\ OAInc(Sel)
    BY <1>2, OA_LargerProps, TL!SMTT("r10")
  <2>4. \A x \in OARng(nx) : x <= largestElem(nx) BY OA_Largest, TL!SMTT("r10")
  <2>. HIDE DEF Sel
  <2>40. OARng(nx) \subseteq Int /\ OARng(Sel) \subseteq Int /\ largestElem(nx) \in Int BY <2>2, OA_RngInt, TL!SMTT("r10")
  <2>41. \A x \in OARng(nx), y \in OARng(Sel) : x < y BY <2>2, <2>4, <2>40, TL!SMTT("r10")
  <2>5. OAInc(nx \o Sel) BY <2>2, <2>41, OA_IncConcat, TL!SMTT("r10")
  <2>. QED BY <2>2, <2>5, TL!SMTT("r10") DEF Sel
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

OAEvPcs == {"strIns", "nestedIns", "set", "flush", "rtrn"}
OAPcSet == {"pick", "put", "waitEv", "endWEv", "chkSnc", "cntns", "onSnc", "insrt",
            "isMth", "cas", "tryEv", "waitIns", "endEv", "strIns", "nestedIns",
            "set", "flush", "rtrn", "Done"}
OASaved == [procedure |-> "Evict", pc |-> "endEv", ei |-> 1, ej |-> 1, lo |-> 0]

OAT_tab == table \in [1..K -> Int \cup {empty}]
OAT_ext == external \in Seq(Int)
OAT_nx == newexternal \in Seq(Int)
OAT_hist == history \subseteq fps
OAT_pc == pc \in [Writer -> OAPcSet]
OAT_fp == fp \in [Writer -> fps \cup {0}]
OAT_ei == ei \in [Writer -> Int]
OAT_ej == ej \in [Writer -> Int]
OAT_lo == lo \in [Writer -> Int \cup {empty}]
OAT_res == result \in [Writer -> BOOLEAN]
OAC_fp == \A w \in Writer : pc[w] \notin {"pick", "Done"} => fp[w] \in fps
OAC_done == \A w \in Writer : pc[w] = "Done" => fps \subseteq history
OAC_stack == stack = [w \in Writer |-> IF pc[w] \in OAEvPcs THEN <<OASaved>> ELSE << >>]
OAC_reset == \A w \in Writer : pc[w] \notin OAEvPcs => (ei[w] = 1 /\ ej[w] = 1 /\ lo[w] = 0)
OAS_ext == OAInc(external)
OAS_nx == OAInc(newexternal)
OAInvA == OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx

LEMMA OA_HeadTail1 == \A x : Head(<<x>>) = x /\ Tail(<<x>>) = << >>
<1>1. \A x : Head(<<x>>) = x BY TL!SMTT("r10")
<1>2. \A x : Tail(<<x>>) = << >> BY TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_InvA_Init == Init => OAInvA
<1>. SUFFICES ASSUME Init PROVE OAInvA BY TL!SMTT("r10")
<1>1. OAInc(<< >>) BY TL!SMTT("r10") DEF OAInc
<1>. USE DEF Init, ProcSet
<1>2. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res
  BY OAAssumption, TL!SMTT("r10") DEF OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAPcSet
<1>3. OAC_fp /\ OAC_done /\ OAC_reset BY TL!SMTT("r10") DEF OAC_fp, OAC_done, OAC_reset, OAEvPcs
<1>4. OAC_stack BY TL!SMTT("r10") DEF OAC_stack, OAEvPcs
<1>5. OAS_ext /\ OAS_nx BY <1>1, TL!SMTT("r10") DEF OAS_ext, OAS_nx
<1>. QED BY <1>2, <1>3, <1>4, <1>5, TL!SMTT("r10") DEF OAInvA

LEMMA OA_A_flush == ASSUME OAInvA, NEW self \in Writer, flush(self) PROVE OAInvA'
<1>. USE DEF OAInvA
<1>0. pc[self] = "flush" /\ pc' = [pc EXCEPT ![self] = IF ei[self] <= K + L THEN "flush" ELSE "rtrn"]
  BY TL!SMTT("r10") DEF flush
<1>00. UNCHANGED << evict, waitCnt, history, stack, ej, fp, index, result, expected >> BY TL!SMTT("r10") DEF flush
<1>a1. OAT_pc' BY <1>0, TL!SMTT("r10") DEF OAT_pc, OAPcSet
<1>a2. OAC_fp' BY <1>0, <1>00, TL!SMTT("r10") DEF OAC_fp, OAT_pc, OAT_fp
<1>a3. OAC_done' BY <1>0, <1>00, TL!SMTT("r10") DEF OAC_done, OAT_pc
<1>a4. OAC_stack' BY <1>0, <1>00, TL!SMTT("r10") DEF OAC_stack, OAT_pc, OAEvPcs
<1>a6. OAT_hist' /\ OAT_fp' /\ OAT_ej' /\ OAT_res' BY <1>00, TL!SMTT("r10") DEF OAT_hist, OAT_fp, OAT_ej, OAT_res
<1>a. OAT_pc' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAT_hist' /\ OAT_fp' /\ OAT_ej' /\ OAT_res'
  BY <1>a1, <1>a2, <1>a3, <1>a4, <1>a6, TL!SMTT("r10")
<1>a5. ASSUME ei' \in [Writer -> Int], lo' \in [Writer -> Int \cup {empty}],
              \A w \in Writer \ {self} : ei'[w] = ei[w] /\ lo'[w] = lo[w]
       PROVE OAC_reset'
  BY <1>a5, <1>0, <1>00, TL!SMTT("r10") DEF OAC_reset, OAT_pc, OAEvPcs
<1>1. CASE ei[self] <= K + L
  <2>1. lo'[self] = table[mod(ei[self], K)]
        /\ ei' = [ei EXCEPT ![self] = ei[self] + 1] /\ lo' = [lo EXCEPT ![self] = table[mod(ei[self], K)]]
        /\ UNCHANGED external
    BY <1>1, TL!SMTT("r10") DEF flush, OAT_lo
  <2>2. lo'[self] \in Int \cup {empty} BY <2>1, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF OAT_tab, OAT_ei
  <2>3. OAT_ei' /\ OAT_lo' BY <2>1, <2>2, TL!SMTT("r10") DEF OAT_ei, OAT_lo
  <2>3b. OAC_reset' BY <2>1, <2>3, <1>a5, TL!SMTT("r10") DEF OAT_ei, OAT_lo
  <2>4. OAT_ext' /\ OAS_ext' BY <2>1, TL!SMTT("r10") DEF OAT_ext, OAS_ext
  <2>5. CASE lo'[self] # empty /\ lo'[self] > largestElem(newexternal) /\
              ((ei[self] <= K /\ ~wrapped(lo'[self],ei[self])) \/
               (ei[self] > K /\ wrapped(lo'[self],ei[self])))
    <3>1. newexternal' = Append(newexternal \o subSeqSmaller(external, newexternal, lo'[self]), lo'[self])
          /\ table' = [table EXCEPT ![mod(ei[self], K)] = lo'[self] * (-1)]
      BY <1>1, <2>5, TL!SMTT("r10") DEF flush
    <3>2. lo'[self] \in Int BY <2>2, <2>5, TL!SMTT("r10")
    <3>3. newexternal' \in Seq(Int) /\ OAInc(newexternal')
      BY <3>1, <3>2, <2>5, OA_FlushSeq, TL!SMTT("r10") DEF OAT_ext, OAT_nx, OAS_ext, OAS_nx
    <3>4. OAT_tab' BY <3>1, <3>2, TL!SMTT("r10") DEF OAT_tab
    <3>. QED BY <1>a, <2>3, <2>3b, <2>4, <3>3, <3>4, TL!SMTT("r10") DEF OAT_nx, OAS_nx
  <2>6. CASE ~(lo'[self] # empty /\ lo'[self] > largestElem(newexternal) /\
              ((ei[self] <= K /\ ~wrapped(lo'[self],ei[self])) \/
               (ei[self] > K /\ wrapped(lo'[self],ei[self]))))
    <3>1. UNCHANGED << table, newexternal >> BY <1>1, <2>6, TL!SMTT("r10") DEF flush
    <3>. QED BY <1>a, <2>3, <2>3b, <2>4, <3>1, TL!SMTT("r10") DEF OAT_tab, OAT_nx, OAS_nx
  <2>. QED BY <2>5, <2>6, TL!SMTT("r10")
<1>2. CASE ~(ei[self] <= K + L)
  <2>1. external' = newexternal \o subSeqLarger(external, newexternal) /\ newexternal' = << >>
        /\ UNCHANGED << table, ei, lo >>
    BY <1>2, TL!SMTT("r10") DEF flush
  <2>2. external' \in Seq(Int) /\ OAInc(external') BY <2>1, OA_FlushEndSeq, TL!SMTT("r10") DEF OAT_ext, OAT_nx, OAS_ext, OAS_nx
  <2>3. OAInc(<< >>) BY TL!SMTT("r10") DEF OAInc
  <2>4. OAC_reset' BY <2>1, <1>a5, TL!SMTT("r10") DEF OAT_ei, OAT_lo
  <2>. QED BY <1>a, <2>1, <2>2, <2>3, <2>4, TL!SMTT("r10") DEF OAT_tab, OAT_ext, OAT_nx, OAS_ext, OAS_nx, OAT_ei, OAT_lo
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_A_rtrn == ASSUME OAInvA, NEW self \in Writer, rtrn(self) PROVE OAInvA'
<1>. USE DEF OAInvA
<1>0. pc[self] = "rtrn" BY TL!SMTT("r10") DEF rtrn
<1>1. stack[self] = <<OASaved>> BY <1>0, TL!SMTT("r10") DEF OAC_stack, OAEvPcs
<1>2. Head(stack[self]) = OASaved /\ Tail(stack[self]) = << >> BY <1>1, OA_HeadTail1, TL!SMTT("r10")
<1>3. pc' = [pc EXCEPT ![self] = "endEv"] /\ ei' = [ei EXCEPT ![self] = 1]
      /\ ej' = [ej EXCEPT ![self] = 1] /\ lo' = [lo EXCEPT ![self] = 0]
      /\ stack' = [stack EXCEPT ![self] = << >>]
  BY <1>2, TL!SMTT("r10") DEF rtrn, OASaved
<1>4. UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >>
  BY TL!SMTT("r10") DEF rtrn
<1>5. OAT_pc' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' BY <1>3, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_ej, OAT_lo, OAPcSet
<1>6a. OAC_fp' BY <1>0, <1>3, <1>4, TL!SMTT("r10") DEF OAC_fp, OAT_pc, OAT_fp
<1>6b. OAC_done' BY <1>0, <1>3, <1>4, TL!SMTT("r10") DEF OAC_done, OAT_pc
<1>6c. OAC_reset' BY <1>0, <1>3, <1>4, TL!SMTT("r10") DEF OAC_reset, OAT_pc, OAT_ei, OAT_ej, OAT_lo, OAEvPcs
<1>6. OAC_fp' /\ OAC_done' /\ OAC_reset' BY <1>6a, <1>6b, <1>6c, TL!SMTT("r10")
<1>7. OAC_stack' BY <1>0, <1>3, TL!SMTT("r10") DEF OAC_stack, OAT_pc, OAEvPcs
<1>8. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_fp' /\ OAT_res' /\ OAS_ext' /\ OAS_nx'
  BY <1>4, TL!SMTT("r10") DEF OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_fp, OAT_res, OAS_ext, OAS_nx
<1>. QED BY <1>5, <1>6, <1>7, <1>8, TL!SMTT("r10")


LEMMA OA_A_waitInsStack == ASSUME OAInvA, NEW self \in Writer, waitIns(self) PROVE OAC_stack'
<1>. USE DEF OAInvA
<1>0. pc[self] = "waitIns" BY TL!SMTT("r10") DEF waitIns
<1>1. ei[self] = 1 /\ ej[self] = 1 /\ lo[self] = 0 BY <1>0, TL!SMTT("r10") DEF OAC_reset, OAEvPcs
<1>2. stack[self] = << >> BY <1>0, TL!SMTT("r10") DEF OAC_stack, OAEvPcs
<1>3. [procedure |-> "Evict", pc |-> "endEv", ei |-> ei[self], ej |-> ej[self], lo |-> lo[self]] = OASaved
  BY <1>1, TL!SMTT("r10") DEF OASaved
<1>4. << OASaved >> \o << >> = << OASaved >> BY TL!SMTT("r10")
<1>5. stack' = [stack EXCEPT ![self] = << OASaved >>] BY <1>2, <1>3, <1>4, TL!SMTT("r10") DEF waitIns
<1>6. pc' = [pc EXCEPT ![self] = "strIns"] BY TL!SMTT("r10") DEF waitIns
<1>. QED BY <1>5, <1>6, <1>0, TL!SMTT("r10") DEF OAC_stack, OAT_pc, OAEvPcs

LEMMA OA_InvA_Step == ASSUME OAInvA, [Next]_vars PROVE OAInvA'
<1>. USE DEF OAInvA
<1>1. ASSUME NEW self \in Writer, pick(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >> BY <1>1, TL!SMTT("r10") DEF pick
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAT_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>1, <2>0, TL!SMTT("r10") DEF pick, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>2. ASSUME NEW self \in Writer, put(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp >> BY <1>2, TL!SMTT("r10") DEF put
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAT_res, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>11. OAC_fp' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>2, <2>0, TL!SMTT("r10") DEF put, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>3. ASSUME NEW self \in Writer, waitEv(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>3, TL!SMTT("r10") DEF waitEv
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>3, <2>0, TL!SMTT("r10") DEF waitEv, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>3, <2>0, TL!SMTT("r10") DEF waitEv, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>3, <2>0, TL!SMTT("r10") DEF waitEv, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>3, <2>0, TL!SMTT("r10") DEF waitEv, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>3, <2>0, TL!SMTT("r10") DEF waitEv, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>4. ASSUME NEW self \in Writer, endWEv(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>4, TL!SMTT("r10") DEF endWEv
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>4, <2>0, TL!SMTT("r10") DEF endWEv, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>4, <2>0, TL!SMTT("r10") DEF endWEv, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>4, <2>0, TL!SMTT("r10") DEF endWEv, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>4, <2>0, TL!SMTT("r10") DEF endWEv, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>4, <2>0, TL!SMTT("r10") DEF endWEv, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>5. ASSUME NEW self \in Writer, chkSnc(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>5, TL!SMTT("r10") DEF chkSnc
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>5, <2>0, TL!SMTT("r10") DEF chkSnc, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>5, <2>0, TL!SMTT("r10") DEF chkSnc, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>5, <2>0, TL!SMTT("r10") DEF chkSnc, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>5, <2>0, TL!SMTT("r10") DEF chkSnc, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>5, <2>0, TL!SMTT("r10") DEF chkSnc, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>6. ASSUME NEW self \in Writer, cntns(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> BY <1>6, TL!SMTT("r10") DEF cntns
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>6, <2>0, TL!SMTT("r10") DEF cntns, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>6, <2>0, TL!SMTT("r10") DEF cntns, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>6, <2>0, TL!SMTT("r10") DEF cntns, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>6, <2>0, TL!SMTT("r10") DEF cntns, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>6, <2>0, TL!SMTT("r10") DEF cntns, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>7. ASSUME NEW self \in Writer, onSnc(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> BY <1>7, TL!SMTT("r10") DEF onSnc
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>7, <2>0, TL!SMTT("r10") DEF onSnc, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>7, <2>0, TL!SMTT("r10") DEF onSnc, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>7, <2>0, TL!SMTT("r10") DEF onSnc, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>7, <2>0, TL!SMTT("r10") DEF onSnc, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>7, <2>0, TL!SMTT("r10") DEF onSnc, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>8. ASSUME NEW self \in Writer, insrt(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result >> BY <1>8, TL!SMTT("r10") DEF insrt
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>8, <2>0, TL!SMTT("r10") DEF insrt, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>8, <2>0, TL!SMTT("r10") DEF insrt, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>8, <2>0, TL!SMTT("r10") DEF insrt, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>8, <2>0, TL!SMTT("r10") DEF insrt, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>8, <2>0, TL!SMTT("r10") DEF insrt, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>9. ASSUME NEW self \in Writer, isMth(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result, expected >> BY <1>9, TL!SMTT("r10") DEF isMth
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>9, <2>0, TL!SMTT("r10") DEF isMth, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>9, <2>0, TL!SMTT("r10") DEF isMth, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>9, <2>0, TL!SMTT("r10") DEF isMth, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>9, <2>0, TL!SMTT("r10") DEF isMth, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>9, <2>0, TL!SMTT("r10") DEF isMth, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>10. ASSUME NEW self \in Writer, cas(self) PROVE OAInvA'
  <2>0. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY <1>10, TL!SMTT("r10") DEF cas
  <2>1. OAT_tab' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAT_tab, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAT_hist, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>5. OAT_pc' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAT_res, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>11. OAC_fp' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>10, <2>0, OAAssumption, TL!SMTT("r10") DEF cas, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>11. ASSUME NEW self \in Writer, tryEv(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>11, TL!SMTT("r10") DEF tryEv
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>11, <2>0, TL!SMTT("r10") DEF tryEv, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>11, <2>0, TL!SMTT("r10") DEF tryEv, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>11, <2>0, TL!SMTT("r10") DEF tryEv, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>11, <2>0, TL!SMTT("r10") DEF tryEv, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>11, <2>0, TL!SMTT("r10") DEF tryEv, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>12. ASSUME NEW self \in Writer, waitIns(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >> BY <1>12, TL!SMTT("r10") DEF waitIns
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAT_ei, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>8. OAT_ej' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAT_ej, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>9. OAT_lo' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAT_lo, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>12. OAC_done' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>13. OAC_stack' BY <1>12, OA_A_waitInsStack, TL!SMTT("r10")
  <2>14. OAC_reset' BY <1>12, <2>0, TL!SMTT("r10") DEF waitIns, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet, OASaved
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>13. ASSUME NEW self \in Writer, endEv(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>13, TL!SMTT("r10") DEF endEv
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>13, <2>0, TL!SMTT("r10") DEF endEv, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>13, <2>0, TL!SMTT("r10") DEF endEv, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>13, <2>0, TL!SMTT("r10") DEF endEv, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>13, <2>0, TL!SMTT("r10") DEF endEv, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>13, <2>0, TL!SMTT("r10") DEF endEv, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>14. ASSUME NEW self \in Writer, strIns(self) PROVE OAInvA'
  <2>0. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ej, fp, index, result, expected >> BY <1>14, TL!SMTT("r10") DEF strIns
  <2>1. OAT_tab' BY <2>0, TL!SMTT("r10") DEF OAT_tab
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAT_ei, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>8. OAT_ej' BY <2>0, TL!SMTT("r10") DEF OAT_ej
  <2>9. OAT_lo' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAT_lo, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>14, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF strIns, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>15. ASSUME NEW self \in Writer, nestedIns(self) PROVE OAInvA'
  <2>0. UNCHANGED << external, newexternal, evict, waitCnt, history, stack, ei, lo, fp, index, result, expected >> BY <1>15, TL!SMTT("r10") DEF nestedIns
  <2>1. OAT_tab' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAT_tab, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <2>0, TL!SMTT("r10") DEF OAT_ei
  <2>8. OAT_ej' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAT_ej, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>15, <2>0, OA_ModRange, OAAssumption, TL!SMTT("r10") DEF nestedIns, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>16. ASSUME NEW self \in Writer, set(self) PROVE OAInvA'
  <2>0. UNCHANGED << external, newexternal, evict, waitCnt, history, stack, lo, fp, index, result, expected >> BY <1>16, TL!SMTT("r10") DEF set
  <2>1. OAT_tab' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAT_tab, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>2. OAT_ext' BY <2>0, TL!SMTT("r10") DEF OAT_ext
  <2>3. OAT_nx' BY <2>0, TL!SMTT("r10") DEF OAT_nx
  <2>4. OAT_hist' BY <2>0, TL!SMTT("r10") DEF OAT_hist
  <2>5. OAT_pc' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAT_pc, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>6. OAT_fp' BY <2>0, TL!SMTT("r10") DEF OAT_fp
  <2>7. OAT_ei' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAT_ei, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>8. OAT_ej' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAT_ej, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>9. OAT_lo' BY <2>0, TL!SMTT("r10") DEF OAT_lo
  <2>10. OAT_res' BY <2>0, TL!SMTT("r10") DEF OAT_res
  <2>11. OAC_fp' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAC_fp, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>12. OAC_done' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAC_done, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>13. OAC_stack' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAC_stack, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>14. OAC_reset' BY <1>16, <2>0, TL!SMTT("r10") DEF set, OAC_reset, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAEvPcs, OAPcSet
  <2>15. OAS_ext' BY <2>0, TL!SMTT("r10") DEF OAS_ext
  <2>16. OAS_nx' BY <2>0, TL!SMTT("r10") DEF OAS_nx
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, TL!SMTT("r10") DEF OAInvA
<1>17. ASSUME NEW self \in Writer, flush(self) PROVE OAInvA'
  BY <1>17, OA_A_flush, TL!SMTT("r10")
<1>18. ASSUME NEW self \in Writer, rtrn(self) PROVE OAInvA'
  BY <1>18, OA_A_rtrn, TL!SMTT("r10")
<1>19. ASSUME UNCHANGED vars PROVE OAInvA'
  <2>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, ei, ej, lo, fp, index, result, expected >> BY <1>19, TL!SMTT("r10") DEF vars
  <2>. QED BY <2>1, TL!SMTT("r10") DEF OAInvA, OAT_tab, OAT_ext, OAT_nx, OAT_hist, OAT_pc, OAT_fp, OAT_ei, OAT_ej, OAT_lo, OAT_res, OAC_fp, OAC_done, OAC_stack, OAC_reset, OAS_ext, OAS_nx
<1>20. ASSUME Terminating PROVE OAInvA' BY <1>20, <1>19, TL!SMTT("r10") DEF Terminating
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, TL!SMTT("r10") DEF Next, Evict, p, ProcSet

THEOREM OA_InvA_Spec == Spec => []OAInvA
<1>1. Init => OAInvA BY OA_InvA_Init, TL!SMTT("r10")
<1>2. OAInvA /\ [Next]_vars => OAInvA' BY OA_InvA_Step, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec

OABPcs == {"pick", "put", "chkSnc", "insrt", "isMth", "cas", "Done"}

B_ev == evict = FALSE
B_ext == external = << >>
B_nx == newexternal = << >>
B_wc == waitCnt = 0
B_idx == index \in [Writer -> Int]
B_exp == expected \in [Writer -> Int \cup {empty}]
B_pc == \A w \in Writer : pc[w] \in OABPcs
B_i0 == \A w \in Writer : pc[w] \in {"chkSnc", "insrt", "isMth", "cas"} => index[w] = 0
B_tab == \A q \in 1..K : table[q] = empty \/ (table[q] \in history /\ idx(table[q], 0) = q)
B_hist == \A g \in history : table[idx(g, 0)] = g
B_mth == \A w \in Writer : pc[w] = "isMth" => table[idx(fp[w], 0)] = fp[w]
B_cas == \A w \in Writer : pc[w] = "cas" => expected[w] = empty

OAInvB == /\ B_ev /\ B_ext /\ B_nx /\ B_wc /\ B_idx /\ B_exp /\ B_pc
          /\ B_i0 /\ B_tab /\ B_hist /\ B_mth /\ B_cas

LEMMA OA_B_Init == Init => OAInvB
<1>. SUFFICES ASSUME Init PROVE OAInvB BY TL!SMTT("r10")
<1>1. B_ev /\ B_ext /\ B_nx /\ B_wc /\ B_idx /\ B_exp BY OAAssumption, TL!SMTT("r10") DEF Init, ProcSet, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp
<1>2. B_pc /\ B_i0 /\ B_mth /\ B_cas BY TL!SMTT("r10") DEF Init, ProcSet, B_pc, B_i0, B_mth, B_cas, OABPcs
<1>3. B_tab /\ B_hist BY TL!SMTT("r10") DEF Init, B_tab, B_hist
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r10") DEF OAInvB

LEMMA OA_FpsIdx == \A g \in fps : idx(g, 0) \in 1..K /\ g \in Int /\ g # empty /\ g > 0
  BY OA_IdxRange, OAAssumption, EmptyNotInt, TL!SMTT("r10")

LEMMA OA_B_Step == ASSUME OARegB, OAInvA, OAInvB, [Next]_vars, OAInvA' PROVE OAInvB'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset BY TL!SMTT("r10") DEF OAInvA
<1>c. B_ev /\ B_ext /\ B_nx /\ B_wc /\ B_idx /\ B_exp /\ B_pc /\ B_i0 /\ B_tab /\ B_hist /\ B_mth /\ B_cas BY TL!SMTT("r10") DEF OAInvB
<1>0. L >= 1 /\ L \in Nat BY OAAssumption, TL!SMTT("r10") DEF OARegB
<1>1. ASSUME NEW self \in Writer, pick(self) PROVE OAInvB'
  <2>1. pc[self] = "pick" BY <1>1, TL!SMTT("r10") DEF pick
  <2>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >> BY <1>1, TL!SMTT("r10") DEF pick
  <2>3. PICK np \in {"Done", "put"} : pc' = [pc EXCEPT ![self] = np] BY <1>1, TL!SMTT("r10") DEF pick
  <2>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] BY <1>1, <2>3, <1>a, TL!SMTT("r10") DEF pick, OAT_pc, OAT_fp
  <2>5. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_exp' /\ B_tab' /\ B_hist'
    BY <2>2, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_tab, B_hist
  <2>6. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <2>2, <2>3, <2>4, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, OABPcs, OAT_pc
  <2>. QED BY <2>5, <2>6, TL!SMTT("r10") DEF OAInvB
<1>2. ASSUME NEW self \in Writer, put(self) PROVE OAInvB'
  <2>1. pc[self] = "put" /\ evict = FALSE BY <1>2, <1>c, TL!SMTT("r10") DEF put, B_ev
  <2>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp >> BY <1>2, <2>1, TL!SMTT("r10") DEF put
  <2>3. pc' = [pc EXCEPT ![self] = "chkSnc"] /\ index' = [index EXCEPT ![self] = 0]
        /\ expected' = [expected EXCEPT ![self] = L]
    BY <1>2, <2>1, TL!SMTT("r10") DEF put
  <2>5. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_tab' /\ B_hist'
    BY <2>2, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_tab, B_hist
  <2>6. B_idx' /\ B_exp' BY <2>3, <1>c, <1>0, TL!SMTT("r10") DEF B_idx, B_exp
  <2>7. B_pc' /\ B_mth' BY <2>2, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_mth, OABPcs, OAT_pc
  <2>8. B_i0' BY <2>2, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_i0, B_idx, OAT_pc
  <2>9. B_cas' BY <2>2, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_cas, B_exp, OAT_pc
  <2>. QED BY <2>5, <2>6, <2>7, <2>8, <2>9, TL!SMTT("r10") DEF OAInvB
<1>5. ASSUME NEW self \in Writer, chkSnc(self) PROVE OAInvB'
  <2>1. pc[self] = "chkSnc" /\ external = << >> BY <1>5, <1>c, TL!SMTT("r10") DEF chkSnc, B_ext
  <2>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY <1>5, TL!SMTT("r10") DEF chkSnc
  <2>3. pc' = [pc EXCEPT ![self] = "insrt"] BY <1>5, <2>1, TL!SMTT("r10") DEF chkSnc
  <2>5. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_exp' /\ B_tab' /\ B_hist'
    BY <2>2, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_tab, B_hist
  <2>6. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <2>1, <2>2, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, OABPcs, OAT_pc
  <2>. QED BY <2>5, <2>6, TL!SMTT("r10") DEF OAInvB
<1>8. ASSUME NEW self \in Writer, insrt(self) PROVE OAInvB'
  <2>. DEFINE f == fp[self]
  <2>1. pc[self] = "insrt" /\ index[self] = 0 /\ f \in fps BY <1>8, <1>a, <1>c, TL!SMTT("r10") DEF insrt, B_i0, OAC_fp
  <2>2. idx(f, 0) \in 1..K /\ f \in Int /\ f # empty /\ f > 0 BY <2>1, OA_FpsIdx, TL!SMTT("r10")
  <2>3. table[idx(f, 0)] = empty \/ table[idx(f, 0)] = f
    <3>1. table[idx(f, 0)] = empty \/ (table[idx(f, 0)] \in history /\ idx(table[idx(f, 0)], 0) = idx(f, 0))
      BY <2>2, <1>c, TL!SMTT("r10") DEF B_tab
    <3>. QED BY <3>1, <2>1, <1>a, OA_HomeInj, TL!SMTT("r10") DEF OAT_hist
  <2>4. expected' = [expected EXCEPT ![self] = table[idx(f, 0)]] BY <1>8, <2>1, <1>0, TL!SMTT("r10") DEF insrt
  <2>5. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result >> BY <1>8, TL!SMTT("r10") DEF insrt
  <2>6. expected'[self] = table[idx(f, 0)] BY <2>4, <1>c, TL!SMTT("r10") DEF B_exp
  <2>7. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_tab' /\ B_hist'
    BY <2>5, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_tab, B_hist
  <2>8. B_exp' BY <2>4, <2>2, <1>a, <1>c, TL!SMTT("r10") DEF B_exp, OAT_tab
  <2>9. CASE table[idx(f, 0)] = empty
    <3>1. pc' = [pc EXCEPT ![self] = "cas"] BY <1>8, <2>1, <2>6, <2>9, <1>0, TL!SMTT("r10") DEF insrt
    <3>2. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <3>1, <2>1, <2>4, <2>5, <2>6, <2>9, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, B_exp, OABPcs, OAT_pc
    <3>. QED BY <2>7, <2>8, <3>2, TL!SMTT("r10") DEF OAInvB
  <2>10. CASE table[idx(f, 0)] = f
    <3>1. pc' = [pc EXCEPT ![self] = "isMth"] BY <1>8, <2>1, <2>2, <2>6, <2>10, <1>0, TL!SMTT("r10") DEF insrt
    <3>2. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <3>1, <2>1, <2>4, <2>5, <2>10, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, B_exp, OABPcs, OAT_pc
    <3>. QED BY <2>7, <2>8, <3>2, TL!SMTT("r10") DEF OAInvB
  <2>. QED BY <2>3, <2>9, <2>10, TL!SMTT("r10")
<1>9. ASSUME NEW self \in Writer, isMth(self) PROVE OAInvB'
  <2>1. pc[self] = "isMth" /\ index[self] = 0 /\ table[idx(fp[self], 0)] = fp[self]
    BY <1>9, <1>c, TL!SMTT("r10") DEF isMth, B_i0, B_mth
  <2>2. isMatch(fp[self], idx(fp[self], index[self]), table) BY <2>1, TL!SMTT("r10") DEF isMatch
  <2>3. pc' = [pc EXCEPT ![self] = "pick"] /\ index' = index BY <1>9, <2>2, TL!SMTT("r10") DEF isMth
  <2>4. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result, expected >> BY <1>9, TL!SMTT("r10") DEF isMth
  <2>5. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_exp' /\ B_tab' /\ B_hist'
    BY <2>3, <2>4, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_tab, B_hist
  <2>6. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <2>3, <2>4, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, OABPcs, OAT_pc
  <2>. QED BY <2>5, <2>6, TL!SMTT("r10") DEF OAInvB
<1>10. ASSUME NEW self \in Writer, cas(self) PROVE OAInvB'
  <2>. DEFINE f == fp[self]  h == idx(f, 0)
  <2>1. pc[self] = "cas" /\ index[self] = 0 /\ f \in fps /\ expected[self] = empty
    BY <1>10, <1>a, <1>c, TL!SMTT("r10") DEF cas, B_i0, B_cas, OAC_fp
  <2>2. h \in 1..K /\ f \in Int /\ f # empty /\ f > 0 BY <2>1, OA_FpsIdx, TL!SMTT("r10")
  <2>3. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY <1>10, TL!SMTT("r10") DEF cas
  <2>4. CASE table[h] = expected[self]
    <3>1. table' = [table EXCEPT ![h] = f] /\ history' = history \cup {f} /\ pc' = [pc EXCEPT ![self] = "pick"]
      BY <1>10, <2>1, <2>4, <1>a, TL!SMTT("r10") DEF cas, OAT_res
    <3>2. table[h] = empty BY <2>1, <2>4, TL!SMTT("r10")
    <3>4. \A g \in history : g # f => idx(g, 0) # h BY <2>1, <1>a, OA_HomeInj, TL!SMTT("r10") DEF OAT_hist
    <3>5. \A w \in Writer : pc[w] = "isMth" => idx(fp[w], 0) # h
      <4>. SUFFICES ASSUME NEW w \in Writer, pc[w] = "isMth", idx(fp[w], 0) = h PROVE FALSE BY TL!SMTT("r10")
      <4>1. fp[w] \in fps BY <1>a, TL!SMTT("r10") DEF OAC_fp
      <4>2. table[h] = fp[w] BY <1>c, TL!SMTT("r10") DEF B_mth
      <4>. QED BY <4>1, <4>2, <3>2, OAAssumption, TL!SMTT("r10")
    <3>6. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_exp' BY <2>3, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_exp
    <3>7. B_pc' /\ B_i0' /\ B_cas' BY <3>1, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_cas, OABPcs, OAT_pc
    <3>8. B_tab'
      <4>. SUFFICES ASSUME NEW q \in 1..K PROVE table'[q] = empty \/ (table'[q] \in history' /\ idx(table'[q], 0) = q) BY TL!SMTT("r10") DEF B_tab
      <4>1. CASE q = h BY <4>1, <3>1, <2>2, <1>a, TL!SMTT("r10") DEF OAT_tab
      <4>2. CASE q # h BY <4>2, <3>1, <1>a, <1>c, TL!SMTT("r10") DEF OAT_tab, B_tab
      <4>. QED BY <4>1, <4>2, TL!SMTT("r10")
    <3>9. B_hist'
      <4>. SUFFICES ASSUME NEW g \in history' PROVE table'[idx(g, 0)] = g BY TL!SMTT("r10") DEF B_hist
      <4>1. CASE g = f BY <4>1, <3>1, <2>2, <1>a, TL!SMTT("r10") DEF OAT_tab
      <4>2. CASE g # f
        <5>1. g \in history /\ g \in fps BY <4>2, <3>1, <1>a, TL!SMTT("r10") DEF OAT_hist
        <5>2. idx(g, 0) # h /\ idx(g, 0) \in 1..K BY <5>1, <4>2, <3>4, OA_FpsIdx, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>2, <3>1, <1>a, <1>c, TL!SMTT("r10") DEF OAT_tab, B_hist
      <4>. QED BY <4>1, <4>2, TL!SMTT("r10")
    <3>10. B_mth'
      <4>. SUFFICES ASSUME NEW w \in Writer, pc'[w] = "isMth" PROVE table'[idx(fp'[w], 0)] = fp'[w] BY TL!SMTT("r10") DEF B_mth
      <4>1. w # self /\ pc[w] = "isMth" BY <3>1, <1>a, TL!SMTT("r10") DEF OAT_pc
      <4>2. idx(fp[w], 0) # h /\ fp'[w] = fp[w] BY <4>1, <3>5, <2>3, TL!SMTT("r10")
      <4>3. fp[w] \in fps BY <4>1, <1>a, TL!SMTT("r10") DEF OAC_fp
      <4>. QED BY <4>1, <4>2, <4>3, <3>1, <1>a, <1>c, OA_FpsIdx, TL!SMTT("r10") DEF OAT_tab, B_mth
    <3>. QED BY <3>6, <3>7, <3>8, <3>9, <3>10, TL!SMTT("r10") DEF OAInvB
  <2>5. CASE table[h] # expected[self]
    <3>1. table' = table /\ history' = history /\ pc' = [pc EXCEPT ![self] = "insrt"]
      BY <1>10, <2>1, <2>5, <1>a, TL!SMTT("r10") DEF cas, OAT_res
    <3>6. B_ev' /\ B_ext' /\ B_nx' /\ B_wc' /\ B_idx' /\ B_exp' /\ B_tab' /\ B_hist'
      BY <3>1, <2>3, <1>c, TL!SMTT("r10") DEF B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_tab, B_hist
    <3>7. B_pc' /\ B_i0' /\ B_mth' /\ B_cas' BY <3>1, <2>1, <2>3, <1>a, <1>c, TL!SMTT("r10") DEF B_pc, B_i0, B_mth, B_cas, OABPcs, OAT_pc
    <3>. QED BY <3>6, <3>7, TL!SMTT("r10") DEF OAInvB
  <2>. QED BY <2>4, <2>5, TL!SMTT("r10")
<1>20. ASSUME NEW self \in Writer,
              \/ waitEv(self) \/ endWEv(self) \/ cntns(self) \/ onSnc(self) \/ tryEv(self)
              \/ waitIns(self) \/ endEv(self) \/ strIns(self) \/ nestedIns(self) \/ set(self)
              \/ flush(self) \/ rtrn(self)
       PROVE FALSE
  <2>1. pc[self] \in OABPcs BY <1>c, TL!SMTT("r10") DEF B_pc
  <2>. QED BY <1>20, <2>1, TL!SMTT("r10") DEF OABPcs, waitEv, endWEv, cntns, onSnc, tryEv, waitIns, endEv, strIns, nestedIns, set, flush, rtrn
<1>21. ASSUME UNCHANGED vars PROVE OAInvB'
  <2>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, ei, ej, lo, fp, index, result, expected >>
    BY <1>21, TL!SMTT("r10") DEF vars
  <2>. QED BY <2>1, <1>c, TL!SMTT("r10") DEF OAInvB, B_ev, B_ext, B_nx, B_wc, B_idx, B_exp, B_pc, B_i0, B_tab, B_hist, B_mth, B_cas
<1>22. ASSUME Terminating PROVE OAInvB' BY <1>22, <1>21, TL!SMTT("r10") DEF Terminating
<1>. QED BY <1>1, <1>2, <1>5, <1>8, <1>9, <1>10, <1>20, <1>21, <1>22, TL!SMTT("r10") DEF Next, Evict, p, ProcSet

THEOREM OA_B_Spec == ASSUME OARegB PROVE Spec => [](OAInvA /\ OAInvB)
<1>1. Init => OAInvA /\ OAInvB BY OA_InvA_Init, OA_B_Init, TL!SMTT("r10")
<1>2. OAInvA /\ OAInvB /\ [Next]_vars => (OAInvA /\ OAInvB)'
  <2>. SUFFICES ASSUME OAInvA, OAInvB, [Next]_vars PROVE (OAInvA /\ OAInvB)' BY TL!SMTT("r10")
  <2>1. OAInvA' BY OA_InvA_Step, TL!SMTT("r10")
  <2>2. OAInvB' BY <2>1, OA_B_Step, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec

LEMMA OA_B_Props == ASSUME OARegB, OAInvA, OAInvB PROVE Contains /\ Duplicates /\ Consistent
<1>a. OAT_tab /\ OAT_hist /\ OAT_lo BY TL!SMTT("r10") DEF OAInvA
<1>c. B_ev /\ B_ext /\ B_nx /\ B_wc /\ B_idx /\ B_exp /\ B_pc /\ B_i0 /\ B_tab /\ B_hist /\ B_mth /\ B_cas BY TL!SMTT("r10") DEF OAInvB
<1>1. Contains
  <2>1. ASSUME NEW f \in history PROVE contains(f, table, external, L)
    <3>1. f \in fps BY <1>a, TL!SMTT("r10") DEF OAT_hist
    <3>2. table[idx(f, 0)] = f BY <1>c, TL!SMTT("r10") DEF B_hist
    <3>3. isMatch(f, idx(f, 0), table) BY <3>2, TL!SMTT("r10") DEF isMatch
    <3>4. 0 \in 0..L BY OAAssumption, TL!SMTT("r10")
    <3>. QED BY <3>3, <3>4, TL!SMTT("r10") DEF contains
  <2>2. ASSUME NEW f \in fps \ history PROVE ~contains(f, table, external, L)
    <3>1. f \in Int /\ f # empty /\ f > 0 BY OA_FpsIdx, TL!SMTT("r10")
    <3>2. \A i \in 0..L : ~isMatch(f, idx(f, i), table)
      <4>. SUFFICES ASSUME NEW i \in 0..L, isMatch(f, idx(f, i), table) PROVE FALSE BY TL!SMTT("r10")
      <4>1. idx(f, i) \in 1..K BY OA_IdxRange, <3>1, OAAssumption, TL!SMTT("r10")
      <4>2. table[idx(f, i)] = empty \/ (table[idx(f, i)] \in history) BY <4>1, <1>c, TL!SMTT("r10") DEF B_tab
      <4>3. history \subseteq fps BY <1>a, TL!SMTT("r10") DEF OAT_hist
      <4>. QED BY <4>2, <4>3, <3>1, OAAssumption, EmptyNotInt, TL!SMTT("r20") DEF isMatch
    <3>3. ~(\E i \in 1..Len(external) : external[i] = f) BY <1>c, TL!SMTT("r10") DEF B_ext
    <3>4. evict = FALSE BY <1>c, TL!SMTT("r10") DEF B_ev
    <3>. QED BY <3>2, <3>3, <3>4, TL!SMTT("r10") DEF contains
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF Contains
<1>2. Duplicates
  <2>. SUFFICES ASSUME NEW i \in 1..K, NEW j \in (i+1)..K, table[i] # empty, table[j] # empty,
                      abs(table[i]) = abs(table[j])
               PROVE FALSE
    BY TL!SMTT("r10") DEF Duplicates
  <2>1. j \in 1..K /\ i # j BY OAAssumption, TL!SMTT("r10")
  <2>2. table[i] \in history /\ idx(table[i], 0) = i /\ table[j] \in history /\ idx(table[j], 0) = j
    BY <2>1, <1>c, TL!SMTT("r10") DEF B_tab
  <2>3. table[i] \in Nat /\ table[j] \in Nat BY <2>2, <1>a, OAAssumption, TL!SMTT("r10") DEF OAT_hist
  <2>4. table[i] = table[j] BY <2>3, TL!SMTT("r10") DEF abs
  <2>. QED BY <2>1, <2>2, <2>4, TL!SMTT("r10")
<1>3. Consistent
  <2>. SUFFICES ASSUME NEW f \in history
               PROVE /\ containedInTable(f) => ~containsElem(external, f)
                     /\ containedInTable(f * (-1)) => containsElem(external, f)
                     /\ ~containedInTable(f) => containsElem(external, f)
    BY TL!SMTT("r10") DEF Consistent
  <2>1. f \in fps /\ f \in Int /\ f > 0 /\ f # empty BY <1>a, OA_FpsIdx, TL!SMTT("r10") DEF OAT_hist
  <2>2. ~containsElem(external, f) BY <1>c, TL!SMTT("r10") DEF B_ext, containsElem
  <2>3. containedInTable(f)
    <3>1. abs(f) = f BY <2>1, TL!SMTT("r10") DEF abs
    <3>2. table[idx(f, 0)] = f BY <1>c, TL!SMTT("r10") DEF B_hist
    <3>3. 0 \in 0..L BY OAAssumption, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, <3>3, TL!SMTT("r10") DEF containedInTable
  <2>4. ~containedInTable(f * (-1))
    <3>. SUFFICES ASSUME NEW l \in 0..L, table[idx(abs(f * (-1)), l)] = f * (-1) PROVE FALSE
      BY TL!SMTT("r10") DEF containedInTable
    <3>1. abs(f * (-1)) = f BY <2>1, TL!SMTT("r10") DEF abs
    <3>2. idx(f, l) \in 1..K BY OA_IdxRange, <2>1, OAAssumption, TL!SMTT("r10")
    <3>3. table[idx(f, l)] = empty \/ table[idx(f, l)] \in history BY <3>2, <1>c, TL!SMTT("r10") DEF B_tab
    <3>. QED BY <3>1, <3>3, <2>1, <1>a, OAAssumption, EmptyNotInt, TL!SMTT("r20") DEF OAT_hist
  <2>. QED BY <2>2, <2>3, <2>4, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r10")

OAHoldPcs == OAEvPcs \cup {"waitIns", "endEv"}
OAWaitPcs == {"waitEv", "endWEv"}
OAEvEnd == OAEvPcs \cup {"endEv"}
OAWaitPut == OAWaitPcs \cup {"put"}
OAInsPcs == {"insrt", "isMth", "cas"}
OAScanPcs == {"cntns", "onSnc"}
OANeg == {-g : g \in fps}
OAVals == fps \cup OANeg \cup {empty}
OASl(k) == mod(k, K)

OATabOK(T, H, E, N) ==
  /\ T \in [1..K -> OAVals]
  /\ \A q \in 1..K : T[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  /\ \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] # empty
  /\ \A q1, q2 \in 1..K : (q1 # q2 /\ T[q1] # empty /\ T[q2] # empty) => abs(T[q1]) # abs(T[q2])
  /\ \A q \in 1..K : T[q] \in fps => (T[q] \notin OARng(E) /\ T[q] \notin OARng(N))
  /\ \A q \in 1..K : T[q] \in OANeg => (-T[q] \in OARng(E) \cup OARng(N))
  /\ \A f \in H : (\E q \in 1..K : T[q] # empty /\ abs(T[q]) = f) \/ f \in OARng(E)
  /\ \A q \in 1..K : T[q] # empty => abs(T[q]) \in H

OAScanOK(T, f, i, x, pcv) ==
  /\ i \in 0..L
  /\ x \in 0..L
  /\ pcv = "onSnc" => x <= i
  /\ \A k \in 0..(i-1) : T[OASl(k)] # empty
  /\ \A k \in 0..(i-1) : k < x => (T[OASl(k)] \in fps /\ T[OASl(k)] # f)
  /\ \A j \in 0..(L-1) : T[OASl(j)] = f =>
        \/ (pcv = "cntns" /\ j >= i)
        \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)

OAInsOK(T, E, f, i, x, pcv) ==
  /\ i \in 0..L
  /\ \A k \in 0..(i-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f
  /\ \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps
  /\ f \notin OARng(E)
  /\ pcv = "isMth" => (i < L /\ T[OASl(i)] \in fps)
  /\ pcv = "cas" => (i < L /\ x \in OAVals /\ x \notin fps)

OATStar(e) == [table EXCEPT ![OASl(ej[e] + 1)] = lo[e]]
OAMerge(E, N) == \A x \in OARng(E) : x <= largestElem(N) => x \in OARng(N)

C_tab == table \in [1..K -> OAVals]
C_idx == index \in [Writer -> Int]
C_exp == expected \in [Writer -> Int \cup {empty}]
C_ev == evict \in BOOLEAN
C_lo == lo \in [Writer -> OAVals \cup {0}]
C_th == \A q \in 1..K : table[q] # empty => abs(table[q]) \in history
C_eh == OARng(external) \subseteq history
C_nh == OARng(newexternal) \subseteq history
C_loh == \A w \in Writer : lo[w] \in {0, empty} \cup history \cup {-g : g \in history}
C_mg == OAMerge(external, newexternal)
C_evh == evict = (\E w \in Writer : pc[w] \in OAHoldPcs)
C_uh == \A w1, w2 \in Writer : (pc[w1] \in OAHoldPcs /\ pc[w2] \in OAHoldPcs) => w1 = w2
C_wc == waitCnt = Cardinality({w \in Writer : pc[w] \in OAWaitPcs})
C_mx == \A e \in Writer : pc[e] \in OAEvEnd => \A w \in Writer \ {e} : pc[w] \in OAWaitPut
C_nx == (\A w \in Writer : pc[w] # "flush") => newexternal = << >>
OAEvOK(e) ==
  /\ pc[e] = "strIns" => ej[e] = ei[e]
  /\ pc[e] \in {"nestedIns", "set"} =>
        /\ (lo[e] \in fps \/ table[OASl(ej[e] + 1)] = lo[e])
        /\ OATabOK(OATStar(e), history, external, newexternal)
OAWrOK(w) ==
  /\ pc[w] = "chkSnc" => (index[w] = 0 /\ expected[w] = L)
  /\ pc[w] \in OAScanPcs => OAScanOK(table, fp[w], index[w], expected[w], pc[w])
  /\ pc[w] \in OAInsPcs => OAInsOK(table, external, fp[w], index[w], expected[w], pc[w])

C_e == \A e \in Writer : OAEvOK(e)
C_t1 == (\A w \in Writer : pc[w] \notin {"nestedIns", "set"}) => OATabOK(table, history, external, newexternal)
C_w == \A w \in Writer : OAWrOK(w)

OAInvC == /\ C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo
          /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg
          /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx
          /\ C_e /\ C_t1 /\ C_w

LEMMA OA_SlRange == \A n \in Int : OASl(n) \in 1..K
  BY OA_ModRange, TL!SMTT("r10") DEF OASl

LEMMA OA_LK == L >= 1 => (K >= 2 /\ L < K)
  BY OAAssumption, TL!SMTT("r10")

LEMMA OA_ModSmall == \A k \in Int, n \in Int : (n > 0 /\ 0 <= k /\ k < n) => k % n = k
  BY TL!SMTT("r10")

LEMMA OA_ModZero == \A n \in Nat \ {0} : 0 % n = 0
  BY TL!SMTT("r10")

LEMMA OA_SlVal == ASSUME L >= 1 PROVE /\ OASl(0) = K
                                      /\ \A k \in 1..L : OASl(k) = k
<1>1. K >= 2 /\ L < K /\ K \in Nat \ {0} /\ L \in Nat BY OA_LK, OAAssumption, TL!SMTT("r10")
<1>2. 0 % K = 0 BY <1>1, OA_ModZero, TL!SMTT("r10")
<1>3. OASl(0) = K BY <1>2, TL!SMTT("r10") DEF OASl, mod
<1>4. \A k \in 1..L : k % K = k BY <1>1, OA_ModSmall, TL!SMTT("r10")
<1>5. \A k \in 1..L : OASl(k) = k BY <1>4, <1>1, TL!SMTT("r10") DEF OASl, mod
<1>. QED BY <1>3, <1>5, TL!SMTT("r10")

LEMMA OA_SlInj == ASSUME L >= 1 PROVE \A k1, k2 \in 0..L : OASl(k1) = OASl(k2) => k1 = k2
<1>1. K >= 2 /\ L < K /\ K \in Nat /\ L \in Nat BY OA_LK, OAAssumption, TL!SMTT("r10")
<1>2. \A k \in 0..L : OASl(k) = IF k = 0 THEN K ELSE k
  <2>. SUFFICES ASSUME NEW k \in 0..L PROVE OASl(k) = IF k = 0 THEN K ELSE k BY TL!SMTT("r10")
  <2>1. CASE k = 0 BY <2>1, OA_SlVal, TL!SMTT("r10")
  <2>2. CASE k # 0
    <3>1. k \in 1..L BY <2>2, <1>1, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, OA_SlVal, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. SUFFICES ASSUME NEW k1 \in 0..L, NEW k2 \in 0..L, OASl(k1) = OASl(k2) PROVE k1 = k2 BY TL!SMTT("r10")
<1>3. OASl(k1) = (IF k1 = 0 THEN K ELSE k1) /\ OASl(k2) = (IF k2 = 0 THEN K ELSE k2) BY <1>2, TL!SMTT("r10")
<1>. QED BY <1>3, <1>1, TL!SMTT("r10")

LEMMA OA_NegFacts == /\ \A g \in fps : g \in Int /\ g > 0 /\ g # empty /\ abs(g) = g
                     /\ \A g \in fps : -g \in Int /\ -g < 0 /\ -g # empty /\ abs(-g) = g /\ -g \notin fps
                     /\ \A v \in OANeg : v \in Int /\ v < 0 /\ v # empty /\ -v \in fps /\ abs(v) = -v /\ v \notin fps
                     /\ empty \notin OANeg /\ empty \notin fps
  BY OAAssumption, EmptyNotInt, TL!SMTT("r10") DEF abs, OANeg

LEMMA OA_SwapTabOK ==
  ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N),
         NEW a \in 1..K, NEW b \in 1..K, a # b, T[a] \in fps, T[b] \in fps
  PROVE OATabOK([T EXCEPT ![a] = T[b], ![b] = T[a]], H, E, N)
<1>. DEFINE T2 == [T EXCEPT ![a] = T[b], ![b] = T[a]]
            sg(q) == IF q = a THEN b ELSE IF q = b THEN a ELSE q
<1>1. T \in [1..K -> OAVals] BY TL!SMTT("r10") DEF OATabOK
<1>2. \A q \in 1..K : T2[q] = T[sg(q)] /\ sg(q) \in 1..K /\ sg(sg(q)) = q BY <1>1, TL!SMTT("r10")
<1>3. \A q1, q2 \in 1..K : sg(q1) = sg(q2) => q1 = q2 BY TL!SMTT("r10")
<1>4. \A q \in 1..K : (T2[q] # empty) <=> (T[q] # empty) BY <1>1, <1>2, OA_NegFacts, TL!SMTT("r10")
<1>. HIDE DEF T2, sg
<1>t1. T2 \in [1..K -> OAVals] BY <1>1, TL!SMTT("r10") DEF T2
<1>t2. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k) BY <1>4, TL!SMTT("r10") DEF OATabOK
<1>t3. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
               PROVE T2[OASl(k)] # empty BY TL!SMTT("r10")
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, TL!SMTT("r10") DEF OATabOK
<1>t4. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  <2>. SUFFICES ASSUME NEW q1 \in 1..K, NEW q2 \in 1..K, q1 # q2, T2[q1] # empty, T2[q2] # empty
               PROVE abs(T2[q1]) # abs(T2[q2]) BY TL!SMTT("r10")
  <2>1. sg(q1) # sg(q2) /\ sg(q1) \in 1..K /\ sg(q2) \in 1..K BY <1>2, <1>3, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>2, TL!SMTT("r10") DEF OATabOK
<1>t5. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N))
  BY <1>2, TL!SMTT("r10") DEF OATabOK
<1>t6. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(N))
  BY <1>2, TL!SMTT("r10") DEF OATabOK
<1>t7. \A f \in H : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f) \/ f \in OARng(E)
  <2>. SUFFICES ASSUME NEW f \in H, \E q \in 1..K : T[q] # empty /\ abs(T[q]) = f
               PROVE \E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f
    BY TL!SMTT("r10") DEF OATabOK
  <2>1. PICK q \in 1..K : T[q] # empty /\ abs(T[q]) = f BY TL!SMTT("r10")
  <2>2. T2[sg(q)] = T[q] /\ sg(q) \in 1..K BY <1>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>t8. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H BY <1>2, TL!SMTT("r10") DEF OATabOK
<1>. QED BY <1>t1, <1>t2, <1>t3, <1>t4, <1>t5, <1>t6, <1>t7, <1>t8, TL!SMTT("r10") DEF OATabOK, T2

LEMMA OA_CasTabOK ==
  ASSUME NEW T, NEW H, NEW E, OATabOK(T, H, E, << >>),
         NEW i \in 0..(L-1), NEW f \in fps, f \notin OARng(E),
         T[OASl(i)] \notin fps,
         \A k \in 0..(i-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f,
         \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps
  PROVE OATabOK([T EXCEPT ![OASl(i)] = f], H \cup {f}, E, << >>)
<1>. DEFINE s == OASl(i)
            T2 == [T EXCEPT ![s] = f]
<1>0. L >= 1 /\ L \in Nat BY OAAssumption, TL!SMTT("r10")
<1>1. T \in [1..K -> OAVals] /\ s \in 1..K BY OA_SlRange, TL!SMTT("r10") DEF OATabOK
<1>2. \A k1, k2 \in 0..L : OASl(k1) = OASl(k2) => k1 = k2 BY <1>0, OA_SlInj, TL!SMTT("r10")
<1>3. T2[s] = f /\ \A q \in 1..K : q # s => T2[q] = T[q] BY <1>1, TL!SMTT("r10")
<1>4. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
<1>5. f \in Int /\ f # empty /\ abs(f) = f /\ f \notin OANeg BY OA_NegFacts, TL!SMTT("r10")
<1>. HIDE DEF s, T2
<1>t1. T2 \in [1..K -> OAVals] BY <1>1, <1>5, TL!SMTT("r10") DEF T2, OAVals
<1>t2. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k)
  BY <1>3, TL!SMTT("r10") DEF OATabOK, s
<1>t3. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
               PROVE T2[OASl(k)] # empty BY TL!SMTT("r10")
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>2. CASE OASl(k) = s BY <2>2, <1>3, <1>5, TL!SMTT("r10")
  <2>3. CASE OASl(k) # s
    <3>1. T2[OASl(k)] = T[OASl(k)] BY <2>3, <2>1, <1>3, TL!SMTT("r10")
    <3>2. CASE j = i
      <4>1. k \in 0..(i-1) BY <3>2, TL!SMTT("r10")
      <4>. QED BY <4>1, <3>1, OA_NegFacts, TL!SMTT("r10")
    <3>3. CASE j # i
      <4>1. OASl(j) # s BY <3>3, <1>2, <1>0, TL!SMTT("r10") DEF s
      <4>2. T[OASl(j)] # empty BY <4>1, <2>1, <1>3, TL!SMTT("r10")
      <4>. QED BY <4>2, <3>1, TL!SMTT("r10") DEF OATabOK
    <3>. QED BY <3>2, <3>3, TL!SMTT("r10")
  <2>. QED BY <2>2, <2>3, TL!SMTT("r10")
<1>6. \A q \in 1..K : q # s /\ T[q] # empty => abs(T[q]) # f
  <2>. SUFFICES ASSUME NEW q \in 1..K, q # s, T[q] # empty, abs(T[q]) = f PROVE FALSE BY TL!SMTT("r10")
  <2>1. T[q] \in fps \/ T[q] \in OANeg BY <1>1, TL!SMTT("r10") DEF OAVals
  <2>2. CASE T[q] \in OANeg
    <3>1. -T[q] = f BY <2>2, OA_NegFacts, TL!SMTT("r10")
    <3>2. -T[q] \in OARng(E) \cup OARng(<< >>) BY <2>2, TL!SMTT("r10") DEF OATabOK
    <3>. QED BY <3>1, <3>2, <1>4, TL!SMTT("r10")
  <2>3. CASE T[q] \in fps
    <3>1. T[q] = f BY <2>3, OA_NegFacts, TL!SMTT("r10")
    <3>2. PICK j \in 0..(L-1) : q = OASl(j) BY TL!SMTT("r10") DEF OATabOK
    <3>3. j # i BY <3>2, TL!SMTT("r10") DEF s
    <3>4. CASE j < i BY <3>1, <3>2, <3>4, <1>0, TL!SMTT("r10")
    <3>5. CASE j > i
      <4>1. \A k \in 0..(j-1) : T[OASl(k)] \in fps BY <3>1, <3>2, TL!SMTT("r10")
      <4>2. i \in 0..(j-1) BY <3>5, <1>0, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>2, TL!SMTT("r10") DEF s
    <3>. QED BY <3>3, <3>4, <3>5, <1>0, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r10")
<1>t4. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  <2>. SUFFICES ASSUME NEW q1 \in 1..K, NEW q2 \in 1..K, q1 # q2, T2[q1] # empty, T2[q2] # empty
               PROVE abs(T2[q1]) # abs(T2[q2]) BY TL!SMTT("r10")
  <2>1. CASE q1 = s BY <2>1, <1>3, <1>5, <1>6, TL!SMTT("r10")
  <2>2. CASE q2 = s BY <2>2, <1>3, <1>5, <1>6, TL!SMTT("r10")
  <2>3. CASE q1 # s /\ q2 # s BY <2>3, <1>3, TL!SMTT("r10") DEF OATabOK
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r10")
<1>t5. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(<< >>))
  BY <1>3, <1>4, TL!SMTT("r10") DEF OATabOK
<1>t6. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(<< >>))
  BY <1>3, <1>5, TL!SMTT("r10") DEF OATabOK
<1>t7. \A g \in H \cup {f} : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = g) \/ g \in OARng(E)
  <2>. SUFFICES ASSUME NEW g \in H \cup {f}, ~(g \in OARng(E))
               PROVE \E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = g BY TL!SMTT("r10")
  <2>1. CASE g = f BY <2>1, <1>3, <1>5, <1>1, TL!SMTT("r10")
  <2>2. CASE g # f
    <3>1. g \in H BY <2>2, TL!SMTT("r10")
    <3>2. PICK q \in 1..K : T[q] # empty /\ abs(T[q]) = g BY <3>1, TL!SMTT("r10") DEF OATabOK
    <3>3. CASE q # s BY <3>2, <3>3, <1>3, TL!SMTT("r10")
    <3>4. CASE q = s
      <4>1. T[q] \in OANeg BY <3>2, <3>4, <1>1, TL!SMTT("r10") DEF OAVals, s
      <4>2. -T[q] \in OARng(E) BY <4>1, <1>4, TL!SMTT("r10") DEF OATabOK
      <4>. QED BY <4>1, <4>2, <3>2, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <3>3, <3>4, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>t8. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H \cup {f}
  BY <1>3, <1>5, TL!SMTT("r10") DEF OATabOK
<1>. QED BY <1>t1, <1>t2, <1>t3, <1>t4, <1>t5, <1>t6, <1>t7, <1>t8, TL!SMTT("r10") DEF OATabOK, T2, s

LEMMA OA_ScanMono ==
  ASSUME NEW T, NEW i \in 0..(L-1), NEW v \in fps, T[OASl(i)] \notin fps,
         \A k \in 0..(i-1) : T[OASl(k)] \in fps,
         NEW f, NEW i2, NEW x, NEW pcv \in {"cntns", "onSnc"}, OAScanOK(T, f, i2, x, pcv),
         T \in [1..K -> OAVals]
  PROVE OAScanOK([T EXCEPT ![OASl(i)] = v], f, i2, x, pcv)
<1>. DEFINE s == OASl(i)
            T2 == [T EXCEPT ![s] = v]
<1>0. L >= 1 /\ L \in Nat BY OAAssumption, TL!SMTT("r10")
<1>1. s \in 1..K BY OA_SlRange, TL!SMTT("r10")
<1>2. \A k1, k2 \in 0..L : OASl(k1) = OASl(k2) => k1 = k2 BY <1>0, OA_SlInj, TL!SMTT("r10")
<1>3. T2[s] = v /\ \A q \in 1..K : q # s => T2[q] = T[q] BY <1>1, TL!SMTT("r10")
<1>4. v \in Int /\ v # empty BY OA_NegFacts, TL!SMTT("r10")
<1>5. i2 \in 0..L /\ x \in 0..L /\ (pcv = "onSnc" => x <= i2) BY TL!SMTT("r10") DEF OAScanOK
<1>. HIDE DEF s, T2
<1>c1. \A k \in 0..(i2-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW k \in 0..(i2-1) PROVE T2[OASl(k)] # empty BY TL!SMTT("r10")
  <2>1. OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>3, <1>4, TL!SMTT("r10") DEF OAScanOK
<1>c2. \A k \in 0..(i2-1) : k < x => (T2[OASl(k)] \in fps /\ T2[OASl(k)] # f)
  <2>. SUFFICES ASSUME NEW k \in 0..(i2-1), k < x PROVE T2[OASl(k)] \in fps /\ T2[OASl(k)] # f BY TL!SMTT("r10")
  <2>1. T[OASl(k)] \in fps /\ T[OASl(k)] # f BY TL!SMTT("r10") DEF OAScanOK
  <2>2. k # i BY <2>1, TL!SMTT("r10") DEF s
  <2>3. OASl(k) # s /\ OASl(k) \in 1..K BY <2>2, <1>2, <1>5, OA_SlRange, <1>0, TL!SMTT("r10") DEF s
  <2>. QED BY <2>1, <2>3, <1>3, TL!SMTT("r10")
<1>c3. \A j \in 0..(L-1) : T2[OASl(j)] = f =>
          \/ (pcv = "cntns" /\ j >= i2)
          \/ (j >= x /\ \A k \in 0..(j-1) : T2[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] = f
               PROVE \/ (pcv = "cntns" /\ j >= i2)
                     \/ (j >= x /\ \A k \in 0..(j-1) : T2[OASl(k)] \in fps)
    BY TL!SMTT("r10")
  <2>0. OASl(j) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>1. CASE j = i
    <3>1. \A k \in 0..(j-1) : T2[OASl(k)] \in fps
      <4>. SUFFICES ASSUME NEW k \in 0..(j-1) PROVE T2[OASl(k)] \in fps BY TL!SMTT("r10")
      <4>1. OASl(k) # s /\ OASl(k) \in 1..K BY <2>1, <1>2, <1>0, OA_SlRange, TL!SMTT("r10") DEF s
      <4>. QED BY <4>1, <1>3, <2>1, TL!SMTT("r10")
    <3>2. CASE i < x
      <4>1. CASE i < i2
        <5>1. T[OASl(i)] \in fps BY <4>1, <3>2, <1>5, TL!SMTT("r10") DEF OAScanOK
        <5>. QED BY <5>1, TL!SMTT("r10")
      <4>2. CASE i >= i2
        <5>1. pcv = "cntns" BY <4>2, <3>2, <1>5, <1>0, TL!SMTT("r10")
        <5>. QED BY <5>1, <4>2, <2>1, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>2, <1>5, <1>0, TL!SMTT("r10")
    <3>3. CASE i >= x BY <3>1, <3>3, <2>1, TL!SMTT("r10")
    <3>. QED BY <3>2, <3>3, <1>5, <1>0, TL!SMTT("r10")
  <2>2. CASE j # i
    <3>1. OASl(j) # s BY <2>2, <1>2, <1>0, TL!SMTT("r10") DEF s
    <3>2. T[OASl(j)] = f BY <3>1, <2>0, <1>3, TL!SMTT("r10")
    <3>3. \/ (pcv = "cntns" /\ j >= i2)
          \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
      BY <3>2, TL!SMTT("r10") DEF OAScanOK
    <3>4. \A k \in 0..(j-1) : T[OASl(k)] \in fps => T2[OASl(k)] \in fps
      <4>. SUFFICES ASSUME NEW k \in 0..(j-1), T[OASl(k)] \in fps PROVE T2[OASl(k)] \in fps BY TL!SMTT("r10")
      <4>1. OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
      <4>. QED BY <4>1, <1>3, TL!SMTT("r10")
    <3>. QED BY <3>3, <3>4, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>5, <1>c1, <1>c2, <1>c3, TL!SMTT("r10") DEF OAScanOK, T2, s

LEMMA OA_InsMono ==
  ASSUME NEW T, NEW E, NEW i \in 0..(L-1), NEW v \in fps, T[OASl(i)] \notin fps,
         \A k \in 0..(i-1) : T[OASl(k)] \in fps,
         NEW f, NEW i2, NEW x, NEW pcv, OAInsOK(T, E, f, i2, x, pcv),
         T \in [1..K -> OAVals]
  PROVE OAInsOK([T EXCEPT ![OASl(i)] = v], E, f, i2, x, pcv)
<1>. DEFINE s == OASl(i)
            T2 == [T EXCEPT ![s] = v]
<1>0. L >= 1 /\ L \in Nat BY OAAssumption, TL!SMTT("r10")
<1>1. s \in 1..K BY OA_SlRange, TL!SMTT("r10")
<1>2. \A k1, k2 \in 0..L : OASl(k1) = OASl(k2) => k1 = k2 BY <1>0, OA_SlInj, TL!SMTT("r10")
<1>3. T2[s] = v /\ \A q \in 1..K : q # s => T2[q] = T[q] BY <1>1, TL!SMTT("r10")
<1>5. i2 \in 0..L BY TL!SMTT("r10") DEF OAInsOK
<1>. HIDE DEF s, T2
<1>c1. \A k \in 0..(i2-1) : T2[OASl(k)] \in fps /\ T2[OASl(k)] # f
  <2>. SUFFICES ASSUME NEW k \in 0..(i2-1) PROVE T2[OASl(k)] \in fps /\ T2[OASl(k)] # f BY TL!SMTT("r10")
  <2>1. T[OASl(k)] \in fps /\ T[OASl(k)] # f BY TL!SMTT("r10") DEF OAInsOK
  <2>2. k # i BY <2>1, TL!SMTT("r10") DEF s
  <2>3. OASl(k) # s /\ OASl(k) \in 1..K BY <2>2, <1>2, <1>5, OA_SlRange, <1>0, TL!SMTT("r10") DEF s
  <2>. QED BY <2>1, <2>3, <1>3, TL!SMTT("r10")
<1>c2. \A j \in 0..(L-1) : T2[OASl(j)] = f => \A k \in 0..(j-1) : T2[OASl(k)] \in fps
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] = f, NEW k \in 0..(j-1)
               PROVE T2[OASl(k)] \in fps BY TL!SMTT("r10")
  <2>0. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>1. CASE OASl(k) = s BY <2>1, <1>3, TL!SMTT("r10")
  <2>2. CASE OASl(k) # s
    <3>1. T2[OASl(k)] = T[OASl(k)] BY <2>2, <2>0, <1>3, TL!SMTT("r10")
    <3>2. CASE j = i BY <3>1, <3>2, TL!SMTT("r10")
    <3>3. CASE j # i
      <4>1. OASl(j) # s BY <3>3, <1>2, <1>0, TL!SMTT("r10") DEF s
      <4>2. T[OASl(j)] = f BY <4>1, <2>0, <1>3, TL!SMTT("r10")
      <4>. QED BY <4>2, <3>1, TL!SMTT("r10") DEF OAInsOK
    <3>. QED BY <3>2, <3>3, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>c3. pcv = "isMth" => (i2 < L /\ T2[OASl(i2)] \in fps)
  <2>. SUFFICES ASSUME pcv = "isMth" PROVE i2 < L /\ T2[OASl(i2)] \in fps BY TL!SMTT("r10")
  <2>1. i2 < L /\ T[OASl(i2)] \in fps BY TL!SMTT("r10") DEF OAInsOK
  <2>2. OASl(i2) \in 1..K BY <1>5, OA_SlRange, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <1>3, TL!SMTT("r10")
<1>. QED BY <1>5, <1>c1, <1>c2, <1>c3, TL!SMTT("r10") DEF OAInsOK, T2, s

LEMMA OA_Str_evh ==
  ASSUME C_evh, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         evict' = evict, (pc[self] \in OAHoldPcs) <=> (np \in OAHoldPcs)
  PROVE C_evh'
<1>1. \A w \in Writer : (pc'[w] \in OAHoldPcs) <=> (pc[w] \in OAHoldPcs) BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, TL!SMTT("r10") DEF C_evh

LEMMA OA_Str_uh ==
  ASSUME C_uh, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         (pc[self] \in OAHoldPcs) <=> (np \in OAHoldPcs)
  PROVE C_uh'
<1>1. \A w \in Writer : (pc'[w] \in OAHoldPcs) <=> (pc[w] \in OAHoldPcs) BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, TL!SMTT("r10") DEF C_uh

LEMMA OA_Str_wc ==
  ASSUME C_wc, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         waitCnt' = waitCnt, (pc[self] \in OAWaitPcs) <=> (np \in OAWaitPcs)
  PROVE C_wc'
<1>1. {w \in Writer : pc'[w] \in OAWaitPcs} = {w \in Writer : pc[w] \in OAWaitPcs} BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, TL!SMTT("r10") DEF C_wc

LEMMA OA_Str_mx ==
  ASSUME C_mx, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         \/ /\ (pc[self] \in OAEvEnd) <=> (np \in OAEvEnd)
            /\ (pc[self] \in OAWaitPut) <=> (np \in OAWaitPut)
         \/ /\ pc[self] \notin OAEvEnd \cup OAWaitPut
            /\ np \notin OAEvEnd
  PROVE C_mx'
<1>1. \A w \in Writer \ {self} : pc'[w] = pc[w] BY TL!SMTT("r10") DEF OAT_pc
<1>2. pc'[self] = np BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, <1>2, TL!SMTT("r10") DEF C_mx

LEMMA OA_Str_nx ==
  ASSUME C_nx, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         newexternal' = newexternal, (pc[self] = "flush") <=> (np = "flush")
  PROVE C_nx'
<1>1. \A w \in Writer : (pc'[w] = "flush") <=> (pc[w] = "flush") BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, TL!SMTT("r10") DEF C_nx

LEMMA OA_NoEv ==
  ASSUME OAInvA, OAInvC, NEW self \in Writer, pc[self] \notin OAEvEnd \cup OAWaitPut
  PROVE /\ \A e \in Writer : pc[e] \notin OAEvEnd
        /\ newexternal = << >>
        /\ \A w \in Writer : pc[w] \notin {"nestedIns", "set", "strIns", "flush", "rtrn", "endEv"}
        /\ OATabOK(table, history, external, << >>)
<1>1. \A e \in Writer : pc[e] \notin OAEvEnd BY TL!SMTT("r10") DEF OAInvC, C_mx
<1>2. \A w \in Writer : pc[w] \notin {"nestedIns", "set", "strIns", "flush", "rtrn", "endEv"}
  BY <1>1, TL!SMTT("r10") DEF OAEvEnd, OAEvPcs
<1>3. newexternal = << >> BY <1>2, TL!SMTT("r10") DEF OAInvC, C_nx
<1>4. OATabOK(table, history, external, newexternal) BY <1>2, TL!SMTT("r10") DEF OAInvC, C_t1
<1>. QED BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r10")

LEMMA OA_FrameE ==
  ASSUME C_e, OAT_pc, OAT_ei, OAT_ej, OAT_lo, NEW self \in Writer,
         \A w \in Writer \ {self} : pc'[w] = pc[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w],
         UNCHANGED << table, history, external, newexternal >>,
         OAEvOK(self)'
  PROVE C_e'
<1>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
<1>1. CASE e = self BY <1>1, TL!SMTT("r10")
<1>2. CASE e # self
  <2>1. OAEvOK(e) BY TL!SMTT("r10") DEF C_e
  <2>2. pc'[e] = pc[e] /\ ei'[e] = ei[e] /\ ej'[e] = ej[e] /\ lo'[e] = lo[e] BY <1>2, TL!SMTT("r10")
  <2>3. OATStar(e)' = OATStar(e) BY <2>2, TL!SMTT("r10") DEF OATStar
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r10") DEF OAEvOK
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_FrameW ==
  ASSUME C_w, NEW self \in Writer,
         \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w],
         UNCHANGED << table, external >>,
         OAWrOK(self)'
  PROVE C_w'
<1>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
<1>1. CASE w = self BY <1>1, TL!SMTT("r10")
<1>2. CASE w # self
  <2>1. OAWrOK(w) BY TL!SMTT("r10") DEF C_w
  <2>2. pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] BY <1>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF OAWrOK
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_FrameT1 ==
  ASSUME C_t1, OAT_pc, NEW self \in Writer, NEW np, pc' = [pc EXCEPT ![self] = np],
         UNCHANGED << table, history, external, newexternal >>,
         pc[self] \notin {"nestedIns", "set"}, np \notin {"nestedIns", "set"}
  PROVE C_t1'
<1>1. \A w \in Writer : (pc'[w] \in {"nestedIns", "set"}) <=> (pc[w] \in {"nestedIns", "set"}) BY TL!SMTT("r10") DEF OAT_pc
<1>. QED BY <1>1, TL!SMTT("r10") DEF C_t1

LEMMA OA_NoNegPrefix ==
  ASSUME NEW T, NEW H, OATabOK(T, H, << >>, << >>)
  PROVE \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] \in fps
<1>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] # empty, NEW k \in 0..(j-1)
             PROVE T[OASl(k)] \in fps BY TL!SMTT("r10")
<1>1. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
<1>2. T \in [1..K -> OAVals] /\ OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10") DEF OATabOK
<1>3. T[OASl(k)] # empty BY TL!SMTT("r10") DEF OATabOK
<1>4. T[OASl(k)] \notin OANeg BY <1>1, <1>2, TL!SMTT("r10") DEF OATabOK
<1>. QED BY <1>2, <1>3, <1>4, TL!SMTT("r10") DEF OAVals

LEMMA OA_FlushTabOK ==
  ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N),
         NEW q0 \in 1..K, T[q0] \in fps, NEW N2,
         OARng(N2) \subseteq OARng(N) \cup OARng(E) \cup {T[q0]},
         OARng(N) \cup {T[q0]} \subseteq OARng(N2)
  PROVE OATabOK([T EXCEPT ![q0] = T[q0] * (-1)], H, E, N2)
<1>. DEFINE v == T[q0]
            T2 == [T EXCEPT ![q0] = v * (-1)]
<1>1. T \in [1..K -> OAVals] BY TL!SMTT("r10") DEF OATabOK
<1>2. v * (-1) = -v /\ -v \in OANeg /\ -v # empty /\ abs(-v) = v /\ abs(v) = v /\ -v \notin fps /\ v # empty
  BY OA_NegFacts, OAAssumption, TL!SMTT("r10") DEF OANeg
<1>3. T2[q0] = -v /\ \A q \in 1..K : q # q0 => T2[q] = T[q] BY <1>1, <1>2, TL!SMTT("r10")
<1>4. \A q \in 1..K : (T2[q] # empty) <=> (T[q] # empty) BY <1>3, <1>2, TL!SMTT("r10")
<1>5. \A q \in 1..K : T[q] # empty => abs(T2[q]) = abs(T[q]) BY <1>3, <1>2, TL!SMTT("r10")
<1>. HIDE DEF v, T2
<1>t1. T2 \in [1..K -> OAVals] BY <1>1, <1>2, TL!SMTT("r10") DEF T2, OAVals
<1>t2. \A q \in 1..K : T2[q] # empty => \E k \in 0..(L-1) : q = OASl(k) BY <1>4, TL!SMTT("r10") DEF OATabOK
<1>t3. \A j \in 0..(L-1) : T2[OASl(j)] # empty => \A k \in 0..(j-1) : T2[OASl(k)] # empty
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T2[OASl(j)] # empty, NEW k \in 0..(j-1)
               PROVE T2[OASl(k)] # empty BY TL!SMTT("r10")
  <2>1. OASl(j) \in 1..K /\ OASl(k) \in 1..K BY OA_SlRange, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, TL!SMTT("r10") DEF OATabOK
<1>t4. \A q1, q2 \in 1..K : (q1 # q2 /\ T2[q1] # empty /\ T2[q2] # empty) => abs(T2[q1]) # abs(T2[q2])
  BY <1>4, <1>5, TL!SMTT("r10") DEF OATabOK
<1>t5. \A q \in 1..K : T2[q] \in fps => (T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N2))
  <2>. SUFFICES ASSUME NEW q \in 1..K, T2[q] \in fps PROVE T2[q] \notin OARng(E) /\ T2[q] \notin OARng(N2) BY TL!SMTT("r10")
  <2>1. q # q0 BY <1>3, <1>2, TL!SMTT("r10")
  <2>2. T2[q] = T[q] /\ T[q] \in fps BY <2>1, <1>3, TL!SMTT("r10")
  <2>3. T[q] \notin OARng(E) /\ T[q] \notin OARng(N) BY <2>2, TL!SMTT("r10") DEF OATabOK
  <2>4. T[q] # v
    <3>0. T[q] # empty /\ T[q0] # empty BY <2>2, OA_NegFacts, TL!SMTT("r10")
    <3>1. abs(T[q]) # abs(T[q0]) BY <2>1, <3>0, TL!SMTT("r10") DEF OATabOK
    <3>. QED BY <3>1, TL!SMTT("r10") DEF v
  <2>. QED BY <2>2, <2>3, <2>4, TL!SMTT("r10") DEF v
<1>t6. \A q \in 1..K : T2[q] \in OANeg => (-T2[q] \in OARng(E) \cup OARng(N2))
  <2>. SUFFICES ASSUME NEW q \in 1..K, T2[q] \in OANeg PROVE -T2[q] \in OARng(E) \cup OARng(N2) BY TL!SMTT("r10")
  <2>1. CASE q = q0
    <3>1. -T2[q] = v BY <2>1, <1>3, <1>2, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <3>1, TL!SMTT("r10") DEF v
  <2>2. CASE q # q0
    <3>1. T2[q] = T[q] BY <2>2, <1>3, TL!SMTT("r10")
    <3>2. -T[q] \in OARng(E) \cup OARng(N) BY <3>1, TL!SMTT("r10") DEF OATabOK
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>t7. \A f \in H : (\E q \in 1..K : T2[q] # empty /\ abs(T2[q]) = f) \/ f \in OARng(E)
  BY <1>4, <1>5, TL!SMTT("r10") DEF OATabOK
<1>t8. \A q \in 1..K : T2[q] # empty => abs(T2[q]) \in H BY <1>4, <1>5, TL!SMTT("r10") DEF OATabOK
<1>. QED BY <1>t1, <1>t2, <1>t3, <1>t4, <1>t5, <1>t6, <1>t7, <1>t8, TL!SMTT("r10") DEF OATabOK, T2, v

LEMMA OA_FlushEndTabOK ==
  ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N), NEW E2,
         OARng(E2) = OARng(E) \cup OARng(N)
  PROVE OATabOK(T, H, E2, << >>)
<1>1. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
<1>. QED BY <1>1, TL!SMTT("r10") DEF OATabOK

LEMMA OA_FlushEndRng ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), OAInc(ext), OAInc(nx), OAMerge(ext, nx)
  PROVE OARng(nx \o subSeqLarger(ext, nx)) = OARng(ext) \cup OARng(nx)
<1>1. CASE nx = << >>
  <2>1. subSeqLarger(ext, nx) = ext BY <1>1, TL!SMTT("r10") DEF subSeqLarger
  <2>2. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
  <2>. QED BY <2>1, <2>2, <1>1, TL!SMTT("r10")
<1>2. CASE nx # << >>
  <2>1. subSeqLarger(ext, nx) \in Seq(Int) /\ OARng(subSeqLarger(ext, nx)) = {x \in OARng(ext) : x > largestElem(nx)}
    BY <1>2, OA_LargerProps, TL!SMTT("r10")
  <2>2. OARng(nx \o subSeqLarger(ext, nx)) = OARng(nx) \cup OARng(subSeqLarger(ext, nx))
    BY <2>1, OA_RngConcat, TL!SMTT("r10")
  <2>3. OARng(ext) \subseteq Int /\ largestElem(nx) \in Int BY OA_RngInt, TL!SMTT("r10")
  <2>4. \A x \in OARng(ext) : x <= largestElem(nx) => x \in OARng(nx) BY TL!SMTT("r10") DEF OAMerge
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_FlushMerge ==
  ASSUME NEW ext \in Seq(Int), NEW nx \in Seq(Int), OAInc(ext), OAInc(nx), OAMerge(ext, nx),
         NEW v \in Int, v > largestElem(nx)
  PROVE /\ OAMerge(ext, Append(nx \o subSeqSmaller(ext, nx, v), v))
        /\ OARng(Append(nx \o subSeqSmaller(ext, nx, v), v))
             = OARng(nx) \cup {x \in OARng(ext) : x < v /\ x > largestElem(nx)} \cup {v}
<1>. DEFINE Sel == subSeqSmaller(ext, nx, v)
            N2 == Append(nx \o Sel, v)
<1>1. Sel \in Seq(Int) /\ OARng(Sel) = {x \in OARng(ext) : x < v /\ x > largestElem(nx)}
  BY OA_SmallerProps, TL!SMTT("r10")
<1>2. nx \o Sel \in Seq(Int) BY <1>1, TL!SMTT("r10")
<1>3. OARng(nx \o Sel) = OARng(nx) \cup OARng(Sel) BY <1>1, OA_RngConcat, TL!SMTT("r10")
<1>4. OARng(N2) = OARng(nx \o Sel) \cup {v} BY <1>2, OA_RngAppend, TL!SMTT("r10")
<1>5. largestElem(N2) = v BY <1>2, OA_LargestAppend, TL!SMTT("r10")
<1>6. OARng(ext) \subseteq Int /\ largestElem(nx) \in Int BY OA_RngInt, TL!SMTT("r10")
<1>7. \A x \in OARng(ext) : x <= largestElem(nx) => x \in OARng(nx) BY TL!SMTT("r10") DEF OAMerge
<1>. HIDE DEF Sel, N2
<1>8. OAMerge(ext, N2)
  <2>. SUFFICES ASSUME NEW x \in OARng(ext), x <= v PROVE x \in OARng(N2) BY <1>5, TL!SMTT("r10") DEF OAMerge
  <2>. QED BY <1>1, <1>3, <1>4, <1>6, <1>7, TL!SMTT("r10")
<1>. QED BY <1>8, <1>1, <1>3, <1>4, TL!SMTT("r10") DEF N2, Sel

LEMMA OA_WaitAll ==
  ASSUME NEW self \in Writer, NEW S \in SUBSET (Writer \ {self}),
         Cardinality(S) = Cardinality(Writer) - 1 + Cardinality(Reader)
  PROVE S = Writer \ {self}
<1>1. FST!IsFiniteSet(Writer) /\ FST!IsFiniteSet(Reader) BY WriterFinite, ReaderFinite, OA_BrFin, TL!SMTT("r10")
<1>2. FST!IsFiniteSet(Writer \ {self}) /\ FST!Cardinality(Writer \ {self}) = FST!Cardinality(Writer) - 1
  BY <1>1, FST!FS_RemoveElement, TL!SMTT("r10")
<1>3. FST!Cardinality(Reader) \in Nat BY <1>1, FST!FS_CardinalityType, TL!SMTT("r10")
<1>4. FST!Cardinality(S) <= FST!Cardinality(Writer \ {self})
      /\ (FST!Cardinality(Writer \ {self}) = FST!Cardinality(S) => Writer \ {self} = S)
  BY <1>2, FST!FS_Subset, TL!SMTT("r10")
<1>5. FST!Cardinality(Writer) \in Nat BY <1>1, FST!FS_CardinalityType, TL!SMTT("r10")
<1>6. FST!Cardinality(S) = FST!Cardinality(Writer) - 1 + FST!Cardinality(Reader) BY OA_BrCard, TL!SMTT("r10")
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, TL!SMTT("r10")

LEMMA OA_CardAddRem ==
  ASSUME NEW S \in SUBSET Writer, NEW x \in Writer
  PROVE /\ x \notin S => Cardinality(S \cup {x}) = Cardinality(S) + 1
        /\ x \in S => Cardinality(S \ {x}) = Cardinality(S) - 1
<1>1. FST!IsFiniteSet(Writer) BY WriterFinite, OA_BrFin, TL!SMTT("r10")
<1>2. FST!IsFiniteSet(S) BY <1>1, FST!FS_Subset, TL!SMTT("r10")
<1>3. FST!Cardinality(S \cup {x}) = IF x \in S THEN FST!Cardinality(S) ELSE FST!Cardinality(S) + 1
  BY <1>2, FST!FS_AddElement, TL!SMTT("r10")
<1>4. FST!Cardinality(S \ {x}) = IF x \in S THEN FST!Cardinality(S) - 1 ELSE FST!Cardinality(S)
  BY <1>2, FST!FS_RemoveElement, TL!SMTT("r10")
<1>. QED BY <1>3, <1>4, OA_BrCard, TL!SMTT("r10")

OAPrefix(T) == \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] # empty

LEMMA OA_TabPrefix == ASSUME NEW T, NEW H, NEW E, NEW N, OATabOK(T, H, E, N) PROVE OAPrefix(T) /\ T \in [1..K -> OAVals]
  BY TL!SMTT("r10") DEF OATabOK, OAPrefix

LEMMA OA_ScanEmpty ==
  ASSUME NEW T, NEW f \in fps, NEW i \in 0..(L-1), NEW x, OAScanOK(T, f, i, x, "cntns"),
         T[OASl(i)] = empty, OAPrefix(T)
  PROVE OAScanOK(T, f, i, minimum(x, i), "onSnc")
<1>0. L \in Nat /\ x \in 0..L /\ f # empty BY OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>1. minimum(x, i) \in 0..L /\ minimum(x, i) <= i /\ minimum(x, i) <= x BY <1>0, TL!SMTT("r10") DEF minimum
<1>2. \A k \in 0..(i-1) : T[OASl(k)] # empty BY TL!SMTT("r10") DEF OAScanOK
<1>3. \A k \in 0..(i-1) : k < minimum(x, i) => (T[OASl(k)] \in fps /\ T[OASl(k)] # f)
  BY <1>1, <1>0, TL!SMTT("r10") DEF OAScanOK
<1>4. \A j \in 0..(L-1) : T[OASl(j)] = f => (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f
               PROVE j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps BY TL!SMTT("r10")
  <2>1. ~(j >= i)
    <3>1. CASE j = i BY <3>1, <1>0, TL!SMTT("r10")
    <3>2. CASE j > i
      <4>1. i \in 0..(j-1) BY <3>2, <1>0, TL!SMTT("r10")
      <4>. QED BY <4>1, <1>0, TL!SMTT("r10") DEF OAPrefix
    <3>. QED BY <3>1, <3>2, <1>0, TL!SMTT("r10")
  <2>2. j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps BY <2>1, TL!SMTT("r10") DEF OAScanOK
  <2>. QED BY <2>2, <1>1, <1>0, TL!SMTT("r10")
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, TL!SMTT("r10") DEF OAScanOK

LEMMA OA_ScanMarked ==
  ASSUME NEW T, NEW f \in fps, NEW i \in 0..(L-1), NEW x, OAScanOK(T, f, i, x, "cntns"),
         T[OASl(i)] # empty, T[OASl(i)] # f
  PROVE OAScanOK(T, f, i + 1, minimum(x, i), "cntns")
<1>0. L \in Nat /\ x \in 0..L BY OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>1. minimum(x, i) \in 0..L /\ minimum(x, i) <= i /\ minimum(x, i) <= x BY <1>0, TL!SMTT("r10") DEF minimum
<1>2. i + 1 \in 0..L BY <1>0, TL!SMTT("r10")
<1>3. \A k \in 0..(i+1-1) : T[OASl(k)] # empty BY <1>0, TL!SMTT("r10") DEF OAScanOK
<1>4. \A k \in 0..(i+1-1) : k < minimum(x, i) => (T[OASl(k)] \in fps /\ T[OASl(k)] # f)
  BY <1>1, <1>0, TL!SMTT("r10") DEF OAScanOK
<1>5. \A j \in 0..(L-1) : T[OASl(j)] = f =>
         \/ ("cntns" = "cntns" /\ j >= i + 1)
         \/ (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f
               PROVE \/ j >= i + 1
                     \/ (j >= minimum(x, i) /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps) BY TL!SMTT("r10")
  <2>1. j # i BY TL!SMTT("r10")
  <2>. QED BY <2>1, <1>1, <1>0, TL!SMTT("r10") DEF OAScanOK
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, TL!SMTT("r10") DEF OAScanOK

LEMMA OA_ScanPos ==
  ASSUME NEW T, NEW f \in fps, NEW i \in 0..(L-1), NEW x, OAScanOK(T, f, i, x, "cntns"),
         T[OASl(i)] \in fps, T[OASl(i)] # f
  PROVE OAScanOK(T, f, i + 1, x, "cntns")
<1>0. L \in Nat /\ x \in 0..L BY OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>2. i + 1 \in 0..L BY <1>0, TL!SMTT("r10")
<1>3. \A k \in 0..(i+1-1) : T[OASl(k)] # empty BY <1>0, OA_NegFacts, TL!SMTT("r10") DEF OAScanOK
<1>4. \A k \in 0..(i+1-1) : k < x => (T[OASl(k)] \in fps /\ T[OASl(k)] # f)
  BY <1>0, TL!SMTT("r10") DEF OAScanOK
<1>5. \A j \in 0..(L-1) : T[OASl(j)] = f =>
         \/ ("cntns" = "cntns" /\ j >= i + 1)
         \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps)
  <2>. SUFFICES ASSUME NEW j \in 0..(L-1), T[OASl(j)] = f
               PROVE \/ j >= i + 1
                     \/ (j >= x /\ \A k \in 0..(j-1) : T[OASl(k)] \in fps) BY TL!SMTT("r10")
  <2>1. j # i BY TL!SMTT("r10")
  <2>. QED BY <2>1, <1>0, TL!SMTT("r10") DEF OAScanOK
<1>. QED BY <1>0, <1>2, <1>3, <1>4, <1>5, TL!SMTT("r10") DEF OAScanOK

LEMMA OA_ScanEnd ==
  ASSUME NEW T, NEW f, NEW x, OAScanOK(T, f, L, x, "cntns")
  PROVE OAScanOK(T, f, L, x, "onSnc")
<1>0. L \in Nat /\ x \in 0..L BY OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>. QED BY <1>0, TL!SMTT("r10") DEF OAScanOK

LEMMA OA_ScanToIns ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x, OAScanOK(T, f, i, x, "onSnc"), f \notin OARng(E)
  PROVE OAInsOK(T, E, f, x, -1, "insrt")
<1>0. L \in Nat /\ x \in 0..L /\ i \in 0..L /\ x <= i BY OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>1. \A k \in 0..(x-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f BY <1>0, TL!SMTT("r10") DEF OAScanOK
<1>2. \A j \in 0..(L-1) : T[OASl(j)] = f => \A k \in 0..(j-1) : T[OASl(k)] \in fps BY TL!SMTT("r10") DEF OAScanOK
<1>. QED BY <1>0, <1>1, <1>2, TL!SMTT("r10") DEF OAInsOK

LEMMA OA_InsToCas ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x0, OAInsOK(T, E, f, i, x0, "insrt"), i < L,
         T[OASl(i)] \in OAVals, T[OASl(i)] \notin fps
  PROVE OAInsOK(T, E, f, i, T[OASl(i)], "cas")
  BY TL!SMTT("r10") DEF OAInsOK

LEMMA OA_InsToMth ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x0, OAInsOK(T, E, f, i, x0, "insrt"), i < L,
         T[OASl(i)] \in fps
  PROVE OAInsOK(T, E, f, i, T[OASl(i)], "isMth")
  BY TL!SMTT("r10") DEF OAInsOK

LEMMA OA_MthToIns ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "isMth"), T[OASl(i)] # f
  PROVE OAInsOK(T, E, f, i + 1, x, "insrt")
<1>0. L \in Nat /\ i \in 0..L /\ i < L /\ T[OASl(i)] \in fps BY OAAssumption, TL!SMTT("r10") DEF OAInsOK
<1>1. i + 1 \in 0..L BY <1>0, TL!SMTT("r10")
<1>2. \A k \in 0..(i+1-1) : T[OASl(k)] \in fps /\ T[OASl(k)] # f BY <1>0, TL!SMTT("r10") DEF OAInsOK
<1>. QED BY <1>1, <1>2, TL!SMTT("r10") DEF OAInsOK

LEMMA OA_CasToIns ==
  ASSUME NEW T, NEW E, NEW f, NEW i, NEW x, OAInsOK(T, E, f, i, x, "cas")
  PROVE OAInsOK(T, E, f, i, x, "insrt")
  BY TL!SMTT("r10") DEF OAInsOK

LEMMA OA_ChkToScan == \A T, f : OAScanOK(T, f, 0, L, "cntns")
  BY OAAssumption, TL!SMTT("r10") DEF OAScanOK

LEMMA OA_ChkToIns ==
  ASSUME NEW T, NEW H, OATabOK(T, H, << >>, << >>), NEW f \in fps, NEW x
  PROVE OAInsOK(T, << >>, f, 0, x, "insrt")
<1>0. L \in Nat BY OAAssumption, TL!SMTT("r10")
<1>1. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
<1>2. \A j \in 0..(L-1) : T[OASl(j)] # empty => \A k \in 0..(j-1) : T[OASl(k)] \in fps BY OA_NoNegPrefix, TL!SMTT("r10")
<1>3. f # empty BY OA_NegFacts, TL!SMTT("r10")
<1>. QED BY <1>0, <1>1, <1>2, <1>3, TL!SMTT("r10") DEF OAInsOK

LEMMA OA_C_pick ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, pick(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "pick" BY TL!SMTT("r10") DEF pick
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, index, result, expected >> BY TL!SMTT("r10") DEF pick
<1>3. PICK np \in {"Done", "put"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF pick
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>3, <1>a, TL!SMTT("r10") DEF pick, OAT_pc, OAT_fp, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>6. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>8. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>9. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>10. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>11. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>12. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>13. C_w'
  <2>1. OAWrOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_waitEv ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, waitEv(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "waitEv" BY TL!SMTT("r10") DEF waitEv
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF waitEv
<1>3. PICK np \in {"endWEv"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF waitEv
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>3, <1>a, TL!SMTT("r10") DEF waitEv, OAT_pc, OAT_fp, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>6. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>8. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>9. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>10. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>11. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>12. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>13. C_w'
  <2>1. OAWrOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_put ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, put(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "put" BY TL!SMTT("r10") DEF put
<1>2. UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp >> BY TL!SMTT("r10") DEF put
<1>2b. index' = [index EXCEPT ![self] = 0] /\ expected' = [expected EXCEPT ![self] = L] BY TL!SMTT("r10") DEF put
<1>3. PICK np \in {"waitEv", "chkSnc"} : /\ pc' = [pc EXCEPT ![self] = np]
                                          /\ (np = "waitEv") = evict
                                          /\ waitCnt' = IF evict THEN waitCnt + 1 ELSE waitCnt
  BY <1>c, TL!SMTT("r10") DEF put, C_ev
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, <1>c, TL!SMTT("r10") DEF OAT_pc, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2b, <1>c, OAAssumption, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc'
  <2>1. CASE evict
    <3>0. DEFINE W == {w \in Writer : pc[w] \in OAWaitPcs}
    <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = W \cup {self}
      BY <2>1, <1>3, <1>1, <1>a, TL!SMTT("r10") DEF OAT_pc, OAWaitPcs
    <3>2. self \notin W BY <1>1, TL!SMTT("r10") DEF OAWaitPcs
    <3>3. Cardinality(W \cup {self}) = Cardinality(W) + 1 BY <3>2, OA_CardAddRem, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>3, <2>1, <1>3, <1>c, TL!SMTT("r10") DEF C_wc
  <2>2. CASE ~evict
    <3>1. waitCnt' = waitCnt /\ np = "chkSnc" BY <2>2, <1>3, <1>c, TL!SMTT("r10") DEF C_ev
    <3>. QED BY <3>1, <1>1, <1>3, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>8. C_mx'
  <2>1. CASE evict
    <3>1. np = "waitEv" BY <2>1, <1>3, <1>c, TL!SMTT("r10") DEF C_ev
    <3>. QED BY <3>1, <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
  <2>2. CASE ~evict
    <3>1. np = "chkSnc" BY <2>2, <1>3, <1>c, TL!SMTT("r10") DEF C_ev
    <3>2. \A e \in Writer : pc[e] \notin OAEvEnd BY <2>2, <1>c, TL!SMTT("r10") DEF C_evh, OAEvEnd, OAHoldPcs
    <3>3. \A e \in Writer : pc'[e] \notin OAEvEnd BY <3>1, <3>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAEvEnd, OAEvPcs
    <3>. QED BY <3>3, TL!SMTT("r10") DEF C_mx
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>1. CASE np = "chkSnc" BY <3>1, <1>3, <1>2b, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, C_idx, C_exp, OAScanPcs, OAInsPcs
    <3>2. CASE np = "waitEv" BY <3>2, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_endWEv ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, endWEv(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "endWEv" BY TL!SMTT("r10") DEF endWEv
<1>2. UNCHANGED << table, external, newexternal, evict, history, stack, ei, ej, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF endWEv
<1>3. PICK np \in {"put"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF endWEv
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc'
  <3>0. DEFINE W == {w \in Writer : pc[w] \in OAWaitPcs}
  <3>1. {w \in Writer : pc'[w] \in OAWaitPcs} = W \ {self}
    BY <1>3, <1>1, <1>a, TL!SMTT("r10") DEF OAT_pc, OAWaitPcs
  <3>2. self \in W BY <1>1, TL!SMTT("r10") DEF OAWaitPcs
  <3>3. Cardinality(W \ {self}) = Cardinality(W) - 1 BY <3>2, OA_CardAddRem, TL!SMTT("r10")
  <3>4. waitCnt' = waitCnt - 1 BY TL!SMTT("r10") DEF endWEv
  <3>. QED BY <3>1, <3>3, <3>4, <1>c, TL!SMTT("r10") DEF C_wc
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_chkSnc ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, chkSnc(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "chkSnc" BY TL!SMTT("r10") DEF chkSnc
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF chkSnc
<1>3. PICK np \in {"cntns", "insrt"} : /\ pc' = [pc EXCEPT ![self] = np]
                                        /\ (np = "cntns") = (external # << >>)
  BY TL!SMTT("r10") DEF chkSnc
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>0. index[self] = 0 /\ expected[self] = L /\ fp[self] \in fps BY <1>1, <1>a, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAC_fp
    <3>1. CASE np = "cntns"
      <4>1. OAScanOK(table, fp[self], 0, L, "cntns") BY OA_ChkToScan, TL!SMTT("r10")
      <4>. QED BY <4>1, <3>0, <3>1, <1>3, <1>2, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>2. CASE np = "insrt"
      <4>1. external = << >> BY <3>2, <1>3, TL!SMTT("r10")
      <4>2. OATabOK(table, history, external, << >>) BY <1>1, OA_NoEv, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
      <4>3. OAInsOK(table, << >>, fp[self], 0, L, "insrt") BY <4>1, <4>2, <3>0, OA_ChkToIns, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>3, <3>0, <3>2, <1>3, <1>2, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_cntns ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, cntns(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "cntns" BY TL!SMTT("r10") DEF cntns
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> BY TL!SMTT("r10") DEF cntns
<1>3. PICK np \in {"pick", "onSnc", "cntns"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF cntns
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAScanOK(table, fp[self], index[self], expected[self], "cntns") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAScanPcs
<1>si. index[self] \in 0..L /\ expected[self] \in 0..L /\ L \in Nat BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>2b. \/ index' = index
       \/ index' = [index EXCEPT ![self] = index[self] + 1]
  BY TL!SMTT("r10") DEF cntns
<1>2c. \/ expected' = expected
       \/ expected' = [expected EXCEPT ![self] = minimum(expected[self], index[self])]
  BY TL!SMTT("r10") DEF cntns
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>2c, <1>3, <1>a, <1>c, TL!SMTT("r10") DEF OAT_pc, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2b, <1>2c, <1>si, <1>c, TL!SMTT("r10") DEF C_idx, C_exp, minimum
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>0. DEFINE f == fp[self]  i == index[self]  x == expected[self]  s == OASl(index[self])
    <3>1. CASE i < L
      <4>0. idx(f, i) = s /\ s \in 1..K /\ i \in 0..(L-1)
        BY <3>1, <1>s, <1>si, OA_IdxC, OA_SlRange, TL!SMTT("r10") DEF OASl
      <4>1. CASE isMatch(f, s, table)
        <5>1. pc' = [pc EXCEPT ![self] = "pick"] BY <3>1, <4>0, <4>1, TL!SMTT("r10") DEF cntns
        <5>. QED BY <5>1, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
      <4>2. CASE ~isMatch(f, s, table) /\ table[s] = empty
        <5>1. pc' = [pc EXCEPT ![self] = "onSnc"] /\ expected' = [expected EXCEPT ![self] = minimum(x, i)] /\ index' = index
          BY <3>1, <4>0, <4>2, TL!SMTT("r10") DEF cntns, isEmpty
        <5>2. OATabOK(table, history, external, << >>) BY <1>1, OA_NoEv, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
        <5>3. OAPrefix(table) BY <5>2, OA_TabPrefix, TL!SMTT("r10")
        <5>4. OAScanOK(table, f, i, minimum(x, i), "onSnc") BY <5>3, <4>0, <4>2, <1>sc, <1>s, OA_ScanEmpty, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>4, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_exp
      <4>3. CASE ~isMatch(f, s, table) /\ table[s] # empty /\ table[s] < 0
        <5>1. pc' = [pc EXCEPT ![self] = "cntns"] /\ expected' = [expected EXCEPT ![self] = minimum(x, i)]
              /\ index' = [index EXCEPT ![self] = i + 1]
          BY <3>1, <4>0, <4>3, TL!SMTT("r10") DEF cntns, isEmpty, isMarked
        <5>2. table[s] # f BY <4>3, TL!SMTT("r10") DEF isMatch
        <5>4. OAScanOK(table, f, i + 1, minimum(x, i), "cntns") BY <5>2, <4>0, <4>3, <1>sc, <1>s, OA_ScanMarked, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>4, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_exp, C_idx
      <4>4. CASE ~isMatch(f, s, table) /\ table[s] # empty /\ ~(table[s] < 0)
        <5>1. pc' = [pc EXCEPT ![self] = "cntns"] /\ expected' = expected
              /\ index' = [index EXCEPT ![self] = i + 1]
          BY <3>1, <4>0, <4>4, TL!SMTT("r10") DEF cntns, isEmpty, isMarked
        <5>2. table[s] # f BY <4>4, TL!SMTT("r10") DEF isMatch
        <5>3. table[s] \in fps
          <6>1. table[s] \in OAVals BY <4>0, <1>c, TL!SMTT("r10") DEF C_tab
          <6>. QED BY <6>1, <4>4, OA_NegFacts, TL!SMTT("r10") DEF OAVals
        <5>4. OAScanOK(table, f, i + 1, x, "cntns") BY <5>2, <5>3, <4>0, <1>sc, <1>s, OA_ScanPos, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>4, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_idx
      <4>. QED BY <4>1, <4>2, <4>3, <4>4, TL!SMTT("r10")
    <3>2. CASE ~(i < L)
      <4>1. pc' = [pc EXCEPT ![self] = "onSnc"] /\ UNCHANGED << index, expected >> BY <3>2, TL!SMTT("r10") DEF cntns
      <4>2. i = L BY <3>2, <1>si, TL!SMTT("r10")
      <4>3. OAScanOK(table, f, i, x, "onSnc") BY <4>2, <1>sc, OA_ScanEnd, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>3, <1>2, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_onSnc ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, onSnc(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "onSnc" BY TL!SMTT("r10") DEF onSnc
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result >> BY TL!SMTT("r10") DEF onSnc
<1>3. PICK np \in {"pick", "insrt"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF onSnc
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAScanOK(table, fp[self], index[self], expected[self], "onSnc") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAScanPcs
<1>si. index[self] \in 0..L /\ expected[self] \in 0..L /\ L \in Nat BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAScanOK
<1>2b. \/ /\ index' = index /\ expected' = expected
       \/ /\ index' = [index EXCEPT ![self] = expected[self]] /\ expected' = [expected EXCEPT ![self] = -1]
  BY TL!SMTT("r10") DEF onSnc
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, <1>c, TL!SMTT("r10") DEF OAT_pc, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2b, <1>si, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>1. CASE containsElem(external, fp[self])
      <4>1. pc' = [pc EXCEPT ![self] = "pick"] BY <3>1, TL!SMTT("r10") DEF onSnc
      <4>. QED BY <4>1, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>2. CASE ~containsElem(external, fp[self])
      <4>1. pc' = [pc EXCEPT ![self] = "insrt"] /\ index' = [index EXCEPT ![self] = expected[self]]
            /\ expected' = [expected EXCEPT ![self] = -1]
        BY <3>2, TL!SMTT("r10") DEF onSnc
      <4>2. fp[self] \notin OARng(external) BY <3>2, TL!SMTT("r10") DEF containsElem, OARng
      <4>3. OAInsOK(table, external, fp[self], expected[self], -1, "insrt") BY <4>2, <1>sc, OA_ScanToIns, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>3, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_idx, C_exp
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_insrt ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, insrt(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "insrt" BY TL!SMTT("r10") DEF insrt
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, result >> BY TL!SMTT("r10") DEF insrt
<1>3. PICK np \in {"cas", "isMth", "tryEv"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF insrt
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAInsOK(table, external, fp[self], index[self], expected[self], "insrt") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAInsPcs
<1>si. index[self] \in 0..L /\ L \in Nat BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAInsOK
<1>2b. \/ expected' = expected
       \/ expected' = [expected EXCEPT ![self] = table[idx(fp[self], index[self])]]
  BY TL!SMTT("r10") DEF insrt
<1>2c. index[self] < L => idx(fp[self], index[self]) = OASl(index[self]) /\ OASl(index[self]) \in 1..K
  BY <1>s, <1>si, OA_IdxC, OA_SlRange, TL!SMTT("r10") DEF OASl
<1>2d. expected' # expected => (index[self] < L /\ expected' = [expected EXCEPT ![self] = table[OASl(index[self])]])
  BY <1>2c, TL!SMTT("r10") DEF insrt
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, <1>c, TL!SMTT("r10") DEF OAT_pc, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp'
  <2>1. C_idx' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx
  <2>2. C_exp'
    <3>1. CASE expected' = expected BY <3>1, <1>c, TL!SMTT("r10") DEF C_exp
    <3>2. CASE expected' # expected
      <4>1. index[self] < L /\ expected' = [expected EXCEPT ![self] = table[OASl(index[self])]] BY <3>2, <1>2d, TL!SMTT("r10")
      <4>2. table[OASl(index[self])] \in OAVals BY <4>1, <1>2c, <1>c, TL!SMTT("r10") DEF C_tab
      <4>. QED BY <4>1, <4>2, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_exp, OAVals
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>0. DEFINE f == fp[self]  i == index[self]  s == OASl(index[self])
    <3>1. CASE i < L
      <4>0. idx(f, i) = s /\ s \in 1..K BY <3>1, <1>2c, TL!SMTT("r10")
      <4>1. expected' = [expected EXCEPT ![self] = table[s]] BY <3>1, <4>0, TL!SMTT("r10") DEF insrt
      <4>2. table[s] \in OAVals BY <4>0, <1>c, TL!SMTT("r10") DEF C_tab
      <4>3. CASE table[s] = empty \/ (table[s] < 0 /\ table[s] # (-1) * f)
        <5>1. pc' = [pc EXCEPT ![self] = "cas"] BY <3>1, <4>0, <4>1, <4>3, <1>c, TL!SMTT("r10") DEF insrt, C_exp
        <5>2. table[s] \notin fps BY <4>3, OA_NegFacts, TL!SMTT("r10")
        <5>3. OAInsOK(table, external, f, i, table[s], "cas") BY <5>2, <4>2, <3>1, <1>sc, OA_InsToCas, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>3, <4>1, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_exp
      <4>4. CASE ~(table[s] = empty \/ (table[s] < 0 /\ table[s] # (-1) * f))
        <5>1. pc' = [pc EXCEPT ![self] = "isMth"] BY <3>1, <4>0, <4>1, <4>4, <1>c, TL!SMTT("r10") DEF insrt, C_exp
        <5>2. table[s] \in fps
          <6>1. CASE table[s] \in OANeg
            <7>1. table[s] = (-1) * f BY <6>1, <4>4, OA_NegFacts, TL!SMTT("r10")
            <7>2. -table[s] = f BY <7>1, <1>s, OA_NegFacts, TL!SMTT("r10")
            <7>3. OATabOK(table, history, external, << >>) BY <1>1, OA_NoEv, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
            <7>4. -table[s] \in OARng(external) \cup OARng(<< >>) BY <7>3, <6>1, <4>0, TL!SMTT("r10") DEF OATabOK
            <7>5. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
            <7>6. f \notin OARng(external) BY <1>sc, TL!SMTT("r10") DEF OAInsOK
            <7>. QED BY <7>2, <7>4, <7>5, <7>6, TL!SMTT("r10")
          <6>. QED BY <6>1, <4>2, <4>4, TL!SMTT("r10") DEF OAVals
        <5>3. OAInsOK(table, external, f, i, table[s], "isMth") BY <5>2, <3>1, <1>sc, OA_InsToMth, TL!SMTT("r10")
        <5>. QED BY <5>1, <5>3, <4>1, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_exp
      <4>. QED BY <4>3, <4>4, TL!SMTT("r10")
    <3>2. CASE ~(i < L)
      <4>1. pc' = [pc EXCEPT ![self] = "tryEv"] BY <3>2, TL!SMTT("r10") DEF insrt
      <4>. QED BY <4>1, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_isMth ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, isMth(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "isMth" BY TL!SMTT("r10") DEF isMth
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, result, expected >> BY TL!SMTT("r10") DEF isMth
<1>3. PICK np \in {"pick", "insrt"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF isMth
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAInsOK(table, external, fp[self], index[self], expected[self], "isMth") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAInsPcs
<1>si. index[self] \in 0..L /\ index[self] < L /\ L \in Nat BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAInsOK
<1>2b. \/ index' = index
       \/ index' = [index EXCEPT ![self] = index[self] + 1]
  BY TL!SMTT("r10") DEF isMth
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, <1>c, TL!SMTT("r10") DEF OAT_pc, C_idx, C_exp
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>2b, <1>si, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>0. idx(fp[self], index[self]) = OASl(index[self]) BY <1>s, <1>si, OA_IdxC, TL!SMTT("r10") DEF OASl
    <3>1. CASE isMatch(fp[self], OASl(index[self]), table)
      <4>1. pc' = [pc EXCEPT ![self] = "pick"] BY <3>0, <3>1, TL!SMTT("r10") DEF isMth
      <4>. QED BY <4>1, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
    <3>2. CASE ~isMatch(fp[self], OASl(index[self]), table)
      <4>1. pc' = [pc EXCEPT ![self] = "insrt"] /\ index' = [index EXCEPT ![self] = index[self] + 1] BY <3>0, <3>2, TL!SMTT("r10") DEF isMth
      <4>2. table[OASl(index[self])] # fp[self] BY <3>2, TL!SMTT("r10") DEF isMatch
      <4>3. OAInsOK(table, external, fp[self], index[self] + 1, expected[self], "insrt") BY <4>2, <1>sc, OA_MthToIns, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>3, <1>2, <1>a, <1>c, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs, C_idx
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_WrMono ==
  ASSUME NEW T, NEW E, NEW i \in 0..(L-1), NEW v \in fps, T[OASl(i)] \notin fps,
         \A k \in 0..(i-1) : T[OASl(k)] \in fps, T \in [1..K -> OAVals],
         NEW pcv, NEW fv, NEW iv, NEW xv,
         pcv \in OAScanPcs => OAScanOK(T, fv, iv, xv, pcv),
         pcv \in OAInsPcs => OAInsOK(T, E, fv, iv, xv, pcv)
  PROVE /\ pcv \in OAScanPcs => OAScanOK([T EXCEPT ![OASl(i)] = v], fv, iv, xv, pcv)
        /\ pcv \in OAInsPcs => OAInsOK([T EXCEPT ![OASl(i)] = v], E, fv, iv, xv, pcv)
<1>1. pcv \in OAScanPcs => OAScanOK([T EXCEPT ![OASl(i)] = v], fv, iv, xv, pcv) BY OA_ScanMono, TL!SMTT("r10") DEF OAScanPcs
<1>2. pcv \in OAInsPcs => OAInsOK([T EXCEPT ![OASl(i)] = v], E, fv, iv, xv, pcv) BY OA_InsMono, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!SMTT("r10")

LEMMA OA_C_casOK ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, cas(self),
         table[OASl(index[self])] = expected[self]
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "cas" BY TL!SMTT("r10") DEF cas
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAInsOK(table, external, fp[self], index[self], expected[self], "cas") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAInsPcs
<1>si. /\ index[self] \in 0..(L-1) /\ L \in Nat /\ expected[self] \in OAVals /\ expected[self] \notin fps
       /\ \A k \in 0..(index[self]-1) : table[OASl(k)] \in fps /\ table[OASl(k)] # fp[self]
       /\ \A j \in 0..(L-1) : table[OASl(j)] = fp[self] => \A k \in 0..(j-1) : table[OASl(k)] \in fps
       /\ fp[self] \notin OARng(external)
  BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAInsOK
<1>0. idx(fp[self], index[self]) = OASl(index[self]) /\ OASl(index[self]) \in 1..K
  BY <1>s, <1>si, OA_IdxC, OA_SlRange, TL!SMTT("r10") DEF OASl
<1>ne. /\ \A e \in Writer : pc[e] \notin OAEvEnd
       /\ newexternal = << >>
       /\ \A w \in Writer : pc[w] \notin {"nestedIns", "set", "strIns", "flush", "rtrn", "endEv"}
       /\ OATabOK(table, history, external, << >>)
  BY <1>1, OA_NoEv, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>2. UNCHANGED << external, newexternal, evict, waitCnt, stack, ei, ej, lo, fp, index, expected >> BY TL!SMTT("r10") DEF cas
<1>2b. table' = [table EXCEPT ![OASl(index[self])] = fp[self]] /\ history' = history \cup {fp[self]}
       /\ pc' = [pc EXCEPT ![self] = "pick"]
  BY <1>0, <1>a, TL!SMTT("r10") DEF cas, OAT_res
<1>3. PICK np \in {"pick"} : pc' = [pc EXCEPT ![self] = np] BY <1>2b, TL!SMTT("r10")
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' BY <1>2b, <1>s, <1>c, TL!SMTT("r10") DEF C_tab, OAVals
  <2>2. C_ev' /\ C_lo' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_ev, C_lo, C_mg, OAMerge
  <2>3. C_th'
    <3>. SUFFICES ASSUME NEW q \in 1..K, table'[q] # empty PROVE abs(table'[q]) \in history' BY TL!SMTT("r10") DEF C_th
    <3>1. CASE q = OASl(index[self])
      <4>1. table'[q] = fp[self] BY <3>1, <1>2b, <1>0, <1>c, TL!SMTT("r10") DEF C_tab
      <4>. QED BY <4>1, <1>2b, <1>s, OA_NegFacts, TL!SMTT("r10")
    <3>2. CASE q # OASl(index[self])
      <4>1. table'[q] = table[q] BY <3>2, <1>2b, <1>c, TL!SMTT("r10") DEF C_tab
      <4>. QED BY <4>1, <1>2b, <1>c, TL!SMTT("r10") DEF C_th
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>4. C_eh' /\ C_nh' /\ C_loh' BY <1>2, <1>2b, <1>c, TL!SMTT("r10") DEF C_eh, C_nh, C_loh
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. pc'[e] \notin {"strIns", "nestedIns", "set"} BY <1>ne, <1>2b, <1>a, TL!SMTT("r10") DEF OAT_pc
  <2>. QED BY <2>1, TL!SMTT("r10") DEF OAEvOK
<1>11. C_t1'
  <2>1. OATabOK([table EXCEPT ![OASl(index[self])] = fp[self]], history \cup {fp[self]}, external, << >>)
    BY <1>ne, <1>si, <1>s, OA_CasTabOK, TL!SMTT("r10")
  <2>. QED BY <2>1, <1>2b, <1>2, <1>ne, TL!SMTT("r10") DEF C_t1
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>2b, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>2. OAWrOK(w) BY <1>c, TL!SMTT("r10") DEF C_w
    <3>3. table[OASl(index[self])] \notin fps BY <1>si, TL!SMTT("r10")
    <3>4. /\ pc[w] \in OAScanPcs => OAScanOK(table', fp[w], index[w], expected[w], pc[w])
          /\ pc[w] \in OAInsPcs => OAInsOK(table', external, fp[w], index[w], expected[w], pc[w])
      BY <3>2, <3>3, <1>si, <1>s, <1>2b, <1>c, OA_WrMono, TL!SMTT("r10") DEF OAWrOK, C_tab
    <3>. QED BY <3>1, <3>2, <3>4, <1>2, TL!SMTT("r10") DEF OAWrOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_casNo ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, cas(self),
         table[OASl(index[self])] # expected[self]
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "cas" BY TL!SMTT("r10") DEF cas
<1>s. fp[self] \in fps /\ fp[self] \in Int BY <1>1, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAC_fp
<1>sc. OAInsOK(table, external, fp[self], index[self], expected[self], "cas") BY <1>1, <1>c, TL!SMTT("r10") DEF C_w, OAWrOK, OAInsPcs
<1>si. index[self] \in 0..(L-1) /\ L \in Nat BY <1>sc, OAAssumption, TL!SMTT("r10") DEF OAInsOK
<1>0. idx(fp[self], index[self]) = OASl(index[self]) BY <1>s, <1>si, OA_IdxC, TL!SMTT("r10") DEF OASl
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ei, ej, lo, fp, index, expected >>
  BY <1>0, TL!SMTT("r10") DEF cas, OAInvA, OAT_res
<1>3. PICK np \in {"insrt"} : pc' = [pc EXCEPT ![self] = np] BY <1>0, <1>a, TL!SMTT("r10") DEF cas, OAT_res
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    <3>1. OAInsOK(table, external, fp[self], index[self], expected[self], "insrt") BY <1>sc, OA_CasToIns, TL!SMTT("r10")
    <3>. QED BY <3>1, <1>3, <1>2, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_cas ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, cas(self)
  PROVE OAInvC'
  BY OA_C_casOK, OA_C_casNo, TL!SMTT("r10")

LEMMA OA_C_tryEv ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, tryEv(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "tryEv" BY TL!SMTT("r10") DEF tryEv
<1>2. UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF tryEv
<1>3. PICK np \in {"waitIns", "put"} : /\ pc' = [pc EXCEPT ![self] = np]
                                        /\ (np = "waitIns") = (evict = FALSE)
                                        /\ evict' = IF evict = FALSE THEN TRUE ELSE evict
  BY <1>c, TL!SMTT("r10") DEF tryEv, C_ev
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>3, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh'
  <2>1. CASE evict = FALSE
    <3>1. np = "waitIns" /\ evict' = TRUE BY <2>1, <1>3, TL!SMTT("r10")
    <3>2. pc'[self] = "waitIns" BY <3>1, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10") DEF C_evh, OAHoldPcs
  <2>2. CASE evict # FALSE
    <3>1. np = "put" /\ evict' = evict BY <2>2, <1>3, TL!SMTT("r10")
    <3>. QED BY <3>1, <1>1, <1>3, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>6. C_uh'
  <2>1. CASE evict = FALSE
    <3>1. \A w \in Writer : pc[w] \notin OAHoldPcs BY <2>1, <1>c, TL!SMTT("r10") DEF C_evh
    <3>2. \A w \in Writer : pc'[w] \in OAHoldPcs => w = self BY <3>1, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>2, TL!SMTT("r10") DEF C_uh
  <2>2. CASE evict # FALSE
    <3>1. np = "put" BY <2>2, <1>3, TL!SMTT("r10")
    <3>. QED BY <3>1, <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_waitIns ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, waitIns(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "waitIns" BY TL!SMTT("r10") DEF waitIns
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >> BY TL!SMTT("r10") DEF waitIns
<1>2b. ei' = [ei EXCEPT ![self] = 1] /\ ej' = [ej EXCEPT ![self] = 1] /\ lo' = [lo EXCEPT ![self] = 0] BY TL!SMTT("r10") DEF waitIns
<1>3. PICK np \in {"strIns"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF waitIns
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_ej, OAT_lo
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' /\ C_ev' /\ C_th' /\ C_eh' /\ C_nh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_th, C_eh, C_nh, C_mg, OAMerge
  <2>2. C_lo' /\ C_loh' BY <1>2, <1>2b, <1>c, TL!SMTT("r10") DEF C_lo, C_loh
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx'
  <2>0. DEFINE S == {w \in Writer : pc[w] \in OAWaitPcs}
  <2>1. S \in SUBSET (Writer \ {self}) BY <1>1, TL!SMTT("r10") DEF OAWaitPcs
  <2>2. Cardinality(S) = Cardinality(Writer) - 1 + Cardinality(Reader) BY <1>c, TL!SMTT("r10") DEF waitIns, C_wc
  <2>3. S = Writer \ {self} BY <2>1, <2>2, OA_WaitAll, TL!SMTT("r10")
  <2>4. \A w \in Writer \ {self} : pc[w] \in OAWaitPcs BY <2>3, TL!SMTT("r10")
  <2>5. \A w \in Writer \ {self} : pc'[w] \in OAWaitPcs BY <2>4, <1>4, TL!SMTT("r10")
  <2>. QED BY <2>5, <1>3, <1>a, TL!SMTT("r10") DEF C_mx, OAWaitPut, OAEvEnd, OAEvPcs, OAWaitPcs, OAT_pc
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>2b, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc, OAT_ei, OAT_ej
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_endEv ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, endEv(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "endEv" BY TL!SMTT("r10") DEF endEv
<1>2. UNCHANGED << table, external, newexternal, waitCnt, history, stack, ei, ej, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF endEv
<1>3. PICK np \in {"put"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF endEv
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF endEv, C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>h. \A w \in Writer \ {self} : pc[w] \notin OAHoldPcs BY <1>1, <1>c, TL!SMTT("r10") DEF C_uh, OAHoldPcs
<1>5. C_evh'
  <2>1. evict' = FALSE BY TL!SMTT("r10") DEF endEv
  <2>2. \A w \in Writer : pc'[w] \notin OAHoldPcs BY <1>h, <1>3, <1>4, <1>a, TL!SMTT("r10") DEF OAT_pc, OAHoldPcs, OAEvPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF C_evh
<1>6. C_uh'
  <2>2. \A w \in Writer : pc'[w] \notin OAHoldPcs BY <1>h, <1>3, <1>4, <1>a, TL!SMTT("r10") DEF OAT_pc, OAHoldPcs, OAEvPcs
  <2>. QED BY <2>2, TL!SMTT("r10") DEF C_uh
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx'
  <2>1. \A w \in Writer : pc'[w] \notin OAEvEnd BY <1>h, <1>3, <1>4, <1>a, TL!SMTT("r10") DEF OAT_pc, OAHoldPcs, OAEvPcs, OAEvEnd
  <2>. QED BY <2>1, TL!SMTT("r10") DEF C_mx
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_strIns ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, strIns(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "strIns" BY TL!SMTT("r10") DEF strIns
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ej, fp, index, result, expected >> BY TL!SMTT("r10") DEF strIns
<1>3. PICK np \in {"nestedIns", "flush"} :
        /\ pc' = [pc EXCEPT ![self] = np]
        /\ (np = "nestedIns") = (ei[self] <= K + L)
        /\ lo' = IF ei[self] <= K + L THEN [lo EXCEPT ![self] = table[OASl(ei[self] + 1)]] ELSE lo
        /\ ei' = IF ei[self] <= K + L THEN ei ELSE [ei EXCEPT ![self] = 1]
  BY TL!SMTT("r10") DEF strIns, OASl
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_lo
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>sj. ej[self] = ei[self] /\ ei[self] \in Int BY <1>1, <1>a, <1>c, TL!SMTT("r10") DEF C_e, OAEvOK, OAT_ei
<1>nt. \A w \in Writer : pc[w] \notin {"nestedIns", "set"} BY <1>1, <1>nn, TL!SMTT("r10")
<1>tk. OATabOK(table, history, external, newexternal) BY <1>nt, <1>c, TL!SMTT("r10") DEF C_t1
<1>v. OASl(ei[self] + 1) \in 1..K /\ table[OASl(ei[self] + 1)] \in OAVals BY <1>sj, <1>c, OA_SlRange, TL!SMTT("r10") DEF C_tab
<1>vh. table[OASl(ei[self] + 1)] \in {0, empty} \cup history \cup {-g : g \in history}
  <2>1. CASE table[OASl(ei[self] + 1)] = empty BY <2>1, TL!SMTT("r10")
  <2>2. CASE table[OASl(ei[self] + 1)] \in fps
    <3>1. abs(table[OASl(ei[self] + 1)]) \in history BY <2>2, <1>v, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>. QED BY <3>1, <2>2, OA_NegFacts, TL!SMTT("r10")
  <2>3. CASE table[OASl(ei[self] + 1)] \in OANeg
    <3>1. abs(table[OASl(ei[self] + 1)]) \in history BY <2>3, <1>v, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>2. table[OASl(ei[self] + 1)] = -(abs(table[OASl(ei[self] + 1)])) BY <2>3, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <1>v, TL!SMTT("r10") DEF OAVals
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' /\ C_ev' /\ C_th' /\ C_eh' /\ C_nh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_th, C_eh, C_nh, C_mg, OAMerge
  <2>2. C_lo' /\ C_loh'
    <3>1. CASE ei[self] <= K + L
      <4>1. lo' = [lo EXCEPT ![self] = table[OASl(ei[self] + 1)]] BY <3>1, <1>3, TL!SMTT("r10")
      <4>2. C_lo' BY <4>1, <1>v, <1>c, TL!SMTT("r10") DEF C_lo
      <4>3. C_loh'
        <5>. SUFFICES ASSUME NEW w \in Writer PROVE lo'[w] \in {0, empty} \cup history' \cup {-g : g \in history'} BY TL!SMTT("r10") DEF C_loh
        <5>1. CASE w = self BY <5>1, <4>1, <1>vh, <1>2, <1>c, TL!SMTT("r10") DEF C_lo
        <5>2. CASE w # self BY <5>2, <4>1, <1>2, <1>c, TL!SMTT("r10") DEF C_lo, C_loh
        <5>. QED BY <5>1, <5>2, TL!SMTT("r10")
      <4>. QED BY <4>2, <4>3, TL!SMTT("r10")
    <3>2. CASE ~(ei[self] <= K + L)
      <4>1. lo' = lo BY <3>2, <1>3, TL!SMTT("r10")
      <4>. QED BY <4>1, <1>2, <1>c, TL!SMTT("r10") DEF C_lo, C_loh
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx'
  <2>1. CASE np = "nestedIns" BY <2>1, <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
  <2>2. CASE np = "flush"
    <3>1. pc'[self] = "flush" BY <2>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, TL!SMTT("r10") DEF C_nx
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>es. OAEvOK(self)'
  <2>1. CASE np = "nestedIns"
    <3>1. ei[self] <= K + L BY <2>1, <1>3, TL!SMTT("r10")
    <3>2. lo'[self] = table[OASl(ei[self] + 1)] BY <3>1, <1>3, <1>a, TL!SMTT("r10") DEF OAT_lo
    <3>3. table'[OASl(ej'[self] + 1)] = lo'[self] BY <3>2, <1>2, <1>sj, TL!SMTT("r10")
    <3>4. OATStar(self)' = table
      <4>1. OATStar(self)' = [table EXCEPT ![OASl(ei[self] + 1)] = table[OASl(ei[self] + 1)]] BY <3>2, <1>2, <1>sj, TL!SMTT("r10") DEF OATStar
      <4>. QED BY <4>1, <1>v, <1>c, TL!SMTT("r10") DEF C_tab
    <3>5. pc'[self] = "nestedIns" BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>3, <3>4, <3>5, <1>tk, <1>2, TL!SMTT("r10") DEF OAEvOK
  <2>2. CASE np = "flush"
    <3>1. pc'[self] = "flush" BY <2>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>11. C_t1'
  <2>1. CASE np = "nestedIns"
    <3>1. pc'[self] = "nestedIns" BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, TL!SMTT("r10") DEF C_t1
  <2>2. CASE np = "flush" BY <2>2, <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_nestedIns ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, nestedIns(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "nestedIns" BY TL!SMTT("r10") DEF nestedIns
<1>2. UNCHANGED << external, newexternal, evict, waitCnt, history, stack, ei, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF nestedIns
<1>3. PICK np \in {"nestedIns", "set"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF nestedIns
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF nestedIns, OAT_pc, OAT_ej
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>ev. /\ (lo[self] \in fps \/ table[OASl(ej[self] + 1)] = lo[self])
       /\ OATabOK(OATStar(self), history, external, newexternal)
  BY <1>1, <1>c, TL!SMTT("r10") DEF C_e, OAEvOK
<1>ej. ej[self] \in Int /\ ei[self] \in Int /\ OASl(ej[self]) \in 1..K /\ OASl(ej[self] + 1) \in 1..K
  BY <1>a, OA_SlRange, TL!SMTT("r10") DEF OAT_ej, OAT_ei
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>X. ASSUME compare(lo[self], mod(ei[self] + 1, K), table[mod(ej[self], K)], mod(ej[self], K)) <= -1
     PROVE /\ C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' /\ OAEvOK(self)' /\ C_t1'
  <2>0. DEFINE a == OASl(ej[self])  b == OASl(ej[self] + 1)
  <2>1. lo[self] \in fps /\ table[a] \in fps BY <1>X, TL!SMTT("r10") DEF compare, OASl
  <2>2. table' = [table EXCEPT ![b] = table[a]] /\ ej' = [ej EXCEPT ![self] = ej[self] - 1]
    BY <1>X, TL!SMTT("r10") DEF nestedIns, OASl
  <2>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
    <3>1. C_ev' /\ C_lo' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_ev, C_lo, C_eh, C_nh, C_loh, C_mg, OAMerge
    <3>2. C_tab' BY <2>2, <1>ej, <1>c, TL!SMTT("r10") DEF C_tab
    <3>3. C_th'
      <4>. SUFFICES ASSUME NEW q \in 1..K, table'[q] # empty PROVE abs(table'[q]) \in history' BY TL!SMTT("r10") DEF C_th
      <4>1. table'[q] = table[q] \/ table'[q] = table[a] BY <2>2, <1>ej, <1>c, TL!SMTT("r10") DEF C_tab
      <4>2. table[a] # empty BY <2>1, OA_NegFacts, TL!SMTT("r10")
      <4>. QED BY <4>1, <4>2, <1>2, <1>ej, <1>c, TL!SMTT("r10") DEF C_th
    <3>. QED BY <3>1, <3>2, <3>3, TL!SMTT("r10")
  <2>es. OAEvOK(self)'
    <3>1. pc'[self] \in {"nestedIns", "set"} BY <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>2. OATStar(self)' = [table' EXCEPT ![a] = lo[self]]
      <4>1. ej'[self] + 1 = ej[self] BY <2>2, <1>ej, <1>a, TL!SMTT("r10") DEF OAT_ej
      <4>. QED BY <4>1, <1>2, TL!SMTT("r10") DEF OATStar
    <3>3. CASE a = b
      <4>1. table' = table BY <3>3, <2>2, <1>ej, <1>c, TL!SMTT("r10") DEF C_tab
      <4>2. OATStar(self)' = OATStar(self) BY <4>1, <3>2, <3>3, TL!SMTT("r10") DEF OATStar
      <4>. QED BY <4>2, <2>1, <3>1, <1>ev, <1>2, TL!SMTT("r10") DEF OAEvOK
    <3>4. CASE a # b
      <4>0. table \in [1..K -> OAVals] BY <1>c, TL!SMTT("r10") DEF C_tab
      <4>1. OATStar(self)[a] = table[a] /\ OATStar(self)[b] = lo[self] BY <3>4, <4>0, <1>ej, TL!SMTT("r10") DEF OATStar
      <4>2. OATStar(self)' = [OATStar(self) EXCEPT ![a] = OATStar(self)[b], ![b] = OATStar(self)[a]]
        BY <4>0, <4>1, <3>2, <2>2, <3>4, <1>ej, TL!SMTT("r10") DEF OATStar
      <4>3. OATabOK([OATStar(self) EXCEPT ![a] = OATStar(self)[b], ![b] = OATStar(self)[a]], history, external, newexternal)
        BY <4>1, <2>1, <3>4, <1>ej, <1>ev, OA_SwapTabOK, TL!SMTT("r10")
      <4>. QED BY <4>2, <4>3, <2>1, <3>1, <1>2, TL!SMTT("r10") DEF OAEvOK
    <3>. QED BY <3>3, <3>4, TL!SMTT("r10")
  <2>t1. C_t1'
    <3>1. pc'[self] \in {"nestedIns", "set"} BY <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, TL!SMTT("r10") DEF C_t1
  <2>. QED BY <2>t, <2>es, <2>t1, TL!SMTT("r10")
<1>Y. ASSUME ~(compare(lo[self], mod(ei[self] + 1, K), table[mod(ej[self], K)], mod(ej[self], K)) <= -1)
     PROVE /\ C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' /\ OAEvOK(self)' /\ C_t1'
  <2>2. UNCHANGED << table, ej >> BY <1>Y, TL!SMTT("r10") DEF nestedIns
  <2>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
    BY <1>2, <2>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>es. OAEvOK(self)'
    <3>1. pc'[self] \in {"nestedIns", "set"} BY <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>2. OATStar(self)' = OATStar(self) BY <2>2, <1>2, TL!SMTT("r10") DEF OATStar
    <3>. QED BY <3>1, <3>2, <2>2, <1>2, <1>ev, TL!SMTT("r10") DEF OAEvOK
  <2>t1. C_t1'
    <3>1. pc'[self] \in {"nestedIns", "set"} BY <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
    <3>. QED BY <3>1, TL!SMTT("r10") DEF C_t1
  <2>. QED BY <2>t, <2>es, <2>t1, TL!SMTT("r10")
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>X, <1>Y, TL!SMTT("r10")
<1>es. OAEvOK(self)' BY <1>X, <1>Y, TL!SMTT("r10")
<1>11. C_t1' BY <1>X, <1>Y, TL!SMTT("r10")
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_set ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, set(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "set" BY TL!SMTT("r10") DEF set
<1>2. UNCHANGED << external, newexternal, evict, waitCnt, history, stack, lo, fp, index, result, expected >> BY TL!SMTT("r10") DEF set
<1>2b. table' = [table EXCEPT ![OASl(ej[self] + 1)] = lo[self]] /\ ej' = [ej EXCEPT ![self] = ei[self] + 1]
       /\ ei' = [ei EXCEPT ![self] = ei[self] + 1]
  BY TL!SMTT("r10") DEF set, OASl
<1>3. PICK np \in {"strIns"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF set
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_ej
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>ev. /\ (lo[self] \in fps \/ table[OASl(ej[self] + 1)] = lo[self])
       /\ OATabOK(OATStar(self), history, external, newexternal)
  BY <1>1, <1>c, TL!SMTT("r10") DEF C_e, OAEvOK
<1>ej. ej[self] \in Int /\ ei[self] \in Int /\ OASl(ej[self] + 1) \in 1..K BY <1>a, OA_SlRange, TL!SMTT("r10") DEF OAT_ej, OAT_ei
<1>lv. lo[self] \in OAVals BY <1>ev, <1>ej, <1>c, TL!SMTT("r10") DEF C_tab, OAVals
<1>ts. table' = OATStar(self) BY <1>2b, TL!SMTT("r10") DEF OATStar
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_ev' /\ C_lo' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_ev, C_lo, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>2. C_tab' BY <1>ts, <1>ev, TL!SMTT("r10") DEF C_tab, OATabOK
  <2>3. C_th' BY <1>ts, <1>ev, <1>2, TL!SMTT("r10") DEF C_th, OATabOK
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>es. OAEvOK(self)' BY <1>3, <1>2b, <1>ej, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc, OAT_ei, OAT_ej
<1>11. C_t1'
  <2>1. \A w \in Writer : pc'[w] \notin {"nestedIns", "set"} BY <1>3, <1>4, <1>nn, <1>a, TL!SMTT("r10") DEF OAT_pc
  <2>. QED BY <2>1, <1>ts, <1>ev, <1>2, TL!SMTT("r10") DEF C_t1
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_flushW ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, flush(self),
         ei[self] <= K + L, (table[mod(ei[self], K)] # empty /\ table[mod(ei[self], K)] > largestElem(newexternal) /\ ((ei[self] <= K /\ ~wrapped(table[mod(ei[self], K)], ei[self])) \/ (ei[self] > K /\ wrapped(table[mod(ei[self], K)], ei[self]))))
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "flush" BY TL!SMTT("r10") DEF flush
<1>q. ei[self] \in Int /\ OASl(ei[self]) \in 1..K /\ table[OASl(ei[self])] \in OAVals BY <1>a, <1>c, OA_SlRange, TL!SMTT("r10") DEF OAT_ei, C_tab
<1>vh. table[OASl(ei[self])] \in {0, empty} \cup history \cup {-g : g \in history}
  <2>1. CASE table[OASl(ei[self])] = empty BY <2>1, TL!SMTT("r10")
  <2>2. CASE table[OASl(ei[self])] \in fps
    <3>1. abs(table[OASl(ei[self])]) \in history BY <2>2, <1>q, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>. QED BY <3>1, <2>2, OA_NegFacts, TL!SMTT("r10")
  <2>3. CASE table[OASl(ei[self])] \in OANeg
    <3>1. abs(table[OASl(ei[self])]) \in history BY <2>3, <1>q, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>2. table[OASl(ei[self])] = -(abs(table[OASl(ei[self])])) BY <2>3, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <1>q, TL!SMTT("r10") DEF OAVals
<1>0. DEFINE v == table[OASl(ei[self])]
<1>lo. lo' = [lo EXCEPT ![self] = v] /\ lo'[self] = v BY <1>a, TL!SMTT("r10") DEF flush, OASl, OAT_lo
<1>2. UNCHANGED << external, evict, waitCnt, history, stack, ej, fp, index, result, expected >> BY TL!SMTT("r10") DEF flush
<1>2b. /\ newexternal' = Append(newexternal \o subSeqSmaller(external, newexternal, v), v)
       /\ table' = [table EXCEPT ![OASl(ei[self])] = v * (-1)]
       /\ ei' = [ei EXCEPT ![self] = ei[self] + 1]
  BY <1>lo, TL!SMTT("r10") DEF flush, OASl
<1>3. PICK np \in {"flush"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF flush
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>lo, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_lo
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>nx. newexternal \in Seq(Int) /\ OAInc(newexternal) /\ external \in Seq(Int) /\ OAInc(external)
  BY <1>a, TL!SMTT("r10") DEF OAT_nx, OAS_nx, OAT_ext, OAS_ext
<1>lg. largestElem(newexternal) >= 0 /\ largestElem(newexternal) \in Int
  <2>1. CASE newexternal = << >> BY <2>1, <1>nx, OA_Largest, TL!SMTT("r10")
  <2>2. CASE newexternal # << >>
    <3>1. largestElem(newexternal) \in OARng(newexternal) BY <2>2, <1>nx, OA_Largest, TL!SMTT("r10")
    <3>2. OARng(newexternal) \subseteq fps BY <1>c, <1>a, TL!SMTT("r10") DEF C_nh, OAT_hist
    <3>. QED BY <3>1, <3>2, OA_NegFacts, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>vf. v \in fps /\ v \in history /\ v \in Int
  <2>1. v # empty /\ v > largestElem(newexternal) BY TL!SMTT("r10") DEF OASl
  <2>2. v \notin OANeg BY <2>1, <1>lg, OA_NegFacts, TL!SMTT("r10")
  <2>3. v \in fps BY <2>1, <2>2, <1>q, TL!SMTT("r10") DEF OAVals
  <2>4. v \in history
    <3>0. history \subseteq fps /\ v > 0 /\ v # empty /\ v \in Int BY <2>3, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAT_hist
    <3>1. v # 0 BY <3>0, TL!SMTT("r10")
    <3>2. v \notin {-g : g \in history} BY <3>0, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <1>vh, <3>0, <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>3, <2>4, OA_NegFacts, TL!SMTT("r10")
<1>fm. /\ OAMerge(external, newexternal')
       /\ OARng(newexternal') = OARng(newexternal) \cup {x \in OARng(external) : x < v /\ x > largestElem(newexternal)} \cup {v}
  BY <1>2b, <1>nx, <1>vf, <1>c, OA_FlushMerge, TL!SMTT("r10") DEF C_mg, OASl
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_ev' /\ C_eh' BY <1>2, <1>c, TL!SMTT("r10") DEF C_ev, C_eh
  <2>2. C_tab' /\ C_th'
    <3>1. v * (-1) \in OANeg /\ v * (-1) # empty /\ abs(v * (-1)) = v BY <1>vf, OA_NegFacts, OAAssumption, TL!SMTT("r10") DEF OANeg
    <3>2. C_tab' BY <3>1, <1>2b, <1>q, <1>c, TL!SMTT("r10") DEF C_tab, OAVals
    <3>3. C_th'
      <4>. SUFFICES ASSUME NEW q \in 1..K, table'[q] # empty PROVE abs(table'[q]) \in history' BY TL!SMTT("r10") DEF C_th
      <4>1. CASE q = OASl(ei[self]) BY <4>1, <3>1, <1>2b, <1>q, <1>vf, <1>2, <1>c, TL!SMTT("r10") DEF C_tab
      <4>2. CASE q # OASl(ei[self]) BY <4>2, <1>2b, <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_th
      <4>. QED BY <4>1, <4>2, TL!SMTT("r10")
    <3>. QED BY <3>2, <3>3, TL!SMTT("r10")
  <2>3. C_lo' /\ C_loh' BY <1>lo, <1>vf, <1>2, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_lo, C_loh, OAVals
  <2>4. C_nh'
    <3>1. OARng(external) \subseteq history /\ OARng(newexternal) \subseteq history BY <1>c, TL!SMTT("r10") DEF C_eh, C_nh
    <3>. QED BY <3>1, <1>fm, <1>vf, <1>2, TL!SMTT("r10") DEF C_nh
  <2>5. C_mg' BY <1>fm, <1>2, TL!SMTT("r10") DEF C_mg
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx'
  <2>1. pc'[self] = "flush" BY <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
  <2>. QED BY <2>1, TL!SMTT("r10") DEF C_nx
<1>es. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
<1>11. C_t1'
  <2>1. \A w \in Writer : pc[w] \notin {"nestedIns", "set"} BY <1>1, <1>nn, TL!SMTT("r10")
  <2>2. OATabOK(table, history, external, newexternal) BY <2>1, <1>c, TL!SMTT("r10") DEF C_t1
  <2>3. OARng(newexternal') \subseteq OARng(newexternal) \cup OARng(external) \cup {v}
        /\ OARng(newexternal) \cup {v} \subseteq OARng(newexternal') BY <1>fm, TL!SMTT("r10")
  <2>4. OATabOK([table EXCEPT ![OASl(ei[self])] = table[OASl(ei[self])] * (-1)], history, external, newexternal')
    BY <2>2, <2>3, <1>q, <1>vf, OA_FlushTabOK, TL!SMTT("r10")
  <2>. QED BY <2>4, <1>2b, <1>2, TL!SMTT("r10") DEF C_t1
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_flushS ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, flush(self),
         ei[self] <= K + L, ~(table[mod(ei[self], K)] # empty /\ table[mod(ei[self], K)] > largestElem(newexternal) /\ ((ei[self] <= K /\ ~wrapped(table[mod(ei[self], K)], ei[self])) \/ (ei[self] > K /\ wrapped(table[mod(ei[self], K)], ei[self]))))
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "flush" BY TL!SMTT("r10") DEF flush
<1>q. ei[self] \in Int /\ OASl(ei[self]) \in 1..K /\ table[OASl(ei[self])] \in OAVals BY <1>a, <1>c, OA_SlRange, TL!SMTT("r10") DEF OAT_ei, C_tab
<1>vh. table[OASl(ei[self])] \in {0, empty} \cup history \cup {-g : g \in history}
  <2>1. CASE table[OASl(ei[self])] = empty BY <2>1, TL!SMTT("r10")
  <2>2. CASE table[OASl(ei[self])] \in fps
    <3>1. abs(table[OASl(ei[self])]) \in history BY <2>2, <1>q, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>. QED BY <3>1, <2>2, OA_NegFacts, TL!SMTT("r10")
  <2>3. CASE table[OASl(ei[self])] \in OANeg
    <3>1. abs(table[OASl(ei[self])]) \in history BY <2>3, <1>q, <1>c, OA_NegFacts, TL!SMTT("r10") DEF C_th
    <3>2. table[OASl(ei[self])] = -(abs(table[OASl(ei[self])])) BY <2>3, OA_NegFacts, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, <1>q, TL!SMTT("r10") DEF OAVals
<1>lo. lo' = [lo EXCEPT ![self] = table[OASl(ei[self])]] BY <1>a, TL!SMTT("r20") DEF flush, OASl, OAT_lo
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, stack, ej, fp, index, result, expected >>
  BY <1>lo, <1>a, TL!SMTT("r20") DEF flush, OASl, OAT_lo
<1>2b. ei' = [ei EXCEPT ![self] = ei[self] + 1] BY TL!SMTT("r10") DEF flush
<1>3. PICK np \in {"flush"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF flush
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>lo, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_lo
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' /\ C_ev' /\ C_th' /\ C_eh' /\ C_nh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_th, C_eh, C_nh, C_mg, OAMerge
  <2>2. C_lo' BY <1>lo, <1>q, <1>c, TL!SMTT("r10") DEF C_lo
  <2>3. C_loh'
    <3>. SUFFICES ASSUME NEW w \in Writer PROVE lo'[w] \in {0, empty} \cup history' \cup {-g : g \in history'} BY TL!SMTT("r10") DEF C_loh
    <3>1. CASE w = self BY <3>1, <1>lo, <1>vh, <1>2, <1>c, TL!SMTT("r10") DEF C_lo
    <3>2. CASE w # self BY <3>2, <1>lo, <1>2, <1>c, TL!SMTT("r10") DEF C_lo, C_loh
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>es. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_flushE ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, flush(self),
         ~(ei[self] <= K + L)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "flush" BY TL!SMTT("r10") DEF flush
<1>2. UNCHANGED << table, ei, lo, evict, waitCnt, history, stack, ej, fp, index, result, expected >> BY TL!SMTT("r10") DEF flush
<1>2b. external' = newexternal \o subSeqLarger(external, newexternal) /\ newexternal' = << >> BY TL!SMTT("r10") DEF flush
<1>3. PICK np \in {"rtrn"} : pc' = [pc EXCEPT ![self] = np] BY TL!SMTT("r10") DEF flush
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc
<1>mx. \A w \in Writer \ {self} : pc[w] \in OAWaitPut BY <1>1, <1>c, TL!SMTT("r10") DEF C_mx, OAEvEnd, OAEvPcs
<1>nn. \A w \in Writer \ {self} : pc[w] \notin {"strIns", "nestedIns", "set", "flush", "rtrn", "chkSnc", "cntns", "onSnc", "insrt", "isMth", "cas"}
  BY <1>mx, TL!SMTT("r10") DEF OAWaitPut, OAWaitPcs
<1>nx. newexternal \in Seq(Int) /\ OAInc(newexternal) /\ external \in Seq(Int) /\ OAInc(external)
  BY <1>a, TL!SMTT("r10") DEF OAT_nx, OAS_nx, OAT_ext, OAS_ext
<1>rg. OARng(external') = OARng(external) \cup OARng(newexternal) BY <1>2b, <1>nx, <1>c, OA_FlushEndRng, TL!SMTT("r10") DEF C_mg
<1>e0. OARng(<< >>) = {} /\ largestElem(<< >>) = 0 BY TL!SMTT("r10") DEF OARng, largestElem
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_loh' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_lo, C_th, C_loh
  <2>2. C_eh' BY <1>rg, <1>2, <1>c, TL!SMTT("r10") DEF C_eh, C_nh
  <2>3. C_nh' BY <1>2b, <1>e0, TL!SMTT("r10") DEF C_nh
  <2>4. C_mg'
    <3>1. OARng(external') \subseteq fps BY <1>rg, <1>c, <1>a, TL!SMTT("r10") DEF C_eh, C_nh, OAT_hist
    <3>. QED BY <3>1, <1>2b, <1>e0, OA_NegFacts, TL!SMTT("r10") DEF C_mg, OAMerge
  <2>. QED BY <2>1, <2>2, <2>3, <2>4, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>2b, TL!SMTT("r10") DEF C_nx
<1>es. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
<1>11. C_t1'
  <2>1. \A w \in Writer : pc[w] \notin {"nestedIns", "set"} BY <1>1, <1>nn, TL!SMTT("r10")
  <2>2. OATabOK(table, history, external, newexternal) BY <2>1, <1>c, TL!SMTT("r10") DEF C_t1
  <2>3. OATabOK(table, history, external', << >>) BY <2>2, <1>rg, OA_FlushEndTabOK, TL!SMTT("r10")
  <2>. QED BY <2>3, <1>2b, <1>2, TL!SMTT("r10") DEF C_t1
<1>10. C_e'
  <2>. SUFFICES ASSUME NEW e \in Writer PROVE OAEvOK(e)' BY TL!SMTT("r10") DEF C_e
  <2>1. CASE e = self BY <2>1, <1>es, TL!SMTT("r10")
  <2>2. CASE e # self
    <3>1. pc'[e] = pc[e] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAEvOK
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>12. C_w'
  <2>. SUFFICES ASSUME NEW w \in Writer PROVE OAWrOK(w)' BY TL!SMTT("r10") DEF C_w
  <2>1. CASE w = self BY <2>1, <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>2. CASE w # self
    <3>1. pc'[w] = pc[w] BY <2>2, <1>4, TL!SMTT("r10")
    <3>. QED BY <3>1, <2>2, <1>nn, TL!SMTT("r10") DEF OAWrOK, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_flush ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, flush(self)
  PROVE OAInvC'
  BY OA_C_flushW, OA_C_flushS, OA_C_flushE, TL!SMTT("r10")

LEMMA OA_C_rtrn ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, NEW self \in Writer, rtrn(self)
  PROVE OAInvC'
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>b. OAT_tab' /\ OAT_ext' /\ OAT_nx' /\ OAT_hist' /\ OAT_pc' /\ OAT_fp' /\ OAT_ei' /\ OAT_ej' /\ OAT_lo' /\ OAT_res' /\ OAC_fp' /\ OAC_done' /\ OAC_stack' /\ OAC_reset' /\ OAS_ext' /\ OAS_nx' BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>1. pc[self] = "rtrn" BY TL!SMTT("r10") DEF rtrn
<1>st. stack[self] = <<OASaved>> BY <1>1, <1>a, TL!SMTT("r10") DEF OAC_stack, OAEvPcs
<1>hd. Head(stack[self]) = OASaved BY <1>st, TL!SMTT("r10")
<1>2. UNCHANGED << table, external, newexternal, evict, waitCnt, history, fp, index, result, expected >> BY TL!SMTT("r10") DEF rtrn
<1>2b. ei' = [ei EXCEPT ![self] = 1] /\ ej' = [ej EXCEPT ![self] = 1] /\ lo' = [lo EXCEPT ![self] = 0]
  BY <1>hd, TL!SMTT("r10") DEF rtrn, OASaved
<1>3. PICK np \in {"endEv"} : pc' = [pc EXCEPT ![self] = np] BY <1>hd, TL!SMTT("r10") DEF rtrn, OASaved
<1>4. \A w \in Writer \ {self} : pc'[w] = pc[w] /\ fp'[w] = fp[w] /\ index'[w] = index[w] /\ expected'[w] = expected[w] /\ ei'[w] = ei[w] /\ ej'[w] = ej[w] /\ lo'[w] = lo[w]
  BY <1>2, <1>2b, <1>3, <1>a, TL!SMTT("r10") DEF OAT_pc, OAT_ei, OAT_ej, OAT_lo
<1>t. C_tab' /\ C_ev' /\ C_lo' /\ C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg'
  <2>1. C_tab' /\ C_ev' /\ C_th' /\ C_eh' /\ C_nh' /\ C_mg' BY <1>2, <1>c, TL!SMTT("r10") DEF C_tab, C_ev, C_th, C_eh, C_nh, C_mg, OAMerge
  <2>2. C_lo' /\ C_loh' BY <1>2, <1>2b, <1>c, TL!SMTT("r10") DEF C_lo, C_loh
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>ie. C_idx' /\ C_exp' BY <1>2, <1>c, TL!SMTT("r10") DEF C_idx, C_exp
<1>5. C_evh' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_evh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>6. C_uh' BY <1>1, <1>3, <1>a, <1>c, OA_Str_uh, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
<1>7. C_wc' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_wc, TL!SMTT("r10") DEF OAWaitPcs
<1>8. C_mx' BY <1>1, <1>3, <1>a, <1>c, OA_Str_mx, TL!SMTT("r10") DEF OAEvEnd, OAWaitPut, OAEvPcs, OAWaitPcs
<1>9. C_nx' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_Str_nx, TL!SMTT("r10")
<1>10. C_e'
  <2>1. OAEvOK(self)' BY <1>3, <1>a, TL!SMTT("r10") DEF OAEvOK, OAT_pc
  <2>. QED BY <2>1, <1>4, <1>2, <1>a, <1>c, OA_FrameE, TL!SMTT("r10")
<1>11. C_t1' BY <1>1, <1>3, <1>2, <1>a, <1>c, OA_FrameT1, TL!SMTT("r10")
<1>12. C_w'
  <2>1. OAWrOK(self)'
    BY <1>3, <1>a, TL!SMTT("r10") DEF OAWrOK, OAT_pc, OAScanPcs, OAInsPcs
  <2>. QED BY <2>1, <1>4, <1>2, <1>c, OA_FrameW, TL!SMTT("r10")
<1>. QED BY <1>t, <1>ie, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_Step ==
  ASSUME OARegC, OAInvA, OAInvA', OAInvC, [Next]_vars
  PROVE OAInvC'
<1>1. ASSUME NEW self \in Writer, pick(self) PROVE OAInvC' BY <1>1, OA_C_pick, TL!SMTT("r10")
<1>2. ASSUME NEW self \in Writer, put(self) PROVE OAInvC' BY <1>2, OA_C_put, TL!SMTT("r10")
<1>3. ASSUME NEW self \in Writer, waitEv(self) PROVE OAInvC' BY <1>3, OA_C_waitEv, TL!SMTT("r10")
<1>4. ASSUME NEW self \in Writer, endWEv(self) PROVE OAInvC' BY <1>4, OA_C_endWEv, TL!SMTT("r10")
<1>5. ASSUME NEW self \in Writer, chkSnc(self) PROVE OAInvC' BY <1>5, OA_C_chkSnc, TL!SMTT("r10")
<1>6. ASSUME NEW self \in Writer, cntns(self) PROVE OAInvC' BY <1>6, OA_C_cntns, TL!SMTT("r10")
<1>7. ASSUME NEW self \in Writer, onSnc(self) PROVE OAInvC' BY <1>7, OA_C_onSnc, TL!SMTT("r10")
<1>8. ASSUME NEW self \in Writer, insrt(self) PROVE OAInvC' BY <1>8, OA_C_insrt, TL!SMTT("r10")
<1>9. ASSUME NEW self \in Writer, isMth(self) PROVE OAInvC' BY <1>9, OA_C_isMth, TL!SMTT("r10")
<1>10. ASSUME NEW self \in Writer, cas(self) PROVE OAInvC' BY <1>10, OA_C_cas, TL!SMTT("r10")
<1>11. ASSUME NEW self \in Writer, tryEv(self) PROVE OAInvC' BY <1>11, OA_C_tryEv, TL!SMTT("r10")
<1>12. ASSUME NEW self \in Writer, waitIns(self) PROVE OAInvC' BY <1>12, OA_C_waitIns, TL!SMTT("r10")
<1>13. ASSUME NEW self \in Writer, endEv(self) PROVE OAInvC' BY <1>13, OA_C_endEv, TL!SMTT("r10")
<1>14. ASSUME NEW self \in Writer, strIns(self) PROVE OAInvC' BY <1>14, OA_C_strIns, TL!SMTT("r10")
<1>15. ASSUME NEW self \in Writer, nestedIns(self) PROVE OAInvC' BY <1>15, OA_C_nestedIns, TL!SMTT("r10")
<1>16. ASSUME NEW self \in Writer, set(self) PROVE OAInvC' BY <1>16, OA_C_set, TL!SMTT("r10")
<1>17. ASSUME NEW self \in Writer, flush(self) PROVE OAInvC' BY <1>17, OA_C_flush, TL!SMTT("r10")
<1>18. ASSUME NEW self \in Writer, rtrn(self) PROVE OAInvC' BY <1>18, OA_C_rtrn, TL!SMTT("r10")
<1>19. ASSUME UNCHANGED vars PROVE OAInvC'
  <2>1. UNCHANGED << table, external, newexternal, evict, waitCnt, history, pc, stack, ei, ej, lo, fp, index, result, expected >>
    BY <1>19, TL!SMTT("r10") DEF vars
  <2>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
  <2>2. C_tab' /\ C_idx' /\ C_exp' /\ C_ev' /\ C_lo' BY <2>1, <2>c, TL!SMTT("r10") DEF C_tab, C_idx, C_exp, C_ev, C_lo
  <2>3. C_th' /\ C_eh' /\ C_nh' /\ C_loh' /\ C_mg' BY <2>1, <2>c, TL!SMTT("r10") DEF C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
  <2>4a. C_evh' BY <2>1, <2>c, TL!SMTT("r10") DEF C_evh
  <2>4b. C_uh' BY <2>1, <2>c, TL!SMTT("r10") DEF C_uh
  <2>4c. C_wc' BY <2>1, <2>c, TL!SMTT("r10") DEF C_wc
  <2>4d. C_mx' BY <2>1, <2>c, TL!SMTT("r10") DEF C_mx
  <2>4e. C_nx' BY <2>1, <2>c, TL!SMTT("r10") DEF C_nx
  <2>4. C_evh' /\ C_uh' /\ C_wc' /\ C_mx' /\ C_nx' BY <2>4a, <2>4b, <2>4c, <2>4d, <2>4e, TL!SMTT("r10")
  <2>5. C_e' BY <2>1, <2>c, TL!SMTT("r10") DEF C_e, OAEvOK, OATStar
  <2>6. C_t1' BY <2>1, <2>c, TL!SMTT("r10") DEF C_t1
  <2>7. C_w' BY <2>1, <2>c, TL!SMTT("r10") DEF C_w, OAWrOK
  <2>. QED BY <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, TL!SMTT("r10") DEF OAInvC
<1>20. ASSUME Terminating PROVE OAInvC' BY <1>20, <1>19, TL!SMTT("r10") DEF Terminating
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14,
            <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, TL!SMTT("r10") DEF Next, Evict, p, ProcSet

LEMMA OA_C_Init == Init => OAInvC
<1>. SUFFICES ASSUME Init PROVE OAInvC BY TL!SMTT("r10")
<1>0. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
<1>1. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo BY OAAssumption, TL!SMTT("r10") DEF Init, ProcSet, C_tab, C_idx, C_exp, C_ev, C_lo, OAVals
<1>2. C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg BY <1>0, TL!SMTT("r10") DEF Init, ProcSet, C_th, C_eh, C_nh, C_loh, C_mg, OAMerge
<1>3. C_evh /\ C_uh /\ C_mx /\ C_nx BY TL!SMTT("r10") DEF Init, ProcSet, C_evh, C_uh, C_mx, C_nx, OAHoldPcs, OAEvPcs, OAEvEnd
<1>4. C_wc
  <2>1. {w \in Writer : pc[w] \in OAWaitPcs} = {} BY TL!SMTT("r10") DEF Init, ProcSet, OAWaitPcs
  <2>2. Cardinality({}) = 0 BY FST!FS_EmptySet, OA_BrCard, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF Init, C_wc
<1>5. C_e /\ C_w BY TL!SMTT("r10") DEF Init, ProcSet, C_e, C_w, OAEvOK, OAWrOK, OAScanPcs, OAInsPcs
<1>6. C_t1
  <2>0. table = [i \in 1..K |-> empty] /\ history = {} /\ external = << >> /\ newexternal = << >> BY TL!SMTT("r10") DEF Init
  <2>1. table \in [1..K -> OAVals] BY <2>0, TL!SMTT("r10") DEF OAVals
  <2>2. \A q \in 1..K : table[q] = empty BY <2>0, TL!SMTT("r10")
  <2>3. \A q \in 1..K : table[q] \notin fps /\ table[q] \notin OANeg BY <2>2, OA_NegFacts, TL!SMTT("r10")
  <2>5. \A j \in 0..(L-1) : table[OASl(j)] = empty BY <2>2, OA_SlRange, OAAssumption, TL!SMTT("r10")
  <2>4. OATabOK(table, history, external, newexternal)
    <3>1. \A q \in 1..K : table[q] # empty => \E k \in 0..(L-1) : q = OASl(k) BY <2>2, TL!SMTT("r10")
    <3>2. \A j \in 0..(L-1) : table[OASl(j)] # empty => \A k \in 0..(j-1) : table[OASl(k)] # empty BY <2>5, TL!SMTT("r10")
    <3>3. \A q1, q2 \in 1..K : (q1 # q2 /\ table[q1] # empty /\ table[q2] # empty) => abs(table[q1]) # abs(table[q2]) BY <2>2, TL!SMTT("r10")
    <3>4. \A q \in 1..K : table[q] \in fps => (table[q] \notin OARng(external) /\ table[q] \notin OARng(newexternal)) BY <2>3, TL!SMTT("r10")
    <3>5. \A q \in 1..K : table[q] \in OANeg => (-table[q] \in OARng(external) \cup OARng(newexternal)) BY <2>3, TL!SMTT("r10")
    <3>6. \A f \in history : (\E q \in 1..K : table[q] # empty /\ abs(table[q]) = f) \/ f \in OARng(external) BY <2>0, TL!SMTT("r10")
    <3>7. \A q \in 1..K : table[q] # empty => abs(table[q]) \in history BY <2>2, TL!SMTT("r10")
    <3>. QED BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, TL!SMTT("r10") DEF OATabOK
  <2>. QED BY <2>4, TL!SMTT("r10") DEF C_t1
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, TL!SMTT("r10") DEF OAInvC

LEMMA OA_C_Props == ASSUME OARegC, OAInvA, OAInvC PROVE Contains /\ Duplicates /\ Consistent
<1>a. OAT_tab /\ OAT_ext /\ OAT_nx /\ OAT_hist /\ OAT_pc /\ OAT_fp /\ OAT_ei /\ OAT_ej /\ OAT_lo /\ OAT_res /\ OAC_fp /\ OAC_done /\ OAC_stack /\ OAC_reset /\ OAS_ext /\ OAS_nx BY TL!SMTT("r10") DEF OAInvA
<1>c. C_tab /\ C_idx /\ C_exp /\ C_ev /\ C_lo /\ C_th /\ C_eh /\ C_nh /\ C_loh /\ C_mg /\ C_evh /\ C_uh /\ C_wc /\ C_mx /\ C_nx /\ C_e /\ C_t1 /\ C_w BY TL!SMTT("r10") DEF OAInvC
<1>ix. \A g \in Int, k \in 0..(L-1) : idx(g, k) = OASl(k) BY OA_IdxC, TL!SMTT("r10") DEF OASl
<1>ir. \A g \in Int, k \in Int : idx(g, k) \in 1..K BY OA_IdxRange, TL!SMTT("r10")
<1>L. L \in Nat BY OAAssumption, TL!SMTT("r10")
<1>tv. table \in [1..K -> OAVals] BY <1>c, TL!SMTT("r10") DEF C_tab
\* a nonempty table value with abs = f is f or -f
<1>ab. \A f \in fps, q \in 1..K : (table[q] # empty /\ abs(table[q]) = f) => (table[q] = f \/ table[q] = (-1*f))
  <2>. SUFFICES ASSUME NEW f \in fps, NEW q \in 1..K, table[q] # empty, abs(table[q]) = f
               PROVE table[q] = f \/ table[q] = (-1*f) BY TL!SMTT("r10")
  <2>1. table[q] \in fps \/ table[q] \in OANeg BY <1>tv, TL!SMTT("r10") DEF OAVals
  <2>. QED BY <2>1, OA_NegFacts, OAAssumption, TL!SMTT("r10") DEF abs, OANeg
\* a table slot holding f or -f in the insert range yields a match in the probe range
<1>mt. \A f \in fps, q \in 1..K : (table[q] = f \/ table[q] = (-1*f)) /\ (\E k \in 0..(L-1) : q = OASl(k))
          => \E i \in 0..L : isMatch(f, idx(f, i), table)
  <2>. SUFFICES ASSUME NEW f \in fps, NEW q \in 1..K, table[q] = f \/ table[q] = (-1*f),
                      NEW k \in 0..(L-1), q = OASl(k)
               PROVE \E i \in 0..L : isMatch(f, idx(f, i), table) BY TL!SMTT("r10")
  <2>1. idx(f, k) = q BY <1>ix, OA_NegFacts, TL!SMTT("r10")
  <2>2. k \in 0..L BY <1>L, TL!SMTT("r10")
  <2>3. isMatch(f, idx(f, k), table) BY <2>1, TL!SMTT("r10") DEF isMatch
  <2>. QED BY <2>2, <2>3, TL!SMTT("r10")
<1>1. Contains
  <2>1. ASSUME NEW f \in history PROVE contains(f, table, external, L)
    <3>0. f \in fps /\ f \in Int /\ f > 0 /\ f # 0 /\ f # empty /\ abs(f) = f BY <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAT_hist
    <3>x. f \in OARng(external) => contains(f, table, external, L)
      <4>. SUFFICES ASSUME f \in OARng(external) PROVE contains(f, table, external, L) BY TL!SMTT("r10")
      <4>1. DOMAIN external = 1..Len(external) BY <1>a, TL!SMTT("r10") DEF OAT_ext
      <4>. QED BY <4>1, TL!SMTT("r10") DEF OARng, contains
    <3>t. \A T \in {table} : OATabOK(T, history, external, newexternal) => contains(f, table, external, L)
      <4>. SUFFICES ASSUME OATabOK(table, history, external, newexternal) PROVE contains(f, table, external, L) BY TL!SMTT("r10")
      <4>1. (\E q \in 1..K : table[q] # empty /\ abs(table[q]) = f) \/ f \in OARng(external) BY <3>0, TL!SMTT("r10") DEF OATabOK
      <4>2. CASE \E q \in 1..K : table[q] # empty /\ abs(table[q]) = f
        <5>1. PICK q \in 1..K : table[q] # empty /\ abs(table[q]) = f BY <4>2, TL!SMTT("r10")
        <5>2. table[q] = f \/ table[q] = (-1*f) BY <5>1, <3>0, <1>ab, TL!SMTT("r10")
        <5>3. \E k \in 0..(L-1) : q = OASl(k) BY <5>1, TL!SMTT("r10") DEF OATabOK
        <5>. QED BY <5>2, <5>3, <3>0, <1>mt, TL!SMTT("r10") DEF contains
      <4>. QED BY <4>1, <4>2, <3>x, TL!SMTT("r10")
    <3>1. CASE \E e \in Writer : pc[e] \in {"nestedIns", "set"}
      <4>1. PICK e \in Writer : pc[e] \in {"nestedIns", "set"} BY <3>1, TL!SMTT("r10")
      <4>2. /\ (lo[e] \in fps \/ table[OASl(ej[e] + 1)] = lo[e])
            /\ OATabOK(OATStar(e), history, external, newexternal)
        BY <4>1, <1>c, TL!SMTT("r10") DEF C_e, OAEvOK
      <4>3. OASl(ej[e] + 1) \in 1..K BY <1>a, OA_SlRange, TL!SMTT("r10") DEF OAT_ej
      <4>4. (\E q \in 1..K : OATStar(e)[q] # empty /\ abs(OATStar(e)[q]) = f) \/ f \in OARng(external)
        BY <4>2, <3>0, TL!SMTT("r10") DEF OATabOK
      <4>5. CASE \E q \in 1..K : OATStar(e)[q] # empty /\ abs(OATStar(e)[q]) = f
        <5>1. PICK q \in 1..K : OATStar(e)[q] # empty /\ abs(OATStar(e)[q]) = f BY <4>5, TL!SMTT("r10")
        <5>2. \E k \in 0..(L-1) : q = OASl(k) BY <5>1, <4>2, TL!SMTT("r10") DEF OATabOK
        <5>3. CASE OATStar(e)[q] = table[q]
          <6>1. table[q] = f \/ table[q] = (-1*f) BY <5>1, <5>3, <3>0, <1>ab, TL!SMTT("r10")
          <6>. QED BY <6>1, <5>2, <3>0, <1>mt, TL!SMTT("r10") DEF contains
        <5>4. CASE OATStar(e)[q] # table[q]
          <6>1. q = OASl(ej[e] + 1) /\ OATStar(e)[q] = lo[e] BY <5>4, <4>3, <1>tv, TL!SMTT("r10") DEF OATStar
          <6>2. lo[e] \in fps BY <6>1, <5>4, <4>2, TL!SMTT("r10")
          <6>3. lo[e] = f BY <6>1, <6>2, <5>1, OA_NegFacts, TL!SMTT("r10")
          <6>4. f \in ({lo[x] : x \in DOMAIN lo} \ {0}) BY <6>3, <3>0, <1>a, TL!SMTT("r10") DEF OAT_lo
          <6>5. evict = TRUE BY <4>1, <1>c, TL!SMTT("r10") DEF C_evh, OAHoldPcs, OAEvPcs
          <6>. QED BY <6>4, <6>5, TL!SMTT("r10") DEF contains
        <5>. QED BY <5>3, <5>4, TL!SMTT("r10")
      <4>. QED BY <4>4, <4>5, <3>x, TL!SMTT("r10")
    <3>2. CASE ~\E e \in Writer : pc[e] \in {"nestedIns", "set"}
      <4>1. OATabOK(table, history, external, newexternal) BY <3>2, <1>c, TL!SMTT("r10") DEF C_t1
      <4>. QED BY <4>1, <3>t, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, TL!SMTT("r10")
  <2>2. ASSUME NEW f \in fps \ history PROVE ~contains(f, table, external, L)
    <3>0. f \in Int /\ f > 0 /\ f # 0 /\ f # empty /\ abs(f) = f /\ f \notin history BY OA_NegFacts, TL!SMTT("r10")
    <3>1. \A i \in 0..L : ~isMatch(f, idx(f, i), table)
      <4>. SUFFICES ASSUME NEW i \in 0..L, isMatch(f, idx(f, i), table) PROVE FALSE BY TL!SMTT("r10")
      <4>1. idx(f, i) \in 1..K BY <1>ir, <3>0, <1>L, TL!SMTT("r10")
      <4>2. table[idx(f, i)] = f \/ table[idx(f, i)] = (-1*f) BY TL!SMTT("r10") DEF isMatch
      <4>3. table[idx(f, i)] # empty /\ abs(table[idx(f, i)]) = f BY <4>2, <3>0, OA_NegFacts, OAAssumption, TL!SMTT("r10") DEF abs
      <4>4. abs(table[idx(f, i)]) \in history BY <4>1, <4>3, <1>c, TL!SMTT("r10") DEF C_th
      <4>. QED BY <4>3, <4>4, <3>0, TL!SMTT("r10")
    <3>2. ~\E i \in 1..Len(external) : external[i] = f
      <4>1. DOMAIN external = 1..Len(external) BY <1>a, TL!SMTT("r10") DEF OAT_ext
      <4>2. OARng(external) \subseteq history BY <1>c, TL!SMTT("r10") DEF C_eh
      <4>. QED BY <4>1, <4>2, <3>0, TL!SMTT("r10") DEF OARng
    <3>3. f \notin {lo[x] : x \in DOMAIN lo}
      <4>1. DOMAIN lo = Writer BY <1>a, TL!SMTT("r10") DEF OAT_lo
      <4>2. \A x \in Writer : lo[x] \in {0, empty} \cup history \cup {-g : g \in history} BY <1>c, TL!SMTT("r10") DEF C_loh
      <4>3. \A g \in history : -g # f BY <3>0, <1>a, OA_NegFacts, TL!SMTT("r10") DEF OAT_hist
      <4>. QED BY <4>1, <4>2, <4>3, <3>0, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, <3>3, TL!SMTT("r10") DEF contains
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF Contains
<1>nh. evict = FALSE => /\ \A w \in Writer : pc[w] \notin OAHoldPcs
                        /\ newexternal = << >>
                        /\ OATabOK(table, history, external, << >>)
  <2>. SUFFICES ASSUME evict = FALSE PROVE /\ \A w \in Writer : pc[w] \notin OAHoldPcs
                                           /\ newexternal = << >>
                                           /\ OATabOK(table, history, external, << >>) BY TL!SMTT("r10")
  <2>1. \A w \in Writer : pc[w] \notin OAHoldPcs BY <1>c, TL!SMTT("r10") DEF C_evh
  <2>2. \A w \in Writer : pc[w] \notin {"nestedIns", "set", "flush"} BY <2>1, TL!SMTT("r10") DEF OAHoldPcs, OAEvPcs
  <2>3. newexternal = << >> BY <2>2, <1>c, TL!SMTT("r10") DEF C_nx
  <2>4. OATabOK(table, history, external, newexternal) BY <2>2, <1>c, TL!SMTT("r10") DEF C_t1
  <2>. QED BY <2>1, <2>3, <2>4, TL!SMTT("r10")
<1>2. Duplicates
  <2>. SUFFICES ASSUME evict = FALSE, NEW i \in 1..K, NEW j \in (i+1)..K, table[i] # empty, table[j] # empty
               PROVE abs(table[i]) # abs(table[j])
    BY TL!SMTT("r10") DEF Duplicates, FindOrPut
  <2>1. OATabOK(table, history, external, << >>) BY <1>nh, TL!SMTT("r10")
  <2>2. j \in 1..K /\ i # j BY OAAssumption, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10") DEF OATabOK
<1>3. Consistent
  <2>. SUFFICES ASSUME evict = FALSE, NEW f \in history
               PROVE /\ containedInTable(f) => ~containsElem(external, f)
                     /\ containedInTable(f * (-1)) => containsElem(external, f)
                     /\ ~containedInTable(f) => containsElem(external, f)
    BY TL!SMTT("r10") DEF Consistent, FindOrPut
  <2>0. f \in fps /\ f \in Int /\ f > 0 /\ f # empty /\ abs(f) = f /\ abs(f * (-1)) = f /\ f * (-1) = -f
    BY <1>a, OA_NegFacts, OAAssumption, TL!SMTT("r10") DEF OAT_hist, abs
  <2>1. OATabOK(table, history, external, << >>) BY <1>nh, TL!SMTT("r10")
  <2>2. OARng(<< >>) = {} BY TL!SMTT("r10") DEF OARng
  <2>3. containsElem(external, f) <=> f \in OARng(external) BY TL!SMTT("r10") DEF containsElem, OARng
  <2>4. containedInTable(f) => ~containsElem(external, f)
    <3>. SUFFICES ASSUME NEW l \in 0..L, table[idx(abs(f), l)] = f PROVE ~containsElem(external, f)
      BY TL!SMTT("r10") DEF containedInTable
    <3>1. idx(f, l) \in 1..K BY <1>ir, <2>0, <1>L, TL!SMTT("r10")
    <3>2. table[idx(f, l)] \in fps BY <2>0, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, <2>0, <2>1, <2>3, TL!SMTT("r10") DEF OATabOK
  <2>5. containedInTable(f * (-1)) => containsElem(external, f)
    <3>. SUFFICES ASSUME NEW l \in 0..L, table[idx(abs(f * (-1)), l)] = f * (-1) PROVE containsElem(external, f)
      BY TL!SMTT("r10") DEF containedInTable
    <3>1. idx(f, l) \in 1..K BY <1>ir, <2>0, <1>L, TL!SMTT("r10")
    <3>2. table[idx(f, l)] = -f /\ -f \in OANeg BY <2>0, TL!SMTT("r10") DEF OANeg
    <3>3. -(-f) = f BY <2>0, TL!SMTT("r10")
    <3>. QED BY <3>1, <3>2, <3>3, <2>0, <2>1, <2>2, <2>3, TL!SMTT("r10") DEF OATabOK
  <2>6. ~containedInTable(f) => containsElem(external, f)
    <3>. SUFFICES ASSUME ~containedInTable(f), ~(f \in OARng(external)) PROVE FALSE BY <2>3, TL!SMTT("r10")
    <3>1. PICK q \in 1..K : table[q] # empty /\ abs(table[q]) = f BY <2>0, <2>1, TL!SMTT("r10") DEF OATabOK
    <3>2. table[q] = f \/ table[q] = (-1*f) BY <3>1, <2>0, <1>ab, TL!SMTT("r10")
    <3>3. CASE table[q] = f
      <4>1. PICK k \in 0..(L-1) : q = OASl(k) BY <3>1, <2>1, TL!SMTT("r10") DEF OATabOK
      <4>2. idx(f, k) = q BY <4>1, <1>ix, <2>0, TL!SMTT("r10")
      <4>3. k \in 0..L BY <1>L, TL!SMTT("r10")
      <4>. QED BY <4>2, <4>3, <3>3, <2>0, TL!SMTT("r10") DEF containedInTable
    <3>4. CASE table[q] = (-1*f)
      <4>1. table[q] \in OANeg /\ -table[q] = f BY <3>4, <2>0, TL!SMTT("r10") DEF OANeg
      <4>2. -table[q] \in OARng(external) \cup OARng(<< >>) BY <4>1, <2>1, TL!SMTT("r10") DEF OATabOK
      <4>. QED BY <4>1, <4>2, <2>2, TL!SMTT("r10")
    <3>. QED BY <3>2, <3>3, <3>4, TL!SMTT("r10")
  <2>. QED BY <2>4, <2>5, <2>6, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r10")

THEOREM OA_C_Spec == ASSUME OARegC PROVE Spec => [](OAInvA /\ OAInvC)
<1>1. Init => OAInvA /\ OAInvC BY OA_InvA_Init, OA_C_Init, TL!SMTT("r10")
<1>2. OAInvA /\ OAInvC /\ [Next]_vars => (OAInvA /\ OAInvC)'
  <2>. SUFFICES ASSUME OAInvA, OAInvC, [Next]_vars PROVE (OAInvA /\ OAInvC)' BY TL!SMTT("r10")
  <2>1. OAInvA' BY OA_InvA_Step, TL!SMTT("r10")
  <2>2. OAInvC' BY <2>1, OA_C_Step, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!SMTT("r10")
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec
\* END AGENT HELPERS

THEOREM Spec => []CompleteAsSafety
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla
<1>1. OAInvA => CompleteAsSafety BY TL!SMTT("r10") DEF OAInvA, OAT_hist, OAC_done, CompleteAsSafety, ProcSet
<1>. QED BY <1>1, OA_InvA_Spec, TL!PTL
\* END AGENT PROOF OpenAddressing/OpenAddressing_CompleteAsSafety.tla

THEOREM Spec => []Consistent
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla
<1>1. CASE OARegB
  <2>1. Spec => [](OAInvA /\ OAInvB) BY <1>1, OA_B_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvB => Consistent BY <1>1, OA_B_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>2. CASE OARegC
  <2>1. Spec => [](OAInvA /\ OAInvC) BY <1>2, OA_C_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvC => Consistent BY <1>2, OA_C_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>. QED BY <1>1, <1>2, OA_Regimes, TL!SMTT("r10")
\* END AGENT PROOF OpenAddressing/OpenAddressing_Consistent.tla

THEOREM Spec => []Contains
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla
<1>1. CASE OARegB
  <2>1. Spec => [](OAInvA /\ OAInvB) BY <1>1, OA_B_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvB => Contains BY <1>1, OA_B_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>2. CASE OARegC
  <2>1. Spec => [](OAInvA /\ OAInvC) BY <1>2, OA_C_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvC => Contains BY <1>2, OA_C_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>. QED BY <1>1, <1>2, OA_Regimes, TL!SMTT("r10")
\* END AGENT PROOF OpenAddressing/OpenAddressing_Contains.tla

THEOREM Spec => []Duplicates
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla
<1>1. CASE OARegB
  <2>1. Spec => [](OAInvA /\ OAInvB) BY <1>1, OA_B_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvB => Duplicates BY <1>1, OA_B_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>2. CASE OARegC
  <2>1. Spec => [](OAInvA /\ OAInvC) BY <1>2, OA_C_Spec, TL!SMTT("r10")
  <2>2. OAInvA /\ OAInvC => Duplicates BY <1>2, OA_C_Props, TL!SMTT("r10")
  <2>. QED BY <2>1, <2>2, TL!PTL
<1>. QED BY <1>1, <1>2, OA_Regimes, TL!SMTT("r10")
\* END AGENT PROOF OpenAddressing/OpenAddressing_Duplicates.tla

THEOREM Spec => []Sorted
\* BEGIN AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
<1>1. OAInvA => Sorted BY OA_IsSorted, TL!SMTT("r10") DEF OAInvA, OAT_ext, OAT_nx, OAS_ext, OAS_nx, Sorted
<1>. QED BY <1>1, OA_InvA_Spec, TL!PTL
\* END AGENT PROOF OpenAddressing/OpenAddressing_Sorted.tla
====
