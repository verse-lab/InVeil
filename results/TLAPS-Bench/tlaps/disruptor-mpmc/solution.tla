---- MODULE Disruptor_MPMC ----
EXTENDS Disruptor_MPMCDefs

\* BEGIN AGENT HELPERS
LOCAL TP == INSTANCE TLAPS
LOCAL NI == INSTANCE NaturalsInduction
LOCAL FST == INSTANCE FiniteSetTheorems

LEMMA DSizeNat == Size \in Nat /\ Size > 0
  BY SizeIsPositive, TP!SMTT("r5")

LEMMA DDivMod == \A x \in Int : x = (x \div Size) * Size + (x % Size) /\ (x % Size) \in 0..Size-1 /\ (x \div Size) \in Int
  BY DSizeNat, TP!SMTT("r10")

LEMMA DMulSmall == \A k \in Int : (k * Size < Size /\ -Size < k * Size) => k = 0
<1> SUFFICES ASSUME NEW k \in Int, k * Size < Size, -Size < k * Size PROVE k = 0
  BY TP!SMTT("r20")
<1>1. CASE k >= 1
  <2>1. k * Size >= 1 * Size
    BY <1>1, DSizeNat, TP!SMTT("r10")
  <2> QED BY <2>1, DSizeNat, TP!SMTT("r10")
<1>2. CASE k <= -1
  <2>1. k * Size <= (-1) * Size
    BY <1>2, DSizeNat, TP!SMTT("r10")
  <2> QED BY <2>1, DSizeNat, TP!SMTT("r10")
<1> QED BY <1>1, <1>2, TP!SMTT("r10")

LEMMA DUniqAux == \A q1, q2 \in Int : \A r1, r2 \in 0..Size-1 : q1 * Size + r1 = q2 * Size + r2 => (q1 = q2 /\ r1 = r2)
<1> SUFFICES ASSUME NEW q1 \in Int, NEW q2 \in Int, NEW r1 \in 0..Size-1, NEW r2 \in 0..Size-1,
                    q1 * Size + r1 = q2 * Size + r2
             PROVE q1 = q2 /\ r1 = r2
  BY TP!SMTT("r20")
<1>1. (q1 - q2) * Size = r2 - r1
  BY DSizeNat, TP!SMTT("r10")
<1>2. (q1 - q2) * Size < Size /\ -Size < (q1 - q2) * Size
  BY <1>1, DSizeNat, TP!SMTT("r10")
<1>3. q1 - q2 = 0
  BY <1>2, DMulSmall, TP!SMTT("r10")
<1> QED BY <1>3, DSizeNat, TP!SMTT("r10")

LEMMA DDivModUnique == \A x, q \in Int : \A r \in 0..Size-1 : x = q * Size + r => (x \div Size = q /\ x % Size = r)
<1> SUFFICES ASSUME NEW x \in Int, NEW q \in Int, NEW r \in 0..Size-1, x = q * Size + r
             PROVE x \div Size = q /\ x % Size = r
  BY TP!SMTT("r20")
<1>1. x = (x \div Size) * Size + (x % Size) /\ (x % Size) \in 0..Size-1 /\ (x \div Size) \in Int
  BY DDivMod, TP!SMTT("r20")
<1> QED BY <1>1, DUniqAux, TP!SMTT("r20")

LEMMA DModShift == \A x \in Int : (x + Size) % Size = x % Size /\ (x + Size) \div Size = (x \div Size) + 1
<1> SUFFICES ASSUME NEW x \in Int PROVE (x + Size) % Size = x % Size /\ (x + Size) \div Size = (x \div Size) + 1
  BY TP!SMTT("r20")
<1>1. x = (x \div Size) * Size + (x % Size) /\ (x % Size) \in 0..Size-1 /\ (x \div Size) \in Int
  BY DDivMod, TP!SMTT("r20")
<1>2. x + Size = ((x \div Size) + 1) * Size + (x % Size)
  BY <1>1, DSizeNat, TP!SMTT("r10")
<1>3. (x \div Size) + 1 \in Int
  BY <1>1, TP!SMTT("r5")
<1> QED BY <1>1, <1>2, <1>3, DDivModUnique, DSizeNat, TP!SMTT("r20")

LEMMA DModInjGen == \A x, y, qx, qy \in Int : \A m \in 0..Size-1 :
                       (x = qx * Size + m /\ y = qy * Size + m /\ x - y < Size /\ y - x < Size) => x = y
<1> SUFFICES ASSUME NEW x \in Int, NEW y \in Int, NEW qx \in Int, NEW qy \in Int, NEW m \in 0..Size-1,
                    x = qx * Size + m, y = qy * Size + m, x - y < Size, y - x < Size
             PROVE x = y
  BY TP!SMTT("r20")
<1>1. (qx - qy) * Size < Size /\ -Size < (qx - qy) * Size
  BY DSizeNat, TP!SMTT("r10")
<1>2. qx - qy = 0
  BY <1>1, DMulSmall, TP!SMTT("r10")
<1> QED BY <1>2, TP!SMTT("r10")

LEMMA DModInj == \A x, y \in Int : (x % Size = y % Size /\ x - y < Size /\ y - x < Size) => x = y
<1> SUFFICES ASSUME NEW x \in Int, NEW y \in Int, x % Size = y % Size, x - y < Size, y - x < Size
             PROVE x = y
  BY TP!SMTT("r20")
<1>1. x = (x \div Size) * Size + (x % Size) /\ (x % Size) \in 0..Size-1 /\ (x \div Size) \in Int
  BY DDivMod, TP!SMTT("r20")
<1>2. y = (y \div Size) * Size + (x % Size) /\ (y \div Size) \in Int
  BY DDivMod, TP!SMTT("r20")
<1> QED BY <1>1, <1>2, DModInjGen, TP!SMTT("r20")

LEMMA DModLe == \A x \in Nat : x % Size <= x
  BY DSizeNat, TP!SMTT("r10")

LEMMA DDivSmall == \A x \in Int : (0 <= x /\ x < Size) => (x \div Size = 0 /\ x % Size = x)
<1> SUFFICES ASSUME NEW x \in Int, 0 <= x, x < Size PROVE x \div Size = 0 /\ x % Size = x
  BY TP!SMTT("r20")
<1>1. x = 0 * Size + x /\ x \in 0..Size-1
  BY DSizeNat, TP!SMTT("r10")
<1> QED BY <1>1, DDivModUnique, TP!SMTT("r20")

-----------------------------------------------------------------------------
LEMMA DIdxRange == \A x \in Int : Buffer!IndexOf(x) \in 0..Size-1
  BY DDivMod, TP!SMTT("r20") DEF Buffer!IndexOf

LEMMA DIdxInj == \A x, y \in Int : (Buffer!IndexOf(x) = Buffer!IndexOf(y) /\ x - y < Size /\ y - x < Size) => x = y
  BY DModInj, TP!SMTT("r20") DEF Buffer!IndexOf

LEMMA DIdxShift == \A x \in Int : Buffer!IndexOf(x + Size) = Buffer!IndexOf(x)
  BY DModShift, TP!SMTT("r20") DEF Buffer!IndexOf

LEMMA DIdxSmall == \A x \in Int : (0 <= x /\ x < Size) => Buffer!IndexOf(x) = x
  BY DDivSmall, TP!SMTT("r20") DEF Buffer!IndexOf

LEMMA DIdxLe == \A x \in Nat : Buffer!IndexOf(x) <= x
  BY DModLe, TP!SMTT("r20") DEF Buffer!IndexOf

LEMMA DParityBool == \A b \in BOOLEAN, q \in Int : (b = ((q + 1) % 2 = 0)) <=> ~(b = (q % 2 = 0))
  BY TP!SMTT("r10")

LEMMA DPubShift ==
  ASSUME published \in [0..Size-1 -> BOOLEAN], NEW s \in Int
  PROVE  IsPublished(s + Size) <=> ~IsPublished(s)
<1>1. (s + Size) % Size = s % Size /\ (s + Size) \div Size = (s \div Size) + 1
  BY DModShift, TP!SMTT("r20")
<1>2. s % Size \in 0..Size-1 /\ s \div Size \in Int
  BY DDivMod, TP!SMTT("r20")
<1>3. published[s % Size] \in BOOLEAN
  BY <1>2, TP!SMTT("r20")
<1>4. IsPublished(s + Size) <=> (published[s % Size] = (((s \div Size) + 1) % 2 = 0))
  BY <1>1, TP!SMTT("r20") DEF IsPublished, Buffer!IndexOf
<1>5. IsPublished(s) <=> (published[s % Size] = ((s \div Size) % 2 = 0))
  BY TP!SMTT("r20") DEF IsPublished, Buffer!IndexOf
<1> QED BY <1>2, <1>3, <1>4, <1>5, DParityBool, TP!SMTT("r20")

LEMMA DPubInit ==
  ASSUME published = [i \in 0..Size-1 |-> FALSE], NEW s \in Int, 0 <= s, s < Size
  PROVE  ~IsPublished(s)
<1>1. s \div Size = 0 /\ s % Size = s
  BY DDivSmall, TP!SMTT("r20")
<1>2. s \in 0..Size-1
  BY DSizeNat, TP!SMTT("r5")
<1>3. published[s] = FALSE
  BY <1>2, TP!SMTT("r20")
<1>4. 0 % 2 = 0
  BY TP!SMTT("r5")
<1> QED BY <1>1, <1>3, <1>4, TP!SMTT("r20") DEF IsPublished, Buffer!IndexOf

LEMMA DPubUnch ==
  ASSUME published' = published, NEW s
  PROVE  IsPublished(s)' <=> IsPublished(s)
  BY TP!SMTT("r20") DEF IsPublished

LEMMA DPubToggle ==
  ASSUME published \in [0..Size-1 -> BOOLEAN], NEW c \in Int,
         published' = [published EXCEPT ![Buffer!IndexOf(c)] = Xor(TRUE, @)],
         NEW s \in Int
  PROVE  /\ Buffer!IndexOf(s) = Buffer!IndexOf(c) => (IsPublished(s)' <=> ~IsPublished(s))
         /\ Buffer!IndexOf(s) # Buffer!IndexOf(c) => (IsPublished(s)' <=> IsPublished(s))
<1>1. Buffer!IndexOf(s) \in 0..Size-1 /\ Buffer!IndexOf(c) \in 0..Size-1
  BY DIdxRange, TP!SMTT("r20")
<1>2. IsPublished(s)' <=> (published'[Buffer!IndexOf(s)] = ((s \div Size) % 2 = 0))
  BY TP!SMTT("r20") DEF IsPublished
<1>3. IsPublished(s) <=> (published[Buffer!IndexOf(s)] = ((s \div Size) % 2 = 0))
  BY TP!SMTT("r20") DEF IsPublished
<1>4. CASE Buffer!IndexOf(s) = Buffer!IndexOf(c)
  <2>1. published'[Buffer!IndexOf(s)] = ~published[Buffer!IndexOf(s)]
    BY <1>1, <1>4, TP!SMTT("r20") DEF Xor
  <2>2. published[Buffer!IndexOf(s)] \in BOOLEAN
    BY <1>1, TP!SMTT("r20")
  <2> QED BY <1>2, <1>3, <1>4, <2>1, <2>2, TP!SMTT("r20")
<1>5. CASE Buffer!IndexOf(s) # Buffer!IndexOf(c)
  <2>1. published'[Buffer!IndexOf(s)] = published[Buffer!IndexOf(s)]
    BY <1>1, <1>5, TP!SMTT("r20")
  <2> QED BY <1>2, <1>3, <2>1, <1>5, TP!SMTT("r20")
<1> QED BY <1>4, <1>5, TP!SMTT("r20")

-----------------------------------------------------------------------------
DInProg(s) == \E w \in Writers : pc[w] = Access /\ claimed_sequence[w] = s

DWSet(i) == {w \in Writers : pc[w] = Access /\ Buffer!IndexOf(claimed_sequence[w]) = i}

DRSet(i) == {r \in Readers : pc[r] = Access /\ Buffer!IndexOf(read[r] + 1) = i}

DRBType ==
  ringbuffer \in [slots   : [0..Size-1 -> Nat \cup {NULL}],
                  readers : [0..Size-1 -> SUBSET Readers],
                  writers : [0..Size-1 -> SUBSET Writers]]

DTypeInv ==
  /\ DRBType
  /\ next_sequence    \in Nat
  /\ claimed_sequence \in [Writers -> Int]
  /\ published        \in [0..Size-1 -> BOOLEAN]
  /\ read             \in [Readers -> Int]
  /\ consumed         \in [Readers -> Seq(Nat)]
  /\ pc               \in [Writers \cup Readers -> {Access, Advance}]

DReadersInv ==
  \A r \in Readers :
    /\ -1 <= read[r]
    /\ next_sequence - Size - 1 <= read[r]
    /\ read[r] < next_sequence
    /\ pc[r] = Access => (read[r] + 1 < next_sequence /\ ~DInProg(read[r] + 1))

DWritersInv ==
  \A w \in Writers : pc[w] = Access =>
    /\ 0 <= claimed_sequence[w]
    /\ claimed_sequence[w] < next_sequence
    /\ \A r \in Readers : read[r] < claimed_sequence[w]

DUniqueInv ==
  \A w1, w2 \in Writers :
    (pc[w1] = Access /\ pc[w2] = Access /\ claimed_sequence[w1] = claimed_sequence[w2]) => w1 = w2

DPubInv ==
  /\ \A s \in Int : (0 <= s /\ next_sequence - Size <= s /\ s < next_sequence) =>
                      (IsPublished(s) <=> ~DInProg(s))
  /\ \A s \in Int : (next_sequence <= s /\ s < next_sequence + Size) =>
                      (IsPublished(s) <=> (Size <= s /\ DInProg(s - Size)))

DBufInv ==
  \A i \in 0..Size-1 :
    /\ ringbuffer.writers[i] = DWSet(i)
    /\ ringbuffer.readers[i] = DRSet(i)
    /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i))

DInv == DTypeInv /\ DReadersInv /\ DWritersInv /\ DUniqueInv /\ DPubInv /\ DBufInv

-----------------------------------------------------------------------------
LEMMA DAccessAdvance == Access # Advance
  BY TP!SMTT("r20") DEF Access, Advance

LEMMA DInitInv == Init => DInv
<1> SUFFICES ASSUME Init PROVE DInv
  BY TP!SMTT("r20")
<1>0. /\ next_sequence = 0
      /\ published = [i \in 0..Size-1 |-> FALSE]
      /\ pc = [a \in Writers \cup Readers |-> Advance]
  BY TP!SMTT("r20") DEF Init, Buffer!LastIndex
<1>1. DTypeInv
  BY DSizeNat, TP!SMTT("r20") DEF Init, Buffer!Init, Buffer!LastIndex, DTypeInv, DRBType
<1>2. DReadersInv
  BY DSizeNat, DAccessAdvance, TP!SMTT("r10") DEF Init, DReadersInv
<1>3. DWritersInv
  BY DAccessAdvance, TP!SMTT("r20") DEF Init, DWritersInv
<1>4. DUniqueInv
  BY DAccessAdvance, TP!SMTT("r20") DEF Init, DUniqueInv
<1>5. DPubInv
  <2>1. ASSUME NEW s \in Int, 0 <= s /\ next_sequence - Size <= s /\ s < next_sequence
        PROVE  IsPublished(s) <=> ~DInProg(s)
    BY <2>1, <1>0, TP!SMTT("r5")
  <2>2. ASSUME NEW s \in Int, next_sequence <= s /\ s < next_sequence + Size
        PROVE  IsPublished(s) <=> (Size <= s /\ DInProg(s - Size))
    <3>1. 0 <= s /\ s < Size
      BY <2>2, <1>0, DSizeNat, TP!SMTT("r5")
    <3>2. ~IsPublished(s)
      BY <3>1, <1>0, DPubInit, TP!SMTT("r20")
    <3>3. ~(Size <= s)
      BY <3>1, DSizeNat, TP!SMTT("r5")
    <3> QED BY <3>2, <3>3, TP!Zenon
  <2> QED BY <2>1, <2>2, TP!SMTT("r20") DEF DPubInv
<1>6. DBufInv
  BY DAccessAdvance, DSizeNat, TP!SMTT("r10") DEF Init, Buffer!Init, Buffer!LastIndex, DBufInv, DWSet, DRSet
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, TP!SMTT("r20") DEF DInv

LEMMA DMinRead ==
  ASSUME read \in [Readers -> Int], \A r \in Readers : -1 <= read[r]
  PROVE  /\ MinReadSequence \in Int
         /\ \A r \in Readers : MinReadSequence <= read[r]
<1> DEFINE P(n) == \E r \in Readers : read[r] + 1 = n
<1>1. PICK r0 \in Readers : TRUE
  BY AtLeastOneReader, TP!SMTT("r20")
<1>2. read[r0] + 1 \in Nat
  BY <1>1, TP!SMTT("r10")
<1>3. P(read[r0] + 1)
  BY <1>1, TP!SMTT("r20")
<1>4. \E m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
  <2> HIDE DEF P
  <2>1. PICK n0 \in Nat : P(n0)
    BY <1>2, <1>3, TP!SMTT("r20")
  <2> QED BY <2>1, NI!SmallestNatural, TP!Isa
<1>5. PICK m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
  BY <1>4, TP!SMTT("r20")
<1>6. PICK r1 \in Readers : read[r1] + 1 = m
  BY <1>5, TP!SMTT("r20")
<1>7. \A r \in Readers : read[r1] <= read[r]
  <2> SUFFICES ASSUME NEW r \in Readers PROVE read[r1] <= read[r]
    BY TP!SMTT("r20")
  <2>1. ~(read[r] + 1 \in 0..m-1)
    BY <1>5, TP!SMTT("r20")
  <2> QED BY <2>1, <1>6, TP!SMTT("r10")
<1>8. \E min \in Range(read) : \A r \in Readers : min <= read[r]
  <2>1. read[r1] \in Range(read)
    BY <1>6, TP!SMTT("r20") DEF Range
  <2> QED BY <2>1, <1>7, TP!SMTT("r20")
<1>9. MinReadSequence \in Range(read) /\ \A r \in Readers : MinReadSequence <= read[r]
  BY <1>8, TP!SMTT("r20") DEF MinReadSequence
<1> QED BY <1>9, TP!SMTT("r20") DEF Range

LEMMA DInvTypeOk == DInv => TypeOk
<1> SUFFICES ASSUME DInv PROVE TypeOk
  BY TP!SMTT("r20")
<1>1. DTypeInv
  BY TP!SMTT("r20") DEF DInv
<1>2. Buffer!TypeOk
  BY <1>1, TP!SMTT("r20") DEF DTypeInv, DRBType, Buffer!TypeOk, Buffer!LastIndex
<1> QED BY <1>1, <1>2, TP!SMTT("r20") DEF DTypeInv, TypeOk, Buffer!LastIndex


-----------------------------------------------------------------------------
LEMMA DStepBW ==
  ASSUME DInv, NEW w \in Writers, BeginWrite(w)
  PROVE  DInv'
<1> USE DSizeNat, DAccessAdvance
<1>0a. DTypeInv BY TP!SMTT("r20") DEF DInv
<1>0b. DReadersInv BY TP!SMTT("r20") DEF DInv
<1>0c. DWritersInv BY TP!SMTT("r20") DEF DInv
<1>0d. DUniqueInv BY TP!SMTT("r20") DEF DInv
<1>0e. DPubInv BY TP!SMTT("r20") DEF DInv
<1>0f. DBufInv BY TP!SMTT("r20") DEF DInv
<1>1. /\ MinReadSequence >= next_sequence - Size
      /\ claimed_sequence' = [claimed_sequence EXCEPT ![w] = next_sequence]
      /\ next_sequence' = next_sequence + 1
      /\ pc[w] = Advance
      /\ pc' = [pc EXCEPT ![w] = Access]
      /\ ringbuffer' = [ringbuffer EXCEPT !.writers[Buffer!IndexOf(next_sequence)] = @ \union {w},
                                          !.slots[Buffer!IndexOf(next_sequence)] = next_sequence]
      /\ UNCHANGED << consumed, published, read >>
  BY TP!SMTT("r20") DEF BeginWrite, Transition, Buffer!Write
<1>2. \A r \in Readers : next_sequence - Size <= read[r]
  <2>1. MinReadSequence \in Int /\ \A r \in Readers : MinReadSequence <= read[r]
    BY <1>0a, <1>0b, DMinRead, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2> QED BY <2>1, <1>1, <1>0a, TP!SMTT("r10") DEF DTypeInv
<1>3. Buffer!IndexOf(next_sequence) \in 0..Size-1
  BY <1>0a, DIdxRange, TP!SMTT("r20") DEF DTypeInv
<1>4. /\ ringbuffer'.slots = [ringbuffer.slots EXCEPT ![Buffer!IndexOf(next_sequence)] = next_sequence]
      /\ ringbuffer'.readers = ringbuffer.readers
      /\ ringbuffer'.writers = [ringbuffer.writers EXCEPT ![Buffer!IndexOf(next_sequence)] = @ \cup {w}]
      /\ DRBType'
  BY <1>0a, <1>1, <1>3, TP!SMTT("r20") DEF DTypeInv, DRBType
<1>5. \A x : DInProg(x)' <=> (DInProg(x) \/ x = next_sequence)
  BY <1>0a, <1>1, TP!SMTT("r20") DEF DTypeInv, DInProg
<1>6. ~DInProg(next_sequence - Size)
  <2> SUFFICES ASSUME DInProg(next_sequence - Size) PROVE FALSE
    BY TP!SMTT("r20")
  <2>1. PICK w2 \in Writers : pc[w2] = Access /\ claimed_sequence[w2] = next_sequence - Size
    BY TP!SMTT("r20") DEF DInProg
  <2>2. PICK r0 \in Readers : TRUE
    BY AtLeastOneReader, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, <1>2, <1>0c, <1>0a, TP!SMTT("r10") DEF DWritersInv, DTypeInv
<1>7. ~IsPublished(next_sequence)
  <2>1. next_sequence <= next_sequence /\ next_sequence < next_sequence + Size /\ next_sequence \in Int
    BY <1>0a, TP!SMTT("r5") DEF DTypeInv
  <2>2. IsPublished(next_sequence) <=> (Size <= next_sequence /\ DInProg(next_sequence - Size))
    BY <2>1, <1>0e, TP!SMTT("r20") DEF DPubInv
  <2> QED BY <2>2, <1>6, TP!SMTT("r20")
<1>8. IsPublished(next_sequence + Size)
  BY <1>7, DPubShift, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>9. DTypeInv'
  BY <1>4, <1>1, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>10. DReadersInv'
  <2> SUFFICES ASSUME NEW r \in Readers
               PROVE (/\ -1 <= read[r]
                      /\ next_sequence - Size - 1 <= read[r]
                      /\ read[r] < next_sequence
                      /\ pc[r] = Access => (read[r] + 1 < next_sequence /\ ~DInProg(read[r] + 1)))'
    BY TP!SMTT("r20") DEF DReadersInv
  <2>1. r # w /\ pc'[r] = pc[r] /\ read'[r] = read[r]
    BY <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r10") DEF DTypeInv
  <2>2. pc[r] = Access => ~(\E w2 \in Writers : pc'[w2] = Access /\ claimed_sequence'[w2] = read[r] + 1)
    BY <2>1, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DInProg
  <2> QED BY <2>1, <2>2, <1>1, <1>2, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DInProg
<1>11. DWritersInv'
  <2> SUFFICES ASSUME NEW w2 \in Writers, pc'[w2] = Access
               PROVE (/\ 0 <= claimed_sequence[w2]
                      /\ claimed_sequence[w2] < next_sequence
                      /\ \A r \in Readers : read[r] < claimed_sequence[w2])'
    BY TP!SMTT("r20") DEF DWritersInv
  <2>1. CASE w2 = w
    BY <2>1, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2>2. CASE w2 # w
    BY <2>2, <1>1, <1>0a, <1>0c, TP!SMTT("r20") DEF DTypeInv, DWritersInv
  <2> QED BY <2>1, <2>2, TP!SMTT("r20")
<1>12. DUniqueInv'
  BY <1>1, <1>0a, <1>0c, <1>0d, TP!SMTT("r20") DEF DTypeInv, DWritersInv, DUniqueInv
<1>13. DPubInv'
  <2>1. ASSUME NEW s \in Int, 0 <= s, next_sequence' - Size <= s, s < next_sequence'
        PROVE  IsPublished(s)' <=> ~DInProg(s)'
    <3>1. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3>2. CASE s < next_sequence
      <4>1. IsPublished(s) <=> ~DInProg(s)
        BY <1>0e, <1>1, <2>1, <3>2, <1>0a, TP!SMTT("r10") DEF DPubInv, DTypeInv
      <4>2. DInProg(s)' <=> DInProg(s)
        BY <1>5, <3>2, TP!SMTT("r10")
      <4> QED BY <3>1, <4>1, <4>2, TP!SMTT("r20")
    <3>3. CASE s = next_sequence
      <4>1. DInProg(s)'
        BY <1>5, <3>3, TP!SMTT("r20")
      <4> QED BY <3>1, <3>3, <4>1, <1>7, TP!SMTT("r20")
    <3> QED BY <3>2, <3>3, <2>1, <1>1, <1>0a, TP!SMTT("r10") DEF DTypeInv
  <2>2. ASSUME NEW s \in Int, next_sequence' <= s, s < next_sequence' + Size
        PROVE  IsPublished(s)' <=> (Size <= s /\ DInProg(s - Size)')
    <3>1. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3>2. CASE s < next_sequence + Size
      <4>1. IsPublished(s) <=> (Size <= s /\ DInProg(s - Size))
        BY <1>0e, <1>1, <2>2, <3>2, <1>0a, TP!SMTT("r10") DEF DPubInv, DTypeInv
      <4>2. DInProg(s - Size)' <=> DInProg(s - Size)
        BY <1>5, <1>1, <2>2, <3>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
      <4> QED BY <3>1, <4>1, <4>2, TP!SMTT("r20")
    <3>3. CASE s = next_sequence + Size
      <4>1. DInProg(s - Size)'
        BY <1>5, <3>3, <1>0a, TP!SMTT("r10") DEF DTypeInv
      <4>2. Size <= s
        BY <3>3, <1>0a, TP!SMTT("r10") DEF DTypeInv
      <4> QED BY <3>1, <3>3, <4>1, <4>2, <1>8, TP!SMTT("r20")
    <3> QED BY <3>2, <3>3, <2>2, <1>1, <1>0a, TP!SMTT("r10") DEF DTypeInv
  <2> QED BY <2>1, <2>2, TP!SMTT("r20") DEF DPubInv
<1>14. DBufInv'
  <2> SUFFICES ASSUME NEW i \in 0..Size-1
               PROVE (/\ ringbuffer.writers[i] = DWSet(i)
                      /\ ringbuffer.readers[i] = DRSet(i)
                      /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i)))'
    BY TP!SMTT("r20") DEF DBufInv
  <2>1. ringbuffer.writers[i] = DWSet(i) /\ ringbuffer.readers[i] = DRSet(i)
        /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i))
    BY <1>0f, TP!SMTT("r20") DEF DBufInv
  <2>2. ringbuffer'.readers[i] = DRSet(i)'
    BY <2>1, <1>4, <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DRSet
  <2>3. ringbuffer'.writers[i] = DWSet(i)'
    <3>1. CASE i = Buffer!IndexOf(next_sequence)
      BY <3>1, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DWSet
    <3>2. CASE i # Buffer!IndexOf(next_sequence)
      BY <3>2, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DWSet
    <3> QED BY <3>1, <3>2, TP!SMTT("r20")
  <2>4. ringbuffer'.slots[i] \in Nat \/ (ringbuffer'.slots[i] = NULL /\ next_sequence' <= i)
    <3>1. CASE i = Buffer!IndexOf(next_sequence)
      BY <3>1, <1>4, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType
    <3>2. CASE i # Buffer!IndexOf(next_sequence)
      <4>1. ringbuffer'.slots[i] = ringbuffer.slots[i]
        BY <3>2, <1>4, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType
      <4>2. i # next_sequence
        <5> SUFFICES ASSUME i = next_sequence PROVE FALSE
          BY TP!SMTT("r20")
        <5>1. Buffer!IndexOf(next_sequence) = next_sequence
          BY DIdxSmall, <1>0a, TP!SMTT("r20") DEF DTypeInv
        <5> QED BY <5>1, <3>2, TP!SMTT("r20")
      <4> QED BY <4>1, <4>2, <2>1, <1>1, <1>0a, TP!SMTT("r10") DEF DTypeInv
    <3> QED BY <3>1, <3>2, TP!SMTT("r20")
  <2> QED BY <2>2, <2>3, <2>4, TP!SMTT("r20")
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, TP!SMTT("r20") DEF DInv

-----------------------------------------------------------------------------
LEMMA DStepEW ==
  ASSUME DInv, NEW w \in Writers, EndWrite(w)
  PROVE  DInv'
<1> USE DSizeNat, DAccessAdvance
<1>0a. DTypeInv BY TP!SMTT("r20") DEF DInv
<1>0b. DReadersInv BY TP!SMTT("r20") DEF DInv
<1>0c. DWritersInv BY TP!SMTT("r20") DEF DInv
<1>0d. DUniqueInv BY TP!SMTT("r20") DEF DInv
<1>0e. DPubInv BY TP!SMTT("r20") DEF DInv
<1>0f. DBufInv BY TP!SMTT("r20") DEF DInv
<1> DEFINE c == claimed_sequence[w]
<1>1. /\ pc[w] = Access
      /\ pc' = [pc EXCEPT ![w] = Advance]
      /\ ringbuffer' = [ringbuffer EXCEPT !.writers[Buffer!IndexOf(c)] = @ \ {w}]
      /\ published' = [published EXCEPT ![Buffer!IndexOf(c)] = Xor(TRUE, @)]
      /\ UNCHANGED << claimed_sequence, next_sequence, consumed, read >>
  BY TP!SMTT("r20") DEF EndWrite, Transition, Buffer!EndWrite, Publish
<1>2. /\ c \in Int
      /\ 0 <= c
      /\ c < next_sequence
      /\ next_sequence - Size <= c
      /\ \A r \in Readers : read[r] < c
  <2>1. PICK r0 \in Readers : TRUE
    BY AtLeastOneReader, TP!SMTT("r20")
  <2> QED BY <2>1, <1>1, <1>0a, <1>0b, <1>0c, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DWritersInv
<1>3. Buffer!IndexOf(c) \in 0..Size-1
  BY <1>2, DIdxRange, TP!SMTT("r20")
<1>4. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = ringbuffer.readers
      /\ ringbuffer'.writers = [ringbuffer.writers EXCEPT ![Buffer!IndexOf(c)] = @ \ {w}]
      /\ DRBType'
  BY <1>0a, <1>1, <1>3, TP!SMTT("r20") DEF DTypeInv, DRBType
<1>5. \A x : DInProg(x)' <=> (DInProg(x) /\ x # c)
  BY <1>0a, <1>0d, <1>1, TP!SMTT("r20") DEF DTypeInv, DInProg, DUniqueInv
<1>6. DInProg(c)
  BY <1>1, TP!SMTT("r20") DEF DInProg
<1>7. published' \in [0..Size-1 -> BOOLEAN]
  BY <1>1, <1>3, <1>0a, TP!SMTT("r10") DEF DTypeInv, Xor
<1>8. DTypeInv'
  BY <1>4, <1>1, <1>7, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>9. DReadersInv'
  <2> SUFFICES ASSUME NEW r \in Readers
               PROVE (/\ -1 <= read[r]
                      /\ next_sequence - Size - 1 <= read[r]
                      /\ read[r] < next_sequence
                      /\ pc[r] = Access => (read[r] + 1 < next_sequence /\ ~DInProg(read[r] + 1)))'
    BY TP!SMTT("r20") DEF DReadersInv
  <2>1. r # w /\ pc'[r] = pc[r] /\ read'[r] = read[r]
    BY <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r10") DEF DTypeInv
  <2>2. pc[r] = Access => ~(\E w2 \in Writers : pc'[w2] = Access /\ claimed_sequence'[w2] = read[r] + 1)
    BY <2>1, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DInProg
  <2> QED BY <2>1, <2>2, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DInProg
<1>10. DWritersInv'
  BY <1>1, <1>0a, <1>0c, TP!SMTT("r20") DEF DTypeInv, DWritersInv
<1>11. DUniqueInv'
  BY <1>1, <1>0a, <1>0d, TP!SMTT("r20") DEF DTypeInv, DUniqueInv
<1>12. DPubInv'
  <2>1. ASSUME NEW s \in Int, 0 <= s, next_sequence' - Size <= s, s < next_sequence'
        PROVE  IsPublished(s)' <=> ~DInProg(s)'
    <3>0. 0 <= s /\ next_sequence - Size <= s /\ s < next_sequence
      BY <2>1, <1>1, TP!SMTT("r20")
    <3>1. IsPublished(s) <=> ~DInProg(s)
      BY <3>0, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. CASE Buffer!IndexOf(s) = Buffer!IndexOf(c)
      <4>0. s - c < Size /\ c - s < Size
        BY <3>0, <1>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
      <4>1. s = c
        BY <4>0, <3>2, <1>2, DIdxInj, TP!Zenon
      <4>2. IsPublished(s)' <=> ~IsPublished(s)
        BY <3>2, <1>1, <1>2, <1>0a, DPubToggle, TP!SMTT("r20") DEF DTypeInv
      <4>3. ~DInProg(s)'
        BY <4>1, <1>5, TP!SMTT("r20")
      <4> QED BY <3>1, <4>1, <4>2, <4>3, <1>6, TP!SMTT("r20")
    <3>3. CASE Buffer!IndexOf(s) # Buffer!IndexOf(c)
      <4>2. IsPublished(s)' <=> IsPublished(s)
        BY <3>3, <1>1, <1>2, <1>0a, DPubToggle, TP!SMTT("r20") DEF DTypeInv
      <4>3. DInProg(s)' <=> DInProg(s)
        BY <3>3, <1>5, TP!SMTT("r20")
      <4> QED BY <3>1, <4>2, <4>3, TP!SMTT("r20")
    <3> QED BY <3>2, <3>3, TP!SMTT("r20")
  <2>2. ASSUME NEW s \in Int, next_sequence' <= s, s < next_sequence' + Size
        PROVE  IsPublished(s)' <=> (Size <= s /\ DInProg(s - Size)')
    <3>0. next_sequence <= s /\ s < next_sequence + Size
      BY <2>2, <1>1, TP!SMTT("r20")
    <3>1. IsPublished(s) <=> (Size <= s /\ DInProg(s - Size))
      BY <3>0, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. CASE Buffer!IndexOf(s) = Buffer!IndexOf(c)
      <4>1. Buffer!IndexOf(s - Size) = Buffer!IndexOf(s)
        <5>1. s - Size \in Int /\ (s - Size) + Size = s
          BY TP!SMTT("r5")
        <5> QED BY <5>1, DIdxShift, TP!SMTT("r20")
      <4>1a. (s - Size) - c < Size /\ c - (s - Size) < Size /\ s - Size \in Int
        BY <3>0, <1>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
      <4>2. s - Size = c
        BY <4>1, <4>1a, <3>2, <1>2, DIdxInj, TP!Zenon
      <4>3. Size <= s
        BY <4>2, <1>2, TP!SMTT("r10")
      <4>4. IsPublished(s)
        BY <3>1, <4>2, <4>3, <1>6, TP!SMTT("r20")
      <4>5. IsPublished(s)' <=> ~IsPublished(s)
        BY <3>2, <1>1, <1>2, <1>0a, DPubToggle, TP!SMTT("r20") DEF DTypeInv
      <4>6. ~DInProg(s - Size)'
        BY <4>2, <1>5, TP!SMTT("r20")
      <4> QED BY <4>4, <4>5, <4>6, TP!SMTT("r20")
    <3>3. CASE Buffer!IndexOf(s) # Buffer!IndexOf(c)
      <4>1. s - Size # c
        <5> SUFFICES ASSUME s - Size = c PROVE FALSE
          BY TP!SMTT("r20")
        <5>1. s = c + Size
          BY <1>2, TP!SMTT("r5")
        <5>2. Buffer!IndexOf(c + Size) = Buffer!IndexOf(c)
          BY <1>2, DIdxShift, TP!SMTT("r20")
        <5> QED BY <5>1, <5>2, <3>3, TP!SMTT("r20")
      <4>2. IsPublished(s)' <=> IsPublished(s)
        BY <3>3, <1>1, <1>2, <1>0a, DPubToggle, TP!SMTT("r20") DEF DTypeInv
      <4>3. DInProg(s - Size)' <=> DInProg(s - Size)
        BY <4>1, <1>5, TP!SMTT("r20")
      <4> QED BY <3>1, <4>2, <4>3, TP!SMTT("r20")
    <3> QED BY <3>2, <3>3, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, TP!SMTT("r20") DEF DPubInv
<1>13. DBufInv'
  <2> SUFFICES ASSUME NEW i \in 0..Size-1
               PROVE (/\ ringbuffer.writers[i] = DWSet(i)
                      /\ ringbuffer.readers[i] = DRSet(i)
                      /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i)))'
    BY TP!SMTT("r20") DEF DBufInv
  <2>1. ringbuffer.writers[i] = DWSet(i) /\ ringbuffer.readers[i] = DRSet(i)
        /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i))
    BY <1>0f, TP!SMTT("r20") DEF DBufInv
  <2>2. ringbuffer'.readers[i] = DRSet(i)'
    BY <2>1, <1>4, <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DRSet
  <2>3. ringbuffer'.writers[i] = DWSet(i)'
    <3>1. CASE i = Buffer!IndexOf(c)
      BY <3>1, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DWSet
    <3>2. CASE i # Buffer!IndexOf(c)
      BY <3>2, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DWSet
    <3> QED BY <3>1, <3>2, TP!SMTT("r20")
  <2>4. ringbuffer'.slots[i] \in Nat \/ (ringbuffer'.slots[i] = NULL /\ next_sequence' <= i)
    BY <2>1, <1>4, <1>1, TP!SMTT("r20")
  <2> QED BY <2>2, <2>3, <2>4, TP!SMTT("r20")
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TP!SMTT("r20") DEF DInv

-----------------------------------------------------------------------------
LEMMA DStepBR ==
  ASSUME DInv, NEW r \in Readers, BeginRead(r)
  PROVE  DInv'
<1> USE DSizeNat, DAccessAdvance
<1>0a. DTypeInv BY TP!SMTT("r20") DEF DInv
<1>0b. DReadersInv BY TP!SMTT("r20") DEF DInv
<1>0c. DWritersInv BY TP!SMTT("r20") DEF DInv
<1>0d. DUniqueInv BY TP!SMTT("r20") DEF DInv
<1>0e. DPubInv BY TP!SMTT("r20") DEF DInv
<1>0f. DBufInv BY TP!SMTT("r20") DEF DInv
<1> DEFINE nx == read[r] + 1
<1>1. /\ IsPublished(nx)
      /\ pc[r] = Advance
      /\ pc' = [pc EXCEPT ![r] = Access]
      /\ ringbuffer' = [ringbuffer EXCEPT !.readers[Buffer!IndexOf(nx)] = @ \union {r}]
      /\ consumed' = [consumed EXCEPT ![r] = Append(@, ringbuffer.slots[Buffer!IndexOf(nx)])]
      /\ UNCHANGED << claimed_sequence, next_sequence, published, read >>
  BY TP!SMTT("r20") DEF BeginRead, Transition, Buffer!BeginRead, Buffer!Read
<1>2. /\ nx \in Nat
      /\ next_sequence - Size <= nx
      /\ nx <= next_sequence
  BY <1>0a, <1>0b, TP!SMTT("r10") DEF DTypeInv, DReadersInv
<1>3. nx < next_sequence /\ ~DInProg(nx)
  <2>1. CASE nx < next_sequence
    <3>1. IsPublished(nx) <=> ~DInProg(nx)
      BY <2>1, <1>2, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3> QED BY <3>1, <1>1, <2>1, TP!SMTT("r20")
  <2>2. CASE nx = next_sequence
    <3>1. next_sequence <= nx /\ nx < next_sequence + Size
      BY <2>2, <1>2, TP!SMTT("r5")
    <3>2. IsPublished(nx) <=> (Size <= nx /\ DInProg(nx - Size))
      BY <3>1, <1>2, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>3. DInProg(nx - Size)
      BY <3>2, <1>1, TP!SMTT("r20")
    <3>4. PICK w2 \in Writers : pc[w2] = Access /\ claimed_sequence[w2] = nx - Size
      BY <3>3, TP!SMTT("r20") DEF DInProg
    <3>5. read[r] < nx - Size
      BY <3>4, <1>0c, TP!SMTT("r20") DEF DWritersInv
    <3> QED BY <3>5, <2>2, <1>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
  <2> QED BY <2>1, <2>2, <1>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
<1>4. Buffer!IndexOf(nx) \in 0..Size-1 /\ Buffer!IndexOf(nx) < next_sequence
  BY <1>2, <1>3, DIdxRange, DIdxLe, <1>0a, TP!SMTT("r10") DEF DTypeInv
<1>5. ringbuffer.slots[Buffer!IndexOf(nx)] \in Nat
  <2>1. ringbuffer.slots[Buffer!IndexOf(nx)] \in Nat \/ (ringbuffer.slots[Buffer!IndexOf(nx)] = NULL /\ next_sequence <= Buffer!IndexOf(nx))
    BY <1>4, <1>0f, TP!SMTT("r20") DEF DBufInv
  <2> QED BY <2>1, <1>4, <1>0a, TP!SMTT("r10") DEF DTypeInv
<1>6. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = [ringbuffer.readers EXCEPT ![Buffer!IndexOf(nx)] = @ \cup {r}]
      /\ ringbuffer'.writers = ringbuffer.writers
      /\ DRBType'
  BY <1>0a, <1>1, <1>4, TP!SMTT("r20") DEF DTypeInv, DRBType
<1>7. \A x : DInProg(x)' <=> DInProg(x)
  BY <1>0a, <1>1, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DInProg
<1>8. consumed' \in [Readers -> Seq(Nat)]
  BY <1>1, <1>5, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>9. DTypeInv'
  BY <1>6, <1>1, <1>8, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>10. DReadersInv'
  <2> SUFFICES ASSUME NEW r2 \in Readers
               PROVE (/\ -1 <= read[r2]
                      /\ next_sequence - Size - 1 <= read[r2]
                      /\ read[r2] < next_sequence
                      /\ pc[r2] = Access => (read[r2] + 1 < next_sequence /\ ~DInProg(read[r2] + 1)))'
    BY TP!SMTT("r20") DEF DReadersInv
  <2>1. ~DInProg(read[r2] + 1)' <=> ~DInProg(read[r2] + 1)
    BY <1>7, <1>1, TP!SMTT("r20")
  <2>2. CASE r2 = r
    BY <2>1, <2>2, <1>1, <1>3, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2>3. CASE r2 # r
    BY <2>1, <2>3, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2> QED BY <2>2, <2>3, TP!SMTT("r20")
<1>11. DWritersInv'
  BY <1>1, <1>0a, <1>0c, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DWritersInv
<1>12. DUniqueInv'
  BY <1>1, <1>0a, <1>0d, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DUniqueInv
<1>13. DPubInv'
  <2>1. ASSUME NEW s \in Int, 0 <= s, next_sequence' - Size <= s, s < next_sequence'
        PROVE  IsPublished(s)' <=> ~DInProg(s)'
    <3>1. IsPublished(s) <=> ~DInProg(s)
      BY <2>1, <1>1, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3> QED BY <3>1, <3>2, <1>7, TP!SMTT("r20")
  <2>2. ASSUME NEW s \in Int, next_sequence' <= s, s < next_sequence' + Size
        PROVE  IsPublished(s)' <=> (Size <= s /\ DInProg(s - Size)')
    <3>1. IsPublished(s) <=> (Size <= s /\ DInProg(s - Size))
      BY <2>2, <1>1, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3> QED BY <3>1, <3>2, <1>7, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, TP!SMTT("r20") DEF DPubInv
<1>14. DBufInv'
  <2> SUFFICES ASSUME NEW i \in 0..Size-1
               PROVE (/\ ringbuffer.writers[i] = DWSet(i)
                      /\ ringbuffer.readers[i] = DRSet(i)
                      /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i)))'
    BY TP!SMTT("r20") DEF DBufInv
  <2>1. ringbuffer.writers[i] = DWSet(i) /\ ringbuffer.readers[i] = DRSet(i)
        /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i))
    BY <1>0f, TP!SMTT("r20") DEF DBufInv
  <2>2. ringbuffer'.writers[i] = DWSet(i)'
    BY <2>1, <1>6, <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DWSet
  <2>3. ringbuffer'.readers[i] = DRSet(i)'
    <3>1. CASE i = Buffer!IndexOf(nx)
      BY <3>1, <2>1, <1>6, <1>1, <1>4, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DRSet
    <3>2. CASE i # Buffer!IndexOf(nx)
      BY <3>2, <2>1, <1>6, <1>1, <1>4, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DRSet
    <3> QED BY <3>1, <3>2, TP!SMTT("r20")
  <2>4. ringbuffer'.slots[i] \in Nat \/ (ringbuffer'.slots[i] = NULL /\ next_sequence' <= i)
    BY <2>1, <1>6, <1>1, TP!SMTT("r20")
  <2> QED BY <2>2, <2>3, <2>4, TP!SMTT("r20")
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, TP!SMTT("r20") DEF DInv

-----------------------------------------------------------------------------
LEMMA DStepER ==
  ASSUME DInv, NEW r \in Readers, EndRead(r)
  PROVE  DInv'
<1> USE DSizeNat, DAccessAdvance
<1>0a. DTypeInv BY TP!SMTT("r20") DEF DInv
<1>0b. DReadersInv BY TP!SMTT("r20") DEF DInv
<1>0c. DWritersInv BY TP!SMTT("r20") DEF DInv
<1>0d. DUniqueInv BY TP!SMTT("r20") DEF DInv
<1>0e. DPubInv BY TP!SMTT("r20") DEF DInv
<1>0f. DBufInv BY TP!SMTT("r20") DEF DInv
<1> DEFINE nx == read[r] + 1
<1>1. /\ pc[r] = Access
      /\ pc' = [pc EXCEPT ![r] = Advance]
      /\ ringbuffer' = [ringbuffer EXCEPT !.readers[Buffer!IndexOf(nx)] = @ \ {r}]
      /\ read' = [read EXCEPT ![r] = nx]
      /\ UNCHANGED << claimed_sequence, next_sequence, consumed, published >>
  BY TP!SMTT("r20") DEF EndRead, Transition, Buffer!EndRead
<1>2. /\ nx \in Nat
      /\ next_sequence - Size <= nx
      /\ nx < next_sequence
      /\ ~DInProg(nx)
  BY <1>1, <1>0a, <1>0b, TP!SMTT("r10") DEF DTypeInv, DReadersInv
<1>3. Buffer!IndexOf(nx) \in 0..Size-1
  BY <1>2, DIdxRange, TP!SMTT("r20")
<1>4. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = [ringbuffer.readers EXCEPT ![Buffer!IndexOf(nx)] = @ \ {r}]
      /\ ringbuffer'.writers = ringbuffer.writers
      /\ DRBType'
  BY <1>0a, <1>1, <1>3, TP!SMTT("r20") DEF DTypeInv, DRBType
<1>5. \A x : DInProg(x)' <=> DInProg(x)
  BY <1>0a, <1>1, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DInProg
<1>6. DTypeInv'
  BY <1>4, <1>1, <1>2, <1>0a, TP!SMTT("r20") DEF DTypeInv
<1>7. DReadersInv'
  <2> SUFFICES ASSUME NEW r2 \in Readers
               PROVE (/\ -1 <= read[r2]
                      /\ next_sequence - Size - 1 <= read[r2]
                      /\ read[r2] < next_sequence
                      /\ pc[r2] = Access => (read[r2] + 1 < next_sequence /\ ~DInProg(read[r2] + 1)))'
    BY TP!SMTT("r20") DEF DReadersInv
  <2>1. CASE r2 = r
    BY <2>1, <1>1, <1>2, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2>2. CASE r2 # r
    <3>1. read'[r2] = read[r2] /\ pc'[r2] = pc[r2]
      BY <2>2, <1>1, <1>0a, TP!SMTT("r10") DEF DTypeInv
    <3>2. ~DInProg(read[r2] + 1)' <=> ~DInProg(read[r2] + 1)
      BY <3>1, <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DInProg
    <3> QED BY <3>1, <3>2, <1>1, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2> QED BY <2>1, <2>2, TP!SMTT("r20")
<1>8. DWritersInv'
  <2> SUFFICES ASSUME NEW w \in Writers, pc'[w] = Access
               PROVE (/\ 0 <= claimed_sequence[w]
                      /\ claimed_sequence[w] < next_sequence
                      /\ \A r2 \in Readers : read[r2] < claimed_sequence[w])'
    BY TP!SMTT("r20") DEF DWritersInv
  <2>1. w # r /\ pc[w] = Access
    BY <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r10") DEF DTypeInv
  <2>2. claimed_sequence[w] # nx
    BY <2>1, <1>2, TP!SMTT("r20") DEF DInProg
  <2> QED BY <2>1, <2>2, <1>1, <1>0a, <1>0c, TP!SMTT("r20") DEF DTypeInv, DWritersInv
<1>9. DUniqueInv'
  BY <1>1, <1>0a, <1>0d, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DUniqueInv
<1>10. DPubInv'
  <2>1. ASSUME NEW s \in Int, 0 <= s, next_sequence' - Size <= s, s < next_sequence'
        PROVE  IsPublished(s)' <=> ~DInProg(s)'
    <3>1. IsPublished(s) <=> ~DInProg(s)
      BY <2>1, <1>1, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3> QED BY <3>1, <3>2, <1>5, TP!SMTT("r20")
  <2>2. ASSUME NEW s \in Int, next_sequence' <= s, s < next_sequence' + Size
        PROVE  IsPublished(s)' <=> (Size <= s /\ DInProg(s - Size)')
    <3>1. IsPublished(s) <=> (Size <= s /\ DInProg(s - Size))
      BY <2>2, <1>1, <1>0e, TP!SMTT("r20") DEF DPubInv
    <3>2. IsPublished(s)' <=> IsPublished(s)
      BY <1>1, DPubUnch, TP!SMTT("r20")
    <3> QED BY <3>1, <3>2, <1>5, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, TP!SMTT("r20") DEF DPubInv
<1>11. DBufInv'
  <2> SUFFICES ASSUME NEW i \in 0..Size-1
               PROVE (/\ ringbuffer.writers[i] = DWSet(i)
                      /\ ringbuffer.readers[i] = DRSet(i)
                      /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i)))'
    BY TP!SMTT("r20") DEF DBufInv
  <2>1. ringbuffer.writers[i] = DWSet(i) /\ ringbuffer.readers[i] = DRSet(i)
        /\ (ringbuffer.slots[i] \in Nat \/ (ringbuffer.slots[i] = NULL /\ next_sequence <= i))
    BY <1>0f, TP!SMTT("r20") DEF DBufInv
  <2>2. ringbuffer'.writers[i] = DWSet(i)'
    BY <2>1, <1>4, <1>1, <1>0a, WritersReadersDisjoint, TP!SMTT("r20") DEF DTypeInv, DWSet
  <2>3. ringbuffer'.readers[i] = DRSet(i)'
    <3>1. CASE i = Buffer!IndexOf(nx)
      BY <3>1, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DRSet
    <3>2. CASE i # Buffer!IndexOf(nx)
      BY <3>2, <2>1, <1>4, <1>1, <1>3, <1>0a, TP!SMTT("r20") DEF DTypeInv, DRBType, DRSet
    <3> QED BY <3>1, <3>2, TP!SMTT("r20")
  <2>4. ringbuffer'.slots[i] \in Nat \/ (ringbuffer'.slots[i] = NULL /\ next_sequence' <= i)
    BY <2>1, <1>4, <1>1, TP!SMTT("r20")
  <2> QED BY <2>2, <2>3, <2>4, TP!SMTT("r20")
<1> QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, TP!SMTT("r20") DEF DInv

-----------------------------------------------------------------------------
LEMMA DStepStut ==
  ASSUME DInv, UNCHANGED vars
  PROVE  DInv'
<1>0. /\ ringbuffer' = ringbuffer
      /\ next_sequence' = next_sequence
      /\ claimed_sequence' = claimed_sequence
      /\ published' = published
      /\ read' = read
      /\ consumed' = consumed
      /\ pc' = pc
  BY TP!SMTT("r20") DEF vars
<1>1. \A s : IsPublished(s)' <=> IsPublished(s)
  BY <1>0, DPubUnch, TP!SMTT("r20")
<1>2. \A x : DInProg(x)' <=> DInProg(x)
  BY <1>0, TP!SMTT("r20") DEF DInProg
<1>3. \A i : DWSet(i)' = DWSet(i) /\ DRSet(i)' = DRSet(i)
  BY <1>0, TP!SMTT("r20") DEF DWSet, DRSet
<1> QED BY <1>0, <1>1, <1>2, <1>3, TP!SMTT("r20") DEF DInv, DTypeInv, DRBType, DReadersInv, DWritersInv, DUniqueInv, DPubInv, DBufInv

-----------------------------------------------------------------------------
LEMMA DInvSpec == Spec => []DInv
<1>1. Init => DInv
  BY DInitInv, TP!SMTT("r20")
<1>2. DInv /\ [Next]_vars => DInv'
  <2> SUFFICES ASSUME DInv, [Next]_vars PROVE DInv'
    BY TP!SMTT("r20")
  <2>1. CASE \E w \in Writers : BeginWrite(w)
    BY <2>1, DStepBW, TP!SMTT("r20")
  <2>2. CASE \E w \in Writers : EndWrite(w)
    BY <2>2, DStepEW, TP!SMTT("r20")
  <2>3. CASE \E r \in Readers : BeginRead(r)
    BY <2>3, DStepBR, TP!SMTT("r20")
  <2>4. CASE \E r \in Readers : EndRead(r)
    BY <2>4, DStepER, TP!SMTT("r20")
  <2>5. CASE UNCHANGED vars
    BY <2>5, DStepStut, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, TP!SMTT("r20") DEF Next
<1> QED BY <1>1, <1>2, TP!PTL DEF Spec

LEMMA DCardBuf == \A S : Buffer!Cardinality(S) = Cardinality(S)
  BY TP!Zenon DEF Buffer!Cardinality, Cardinality

LEMMA DCardFST == \A S : FST!Cardinality(S) = Cardinality(S)
  BY TP!Zenon DEF FST!Cardinality, Cardinality

LEMMA DCardEmpty == Cardinality({}) = 0
  BY FST!FS_EmptySet, DCardFST, TP!SMTT("r20")

LEMMA DCardSingle == \A x : Cardinality({x}) = 1
  BY FST!FS_Singleton, DCardFST, TP!SMTT("r20")

LEMMA DInvNoRace == DInv => NoDataRaces
<1> SUFFICES ASSUME DInv PROVE NoDataRaces
  BY TP!SMTT("r20")
<1> USE DSizeNat, DAccessAdvance
<1>0a. DTypeInv BY TP!SMTT("r20") DEF DInv
<1>0b. DReadersInv BY TP!SMTT("r20") DEF DInv
<1>0c. DWritersInv BY TP!SMTT("r20") DEF DInv
<1>0d. DUniqueInv BY TP!SMTT("r20") DEF DInv
<1>0f. DBufInv BY TP!SMTT("r20") DEF DInv
<1>1. PICK r0 \in Readers : TRUE
  BY AtLeastOneReader, TP!SMTT("r20")
<1>2. \A w \in Writers : pc[w] = Access =>
         /\ claimed_sequence[w] \in Int
         /\ next_sequence - Size <= claimed_sequence[w]
         /\ claimed_sequence[w] < next_sequence
  BY <1>1, <1>0a, <1>0b, <1>0c, TP!SMTT("r20") DEF DTypeInv, DReadersInv, DWritersInv
<1> SUFFICES ASSUME NEW i \in 0..Size-1
             PROVE  /\ ringbuffer.readers[i] = {} \/ ringbuffer.writers[i] = {}
                    /\ Cardinality(ringbuffer.writers[i]) <= 1
  BY DCardBuf, TP!SMTT("r20") DEF NoDataRaces, Buffer!NoDataRaces, Buffer!LastIndex
<1>3. ringbuffer.writers[i] = DWSet(i) /\ ringbuffer.readers[i] = DRSet(i)
  BY <1>0f, TP!SMTT("r20") DEF DBufInv
<1>4. \A w1, w2 \in ringbuffer.writers[i] : w1 = w2
  <2> SUFFICES ASSUME NEW w1 \in ringbuffer.writers[i], NEW w2 \in ringbuffer.writers[i]
               PROVE  w1 = w2
    BY TP!SMTT("r20")
  <2>1. /\ w1 \in Writers /\ pc[w1] = Access /\ Buffer!IndexOf(claimed_sequence[w1]) = i
        /\ w2 \in Writers /\ pc[w2] = Access /\ Buffer!IndexOf(claimed_sequence[w2]) = i
    BY <1>3, TP!SMTT("r20") DEF DWSet
  <2>2. /\ claimed_sequence[w1] \in Int /\ claimed_sequence[w2] \in Int
        /\ claimed_sequence[w1] - claimed_sequence[w2] < Size
        /\ claimed_sequence[w2] - claimed_sequence[w1] < Size
    BY <2>1, <1>2, <1>0a, TP!SMTT("r10") DEF DTypeInv
  <2>3. claimed_sequence[w1] = claimed_sequence[w2]
    BY <2>1, <2>2, DIdxInj, TP!Zenon
  <2> QED BY <2>1, <2>3, <1>0d, TP!SMTT("r20") DEF DUniqueInv
<1>5. Cardinality(ringbuffer.writers[i]) <= 1
  <2>1. CASE ringbuffer.writers[i] = {}
    BY <2>1, DCardEmpty, TP!SMTT("r20")
  <2>2. CASE ringbuffer.writers[i] # {}
    <3>1. PICK w1 \in ringbuffer.writers[i] : TRUE
      BY <2>2, TP!SMTT("r20")
    <3>2. ringbuffer.writers[i] = {w1}
      BY <3>1, <1>4, TP!SMTT("r20")
    <3> QED BY <3>2, DCardSingle, TP!SMTT("r20")
  <2> QED BY <2>1, <2>2, TP!SMTT("r20")
<1>6. ringbuffer.readers[i] = {} \/ ringbuffer.writers[i] = {}
  <2> SUFFICES ASSUME NEW r \in ringbuffer.readers[i], NEW w \in ringbuffer.writers[i]
               PROVE  FALSE
    BY TP!SMTT("r20")
  <2>1. /\ r \in Readers /\ pc[r] = Access /\ Buffer!IndexOf(read[r] + 1) = i
        /\ w \in Writers /\ pc[w] = Access /\ Buffer!IndexOf(claimed_sequence[w]) = i
    BY <1>3, TP!SMTT("r20") DEF DWSet, DRSet
  <2>2. /\ read[r] + 1 \in Int
        /\ ~DInProg(read[r] + 1)
        /\ claimed_sequence[w] \in Int
        /\ (read[r] + 1) - claimed_sequence[w] < Size
        /\ claimed_sequence[w] - (read[r] + 1) < Size
    BY <2>1, <1>2, <1>0a, <1>0b, TP!SMTT("r20") DEF DTypeInv, DReadersInv
  <2>3. read[r] + 1 = claimed_sequence[w]
    BY <2>1, <2>2, DIdxInj, TP!Zenon
  <2> QED BY <2>1, <2>2, <2>3, TP!SMTT("r20") DEF DInProg
<1> QED BY <1>5, <1>6, TP!SMTT("r20")
\* END AGENT HELPERS

THEOREM TypeOkCorrect == Spec => []TypeOk
\* BEGIN AGENT PROOF tlaplus_examples_Disruptor/Disruptor_MPMC_TypeOkCorrect.tla
<1>1. DInv => TypeOk
  BY DInvTypeOk, TP!SMTT("r20")
<1> QED BY <1>1, DInvSpec, TP!PTL
\* END AGENT PROOF tlaplus_examples_Disruptor/Disruptor_MPMC_TypeOkCorrect.tla

THEOREM NoDataRacesCorrect == Spec => []NoDataRaces
\* BEGIN AGENT PROOF tlaplus_examples_Disruptor/Disruptor_MPMC_NoDataRacesCorrect.tla
<1>1. DInv => NoDataRaces
  BY DInvNoRace, TP!SMTT("r20")
<1> QED BY <1>1, DInvSpec, TP!PTL
\* END AGENT PROOF tlaplus_examples_Disruptor/Disruptor_MPMC_NoDataRacesCorrect.tla
====
