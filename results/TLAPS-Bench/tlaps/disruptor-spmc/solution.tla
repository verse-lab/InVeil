---- MODULE Disruptor_SPMC ----
EXTENDS Disruptor_SPMCDefs

\* BEGIN AGENT HELPERS
LOCAL DisTL == INSTANCE TLAPS
LOCAL DisFST == INSTANCE FiniteSetTheorems
LOCAL DisFSE == INSTANCE FiniteSetsExtTheorems

(***************************************************************************)
(* Generic arithmetic facts about integer division and remainder.         *)
(***************************************************************************)
LEMMA DisDivMod ==
  ASSUME NEW x \in Int, NEW n \in Int, n > 0
  PROVE  /\ (x \div n) \in Int
         /\ (x % n) \in 0 .. n - 1
         /\ x <= n * (x \div n) + (x % n)
         /\ n * (x \div n) + (x % n) <= x
  BY DisTL!SMTT("r3")

LEMMA DisMulGap ==
  ASSUME NEW n \in Int, NEW k \in Int, n > 0, 0 < n * k
  PROVE  n <= n * k
  BY DisTL!SMTT("r3")

LEMMA DisModNeq ==
  ASSUME NEW a \in Int, NEW b \in Int, NEW n \in Int, n > 0, a < b, b < a + n
  PROVE  (a % n) # (b % n)
<1> DEFINE qa == a \div n
<1> DEFINE qb == b \div n
<1> DEFINE ma == a % n
<1> DEFINE mb == b % n
<1>1. /\ qa \in Int /\ ma \in Int
      /\ a <= n * qa + ma /\ n * qa + ma <= a
  BY DisDivMod, DisTL!SMTT("r3")
<1>2. /\ qb \in Int /\ mb \in Int
      /\ b <= n * qb + mb /\ n * qb + mb <= b
  BY DisDivMod, DisTL!SMTT("r3")
<1> HIDE DEF qa, qb, ma, mb
<1> SUFFICES ASSUME ma = mb PROVE FALSE
  BY DisTL!SMTT("r3") DEF ma, mb
<1>3. 0 < n * qb - n * qa /\ n * qb - n * qa < n
  BY <1>1, <1>2, DisTL!SMTT("r3")
<1>4. n * qb - n * qa <= n * (qb - qa) /\ n * (qb - qa) <= n * qb - n * qa
  BY <1>1, <1>2, DisTL!SMTT("r3")
<1>5. n <= n * (qb - qa)
  BY <1>1, <1>2, <1>3, <1>4, DisMulGap, DisTL!SMTT("r3")
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, DisTL!SMTT("r3")

LEMMA DisModLe ==
  ASSUME NEW x \in Int, NEW n \in Int, n > 0, 0 <= x
  PROVE  (x % n) <= x
  BY DisTL!SMTT("r3")

LEMMA DisModId ==
  ASSUME NEW x \in Int, NEW n \in Int, n > 0, 0 <= x, x < n
  PROVE  (x % n) = x
  BY DisTL!SMTT("r3")

LEMMA DisModRange ==
  ASSUME NEW x \in Int, NEW n \in Int, n > 0
  PROVE  (x % n) \in 0 .. n - 1
  BY DisTL!SMTT("r3")

(***************************************************************************)
(* Bridges between instantiated and local finite-set operators.           *)
(***************************************************************************)
LEMMA DisBridgeFin == \A S : DisFST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DisTL!SMTT("r3") DEF DisFST!IsFiniteSet, IsFiniteSet

LEMMA DisBridgeCard == \A S : DisFST!Cardinality(S) = Cardinality(S)
  BY DisTL!Zenon DEF DisFST!Cardinality, Cardinality

LEMMA DisBridgeBufCard == \A S : Buffer!Cardinality(S) = Cardinality(S)
  BY DisTL!Zenon DEF Buffer!Cardinality, Cardinality

(***************************************************************************)
(* Facts about the constants.                                              *)
(***************************************************************************)
LEMMA DisSizeOk == Size \in Int /\ Size > 0
  BY SizeIsPositive, DisTL!SMTT("r3")

LEMMA DisOneWriter == \A w1, w2 \in Writers : w1 = w2
<1>1. DisFST!IsFiniteSet(Writers) /\ DisFST!Cardinality(Writers) = 1
  BY ExactlyOneWriter, DisBridgeFin, DisBridgeCard, DisTL!SMTT("r3")
<1>2. \E x : Writers = {x}
  BY <1>1, DisFST!FS_Singleton, DisTL!SMTT("r3")
<1> QED BY <1>2, DisTL!SMTT("r3")

LEMMA DisWritersCard == \A S \in SUBSET Writers : Buffer!Cardinality(S) <= 1
<1> SUFFICES ASSUME NEW S \in SUBSET Writers
             PROVE  Buffer!Cardinality(S) <= 1
  BY DisTL!SMTT("r3")
<1>1. DisFST!IsFiniteSet(Writers) /\ DisFST!Cardinality(Writers) = 1
  BY ExactlyOneWriter, DisBridgeFin, DisBridgeCard, DisTL!SMTT("r3")
<1>2. DisFST!Cardinality(S) <= DisFST!Cardinality(Writers)
  BY <1>1, DisFST!FS_Subset, DisTL!SMTT("r3")
<1> QED BY <1>1, <1>2, DisBridgeCard, DisBridgeBufCard, DisTL!SMTT("r3")

(***************************************************************************)
(* The minimum read sequence is a lower bound of all read sequences.       *)
(***************************************************************************)
LEMMA DisMinEx ==
  ASSUME NEW S, NEW f \in [S -> Int], S # {}, \A x \in S : -1 <= f[x]
  PROVE  \E m \in Range(f) : \A x \in S : m <= f[x]
<1>1. Range(f) \in SUBSET Int /\ Range(f) # {} /\ \A y \in Range(f) : -1 <= y
  BY DisTL!SMTT("r3") DEF Range
<1>2. /\ DisFSE!Min(Range(f)) \in Range(f)
      /\ \A y \in Range(f) : DisFSE!Min(Range(f)) <= y
  BY <1>1, DisFSE!MinIntBounded, DisTL!SMTT("r3")
<1> QED BY <1>2, DisTL!SMTT("r3") DEF Range

LEMMA DisMinRead ==
  ASSUME read \in [Readers -> Int], \A r \in Readers : -1 <= read[r]
  PROVE  /\ MinReadSequence \in Int
         /\ \A r \in Readers : MinReadSequence <= read[r]
<1>1. \E m \in Range(read) : \A r \in Readers : m <= read[r]
  BY DisMinEx, AtLeastOneReader, DisTL!SMTT("r3")
<1>2. /\ MinReadSequence \in Range(read)
      /\ \A r \in Readers : MinReadSequence <= read[r]
  BY <1>1, DisTL!SMTT("r3") DEF MinReadSequence
<1>3. MinReadSequence \in Int
  BY <1>2, DisTL!SMTT("r3") DEF Range
<1> QED BY <1>2, <1>3, DisTL!SMTT("r3")

(***************************************************************************)
(* Shape of the ring buffer record.                                        *)
(***************************************************************************)
DisRBT(rb) ==
  /\ rb = [slots |-> rb.slots, readers |-> rb.readers, writers |-> rb.writers]
  /\ rb.slots \in [0 .. Size - 1 -> Int \cup {NULL}]
  /\ rb.readers \in [0 .. Size - 1 -> SUBSET Readers]
  /\ rb.writers \in [0 .. Size - 1 -> SUBSET Writers]

LEMMA DisRBTI ==
  \A rb : DisRBT(rb) <=>
          rb \in [slots:   UNION { [0 .. Size - 1 -> Int \cup {NULL}] },
                  readers: UNION { [0 .. Size - 1 -> SUBSET Readers] },
                  writers: UNION { [0 .. Size - 1 -> SUBSET Writers] }]
  BY DisTL!SMTT("r5") DEF DisRBT

(***************************************************************************)
(* The inductive invariant.                                                *)
(***************************************************************************)
DisWIdx == (published + 1) % Size
DisRIdx(r) == (read[r] + 1) % Size

DisCnt ==
  /\ published >= -1
  /\ \A r \in Readers :
        /\ -1 <= read[r]
        /\ published - Size <= read[r]
        /\ read[r] <= published
        /\ pc[r] = Access => read[r] + 1 <= published

DisWr ==
  \A w \in Writers :
     pc[w] = Access =>
        /\ \A r \in Readers : (published + 1) - Size <= read[r]
        /\ ringbuffer.slots[DisWIdx] \in Nat

DisSl == \A i \in 0 .. Size - 1 : i <= published => ringbuffer.slots[i] \in Nat

DisRs ==
  \A i \in 0 .. Size - 1 :
     ringbuffer.readers[i] = { r \in Readers : pc[r] = Access /\ DisRIdx(r) = i }

DisWs ==
  \A i \in 0 .. Size - 1 :
     ringbuffer.writers[i] = { w \in Writers : pc[w] = Access /\ DisWIdx = i }

DisInv == TypeOk /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs

LEMMA DisInvParts ==
  ASSUME DisInv
  PROVE  /\ DisRBT(ringbuffer)
         /\ published \in Int
         /\ read \in [Readers -> Int]
         /\ consumed \in [Readers -> Seq(Nat)]
         /\ pc \in [Writers \cup Readers -> {Access, Advance}]
         /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs
  BY DisRBTI, DisTL!SMTT("r3") DEF DisInv, TypeOk, Buffer!TypeOk, Buffer!LastIndex

LEMMA DisTypeOkI ==
  ASSUME DisRBT(ringbuffer'),
         published' \in Int,
         read' \in [Readers -> Int],
         consumed' \in [Readers -> Seq(Nat)],
         pc' \in [Writers \cup Readers -> {Access, Advance}]
  PROVE  TypeOk'
  BY DisRBTI, DisTL!SMTT("r3") DEF TypeOk, Buffer!TypeOk, Buffer!LastIndex

LEMMA DisAccAdv == Access # Advance
  BY DisTL!SMTT("r1") DEF Access, Advance

(***************************************************************************)
(* Initiation.                                                             *)
(***************************************************************************)
LEMMA DisInitInv == Init => DisInv
<1> SUFFICES ASSUME Init PROVE DisInv
  BY DisTL!SMTT("r3")
<1>0. Size \in Int /\ Size > 0
  BY DisSizeOk, DisTL!SMTT("r3")
<1>1. /\ ringbuffer = [slots   |-> [i \in 0 .. Size - 1 |-> NULL],
                       readers |-> [i \in 0 .. Size - 1 |-> {}],
                       writers |-> [i \in 0 .. Size - 1 |-> {}]]
      /\ published = -1
      /\ read = [r \in Readers |-> -1]
      /\ consumed = [r \in Readers |-> << >>]
      /\ pc = [a \in Writers \cup Readers |-> Advance]
  BY DisTL!SMTT("r3") DEF Init, Buffer!Init, Buffer!LastIndex
<1>2. TypeOk
  <2>1. DisRBT(ringbuffer)
    BY <1>1, DisTL!SMTT("r3") DEF DisRBT
  <2>2. consumed \in [Readers -> Seq(Nat)]
    BY <1>1, DisTL!SMTT("r3")
  <2> QED BY <1>1, <2>1, <2>2, DisRBTI, DisTL!SMTT("r3")
          DEF TypeOk, Buffer!TypeOk, Buffer!LastIndex, Access, Advance
<1>3. DisCnt
  BY <1>0, <1>1, DisAccAdv, DisTL!SMTT("r3") DEF DisCnt
<1>4. DisWr
  BY <1>1, DisAccAdv, DisTL!SMTT("r3") DEF DisWr
<1>5. DisSl
  BY <1>0, <1>1, DisTL!SMTT("r3") DEF DisSl
<1>6. DisRs
  BY <1>1, DisAccAdv, DisTL!SMTT("r3") DEF DisRs
<1>7. DisWs
  BY <1>1, DisAccAdv, DisTL!SMTT("r3") DEF DisWs
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, DisTL!SMTT("r3") DEF DisInv

(***************************************************************************)
(* Consecution: BeginWrite.                                                *)
(***************************************************************************)
LEMMA DisBW ==
  ASSUME DisInv, NEW w \in Writers, BeginWrite(w)
  PROVE  DisInv'
<1> DEFINE nx == published + 1
<1> DEFINE ix == nx % Size
<1>0. /\ Size \in Int /\ Size > 0
      /\ DisRBT(ringbuffer)
      /\ published \in Int
      /\ read \in [Readers -> Int]
      /\ consumed \in [Readers -> Seq(Nat)]
      /\ pc \in [Writers \cup Readers -> {Access, Advance}]
      /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs
  BY DisSizeOk, DisInvParts, DisTL!SMTT("r3")
<1>1. /\ MinReadSequence >= nx - Size
      /\ pc[w] = Advance
      /\ pc' = [pc EXCEPT ![w] = Access]
      /\ ringbuffer' = [ringbuffer EXCEPT !.writers[ix] = @ \union { w },
                                          !.slots[ix]   = nx]
      /\ consumed' = consumed /\ published' = published /\ read' = read
  BY DisTL!SMTT("r3") DEF BeginWrite, Transition, Buffer!Write, Buffer!IndexOf
<1>2. /\ published >= -1
      /\ \A r \in Readers : -1 <= read[r]
  BY <1>0, DisTL!SMTT("r3") DEF DisCnt
<1>3. ix \in 0 .. Size - 1 /\ nx \in Nat
  <2>1. nx \in Nat
    BY <1>0, <1>2, DisTL!SMTT("r3")
  <2>2. ix \in 0 .. Size - 1
    BY <2>1, DisSizeOk, DisModRange, DisTL!SMTT("r3")
  <2> QED BY <2>1, <2>2, DisTL!SMTT("r3")
<1>4. \A r \in Readers : nx - Size <= read[r]
  <2>1. /\ MinReadSequence \in Int
        /\ \A r \in Readers : MinReadSequence <= read[r]
    BY <1>0, <1>2, DisMinRead, DisTL!SMTT("r3")
  <2> QED BY <1>0, <1>1, <2>1, DisTL!SMTT("r3")
<1>5. /\ ringbuffer'.slots = [ringbuffer.slots EXCEPT ![ix] = nx]
      /\ ringbuffer'.readers = ringbuffer.readers
      /\ ringbuffer'.writers = [ringbuffer.writers EXCEPT ![ix] = ringbuffer.writers[ix] \cup {w}]
  BY <1>0, <1>1, DisTL!SMTT("r5") DEF DisRBT
<1>6. DisRBT(ringbuffer')
  BY <1>0, <1>1, <1>3, <1>5, DisTL!SMTT("r5") DEF DisRBT
<1>7. /\ \A r \in Readers : pc'[r] = pc[r]
      /\ pc'[w] = Access
      /\ pc' \in [Writers \cup Readers -> {Access, Advance}]
  BY <1>0, <1>1, WritersReadersDisjoint, DisTL!SMTT("r3")
<1>8. TypeOk'
  BY <1>0, <1>1, <1>6, <1>7, DisTypeOkI, DisTL!SMTT("r3")
<1>9. DisCnt'
  BY <1>0, <1>1, <1>7, DisTL!SMTT("r3") DEF DisCnt
<1>10. DisWr'
  <2>1. DisWIdx' = ix
    BY <1>1, DisTL!SMTT("r3") DEF DisWIdx
  <2>2. ringbuffer'.slots[ix] = nx
    BY <1>0, <1>3, <1>5, DisTL!SMTT("r3") DEF DisRBT
  <2> QED BY <1>0, <1>1, <1>3, <1>4, <2>1, <2>2, DisTL!SMTT("r3") DEF DisWr
<1>11. DisSl'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1, i <= published'
               PROVE  ringbuffer'.slots[i] \in Nat
    BY DisTL!SMTT("r3") DEF DisSl
  <2>1. CASE i = ix
    BY <2>1, <1>0, <1>3, <1>5, DisTL!SMTT("r3") DEF DisRBT
  <2>2. CASE i # ix
    BY <2>2, <1>0, <1>1, <1>5, DisTL!SMTT("r3") DEF DisRBT, DisSl
  <2> QED BY <2>1, <2>2, DisTL!SMTT("r3")
<1>12. DisRs'
  BY <1>0, <1>1, <1>5, <1>7, DisTL!SMTT("r5") DEF DisRs, DisRIdx
<1>13. DisWs'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1
               PROVE  ringbuffer'.writers[i] = { v \in Writers : pc'[v] = Access /\ DisWIdx' = i }
    BY DisTL!SMTT("r3") DEF DisWs
  <2>1. DisWIdx' = ix /\ DisWIdx = ix
    BY <1>1, DisTL!SMTT("r3") DEF DisWIdx
  <2>2. ringbuffer.writers[i] = { v \in Writers : pc[v] = Access /\ ix = i }
    BY <1>0, <2>1, DisTL!SMTT("r3") DEF DisWs
  <2>3. CASE i = ix
    BY <2>3, <1>0, <1>1, <1>5, <2>1, <2>2, DisTL!SMTT("r5") DEF DisRBT
  <2>4. CASE i # ix
    BY <2>4, <1>0, <1>1, <1>5, <2>1, <2>2, DisTL!SMTT("r5") DEF DisRBT
  <2> QED BY <2>3, <2>4, DisTL!SMTT("r3")
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, DisTL!SMTT("r3") DEF DisInv

(***************************************************************************)
(* Consecution: EndWrite.                                                  *)
(***************************************************************************)
LEMMA DisEW ==
  ASSUME DisInv, NEW w \in Writers, EndWrite(w)
  PROVE  DisInv'
<1> DEFINE nx == published + 1
<1> DEFINE ix == nx % Size
<1>0. /\ Size \in Int /\ Size > 0
      /\ DisRBT(ringbuffer)
      /\ published \in Int
      /\ read \in [Readers -> Int]
      /\ consumed \in [Readers -> Seq(Nat)]
      /\ pc \in [Writers \cup Readers -> {Access, Advance}]
      /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs
  BY DisSizeOk, DisInvParts, DisTL!SMTT("r3")
<1>1. /\ pc[w] = Access
      /\ pc' = [pc EXCEPT ![w] = Advance]
      /\ ringbuffer' = [ringbuffer EXCEPT !.writers[ix] = @ \ { w }]
      /\ published' = nx
      /\ consumed' = consumed /\ read' = read
  BY DisTL!SMTT("r3") DEF EndWrite, Transition, Buffer!EndWrite, Buffer!IndexOf
<1>2. /\ published >= -1
      /\ \A r \in Readers : /\ -1 <= read[r]
                            /\ read[r] <= published
                            /\ pc[r] = Access => read[r] + 1 <= published
  BY <1>0, DisTL!SMTT("r3") DEF DisCnt
<1>3. ix \in 0 .. Size - 1 /\ nx \in Nat
  <2>1. nx \in Nat
    BY <1>0, <1>2, DisTL!SMTT("r3")
  <2>2. ix \in 0 .. Size - 1
    BY <2>1, DisSizeOk, DisModRange, DisTL!SMTT("r3")
  <2> QED BY <2>1, <2>2, DisTL!SMTT("r3")
<1>4. /\ \A r \in Readers : nx - Size <= read[r]
      /\ ringbuffer.slots[ix] \in Nat
  BY <1>0, <1>1, DisTL!SMTT("r3") DEF DisWr, DisWIdx
<1>5. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = ringbuffer.readers
      /\ ringbuffer'.writers = [ringbuffer.writers EXCEPT ![ix] = ringbuffer.writers[ix] \ {w}]
  BY <1>0, <1>1, DisTL!SMTT("r5") DEF DisRBT
<1>6. DisRBT(ringbuffer')
  BY <1>0, <1>1, <1>3, <1>5, DisTL!SMTT("r5") DEF DisRBT
<1>7. /\ \A r \in Readers : pc'[r] = pc[r]
      /\ \A v \in Writers : pc'[v] = Advance
      /\ pc' \in [Writers \cup Readers -> {Access, Advance}]
  BY <1>0, <1>1, WritersReadersDisjoint, DisOneWriter, DisTL!SMTT("r3")
<1>8. TypeOk'
  BY <1>0, <1>1, <1>3, <1>6, <1>7, DisTypeOkI, DisTL!SMTT("r3")
<1>9. DisCnt'
  BY <1>0, <1>1, <1>2, <1>4, <1>7, DisTL!SMTT("r3") DEF DisCnt
<1>10. DisWr'
  BY <1>7, DisAccAdv, DisTL!SMTT("r3") DEF DisWr
<1>11. DisSl'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1, i <= published'
               PROVE  ringbuffer'.slots[i] \in Nat
    BY DisTL!SMTT("r3") DEF DisSl
  <2>1. CASE i <= published
    BY <2>1, <1>0, <1>5, DisTL!SMTT("r3") DEF DisSl
  <2>2. CASE ~(i <= published)
    <3>1. i = nx
      BY <2>2, <1>0, <1>1, DisTL!SMTT("r3")
    <3>2. ix = nx
      BY <3>1, <1>0, <1>3, DisModId, DisTL!SMTT("r3")
    <3> QED BY <3>1, <3>2, <1>4, <1>5, DisTL!SMTT("r3")
  <2> QED BY <2>1, <2>2, DisTL!SMTT("r3")
<1>12. DisRs'
  BY <1>0, <1>1, <1>5, <1>7, DisTL!SMTT("r5") DEF DisRs, DisRIdx
<1>13. DisWs'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1
               PROVE  ringbuffer'.writers[i] = { v \in Writers : pc'[v] = Access /\ DisWIdx' = i }
    BY DisTL!SMTT("r3") DEF DisWs
  <2>1. { v \in Writers : pc'[v] = Access /\ DisWIdx' = i } = {}
    BY <1>7, DisAccAdv, DisTL!SMTT("r3")
  <2>2. DisWIdx = ix
    BY DisTL!SMTT("r3") DEF DisWIdx
  <2>3. ringbuffer.writers[i] = { v \in Writers : pc[v] = Access /\ ix = i }
    BY <1>0, <2>2, DisTL!SMTT("r3") DEF DisWs
  <2>4. CASE i = ix
    BY <2>1, <2>3, <2>4, <1>0, <1>5, DisOneWriter, DisTL!SMTT("r5") DEF DisRBT
  <2>5. CASE i # ix
    BY <2>1, <2>3, <2>5, <1>0, <1>5, DisTL!SMTT("r5") DEF DisRBT
  <2> QED BY <2>4, <2>5, DisTL!SMTT("r3")
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, DisTL!SMTT("r3") DEF DisInv

(***************************************************************************)
(* Consecution: BeginRead.                                                 *)
(***************************************************************************)
LEMMA DisBR ==
  ASSUME DisInv, NEW r \in Readers, BeginRead(r)
  PROVE  DisInv'
<1> DEFINE nx == read[r] + 1
<1> DEFINE ix == nx % Size
<1>0. /\ Size \in Int /\ Size > 0
      /\ DisRBT(ringbuffer)
      /\ published \in Int
      /\ read \in [Readers -> Int]
      /\ consumed \in [Readers -> Seq(Nat)]
      /\ pc \in [Writers \cup Readers -> {Access, Advance}]
      /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs
  BY DisSizeOk, DisInvParts, DisTL!SMTT("r3")
<1>1. /\ published >= nx
      /\ pc[r] = Advance
      /\ pc' = [pc EXCEPT ![r] = Access]
      /\ ringbuffer' = [ringbuffer EXCEPT !.readers[ix] = @ \union { r }]
      /\ consumed' = [consumed EXCEPT ![r] = Append(@, ringbuffer.slots[ix])]
      /\ published' = published /\ read' = read
  BY DisTL!SMTT("r3") DEF BeginRead, Transition, Buffer!BeginRead, Buffer!Read, Buffer!IndexOf
<1>2. -1 <= read[r] /\ nx \in Nat
  BY <1>0, DisTL!SMTT("r3") DEF DisCnt
<1>3. ix \in 0 .. Size - 1 /\ ix <= nx
  <2>1. nx \in Int /\ 0 <= nx
    BY <1>2, DisTL!SMTT("r3")
  <2>2. ix \in 0 .. Size - 1
    BY <2>1, DisSizeOk, DisModRange, DisTL!SMTT("r3")
  <2>3. ix <= nx
    BY <2>1, DisSizeOk, DisModLe, DisTL!SMTT("r3")
  <2> QED BY <2>2, <2>3, DisTL!SMTT("r3")
<1>4. ringbuffer.slots[ix] \in Nat
  BY <1>0, <1>1, <1>3, DisTL!SMTT("r3") DEF DisSl
<1>5. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = [ringbuffer.readers EXCEPT ![ix] = ringbuffer.readers[ix] \cup {r}]
      /\ ringbuffer'.writers = ringbuffer.writers
  BY <1>0, <1>1, DisTL!SMTT("r5") DEF DisRBT
<1>6. DisRBT(ringbuffer')
  BY <1>0, <1>1, <1>3, <1>5, DisTL!SMTT("r5") DEF DisRBT
<1>7. /\ \A v \in Writers : pc'[v] = pc[v]
      /\ \A q \in Readers \ {r} : pc'[q] = pc[q]
      /\ pc'[r] = Access
      /\ pc' \in [Writers \cup Readers -> {Access, Advance}]
  BY <1>0, <1>1, WritersReadersDisjoint, DisTL!SMTT("r3")
<1>8. consumed' \in [Readers -> Seq(Nat)]
  BY <1>0, <1>1, <1>4, DisTL!SMTT("r5")
<1>9. TypeOk'
  BY <1>0, <1>1, <1>6, <1>7, <1>8, DisTypeOkI, DisTL!SMTT("r3")
<1>10. DisCnt'
  BY <1>0, <1>1, <1>7, DisTL!SMTT("r3") DEF DisCnt
<1>11. DisWr'
  BY <1>0, <1>1, <1>5, <1>7, DisTL!SMTT("r3") DEF DisWr, DisWIdx
<1>12. DisSl'
  BY <1>0, <1>1, <1>5, DisTL!SMTT("r3") DEF DisSl
<1>13. DisRs'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1
               PROVE  ringbuffer'.readers[i] = { q \in Readers : pc'[q] = Access /\ DisRIdx(q)' = i }
    BY DisTL!SMTT("r3") DEF DisRs
  <2>1. ringbuffer.readers[i] = { q \in Readers : pc[q] = Access /\ DisRIdx(q) = i }
    BY <1>0, DisTL!SMTT("r3") DEF DisRs
  <2>2. \A q \in Readers : DisRIdx(q)' = DisRIdx(q)
    BY <1>1, DisTL!SMTT("r3") DEF DisRIdx
  <2>3. DisRIdx(r) = ix
    BY DisTL!SMTT("r3") DEF DisRIdx
  <2>4. CASE i = ix
    BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>5, <1>7, DisTL!SMTT("r5") DEF DisRBT
  <2>5. CASE i # ix
    BY <2>1, <2>2, <2>3, <2>5, <1>0, <1>5, <1>7, DisTL!SMTT("r5") DEF DisRBT
  <2> QED BY <2>4, <2>5, DisTL!SMTT("r3")
<1>14. DisWs'
  BY <1>0, <1>1, <1>5, <1>7, DisTL!SMTT("r5") DEF DisWs, DisWIdx
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, DisTL!SMTT("r3") DEF DisInv

(***************************************************************************)
(* Consecution: EndRead.                                                   *)
(***************************************************************************)
LEMMA DisER ==
  ASSUME DisInv, NEW r \in Readers, EndRead(r)
  PROVE  DisInv'
<1> DEFINE nx == read[r] + 1
<1> DEFINE ix == nx % Size
<1>0. /\ Size \in Int /\ Size > 0
      /\ DisRBT(ringbuffer)
      /\ published \in Int
      /\ read \in [Readers -> Int]
      /\ consumed \in [Readers -> Seq(Nat)]
      /\ pc \in [Writers \cup Readers -> {Access, Advance}]
      /\ DisCnt /\ DisWr /\ DisSl /\ DisRs /\ DisWs
  BY DisSizeOk, DisInvParts, DisTL!SMTT("r3")
<1>1. /\ pc[r] = Access
      /\ pc' = [pc EXCEPT ![r] = Advance]
      /\ ringbuffer' = [ringbuffer EXCEPT !.readers[ix] = @ \ { r }]
      /\ read' = [read EXCEPT ![r] = nx]
      /\ consumed' = consumed /\ published' = published
  BY DisTL!SMTT("r3") DEF EndRead, Transition, Buffer!EndRead, Buffer!IndexOf
<1>2. /\ -1 <= read[r]
      /\ published - Size <= read[r]
      /\ nx <= published
  BY <1>0, <1>1, DisTL!SMTT("r3") DEF DisCnt
<1>3. ix \in 0 .. Size - 1
  <2>1. nx \in Int
    BY <1>0, DisTL!SMTT("r3")
  <2> QED BY <2>1, DisSizeOk, DisModRange, DisTL!SMTT("r3")
<1>4. /\ read' \in [Readers -> Int]
      /\ read'[r] = nx
      /\ \A q \in Readers \ {r} : read'[q] = read[q]
  BY <1>0, <1>1, DisTL!SMTT("r3")
<1>5. /\ ringbuffer'.slots = ringbuffer.slots
      /\ ringbuffer'.readers = [ringbuffer.readers EXCEPT ![ix] = ringbuffer.readers[ix] \ {r}]
      /\ ringbuffer'.writers = ringbuffer.writers
  BY <1>0, <1>1, DisTL!SMTT("r5") DEF DisRBT
<1>6. DisRBT(ringbuffer')
  BY <1>0, <1>1, <1>3, <1>5, DisTL!SMTT("r5") DEF DisRBT
<1>7. /\ \A v \in Writers : pc'[v] = pc[v]
      /\ \A q \in Readers \ {r} : pc'[q] = pc[q]
      /\ pc'[r] = Advance
      /\ pc' \in [Writers \cup Readers -> {Access, Advance}]
  BY <1>0, <1>1, WritersReadersDisjoint, DisTL!SMTT("r3")
<1>8. TypeOk'
  BY <1>0, <1>1, <1>4, <1>6, <1>7, DisTypeOkI, DisTL!SMTT("r3")
<1>9. DisCnt'
  BY <1>0, <1>1, <1>2, <1>4, <1>7, DisAccAdv, DisTL!SMTT("r5") DEF DisCnt
<1>10. DisWr'
  BY <1>0, <1>1, <1>4, <1>5, <1>7, DisTL!SMTT("r5") DEF DisWr, DisWIdx
<1>11. DisSl'
  BY <1>0, <1>1, <1>5, DisTL!SMTT("r3") DEF DisSl
<1>12. DisRs'
  <2> SUFFICES ASSUME NEW i \in 0 .. Size - 1
               PROVE  ringbuffer'.readers[i] = { q \in Readers : pc'[q] = Access /\ DisRIdx(q)' = i }
    BY DisTL!SMTT("r3") DEF DisRs
  <2>1. ringbuffer.readers[i] = { q \in Readers : pc[q] = Access /\ DisRIdx(q) = i }
    BY <1>0, DisTL!SMTT("r3") DEF DisRs
  <2>2. \A q \in Readers \ {r} : DisRIdx(q)' = DisRIdx(q)
    BY <1>4, DisTL!SMTT("r3") DEF DisRIdx
  <2>3. DisRIdx(r) = ix
    BY DisTL!SMTT("r3") DEF DisRIdx
  <2>4. CASE i = ix
    BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>5, <1>7, DisAccAdv, DisTL!SMTT("r5") DEF DisRBT
  <2>5. CASE i # ix
    BY <2>1, <2>2, <2>3, <2>5, <1>0, <1>5, <1>7, DisAccAdv, DisTL!SMTT("r5") DEF DisRBT
  <2> QED BY <2>4, <2>5, DisTL!SMTT("r3")
<1>13. DisWs'
  BY <1>0, <1>1, <1>5, <1>7, DisTL!SMTT("r5") DEF DisWs, DisWIdx
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, DisTL!SMTT("r3") DEF DisInv

(***************************************************************************)
(* Consecution: stuttering.                                                *)
(***************************************************************************)
LEMMA DisST ==
  ASSUME DisInv, UNCHANGED vars
  PROVE  DisInv'
<1>1. /\ ringbuffer' = ringbuffer
      /\ published' = published
      /\ read' = read
      /\ consumed' = consumed
      /\ pc' = pc
  BY DisTL!SMTT("r3") DEF vars
<1> QED BY <1>1, DisTL!SMTT("r5")
        DEF DisInv, TypeOk, Buffer!TypeOk, Buffer!LastIndex,
            DisCnt, DisWr, DisSl, DisRs, DisWs, DisWIdx, DisRIdx

LEMMA DisNextInv == DisInv /\ [Next]_vars => DisInv'
<1> SUFFICES ASSUME DisInv, [Next]_vars PROVE DisInv'
  BY DisTL!SMTT("r3")
<1>1. CASE \E w \in Writers : BeginWrite(w)
  BY <1>1, DisBW, DisTL!SMTT("r3")
<1>2. CASE \E w \in Writers : EndWrite(w)
  BY <1>2, DisEW, DisTL!SMTT("r3")
<1>3. CASE \E r \in Readers : BeginRead(r)
  BY <1>3, DisBR, DisTL!SMTT("r3")
<1>4. CASE \E r \in Readers : EndRead(r)
  BY <1>4, DisER, DisTL!SMTT("r3")
<1>5. CASE UNCHANGED vars
  BY <1>5, DisST, DisTL!SMTT("r3")
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, DisTL!SMTT("r3") DEF Next

LEMMA DisSpecInv == Spec => []DisInv
<1>1. Init => DisInv
  BY DisInitInv, DisTL!SMTT("r3")
<1>2. DisInv /\ [Next]_vars => DisInv'
  BY DisNextInv, DisTL!SMTT("r3")
<1> QED BY <1>1, <1>2, DisTL!PTL DEF Spec

(***************************************************************************)
(* The invariant implies the absence of data races.                        *)
(***************************************************************************)
LEMMA DisSafe == DisInv => NoDataRaces
<1> SUFFICES ASSUME DisInv PROVE NoDataRaces
  BY DisTL!SMTT("r3")
<1>0. /\ Size \in Int /\ Size > 0
      /\ DisRBT(ringbuffer)
      /\ published \in Int
      /\ read \in [Readers -> Int]
      /\ DisCnt /\ DisWr /\ DisRs /\ DisWs
  BY DisSizeOk, DisInvParts, DisTL!SMTT("r3")
<1> SUFFICES ASSUME NEW i \in 0 .. Size - 1
             PROVE  /\ ringbuffer.readers[i] = {} \/ ringbuffer.writers[i] = {}
                    /\ Buffer!Cardinality(ringbuffer.writers[i]) <= 1
  BY DisTL!SMTT("r3") DEF NoDataRaces, Buffer!NoDataRaces, Buffer!LastIndex
<1>1. ringbuffer.writers[i] \subseteq Writers
  BY <1>0, DisTL!SMTT("r3") DEF DisWs
<1>2. Buffer!Cardinality(ringbuffer.writers[i]) <= 1
  BY <1>1, DisWritersCard, DisTL!SMTT("r3")
<1>3. ringbuffer.readers[i] = {} \/ ringbuffer.writers[i] = {}
  <2> SUFFICES ASSUME NEW r \in ringbuffer.readers[i],
                      NEW w \in ringbuffer.writers[i]
               PROVE  FALSE
    BY DisTL!SMTT("r3")
  <2>1. r \in Readers /\ pc[r] = Access /\ DisRIdx(r) = i
    BY <1>0, DisTL!SMTT("r3") DEF DisRs
  <2>2. w \in Writers /\ pc[w] = Access /\ DisWIdx = i
    BY <1>0, DisTL!SMTT("r3") DEF DisWs
  <2>3. /\ read[r] \in Int
        /\ read[r] + 1 <= published
        /\ published + 1 - Size <= read[r]
    BY <1>0, <2>1, <2>2, DisTL!SMTT("r3") DEF DisCnt, DisWr
  <2>4. ((read[r] + 1) % Size) # ((published + 1) % Size)
    <3>1. read[r] + 1 \in Int /\ published + 1 \in Int
      BY <1>0, <2>3, DisTL!SMTT("r3")
    <3>2. read[r] + 1 < published + 1 /\ published + 1 < (read[r] + 1) + Size
      BY <1>0, <2>3, DisTL!SMTT("r3")
    <3> QED BY <1>0, <3>1, <3>2, DisModNeq, DisTL!SMTT("r3")
  <2> QED BY <2>1, <2>2, <2>4, DisTL!SMTT("r3") DEF DisRIdx, DisWIdx
<1> QED BY <1>2, <1>3, DisTL!SMTT("r3")
\* END AGENT HELPERS

THEOREM TypeOkCorrect == Spec => []TypeOk
\* BEGIN AGENT PROOF tlaplus_examples_Disruptor/Disruptor_SPMC_TypeOkCorrect.tla
<1>1. DisInv => TypeOk
  BY DisTL!SMTT("r3") DEF DisInv
<1> QED BY <1>1, DisSpecInv, DisTL!PTL
\* END AGENT PROOF tlaplus_examples_Disruptor/Disruptor_SPMC_TypeOkCorrect.tla

THEOREM NoDataRacesCorrect == Spec => []NoDataRaces
\* BEGIN AGENT PROOF tlaplus_examples_Disruptor/Disruptor_SPMC_NoDataRacesCorrect.tla
<1> QED BY DisSafe, DisSpecInv, DisTL!PTL
\* END AGENT PROOF tlaplus_examples_Disruptor/Disruptor_SPMC_NoDataRacesCorrect.tla
====
