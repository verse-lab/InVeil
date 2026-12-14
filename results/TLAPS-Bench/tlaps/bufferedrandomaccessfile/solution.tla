---- MODULE BufferedRandomAccessFile ----
EXTENDS BufferedRandomAccessFileDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS
LOCAL NI == INSTANCE NaturalsInduction

(***************************************************************************)
(* Generic facts about the array encoding of module Common.                *)
(***************************************************************************)

LEMMA BrafArrFacts ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary)
  PROVE  /\ ArrayLen(a) \in Nat
         /\ a.elems \in Seq(SymbolOrArbitrary)
         /\ \A i \in 0..(ArrayLen(a)-1) : ArrayGet(a, i) \in SymbolOrArbitrary
  BY TL!SMTT("r10") DEF ArrayOfAnyLength, ArrayLen, ArrayGet

LEMMA BrafArrFixed ==
  ASSUME NEW n \in Nat, NEW a \in Array(SymbolOrArbitrary, n)
  PROVE  /\ a \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(a) = n
  BY TL!SMTT("r10") DEF ArrayOfAnyLength, Array, ArrayLen

LEMMA BrafArrToFixed ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary)
  PROVE  a \in Array(SymbolOrArbitrary, ArrayLen(a))
  BY TL!SMTT("r10") DEF ArrayOfAnyLength, Array, ArrayLen

LEMMA BrafArrExt ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW b \in ArrayOfAnyLength(SymbolOrArbitrary),
         ArrayLen(a) = ArrayLen(b),
         \A i \in 0..(ArrayLen(a)-1) : ArrayGet(a, i) = ArrayGet(b, i)
  PROVE  a = b
<1>1. a.elems \in Seq(SymbolOrArbitrary) /\ b.elems \in Seq(SymbolOrArbitrary)
  BY TL!Zenon DEF ArrayOfAnyLength
<1>2. Len(a.elems) = Len(b.elems)
  BY TL!Zenon DEF ArrayLen
<1>3. \A k \in 1..Len(a.elems) : a.elems[k] = b.elems[k]
  <2> SUFFICES ASSUME NEW k \in 1..Len(a.elems) PROVE a.elems[k] = b.elems[k]
    BY TL!Zenon
  <2>1. k - 1 \in 0..(ArrayLen(a)-1)
    BY <1>1, TL!SMTT("r5") DEF ArrayLen
  <2>2. ArrayGet(a, k-1) = ArrayGet(b, k-1)
    BY <2>1, TL!Zenon
  <2> QED BY <2>2, <1>1, TL!SMTT("r5") DEF ArrayGet
<1>4. a.elems = b.elems
  BY <1>1, <1>2, <1>3, TL!SMTT("r10")
<1>5. a = [elems |-> a.elems] /\ b = [elems |-> b.elems]
  BY TL!SMTT("r10") DEF ArrayOfAnyLength
<1> QED BY <1>4, <1>5, TL!Zenon

LEMMA BrafMkArr ==
  ASSUME NEW n \in Nat, NEW f
  PROVE  /\ ArrayLen(MkArray(n, f)) = n
         /\ \A i \in 0..(n-1) : ArrayGet(MkArray(n, f), i) = f[i]
  BY TL!SMTT("r10") DEF MkArray, ArrayLen, ArrayGet

LEMMA BrafMkArrType ==
  ASSUME NEW n \in Nat, NEW f, \A i \in 0..(n-1) : f[i] \in SymbolOrArbitrary
  PROVE  /\ MkArray(n, f) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ MkArray(n, f) \in Array(SymbolOrArbitrary, n)
  BY TL!SMTT("r10") DEF MkArray, ArrayOfAnyLength, Array

LEMMA BrafSlice ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW s \in Nat, NEW e \in Nat,
         s <= e, e <= ArrayLen(a)
  PROVE  /\ ArraySlice(a, s, e) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(ArraySlice(a, s, e)) = e - s
         /\ \A i \in 0..(e - s - 1) : ArrayGet(ArraySlice(a, s, e), i) = ArrayGet(a, s + i)
  BY TL!SMTT("r10") DEF ArraySlice, ArrayLen, ArrayGet, ArrayOfAnyLength

LEMMA BrafSliceEmpty ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW s \in Nat, NEW e \in NI!Int, e <= s
  PROVE  /\ ArraySlice(a, s, e) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(ArraySlice(a, s, e)) = 0
  BY TL!SMTT("r10") DEF ArraySlice, ArrayLen, ArrayGet, ArrayOfAnyLength

LEMMA BrafConcat ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW b \in ArrayOfAnyLength(SymbolOrArbitrary)
  PROVE  /\ ArrayConcat(a, b) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(ArrayConcat(a, b)) = ArrayLen(a) + ArrayLen(b)
         /\ \A i \in 0..(ArrayLen(a) + ArrayLen(b) - 1) :
              ArrayGet(ArrayConcat(a, b), i) =
                IF i < ArrayLen(a) THEN ArrayGet(a, i) ELSE ArrayGet(b, i - ArrayLen(a))
  BY TL!SMTT("r10") DEF ArrayConcat, ArrayLen, ArrayGet, ArrayOfAnyLength

LEMMA BrafSet ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW j \in 0..(ArrayLen(a)-1), NEW x \in SymbolOrArbitrary
  PROVE  /\ ArraySet(a, j, x) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(ArraySet(a, j, x)) = ArrayLen(a)
         /\ \A i \in 0..(ArrayLen(a)-1) :
              ArrayGet(ArraySet(a, j, x), i) = IF i = j THEN x ELSE ArrayGet(a, i)
  BY TL!SMTT("r10") DEF ArraySet, ArrayLen, ArrayGet, ArrayOfAnyLength

LEMMA BrafConst ==
  ASSUME NEW n \in Nat, NEW x \in SymbolOrArbitrary
  PROVE  /\ ConstArray(n, x) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(ConstArray(n, x)) = n
         /\ \A i \in 0..(n-1) : ArrayGet(ConstArray(n, x), i) = x
  BY TL!SMTT("r10") DEF ConstArray, ArrayLen, ArrayGet, ArrayOfAnyLength

LEMMA BrafTrunc ==
  ASSUME NEW a \in ArrayOfAnyLength(SymbolOrArbitrary), NEW n \in Nat
  PROVE  /\ TruncateOrExtendFile(a, n) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(TruncateOrExtendFile(a, n)) = n
         /\ \A i \in 0..(n-1) :
              ArrayGet(TruncateOrExtendFile(a, n), i) =
                IF i < ArrayLen(a) THEN ArrayGet(a, i) ELSE ArbitrarySymbol
<1>1. ArrayLen(a) \in Nat
  BY BrafArrFacts, TL!Zenon
<1>2. CASE n > ArrayLen(a)
  <2>1. TruncateOrExtendFile(a, n) = ArrayConcat(a, ConstArray(n - ArrayLen(a), ArbitrarySymbol))
    BY <1>2, TL!Zenon DEF TruncateOrExtendFile
  <2>2. ArbitrarySymbol \in SymbolOrArbitrary
    BY TL!Zenon DEF SymbolOrArbitrary
  <2>3. /\ ConstArray(n - ArrayLen(a), ArbitrarySymbol) \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(ConstArray(n - ArrayLen(a), ArbitrarySymbol)) = n - ArrayLen(a)
        /\ \A i \in 0..(n - ArrayLen(a) - 1) : ArrayGet(ConstArray(n - ArrayLen(a), ArbitrarySymbol), i) = ArbitrarySymbol
    BY <1>1, <1>2, <2>2, BrafConst, TL!SMTT("r10")
  <2> QED
    BY <1>1, <1>2, <2>1, <2>3, BrafConcat, TL!SMTT("r20")
<1>3. CASE ~(n > ArrayLen(a))
  <2>1. TruncateOrExtendFile(a, n) = ArraySlice(a, 0, n)
    BY <1>3, TL!Zenon DEF TruncateOrExtendFile
  <2> QED
    BY <1>1, <1>3, <2>1, BrafSlice, TL!SMTT("r20")
<1> QED BY <1>2, <1>3, TL!SMTT("r30")

BrafWAt(file, off, data, i) ==
  IF i < off THEN (IF i < ArrayLen(file) THEN ArrayGet(file, i) ELSE ArbitrarySymbol)
  ELSE IF i < off + ArrayLen(data) THEN ArrayGet(data, i - off)
  ELSE ArrayGet(file, i)

LEMMA BrafWrite ==
  ASSUME NEW file \in ArrayOfAnyLength(SymbolOrArbitrary), NEW off \in Nat,
         NEW data \in ArrayOfAnyLength(SymbolOrArbitrary)
  PROVE  /\ WriteToFile(file, off, data) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(WriteToFile(file, off, data)) = Max(ArrayLen(file), off + ArrayLen(data))
         /\ \A i \in 0..(Max(ArrayLen(file), off + ArrayLen(data))-1) :
               ArrayGet(WriteToFile(file, off, data), i) = BrafWAt(file, off, data, i)
<1> DEFINE fl == ArrayLen(file)
           dl == ArrayLen(data)
           L == Max(fl, off + dl)
           f == [i \in 0..(L-1) |->
                    CASE
                        i < off -> IF i < fl THEN ArrayGet(file, i) ELSE ArbitrarySymbol
                        []
                        i >= off /\ i < off + dl -> ArrayGet(data, i - off)
                        []
                        i >= off + dl -> ArrayGet(file, i)]
<1>1. WriteToFile(file, off, data) = MkArray(L, f)
  BY TL!Zenon DEF WriteToFile
<1>2. fl \in Nat /\ dl \in Nat /\ L \in Nat /\ fl <= L /\ off + dl <= L
  BY BrafArrFacts, TL!SMTT("r5") DEF Max
<1>3. \A i \in 0..(L-1) : f[i] = BrafWAt(file, off, data, i)
  <2> SUFFICES ASSUME NEW i \in 0..(L-1) PROVE f[i] = BrafWAt(file, off, data, i)
    BY TL!Zenon
  <2>1. CASE i < off
    BY <2>1, <1>2, TL!SMTT("r5") DEF BrafWAt
  <2>2. CASE i >= off /\ i < off + dl
    BY <2>2, <1>2, TL!SMTT("r5") DEF BrafWAt
  <2>3. CASE i >= off + dl
    BY <2>3, <1>2, TL!SMTT("r5") DEF BrafWAt
  <2> QED BY <2>1, <2>2, <2>3, <1>2, TL!SMTT("r5")
<1>4. \A i \in 0..(L-1) : BrafWAt(file, off, data, i) \in SymbolOrArbitrary
  <2> SUFFICES ASSUME NEW i \in 0..(L-1) PROVE BrafWAt(file, off, data, i) \in SymbolOrArbitrary
    BY TL!Zenon
  <2>1. /\ \A k \in 0..(fl-1) : ArrayGet(file, k) \in SymbolOrArbitrary
        /\ \A k \in 0..(dl-1) : ArrayGet(data, k) \in SymbolOrArbitrary
    BY BrafArrFacts, TL!SMTT("r30")
  <2>2. ArbitrarySymbol \in SymbolOrArbitrary
    BY TL!Zenon DEF SymbolOrArbitrary
  <2> QED BY <2>1, <2>2, <1>2, TL!SMTT("r10") DEF BrafWAt, Max
<1>5. MkArray(L, f) \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY <1>2, <1>3, <1>4, BrafMkArrType, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, <1>5, BrafMkArr, TL!SMTT("r10")

BrafSpliceOp(b, d, off, k) ==
  ArrayConcat(ArrayConcat(ArraySlice(b, 0, off), ArraySlice(d, 0, k)),
              ArraySlice(b, off + k, ArrayLen(b)))

LEMMA BrafSplice ==
  ASSUME NEW b \in ArrayOfAnyLength(SymbolOrArbitrary), NEW d \in ArrayOfAnyLength(SymbolOrArbitrary),
         NEW off \in Nat, NEW k \in Nat,
         off + k <= ArrayLen(b), k <= ArrayLen(d)
  PROVE  /\ BrafSpliceOp(b, d, off, k) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(BrafSpliceOp(b, d, off, k)) = ArrayLen(b)
         /\ \A i \in 0..(ArrayLen(b)-1) :
               ArrayGet(BrafSpliceOp(b, d, off, k), i) =
                 IF i < off THEN ArrayGet(b, i)
                 ELSE IF i < off + k THEN ArrayGet(d, i - off)
                 ELSE ArrayGet(b, i)
<1> DEFINE s1 == ArraySlice(b, 0, off)
           s2 == ArraySlice(d, 0, k)
           s3 == ArraySlice(b, off + k, ArrayLen(b))
           c1 == ArrayConcat(s1, s2)
           r == ArrayConcat(c1, s3)
<1>1. ArrayLen(b) \in Nat /\ ArrayLen(d) \in Nat
  BY BrafArrFacts, TL!Zenon
<1>0. /\ 0 \in Nat /\ 0 <= off /\ off <= ArrayLen(b)
      /\ 0 <= k /\ k <= ArrayLen(d)
      /\ off + k \in Nat /\ off + k <= ArrayLen(b) /\ ArrayLen(b) \in Nat
  BY <1>1, TL!SMTT("r5")
<1>2. /\ s1 \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(s1) = off
      /\ \A i \in 0..(off - 1) : ArrayGet(s1, i) = ArrayGet(b, i)
  BY <1>0, BrafSlice, TL!SMTT("r10")
<1>3. /\ s2 \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(s2) = k
      /\ \A i \in 0..(k - 1) : ArrayGet(s2, i) = ArrayGet(d, i)
  BY <1>0, BrafSlice, TL!SMTT("r10")
<1>4. /\ s3 \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(s3) = ArrayLen(b) - (off + k)
      /\ \A i \in 0..(ArrayLen(b) - (off + k) - 1) : ArrayGet(s3, i) = ArrayGet(b, off + k + i)
  BY <1>0, BrafSlice, TL!SMTT("r10")
<1>5. /\ c1 \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(c1) = off + k
      /\ \A i \in 0..(off + k - 1) : ArrayGet(c1, i) = IF i < off THEN ArrayGet(b, i) ELSE ArrayGet(d, i - off)
  <2>1. /\ c1 \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(c1) = off + k
        /\ \A i \in 0..(off + k - 1) : ArrayGet(c1, i) = IF i < off THEN ArrayGet(s1, i) ELSE ArrayGet(s2, i - off)
    BY <1>2, <1>3, BrafConcat, TL!SMTT("r10")
  <2> QED BY <2>1, <1>2, <1>3, TL!SMTT("r10")
<1>6. /\ r \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(r) = ArrayLen(b)
      /\ \A i \in 0..(ArrayLen(b) - 1) : ArrayGet(r, i) = IF i < off + k THEN ArrayGet(c1, i) ELSE ArrayGet(s3, i - (off + k))
  BY <1>1, <1>4, <1>5, BrafConcat, TL!SMTT("r10")
<1>7. BrafSpliceOp(b, d, off, k) = r
  BY TL!Zenon DEF BrafSpliceOp
<1> QED BY <1>1, <1>4, <1>5, <1>6, <1>7, TL!SMTT("r20")

(***************************************************************************)
(* Inductive invariant and the shape of the logical file content.          *)
(***************************************************************************)

BrafInv ==
  /\ TypeOK
  /\ ArrayLen(file_content) <= length
  /\ length <= lo => ArrayLen(file_content) = length
  /\ lo + BuffSz < length => ArrayLen(file_content) = length
  /\ diskPos = file_pointer
  /\ ~dirty => ArrayLen(file_content) = length
  /\ \A i \in 0..(BuffSz-1) : lo + i >= length => ArrayGet(buff, i) = ArbitrarySymbol
  /\ ~dirty => \A i \in 0..(BuffSz-1) :
                  lo + i < length => ArrayGet(buff, i) = ArrayGet(file_content, lo + i)

BrafRBC(ln, l, b) == ArraySlice(b, 0, Min(BuffSz, ln - l))

BrafLFC(ln, l, b, fc) ==
  IF ArrayLen(BrafRBC(ln, l, b)) > 0
  THEN WriteToFile(fc, l, BrafRBC(ln, l, b))
  ELSE fc

BrafDisk(fc, i) == IF i >= 0 /\ i < ArrayLen(fc) THEN ArrayGet(fc, i) ELSE ArbitrarySymbol

BrafLAt(l, b, fc, i) == IF l <= i /\ i < l + BuffSz THEN ArrayGet(b, i - l) ELSE BrafDisk(fc, i)

LEMMA BrafConsts ==
  /\ BuffSz \in Nat /\ BuffSz >= 1
  /\ MaxOffset \in Nat
  /\ ArbitrarySymbol \in SymbolOrArbitrary
  /\ Offset = 0..MaxOffset
<1>1. BuffSz \in Nat /\ BuffSz >= 1
  BY BuffSzIsPositive, TL!SMTT("r5")
<1>2. MaxOffset \in Nat
  BY MaxOffsetIsNat, TL!SMTT("r30")
<1>3. ArbitrarySymbol \in SymbolOrArbitrary
  BY TL!Zenon DEF SymbolOrArbitrary
<1> QED BY <1>1, <1>2, <1>3, TL!Zenon DEF Offset

LEMMA BrafTF ==
  ASSUME TypeOK
  PROVE  /\ dirty \in BOOLEAN
         /\ length \in Nat /\ length <= MaxOffset
         /\ curr \in Nat /\ curr <= MaxOffset
         /\ lo \in Nat /\ lo <= MaxOffset
         /\ buff \in Array(SymbolOrArbitrary, BuffSz)
         /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(buff) = BuffSz
         /\ diskPos \in Nat /\ diskPos <= MaxOffset
         /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(file_content) \in Nat
         /\ ArrayLen(file_content) <= MaxOffset
         /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafConsts, TL!SMTT("r10") DEF TypeOK, Offset
<1>2. buff \in ArrayOfAnyLength(SymbolOrArbitrary) /\ ArrayLen(buff) = BuffSz
  BY <1>1, BrafConsts, BrafArrFixed, TL!SMTT("r30")
<1>3. ArrayLen(file_content) \in Nat
  BY <1>1, BrafArrFacts, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, TL!SMTT("r30")

LEMMA BrafLFCShape ==
  ASSUME NEW ln \in Nat, NEW l \in Nat, NEW b \in Array(SymbolOrArbitrary, BuffSz),
         NEW fc \in ArrayOfAnyLength(SymbolOrArbitrary),
         ArrayLen(fc) <= ln,
         ln <= l => ArrayLen(fc) = ln,
         l + BuffSz < ln => ArrayLen(fc) = ln
  PROVE  /\ BrafLFC(ln, l, b, fc) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(BrafLFC(ln, l, b, fc)) = ln
         /\ \A i \in 0..(ln-1) : ArrayGet(BrafLFC(ln, l, b, fc), i) = BrafLAt(l, b, fc, i)
<1>1. b \in ArrayOfAnyLength(SymbolOrArbitrary) /\ ArrayLen(b) = BuffSz
  BY BrafConsts, BrafArrFixed, TL!SMTT("r30")
<1>2. ArrayLen(fc) \in Nat /\ BuffSz \in Nat /\ BuffSz >= 1
  BY BrafArrFacts, BrafConsts, TL!SMTT("r30")
<1>3. CASE ln <= l
  <2>1. Min(BuffSz, ln - l) \in NI!Int /\ Min(BuffSz, ln - l) <= 0 /\ 0 \in Nat
    BY <1>2, <1>3, TL!SMTT("r5") DEF Min
  <2>2. ArrayLen(BrafRBC(ln, l, b)) = 0
    BY <2>1, <1>1, BrafSliceEmpty, TL!Zenon DEF BrafRBC
  <2>3. BrafLFC(ln, l, b, fc) = fc
    BY <2>2, TL!SMTT("r5") DEF BrafLFC
  <2>4. ArrayLen(fc) = ln
    BY <1>3, TL!Zenon
  <2>5. \A i \in 0..(ln-1) : ArrayGet(fc, i) = BrafLAt(l, b, fc, i)
    BY <1>2, <1>3, <2>4, TL!SMTT("r10") DEF BrafLAt, BrafDisk
  <2> QED BY <2>3, <2>4, <2>5, TL!Zenon
<1>4. CASE l < ln
  <2>0. PICK m \in Nat : m = Min(BuffSz, ln - l)
    BY <1>2, <1>4, TL!SMTT("r5") DEF Min
  <2> DEFINE rbc == BrafRBC(ln, l, b)
  <2>1. /\ 1 <= m /\ m <= BuffSz
        /\ l + m <= ln
        /\ (m < BuffSz => l + m = ln)
        /\ (m = BuffSz \/ l + m = ln)
        /\ 0 \in Nat /\ 0 <= m /\ m <= ArrayLen(b)
    BY <2>0, <1>1, <1>2, <1>4, TL!SMTT("r10") DEF Min
  <2>2. /\ rbc \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(rbc) = m
        /\ \A j \in 0..(m-1) : ArrayGet(rbc, j) = ArrayGet(b, j)
    <3>0. rbc = ArraySlice(b, 0, m)
      BY <2>0, TL!Zenon DEF BrafRBC
    <3>1. /\ ArraySlice(b, 0, m) \in ArrayOfAnyLength(SymbolOrArbitrary)
          /\ ArrayLen(ArraySlice(b, 0, m)) = m - 0
          /\ \A j \in 0..(m - 0 - 1) : ArrayGet(ArraySlice(b, 0, m), j) = ArrayGet(b, 0 + j)
      BY <2>0, <2>1, <1>1, BrafSlice, TL!Zenon
    <3> QED BY <3>0, <3>1, <2>1, TL!SMTT("r10")
  <2>3. BrafLFC(ln, l, b, fc) = WriteToFile(fc, l, rbc)
    BY <2>1, <2>2, TL!SMTT("r5") DEF BrafLFC
  <2>4. Max(ArrayLen(fc), l + ArrayLen(rbc)) = ln
    BY <2>1, <2>2, <1>2, TL!SMTT("r10") DEF Max
  <2>5. /\ WriteToFile(fc, l, rbc) \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(WriteToFile(fc, l, rbc)) = ln
        /\ \A i \in 0..(ln-1) : ArrayGet(WriteToFile(fc, l, rbc), i) = BrafWAt(fc, l, rbc, i)
    <3>1. /\ WriteToFile(fc, l, rbc) \in ArrayOfAnyLength(SymbolOrArbitrary)
          /\ ArrayLen(WriteToFile(fc, l, rbc)) = Max(ArrayLen(fc), l + ArrayLen(rbc))
          /\ \A i \in 0..(Max(ArrayLen(fc), l + ArrayLen(rbc))-1) :
                ArrayGet(WriteToFile(fc, l, rbc), i) = BrafWAt(fc, l, rbc, i)
      BY <2>2, BrafWrite, TL!Zenon
    <3> QED BY <3>1, <2>4, TL!Zenon
  <2>6. \A i \in 0..(ln-1) : BrafWAt(fc, l, rbc, i) = BrafLAt(l, b, fc, i)
    <3> SUFFICES ASSUME NEW i \in 0..(ln-1) PROVE BrafWAt(fc, l, rbc, i) = BrafLAt(l, b, fc, i)
      BY TL!Zenon
    <3>1. CASE i < l
      BY <3>1, <1>2, TL!SMTT("r10") DEF BrafWAt, BrafLAt, BrafDisk
    <3>2. CASE l <= i /\ i < l + m
      <4>1. i - l \in 0..(m-1) /\ i < l + BuffSz
        BY <3>2, <2>1, <1>2, TL!SMTT("r5")
      <4>2. ArrayGet(rbc, i - l) = ArrayGet(b, i - l)
        BY <4>1, <2>2, TL!Zenon
      <4> QED BY <3>2, <4>1, <4>2, <2>2, TL!SMTT("r10") DEF BrafWAt, BrafLAt
    <3>3. CASE l + m <= i
      <4>1. m = BuffSz /\ l + BuffSz < ln /\ ~(i < l + BuffSz)
        BY <3>3, <2>1, <1>2, TL!SMTT("r5")
      <4>2. ArrayLen(fc) = ln
        BY <4>1, TL!Zenon
      <4> QED BY <3>3, <4>1, <4>2, <2>1, <2>2, <1>2, TL!SMTT("r10") DEF BrafWAt, BrafLAt, BrafDisk
    <3> QED BY <3>1, <3>2, <3>3, <2>1, TL!SMTT("r5")
  <2> QED BY <2>3, <2>5, <2>6, TL!Zenon
<1> QED BY <1>3, <1>4, <1>2, TL!SMTT("r5")

LEMMA BrafLFCNow ==
  ASSUME BrafInv
  PROVE  /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(LogicalFileContent) = length
         /\ \A i \in 0..(length-1) :
               ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
<1>1. LogicalFileContent = BrafLFC(length, lo, buff, file_content)
  BY TL!Zenon DEF LogicalFileContent, RelevantBufferContent, BrafLFC, BrafRBC
<1>2. /\ length \in Nat /\ lo \in Nat /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafTF, TL!SMTT("r30") DEF BrafInv
<1>3. /\ ArrayLen(file_content) <= length
      /\ length <= lo => ArrayLen(file_content) = length
      /\ lo + BuffSz < length => ArrayLen(file_content) = length
  BY TL!Zenon DEF BrafInv
<1> QED BY <1>1, <1>2, <1>3, BrafLFCShape, TL!Zenon

LEMMA BrafLFCNext ==
  ASSUME BrafInv'
  PROVE  /\ LogicalFileContent' \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(LogicalFileContent') = length'
         /\ \A i \in 0..(length'-1) :
               ArrayGet(LogicalFileContent', i) = BrafLAt(lo', buff', file_content', i)
<1>1. LogicalFileContent' = BrafLFC(length', lo', buff', file_content')
  BY TL!Zenon DEF LogicalFileContent, RelevantBufferContent, BrafLFC, BrafRBC
<1>2. /\ length' \in Nat /\ lo' \in Nat /\ buff' \in Array(SymbolOrArbitrary, BuffSz)
      /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafConsts, TL!SMTT("r10") DEF BrafInv, TypeOK, Offset
<1>3. /\ ArrayLen(file_content') <= length'
      /\ length' <= lo' => ArrayLen(file_content') = length'
      /\ lo' + BuffSz < length' => ArrayLen(file_content') = length'
  BY TL!Zenon DEF BrafInv
<1> QED BY <1>1, <1>2, <1>3, BrafLFCShape, TL!Zenon

LEMMA BrafInvTypeOK == BrafInv => TypeOK
  BY TL!Zenon DEF BrafInv

LEMMA BrafInvInv1 == BrafInv => Inv1
<1> SUFFICES ASSUME BrafInv PROVE Inv1
  BY TL!SMTT("r30")
<1>1. ArrayLen(LogicalFileContent) = length
  BY BrafLFCNow, TL!SMTT("r30")
<1>2. diskPos = file_pointer
  BY TL!Zenon DEF BrafInv
<1> QED BY <1>1, <1>2, TL!Zenon DEF Inv1

LEMMA BrafInvInv3 == BrafInv => Inv3
<1> SUFFICES ASSUME BrafInv PROVE Inv3
  BY TL!SMTT("r30")
<1>1. /\ length \in Nat /\ lo \in Nat
  BY BrafTF, TL!SMTT("r30") DEF BrafInv
<1>2. BuffSz \in Nat
  BY BrafConsts, TL!SMTT("r30")
<1>3. \A i \in BufferedIndexes : i \in 0..(length-1) /\ lo <= i /\ i < lo + BuffSz
  BY <1>1, <1>2, TL!SMTT("r10") DEF BufferedIndexes, Min
<1>4. \A i \in 0..(length-1) : ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1> QED BY <1>3, <1>4, TL!SMTT("r10") DEF Inv3, BrafLAt

LEMMA BrafInvInv4 == BrafInv => Inv4
<1> SUFFICES ASSUME BrafInv PROVE Inv4
  BY TL!SMTT("r30")
<1>1. /\ length \in Nat /\ lo \in Nat
  BY BrafTF, TL!SMTT("r30") DEF BrafInv
<1>2. BuffSz \in Nat
  BY BrafConsts, TL!SMTT("r30")
<1>3. \A i \in 0..(length-1) : i \notin BufferedIndexes => ~(lo <= i /\ i < lo + BuffSz)
  BY <1>1, <1>2, TL!SMTT("r10") DEF BufferedIndexes, Min
<1>4. \A i \in 0..(length-1) : ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>5. \A i \in 0..(length-1) : BrafDisk(file_content, i) = DiskF(i)
  BY TL!Zenon DEF BrafDisk, DiskF
<1> QED BY <1>3, <1>4, <1>5, TL!SMTT("r10") DEF Inv4, BrafLAt

LEMMA BrafInvInv5 == BrafInv => Inv5
<1> SUFFICES ASSUME BrafInv, ~dirty
             PROVE  \A i \in BufferedIndexes : DiskF(i) = ArrayGet(buff, i - lo)
  BY TL!Zenon DEF Inv5
<1>1. /\ length \in Nat /\ lo \in Nat
  BY BrafTF, TL!SMTT("r30") DEF BrafInv
<1>2. BuffSz \in Nat
  BY BrafConsts, TL!SMTT("r30")
<1>3. ArrayLen(file_content) = length
  BY TL!Zenon DEF BrafInv
<1>4. \A j \in 0..(BuffSz-1) : lo + j < length => ArrayGet(buff, j) = ArrayGet(file_content, lo + j)
  BY TL!Zenon DEF BrafInv
<1> SUFFICES ASSUME NEW i \in BufferedIndexes PROVE DiskF(i) = ArrayGet(buff, i - lo)
  BY TL!Zenon
<1>5. i - lo \in 0..(BuffSz-1) /\ lo + (i - lo) < length /\ lo + (i - lo) = i /\ i >= 0 /\ i < length
  BY <1>1, <1>2, TL!SMTT("r10") DEF BufferedIndexes, Min
<1>6. ArrayGet(buff, i - lo) = ArrayGet(file_content, i)
  BY <1>4, <1>5, TL!SMTT("r10")
<1> QED BY <1>3, <1>5, <1>6, TL!SMTT("r10") DEF DiskF

(***************************************************************************)
(* Inductiveness of BrafInv.                                               *)
(***************************************************************************)

LEMMA BrafDiv ==
  ASSUME NEW p \in Nat
  PROVE  /\ (p \div BuffSz) * BuffSz \in Nat
         /\ (p \div BuffSz) * BuffSz <= p
         /\ p < (p \div BuffSz) * BuffSz + BuffSz
<1>1. BuffSz \in Nat \ {0}
  BY BuffSzIsPositive, TL!SMTT("r30")
<1> QED BY <1>1, TL!SMTT("r10")

LEMMA BrafInvFacts ==
  ASSUME BrafInv
  PROVE  /\ TypeOK
         /\ ArrayLen(file_content) <= length
         /\ length <= lo => ArrayLen(file_content) = length
         /\ lo + BuffSz < length => ArrayLen(file_content) = length
         /\ diskPos = file_pointer
         /\ ~dirty => ArrayLen(file_content) = length
         /\ \A i \in 0..(BuffSz-1) : lo + i >= length => ArrayGet(buff, i) = ArbitrarySymbol
         /\ ~dirty => \A i \in 0..(BuffSz-1) :
                         lo + i < length => ArrayGet(buff, i) = ArrayGet(file_content, lo + i)
  BY TL!Zenon DEF BrafInv

LEMMA BrafInit == Init => BrafInv
<1> SUFFICES ASSUME Init PROVE BrafInv
  BY TL!SMTT("r30")
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ dirty = FALSE /\ length = 0 /\ curr = 0 /\ lo = 0
      /\ buff \in Array({ArbitrarySymbol}, BuffSz)
      /\ diskPos = 0 /\ file_pointer = 0 /\ file_content = EmptyArray
  BY TL!Zenon DEF Init
<1>2. EmptyArray \in ArrayOfAnyLength(SymbolOrArbitrary) /\ ArrayLen(EmptyArray) = 0
  BY TL!SMTT("r5") DEF EmptyArray, ArrayOfAnyLength, ArrayLen
<1>3. /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ \A i \in 0..(BuffSz-1) : ArrayGet(buff, i) = ArbitrarySymbol
  BY <1>0, <1>1, TL!SMTT("r10") DEF Array, ArrayGet, SymbolOrArbitrary
<1>4. TypeOK
  BY <1>0, <1>1, <1>2, <1>3, TL!SMTT("r10") DEF TypeOK, Offset
<1> QED BY <1>0, <1>1, <1>2, <1>3, <1>4, TL!SMTT("r10") DEF BrafInv

LEMMA BrafStepFlush ==
  ASSUME BrafInv, FlushBuffer
  PROVE  BrafInv'
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ ArrayLen(file_content) <= length
      /\ length <= lo => ArrayLen(file_content) = length
      /\ lo + BuffSz < length => ArrayLen(file_content) = length
      /\ \A i \in 0..(BuffSz-1) : lo + i >= length => ArrayGet(buff, i) = ArbitrarySymbol
  BY BrafInvFacts, TL!SMTT("r30")
<1>3. /\ dirty' = FALSE
      /\ length' = length /\ curr' = curr /\ lo' = lo /\ buff' = buff
  BY TL!Zenon DEF FlushBuffer
<1>4. PICK m \in NI!Int : m = Min(length - lo, BuffSz)
  BY <1>0, <1>1, TL!SMTT("r5") DEF Min
<1>5. CASE m > 0
  <2>1. /\ file_content' = WriteToFile(file_content, lo, ArraySlice(buff, 0, m))
        /\ file_pointer' = lo + m
        /\ diskPos' = lo + m
    BY <1>4, <1>5, TL!Zenon DEF FlushBuffer
  <2>2. /\ m \in Nat /\ 1 <= m /\ m <= BuffSz /\ lo + m <= length
        /\ (m = BuffSz \/ lo + m = length)
        /\ 0 \in Nat /\ 0 <= m /\ m <= ArrayLen(buff)
    BY <1>0, <1>1, <1>4, <1>5, TL!SMTT("r10") DEF Min
  <2>3. /\ ArraySlice(buff, 0, m) \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(ArraySlice(buff, 0, m)) = m
        /\ \A j \in 0..(m-1) : ArrayGet(ArraySlice(buff, 0, m), j) = ArrayGet(buff, j)
    <3>1. /\ ArraySlice(buff, 0, m) \in ArrayOfAnyLength(SymbolOrArbitrary)
          /\ ArrayLen(ArraySlice(buff, 0, m)) = m - 0
          /\ \A j \in 0..(m - 0 - 1) : ArrayGet(ArraySlice(buff, 0, m), j) = ArrayGet(buff, 0 + j)
      BY <1>1, <2>2, BrafSlice, TL!Zenon
    <3> QED BY <3>1, <2>2, TL!SMTT("r10")
  <2>4. Max(ArrayLen(file_content), lo + ArrayLen(ArraySlice(buff, 0, m))) = length
    BY <1>0, <1>1, <1>2, <2>2, <2>3, TL!SMTT("r10") DEF Max
  <2>5. /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(file_content') = length
        /\ \A i \in 0..(length-1) :
              ArrayGet(file_content', i) = BrafWAt(file_content, lo, ArraySlice(buff, 0, m), i)
    <3>1. /\ WriteToFile(file_content, lo, ArraySlice(buff, 0, m)) \in ArrayOfAnyLength(SymbolOrArbitrary)
          /\ ArrayLen(WriteToFile(file_content, lo, ArraySlice(buff, 0, m)))
               = Max(ArrayLen(file_content), lo + ArrayLen(ArraySlice(buff, 0, m)))
          /\ \A i \in 0..(Max(ArrayLen(file_content), lo + ArrayLen(ArraySlice(buff, 0, m)))-1) :
                ArrayGet(WriteToFile(file_content, lo, ArraySlice(buff, 0, m)), i)
                  = BrafWAt(file_content, lo, ArraySlice(buff, 0, m), i)
      BY <1>1, <2>3, BrafWrite, TL!Zenon
    <3> QED BY <3>1, <2>1, <2>4, TL!Zenon
  <2>6. TypeOK'
    BY <1>0, <1>1, <1>3, <2>1, <2>2, <2>5, TL!SMTT("r10") DEF TypeOK, Offset
  <2>7. \A i \in 0..(BuffSz-1) : lo + i < length => ArrayGet(buff, i) = ArrayGet(file_content', lo + i)
    <3> SUFFICES ASSUME NEW i \in 0..(BuffSz-1), lo + i < length
                 PROVE  ArrayGet(buff, i) = ArrayGet(file_content', lo + i)
      BY TL!SMTT("r30")
    <3>1. lo + i \in 0..(length-1) /\ i \in 0..(m-1) /\ lo <= lo + i /\ lo + i < lo + m
      BY <1>0, <1>1, <2>2, TL!SMTT("r10")
    <3>2. ArrayGet(file_content', lo + i) = BrafWAt(file_content, lo, ArraySlice(buff, 0, m), lo + i)
      BY <3>1, <2>5, TL!Zenon
    <3>3. BrafWAt(file_content, lo, ArraySlice(buff, 0, m), lo + i) = ArrayGet(ArraySlice(buff, 0, m), (lo + i) - lo)
      BY <3>1, <2>3, <1>1, TL!SMTT("r10") DEF BrafWAt
    <3>4. (lo + i) - lo = i
      BY <1>1, <3>1, TL!SMTT("r5")
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>3, TL!Zenon
  <2>8. /\ ArrayLen(file_content') <= length'
        /\ (length' <= lo' => ArrayLen(file_content') = length')
        /\ (lo' + BuffSz < length' => ArrayLen(file_content') = length')
        /\ (~dirty' => ArrayLen(file_content') = length')
        /\ diskPos' = file_pointer'
    BY <1>1, <1>3, <2>1, <2>5, TL!SMTT("r10")
  <2>9. \A i \in 0..(BuffSz-1) : lo' + i >= length' => ArrayGet(buff', i) = ArbitrarySymbol
    BY <1>2, <1>3, TL!Zenon
  <2>10. ~dirty' => \A i \in 0..(BuffSz-1) :
                       lo' + i < length' => ArrayGet(buff', i) = ArrayGet(file_content', lo' + i)
    BY <2>7, <1>3, TL!Zenon
  <2> QED BY <2>6, <2>8, <2>9, <2>10, TL!Zenon DEF BrafInv
<1>6. CASE ~(m > 0)
  <2>1. UNCHANGED <<diskPos, file_pointer, file_content>>
    BY <1>4, <1>6, TL!Zenon DEF FlushBuffer
  <2>2. length <= lo
    BY <1>0, <1>1, <1>4, <1>6, TL!SMTT("r10") DEF Min
  <2>3. ArrayLen(file_content) = length
    BY <2>2, <1>2, TL!Zenon
  <2>4. TypeOK'
    BY <1>1, <1>3, <2>1, BrafInvFacts, TL!SMTT("r10") DEF TypeOK
  <2>5. \A i \in 0..(BuffSz-1) : ~(lo + i < length)
    BY <2>2, <1>1, <1>0, TL!SMTT("r5")
  <2> QED BY <1>2, <1>3, <2>1, <2>3, <2>4, <2>5, BrafInvFacts, TL!Zenon DEF BrafInv
<1> QED BY <1>5, <1>6, TL!SMTT("r30")

LEMMA BrafStepSeek ==
  ASSUME BrafInv, NEW pos \in Offset, Seek(pos)
  PROVE  BrafInv'
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ pos \in Nat /\ pos <= MaxOffset
  BY BrafConsts, TL!SMTT("r5") DEF Offset
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ curr' = pos /\ dirty' = dirty /\ length' = length /\ file_content' = file_content
  BY TL!Zenon DEF Seek
<1>3. CASE pos < lo \/ pos >= lo + BuffSz
  <2>1. /\ ~dirty
        /\ lo' = (pos \div BuffSz) * BuffSz
        /\ buff' = MkArray(BuffSz, [i \in 0..BuffSz |->
                      IF lo' + i < ArrayLen(file_content)
                      THEN ArrayGet(file_content, lo' + i)
                      ELSE ArbitrarySymbol])
        /\ file_pointer' = Min(lo' + BuffSz, ArrayLen(file_content))
        /\ diskPos' = Min(lo' + BuffSz, ArrayLen(file_content))
    BY <1>3, TL!Zenon DEF Seek, FillBuffer
  <2>2. ArrayLen(file_content) = length
    BY <2>1, BrafInvFacts, TL!SMTT("r30")
  <2>3. lo' \in Nat /\ lo' <= pos
    BY <2>1, <1>0, BrafDiv, TL!SMTT("r30")
  <2> DEFINE f == [i \in 0..BuffSz |->
                      IF lo' + i < ArrayLen(file_content)
                      THEN ArrayGet(file_content, lo' + i)
                      ELSE ArbitrarySymbol]
  <2>4. \A i \in 0..(BuffSz-1) : f[i] \in SymbolOrArbitrary
    <3> SUFFICES ASSUME NEW i \in 0..(BuffSz-1) PROVE f[i] \in SymbolOrArbitrary
      BY TL!Zenon
    <3>1. CASE lo' + i < ArrayLen(file_content)
      <4>1. lo' + i \in 0..(ArrayLen(file_content)-1)
        BY <3>1, <2>3, <1>0, <1>1, TL!SMTT("r5")
      <4>2. ArrayGet(file_content, lo' + i) \in SymbolOrArbitrary
        BY <4>1, <1>1, BrafArrFacts, TL!SMTT("r30")
      <4> QED BY <3>1, <4>2, <1>0, TL!SMTT("r10")
    <3>2. CASE ~(lo' + i < ArrayLen(file_content))
      BY <3>2, <1>0, TL!SMTT("r10")
    <3> QED BY <3>1, <3>2, TL!SMTT("r30")
  <2>5. /\ buff' \in Array(SymbolOrArbitrary, BuffSz)
        /\ \A i \in 0..(BuffSz-1) : ArrayGet(buff', i) = f[i]
    BY <2>1, <2>4, <1>0, BrafMkArr, BrafMkArrType, TL!SMTT("r30")
  <2>6. \A i \in 0..(BuffSz-1) :
           ArrayGet(buff', i) = IF lo' + i < length THEN ArrayGet(file_content, lo' + i)
                                ELSE ArbitrarySymbol
    BY <2>5, <2>2, <2>3, <1>0, TL!SMTT("r10")
  <2>7. /\ file_pointer' \in Nat /\ file_pointer' <= MaxOffset
        /\ diskPos' = file_pointer'
    BY <2>1, <2>3, <1>0, <1>1, TL!SMTT("r10") DEF Min
  <2>8. TypeOK'
    BY <1>0, <1>1, <1>2, <2>3, <2>5, <2>7, TL!SMTT("r10") DEF TypeOK, Offset
  <2>9. \A i \in 0..(BuffSz-1) : lo' + i >= length => ArrayGet(buff', i) = ArbitrarySymbol
    BY <2>6, <2>3, <1>0, <1>1, TL!SMTT("r10")
  <2>10. \A i \in 0..(BuffSz-1) : lo' + i < length => ArrayGet(buff', i) = ArrayGet(file_content, lo' + i)
    BY <2>6, TL!SMTT("r10")
  <2> QED BY <1>2, <2>1, <2>2, <2>7, <2>8, <2>9, <2>10, TL!SMTT("r10") DEF BrafInv
<1>4. CASE ~(pos < lo \/ pos >= lo + BuffSz)
  <2>1. UNCHANGED <<lo, diskPos, file_pointer, buff>>
    BY <1>4, TL!Zenon DEF Seek
  <2>2. TypeOK'
    BY <1>0, <1>1, <1>2, <2>1, TL!SMTT("r10") DEF TypeOK, Offset
  <2> QED BY <1>2, <2>1, <2>2, BrafInvFacts, TL!Zenon DEF BrafInv
<1> QED BY <1>3, <1>4, TL!SMTT("r30")

LEMMA BrafStepSetLength ==
  ASSUME BrafInv, NEW n \in Offset, SetLength(n)
  PROVE  BrafInv'
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ n \in Nat /\ n <= MaxOffset
  BY BrafConsts, TL!SMTT("r5") DEF Offset
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ file_content' = TruncateOrExtendFile(file_content, n)
      /\ file_pointer' \in Offset
      /\ length' = n
      /\ diskPos' = file_pointer'
      /\ curr' = IF curr > n THEN n ELSE curr
      /\ buff' = MkArray(BuffSz, [i \in 0..(BuffSz-1) |->
                    IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol])
      /\ dirty' = dirty /\ lo' = lo
  BY <1>0, TL!Zenon DEF SetLength, Offset
<1>3. /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content') = n
      /\ \A i \in 0..(n-1) :
            ArrayGet(file_content', i) =
              IF i < ArrayLen(file_content) THEN ArrayGet(file_content, i) ELSE ArbitrarySymbol
  BY <1>0, <1>1, <1>2, BrafTrunc, TL!Zenon
<1> DEFINE f == [i \in 0..(BuffSz-1) |-> IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol]
<1>4. \A i \in 0..(BuffSz-1) : f[i] \in SymbolOrArbitrary
  <2> SUFFICES ASSUME NEW i \in 0..(BuffSz-1) PROVE f[i] \in SymbolOrArbitrary
    BY TL!Zenon
  <2>1. ArrayGet(buff, i) \in SymbolOrArbitrary
    BY <1>1, BrafArrFacts, TL!SMTT("r30")
  <2> QED BY <2>1, <1>0, TL!SMTT("r10")
<1>5. /\ buff' \in Array(SymbolOrArbitrary, BuffSz)
      /\ \A i \in 0..(BuffSz-1) : ArrayGet(buff', i) = f[i]
  BY <1>2, <1>4, <1>0, BrafMkArr, BrafMkArrType, TL!SMTT("r30")
<1>6. \A i \in 0..(BuffSz-1) :
         ArrayGet(buff', i) = IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol
  BY <1>5, TL!SMTT("r10")
<1>7. TypeOK'
  BY <1>0, <1>1, <1>2, <1>3, <1>5, TL!SMTT("r10") DEF TypeOK, Offset
<1>8. \A i \in 0..(BuffSz-1) : lo + i >= n => ArrayGet(buff', i) = ArbitrarySymbol
  BY <1>6, <1>0, <1>1, TL!SMTT("r10")
<1>9. ~dirty => \A i \in 0..(BuffSz-1) :
                  lo + i < n => ArrayGet(buff', i) = ArrayGet(file_content', lo + i)
  <2> SUFFICES ASSUME ~dirty, NEW i \in 0..(BuffSz-1), lo + i < n
               PROVE  ArrayGet(buff', i) = ArrayGet(file_content', lo + i)
    BY TL!SMTT("r30")
  <2>1. ArrayLen(file_content) = length
    BY BrafInvFacts, TL!SMTT("r30")
  <2>2. ArrayGet(buff', i) = ArrayGet(buff, i)
    BY <1>6, TL!SMTT("r5")
  <2>3. ArrayGet(file_content', lo + i) =
          IF lo + i < length THEN ArrayGet(file_content, lo + i) ELSE ArbitrarySymbol
    <3>1. lo + i \in 0..(n-1)
      BY <1>0, <1>1, TL!SMTT("r5")
    <3> QED BY <3>1, <1>3, <2>1, TL!SMTT("r10")
  <2>4. CASE lo + i < length
    BY <2>2, <2>3, <2>4, BrafInvFacts, TL!SMTT("r10")
  <2>5. CASE ~(lo + i < length)
    BY <2>2, <2>3, <2>5, BrafInvFacts, <1>0, <1>1, TL!SMTT("r10")
  <2> QED BY <2>4, <2>5, TL!SMTT("r30")
<1>10. /\ length' = n /\ lo' = lo /\ dirty' = dirty
       /\ ArrayLen(file_content') = n
       /\ diskPos' = file_pointer'
  BY <1>2, <1>3, TL!Zenon
<1>11. /\ ArrayLen(file_content') <= length'
       /\ (length' <= lo' => ArrayLen(file_content') = length')
       /\ (lo' + BuffSz < length' => ArrayLen(file_content') = length')
       /\ (~dirty' => ArrayLen(file_content') = length')
  BY <1>10, <1>0, TL!SMTT("r5")
<1>12. \A i \in 0..(BuffSz-1) : lo' + i >= length' => ArrayGet(buff', i) = ArbitrarySymbol
  BY <1>8, <1>10, TL!Zenon
<1>13. ~dirty' => \A i \in 0..(BuffSz-1) :
                    lo' + i < length' => ArrayGet(buff', i) = ArrayGet(file_content', lo' + i)
  BY <1>9, <1>10, TL!Zenon
<1> QED BY <1>7, <1>10, <1>11, <1>12, <1>13, TL!Zenon DEF BrafInv

LEMMA BrafStepRead1 ==
  ASSUME BrafInv, NEW s \in SymbolOrArbitrary, Read1(s)
  PROVE  BrafInv'
<1>1. /\ curr < length /\ curr' = curr + 1
      /\ lo' = lo /\ diskPos' = diskPos /\ buff' = buff /\ file_pointer' = file_pointer
      /\ dirty' = dirty /\ file_content' = file_content /\ length' = length
  BY TL!Zenon DEF Read1
<1>2. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>3. TypeOK'
  BY <1>1, <1>2, BrafConsts, TL!SMTT("r10") DEF TypeOK, Offset
<1> QED BY <1>1, <1>3, BrafInvFacts, TL!Zenon DEF BrafInv

LEMMA BrafStepRead ==
  ASSUME BrafInv, NEW ln \in 1..MaxOffset, NEW data \in Array(SymbolOrArbitrary, ln), Read(data)
  PROVE  BrafInv'
<1>0. ArrayLen(data) = ln /\ ln \in Nat /\ ln >= 1
  BY BrafArrFixed, TL!SMTT("r5")
<1>1. /\ lo <= curr /\ curr < lo + BuffSz
      /\ Min(lo + BuffSz, length) - curr >= 0
      /\ curr' = curr + Min(ArrayLen(data), Min(lo + BuffSz, length) - curr)
      /\ buff' = buff /\ dirty' = dirty /\ diskPos' = diskPos /\ file_content' = file_content
      /\ file_pointer' = file_pointer /\ length' = length /\ lo' = lo
  BY TL!Zenon DEF Read, Inv2
<1>2. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
      /\ BuffSz \in Nat
  BY BrafTF, BrafInvFacts, BrafConsts, TL!SMTT("r30")
<1>3. PICK r \in Nat : r = Min(lo + BuffSz, length) - curr
  BY <1>1, <1>2, TL!SMTT("r5") DEF Min
<1>4. r <= length - curr
  BY <1>2, <1>3, TL!SMTT("r5") DEF Min
<1>5. curr' = curr + Min(ln, r)
  BY <1>0, <1>1, <1>3, TL!Zenon
<1>6. curr' \in Nat /\ curr' <= MaxOffset
  BY <1>0, <1>2, <1>4, <1>5, BrafConsts, TL!SMTT("r10") DEF Min
<1>7. TypeOK'
  BY <1>1, <1>2, <1>6, TL!SMTT("r10") DEF TypeOK, Offset
<1> QED BY <1>1, <1>7, BrafInvFacts, TL!Zenon DEF BrafInv

LEMMA BrafStepWrite1 ==
  ASSUME BrafInv, NEW s \in SymbolOrArbitrary, Write1(s)
  PROVE  BrafInv'
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ curr + 1 <= MaxOffset /\ lo <= curr /\ curr < lo + BuffSz
      /\ buff' = ArraySet(buff, curr - lo, s)
      /\ curr' = curr + 1 /\ dirty' = TRUE /\ length' = Max(length, curr + 1)
      /\ lo' = lo /\ diskPos' = diskPos /\ file_pointer' = file_pointer /\ file_content' = file_content
  BY TL!Zenon DEF Write1, Inv2
<1>3. curr - lo \in 0..(ArrayLen(buff)-1)
  BY <1>0, <1>1, <1>2, TL!SMTT("r5")
<1>4. /\ ArraySet(buff, curr - lo, s) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(ArraySet(buff, curr - lo, s)) = ArrayLen(buff)
      /\ \A i \in 0..(ArrayLen(buff)-1) :
           ArrayGet(ArraySet(buff, curr - lo, s), i) = IF i = curr - lo THEN s ELSE ArrayGet(buff, i)
  BY <1>1, <1>3, BrafSet, TL!Zenon
<1>5. buff' \in Array(SymbolOrArbitrary, BuffSz)
  <2>1. ArraySet(buff, curr - lo, s) \in Array(SymbolOrArbitrary, ArrayLen(ArraySet(buff, curr - lo, s)))
    BY <1>4, BrafArrToFixed, TL!Zenon
  <2> QED BY <2>1, <1>1, <1>2, <1>4, TL!Zenon
<1>6. length' \in Nat /\ length' <= MaxOffset /\ length' >= length /\ length' >= curr + 1
      /\ (lo + BuffSz < length' => length' = length)
  BY <1>0, <1>1, <1>2, TL!SMTT("r10") DEF Max
<1>7. TypeOK'
  BY <1>0, <1>1, <1>2, <1>5, <1>6, TL!SMTT("r10") DEF TypeOK, Offset
<1>8. \A i \in 0..(BuffSz-1) : lo + i >= length' => ArrayGet(buff', i) = ArbitrarySymbol
  <2> SUFFICES ASSUME NEW i \in 0..(BuffSz-1), lo + i >= length'
               PROVE  ArrayGet(buff', i) = ArbitrarySymbol
    BY TL!SMTT("r30")
  <2>1. i # curr - lo /\ lo + i >= length
    BY <1>0, <1>1, <1>2, <1>6, TL!SMTT("r5")
  <2>2. ArrayGet(buff', i) = ArrayGet(buff, i)
    BY <2>1, <1>1, <1>2, <1>4, TL!SMTT("r10")
  <2> QED BY <2>1, <2>2, BrafInvFacts, TL!SMTT("r10")
<1>9. /\ ArrayLen(file_content) <= length'
      /\ ~(length' <= lo)
      /\ (lo + BuffSz < length' => ArrayLen(file_content) = length')
  BY <1>0, <1>1, <1>2, <1>6, BrafInvFacts, TL!SMTT("r10")
<1> QED BY <1>2, <1>7, <1>8, <1>9, BrafInvFacts, TL!SMTT("r10") DEF BrafInv

LEMMA BrafStepWriteAtMost ==
  ASSUME BrafInv, NEW ln \in 1..MaxOffset, NEW data \in Array(SymbolOrArbitrary, ln),
         WriteAtMost(data)
  PROVE  BrafInv'
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ ArrayLen(data) = ln /\ ln \in Nat /\ ln >= 1
      /\ data \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafConsts, BrafArrFixed, TL!SMTT("r5")
<1>1. /\ dirty \in BOOLEAN
      /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat /\ lo <= MaxOffset
      /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ diskPos \in Nat /\ diskPos <= MaxOffset
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
      /\ ArrayLen(file_content) <= MaxOffset
      /\ file_pointer \in Nat /\ file_pointer <= MaxOffset
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. lo <= curr /\ curr < lo + BuffSz
  BY TL!Zenon DEF WriteAtMost, Inv2
<1>3. PICK k \in Nat : k = Min(ArrayLen(data), lo + BuffSz - curr)
  BY <1>0, <1>1, <1>2, TL!SMTT("r5") DEF Min
<1>4. /\ 1 <= k /\ k <= ln /\ k <= lo + BuffSz - curr
      /\ curr - lo \in Nat /\ (curr - lo) + k <= ArrayLen(buff) /\ k <= ArrayLen(data)
  BY <1>0, <1>1, <1>2, <1>3, TL!SMTT("r10") DEF Min
<1>5. /\ curr + k <= MaxOffset
      /\ buff' = ArrayConcat(ArrayConcat(ArraySlice(buff, 0, curr - lo),
                                         ArraySlice(data, 0, k)),
                             ArraySlice(buff, (curr - lo) + k, ArrayLen(buff)))
      /\ dirty' = TRUE /\ curr' = curr + k /\ length' = Max(length, curr + k)
      /\ lo' = lo /\ diskPos' = diskPos /\ file_content' = file_content /\ file_pointer' = file_pointer
  BY <1>3, TL!Zenon DEF WriteAtMost
<1>6. /\ buff' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff') = ArrayLen(buff)
      /\ \A i \in 0..(ArrayLen(buff)-1) :
            ArrayGet(buff', i) = IF i < curr - lo THEN ArrayGet(buff, i)
                                 ELSE IF i < (curr - lo) + k THEN ArrayGet(data, i - (curr - lo))
                                 ELSE ArrayGet(buff, i)
  <2>1. buff' = BrafSpliceOp(buff, data, curr - lo, k)
    BY <1>5, TL!Zenon DEF BrafSpliceOp
  <2>2. /\ BrafSpliceOp(buff, data, curr - lo, k) \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(BrafSpliceOp(buff, data, curr - lo, k)) = ArrayLen(buff)
        /\ \A i \in 0..(ArrayLen(buff)-1) :
              ArrayGet(BrafSpliceOp(buff, data, curr - lo, k), i) =
                IF i < curr - lo THEN ArrayGet(buff, i)
                ELSE IF i < (curr - lo) + k THEN ArrayGet(data, i - (curr - lo))
                ELSE ArrayGet(buff, i)
    BY <1>0, <1>1, <1>4, BrafSplice, TL!SMTT("r20")
  <2> QED BY <2>1, <2>2, TL!Zenon
<1>7. buff' \in Array(SymbolOrArbitrary, BuffSz)
  <2>1. buff' \in Array(SymbolOrArbitrary, ArrayLen(buff'))
    BY <1>6, BrafArrToFixed, TL!Zenon
  <2> QED BY <2>1, <1>1, <1>6, TL!Zenon
<1>8. /\ length' \in Nat /\ length' <= MaxOffset /\ length' >= length /\ length' >= curr + k
      /\ curr' \in Nat /\ curr' <= MaxOffset
      /\ (lo + BuffSz < length' => length' = length)
  BY <1>0, <1>1, <1>2, <1>4, <1>5, TL!SMTT("r10") DEF Max
<1>9. TypeOK'
  BY <1>0, <1>1, <1>5, <1>7, <1>8, TL!SMTT("r10") DEF TypeOK, Offset
<1>10. \A i \in 0..(BuffSz-1) : lo + i >= length' => ArrayGet(buff', i) = ArbitrarySymbol
  <2> SUFFICES ASSUME NEW i \in 0..(BuffSz-1), lo + i >= length'
               PROVE  ArrayGet(buff', i) = ArbitrarySymbol
    BY TL!SMTT("r30")
  <2>1. ~(i < curr - lo) /\ ~(i < (curr - lo) + k) /\ lo + i >= length /\ i \in 0..(ArrayLen(buff)-1)
    BY <1>0, <1>1, <1>2, <1>4, <1>8, TL!SMTT("r10")
  <2>2. ArrayGet(buff', i) = ArrayGet(buff, i)
    BY <2>1, <1>6, TL!SMTT("r10")
  <2> QED BY <2>1, <2>2, BrafInvFacts, TL!SMTT("r10")
<1>11. /\ ArrayLen(file_content) <= length'
       /\ ~(length' <= lo)
       /\ (lo + BuffSz < length' => ArrayLen(file_content) = length')
  BY <1>0, <1>1, <1>2, <1>4, <1>8, BrafInvFacts, TL!SMTT("r10")
<1> QED BY <1>5, <1>9, <1>10, <1>11, BrafInvFacts, TL!SMTT("r10") DEF BrafInv

LEMMA BrafStepStutter ==
  ASSUME BrafInv, UNCHANGED vars
  PROVE  BrafInv'
<1>1. /\ dirty' = dirty /\ length' = length /\ curr' = curr /\ lo' = lo
      /\ buff' = buff /\ diskPos' = diskPos /\ file_content' = file_content
      /\ file_pointer' = file_pointer
  BY TL!Zenon DEF vars
<1>2. TypeOK'
  BY <1>1, BrafInvFacts, TL!Zenon DEF TypeOK
<1> QED BY <1>1, <1>2, BrafInvFacts, TL!Zenon DEF BrafInv

LEMMA BrafNext == BrafInv /\ [Next]_vars => BrafInv'
<1> SUFFICES ASSUME BrafInv, [Next]_vars PROVE BrafInv'
  BY TL!SMTT("r30")
<1>1. CASE FlushBuffer
  BY <1>1, BrafStepFlush, TL!SMTT("r30")
<1>2. CASE \E offset \in Offset : Seek(offset) \/ SetLength(offset)
  BY <1>2, BrafStepSeek, BrafStepSetLength, TL!SMTT("r30")
<1>3. CASE \E symbol \in SymbolOrArbitrary : Read1(symbol) \/ Write1(symbol)
  BY <1>3, BrafStepRead1, BrafStepWrite1, TL!SMTT("r30")
<1>4. CASE \E ln \in 1..MaxOffset : \E data \in Array(SymbolOrArbitrary, ln) :
              WriteAtMost(data) \/ Read(data)
  BY <1>4, BrafStepWriteAtMost, BrafStepRead, TL!SMTT("r30")
<1>5. CASE UNCHANGED vars
  BY <1>5, BrafStepStutter, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, TL!Zenon DEF Next

LEMMA BrafInvariant == Spec => []BrafInv
<1>1. Init => BrafInv
  BY BrafInit, TL!SMTT("r30")
<1>2. BrafInv /\ [Next]_vars => BrafInv'
  BY BrafNext, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, TL!PTL DEF Spec

(***************************************************************************)
(* Refinement of RandomAccessFile under the mapping RAF.                   *)
(***************************************************************************)

LEMMA BrafBridge ==
  /\ RAF!Offset = Offset
  /\ RAF!EmptyArray = EmptyArray
  /\ \A a : RAF!ArrayLen(a) = ArrayLen(a)
  /\ \A a, b : RAF!Min(a, b) = Min(a, b)
  /\ \A a, s, e : RAF!ArraySlice(a, s, e) = ArraySlice(a, s, e)
  /\ \A f, o, d : RAF!WriteToFile(f, o, d) = WriteToFile(f, o, d)
  /\ \A f, n : RAF!TruncateOrExtendFile(f, n) = TruncateOrExtendFile(f, n)
  /\ \A n : RAF!Array(SymbolOrArbitrary, n) = Array(SymbolOrArbitrary, n)
  /\ RAF!SymbolOrArbitrary = SymbolOrArbitrary
  BY TL!Zenon DEF RAF!Offset, Offset, RAF!EmptyArray, EmptyArray, RAF!ArrayLen, ArrayLen,
     RAF!Min, Min, RAF!ArraySlice, ArraySlice, RAF!WriteToFile, WriteToFile,
     RAF!Max, Max, RAF!MkArray, MkArray, RAF!ArrayGet, ArrayGet,
     RAF!TruncateOrExtendFile, TruncateOrExtendFile, RAF!ArrayConcat, ArrayConcat,
     RAF!ConstArray, ConstArray, RAF!Array, Array, RAF!SymbolOrArbitrary, SymbolOrArbitrary

LEMMA BrafRAFvars == RAF!vars = <<LogicalFileContent, curr>>
  BY TL!Zenon DEF RAF!vars

LEMMA BrafRAFInit == RAF!Init <=> (LogicalFileContent = EmptyArray /\ curr = 0)
  BY BrafBridge, TL!Zenon DEF RAF!Init

LEMMA BrafRAFSeek ==
  ASSUME NEW o
  PROVE  RAF!Seek(o) <=> (o \in Offset /\ curr' = o /\ LogicalFileContent' = LogicalFileContent)
  BY BrafBridge, TL!Zenon DEF RAF!Seek

LEMMA BrafRAFSetLength ==
  ASSUME NEW n
  PROVE  RAF!SetLength(n) <=>
           (/\ LogicalFileContent' = TruncateOrExtendFile(LogicalFileContent, n)
            /\ IF ArrayLen(LogicalFileContent) > n /\ curr > n
               THEN curr' = n
               ELSE curr' \in Offset)
  BY BrafBridge, TL!Zenon DEF RAF!SetLength

LEMMA BrafRAFRead ==
  ASSUME NEW d
  PROVE  RAF!Read(d) <=>
           (/\ d = ArraySlice(LogicalFileContent, curr,
                              Min(curr + ArrayLen(d), ArrayLen(LogicalFileContent)))
            /\ curr' = curr + ArrayLen(d)
            /\ LogicalFileContent' = LogicalFileContent)
  BY BrafBridge, TL!Zenon DEF RAF!Read

LEMMA BrafRAFWrite ==
  ASSUME NEW d
  PROVE  RAF!Write(d) <=>
           (/\ curr + ArrayLen(d) <= MaxOffset
            /\ LogicalFileContent' = WriteToFile(LogicalFileContent, curr, d)
            /\ curr' = curr + ArrayLen(d))
  BY BrafBridge, TL!Zenon DEF RAF!Write

LEMMA BrafRAFNext ==
  RAF!Next <=>
    \/ \E offset \in Offset : RAF!Seek(offset) \/ RAF!SetLength(offset)
    \/ \E ln \in 1..MaxOffset : \E data \in Array(SymbolOrArbitrary, ln) :
          RAF!Write(data) \/ RAF!Read(data)
  BY BrafBridge, TL!Zenon DEF RAF!Next

LEMMA BrafSameLFC ==
  ASSUME length' = length, lo' = lo, buff' = buff, file_content' = file_content
  PROVE  LogicalFileContent' = LogicalFileContent
  BY TL!Zenon DEF LogicalFileContent, RelevantBufferContent

LEMMA BrafLFCDefNow == LogicalFileContent = BrafLFC(length, lo, buff, file_content)
  BY TL!Zenon DEF LogicalFileContent, RelevantBufferContent, BrafLFC, BrafRBC

LEMMA BrafLFCDefNext == LogicalFileContent' = BrafLFC(length', lo', buff', file_content')
  BY TL!Zenon DEF LogicalFileContent, RelevantBufferContent, BrafLFC, BrafRBC

LEMMA BrafCleanP ==
  ASSUME NEW ln \in Nat, NEW l \in Nat, NEW b \in Array(SymbolOrArbitrary, BuffSz),
         NEW fc \in ArrayOfAnyLength(SymbolOrArbitrary),
         ArrayLen(fc) = ln,
         \A j \in 0..(BuffSz-1) : l + j < ln => ArrayGet(b, j) = ArrayGet(fc, l + j)
  PROVE  BrafLFC(ln, l, b, fc) = fc
<1>0. BuffSz \in Nat /\ BuffSz >= 1
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ BrafLFC(ln, l, b, fc) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(BrafLFC(ln, l, b, fc)) = ln
      /\ \A i \in 0..(ln-1) : ArrayGet(BrafLFC(ln, l, b, fc), i) = BrafLAt(l, b, fc, i)
  <2>1. /\ ArrayLen(fc) <= ln
        /\ (ln <= l => ArrayLen(fc) = ln)
        /\ (l + BuffSz < ln => ArrayLen(fc) = ln)
    BY TL!SMTT("r5")
  <2> QED BY <2>1, BrafLFCShape, TL!Zenon
<1>2. \A i \in 0..(ln-1) : BrafLAt(l, b, fc, i) = ArrayGet(fc, i)
  <2> SUFFICES ASSUME NEW i \in 0..(ln-1) PROVE BrafLAt(l, b, fc, i) = ArrayGet(fc, i)
    BY TL!Zenon
  <2>1. CASE l <= i /\ i < l + BuffSz
    <3>1. i - l \in 0..(BuffSz-1) /\ l + (i - l) < ln /\ l + (i - l) = i
      BY <2>1, <1>0, TL!SMTT("r5")
    <3>2. ArrayGet(b, i - l) = ArrayGet(fc, i)
      BY <3>1, TL!SMTT("r10")
    <3> QED BY <2>1, <3>2, TL!SMTT("r5") DEF BrafLAt
  <2>2. CASE ~(l <= i /\ i < l + BuffSz)
    BY <2>2, TL!SMTT("r10") DEF BrafLAt, BrafDisk
  <2> QED BY <2>1, <2>2, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, BrafArrExt, TL!SMTT("r10")

LEMMA BrafCleanNow ==
  ASSUME BrafInv, ~dirty
  PROVE  LogicalFileContent = file_content
<1>1. /\ length \in Nat /\ lo \in Nat /\ buff \in Array(SymbolOrArbitrary, BuffSz)
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ ArrayLen(file_content) = length
      /\ \A j \in 0..(BuffSz-1) : lo + j < length => ArrayGet(buff, j) = ArrayGet(file_content, lo + j)
  BY BrafInvFacts, TL!SMTT("r30")
<1>3. BrafLFC(length, lo, buff, file_content) = file_content
  BY <1>1, <1>2, BrafCleanP, TL!Zenon
<1> QED BY <1>3, BrafLFCDefNow, TL!Zenon

LEMMA BrafCleanNext ==
  ASSUME BrafInv', ~dirty'
  PROVE  LogicalFileContent' = file_content'
<1>1. /\ length' \in Nat /\ lo' \in Nat /\ buff' \in Array(SymbolOrArbitrary, BuffSz)
      /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafConsts, TL!SMTT("r10") DEF BrafInv, TypeOK, Offset
<1>2. /\ ArrayLen(file_content') = length'
      /\ \A j \in 0..(BuffSz-1) : lo' + j < length' => ArrayGet(buff', j) = ArrayGet(file_content', lo' + j)
  BY TL!Zenon DEF BrafInv
<1>3. BrafLFC(length', lo', buff', file_content') = file_content'
  BY <1>1, <1>2, BrafCleanP, TL!Zenon
<1> QED BY <1>3, BrafLFCDefNext, TL!Zenon

LEMMA BrafFlushIsLFC ==
  ASSUME BrafInv, FlushBuffer
  PROVE  file_content' = LogicalFileContent
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ length \in Nat /\ lo \in Nat
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary) /\ ArrayLen(buff) = BuffSz
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. PICK m \in NI!Int : m = Min(length - lo, BuffSz)
  BY <1>0, <1>1, TL!SMTT("r5") DEF Min
<1>3. Min(BuffSz, length - lo) = m
  BY <1>0, <1>1, <1>2, TL!SMTT("r5") DEF Min
<1>4. LogicalFileContent =
        IF ArrayLen(ArraySlice(buff, 0, m)) > 0
        THEN WriteToFile(file_content, lo, ArraySlice(buff, 0, m))
        ELSE file_content
  BY <1>3, TL!Zenon DEF LogicalFileContent, RelevantBufferContent
<1>5. CASE m > 0
  <2>1. file_content' = WriteToFile(file_content, lo, ArraySlice(buff, 0, m))
    BY <1>2, <1>5, TL!Zenon DEF FlushBuffer
  <2>2. /\ m \in Nat /\ 0 \in Nat /\ 0 <= m /\ m <= ArrayLen(buff)
    BY <1>0, <1>1, <1>2, <1>5, TL!SMTT("r10") DEF Min
  <2>3. ArrayLen(ArraySlice(buff, 0, m)) = m - 0
    BY <2>2, <1>1, BrafSlice, TL!Zenon
  <2>4. ArrayLen(ArraySlice(buff, 0, m)) > 0
    BY <2>2, <2>3, <1>5, TL!SMTT("r5")
  <2> QED BY <1>4, <2>1, <2>4, TL!Zenon
<1>6. CASE ~(m > 0)
  <2>1. file_content' = file_content
    BY <1>2, <1>6, TL!Zenon DEF FlushBuffer
  <2>2. /\ m \in NI!Int /\ m <= 0 /\ 0 \in Nat
    BY <1>6, TL!SMTT("r5")
  <2>3. ArrayLen(ArraySlice(buff, 0, m)) = 0
    BY <2>2, <1>1, BrafSliceEmpty, TL!Zenon
  <2>4. ~(ArrayLen(ArraySlice(buff, 0, m)) > 0)
    BY <2>3, TL!SMTT("r5")
  <2> QED BY <1>4, <2>1, <2>4, TL!Zenon
<1> QED BY <1>5, <1>6, TL!SMTT("r30")

LEMMA BrafRefFlush ==
  ASSUME BrafInv, FlushBuffer
  PROVE  LogicalFileContent' = LogicalFileContent /\ curr' = curr
<1>1. BrafInv'
  BY BrafStepFlush, TL!SMTT("r30")
<1>2. dirty' = FALSE /\ curr' = curr
  BY TL!Zenon DEF FlushBuffer
<1>3. LogicalFileContent' = file_content'
  BY <1>1, <1>2, BrafCleanNext, TL!SMTT("r30")
<1>4. file_content' = LogicalFileContent
  BY BrafFlushIsLFC, TL!SMTT("r30")
<1> QED BY <1>2, <1>3, <1>4, TL!Zenon

LEMMA BrafRefSeek ==
  ASSUME BrafInv, NEW pos \in Offset, Seek(pos)
  PROVE  RAF!Seek(pos)
<1>1. curr' = pos /\ dirty' = dirty /\ length' = length /\ file_content' = file_content
  BY TL!Zenon DEF Seek
<1>2. LogicalFileContent' = LogicalFileContent
  <2>1. CASE pos < lo \/ pos >= lo + BuffSz
    <3>1. ~dirty
      BY <2>1, TL!Zenon DEF Seek
    <3>2. BrafInv'
      BY BrafStepSeek, TL!SMTT("r30")
    <3>3. LogicalFileContent = file_content
      BY <3>1, BrafCleanNow, TL!SMTT("r30")
    <3>4. LogicalFileContent' = file_content'
      BY <3>1, <3>2, <1>1, BrafCleanNext, TL!SMTT("r30")
    <3> QED BY <1>1, <3>3, <3>4, TL!Zenon
  <2>2. CASE ~(pos < lo \/ pos >= lo + BuffSz)
    <3>1. lo' = lo /\ buff' = buff
      BY <2>2, TL!Zenon DEF Seek
    <3> QED BY <1>1, <3>1, BrafSameLFC, TL!SMTT("r30")
  <2> QED BY <2>1, <2>2, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, BrafRAFSeek, TL!Zenon

LEMMA BrafSeekInv2 ==
  ASSUME TypeOK, NEW pos \in Offset, Seek(pos)
  PROVE  Inv2'
<1>0. BuffSz \in Nat /\ BuffSz >= 1 /\ pos \in Nat
  BY BrafConsts, TL!SMTT("r5") DEF Offset
<1>1. lo \in Nat
  BY BrafTF, TL!SMTT("r30")
<1>2. curr' = pos
  BY TL!Zenon DEF Seek
<1>3. CASE pos < lo \/ pos >= lo + BuffSz
  <2>1. lo' = (pos \div BuffSz) * BuffSz
    BY <1>3, TL!Zenon DEF Seek
  <2>2. lo' <= pos /\ pos < lo' + BuffSz
    BY <2>1, <1>0, BrafDiv, TL!SMTT("r30")
  <2> QED BY <1>2, <2>2, TL!Zenon DEF Inv2
<1>4. CASE ~(pos < lo \/ pos >= lo + BuffSz)
  <2>1. lo' = lo
    BY <1>4, TL!Zenon DEF Seek
  <2> QED BY <1>0, <1>1, <1>2, <1>4, <2>1, TL!SMTT("r5") DEF Inv2
<1> QED BY <1>3, <1>4, TL!SMTT("r30")

LEMMA BrafSetLengthFacts ==
  ASSUME BrafInv, NEW n \in Offset, SetLength(n)
  PROVE  /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ ArrayLen(file_content') = n
         /\ \A i \in 0..(n-1) :
               ArrayGet(file_content', i) =
                 IF i < ArrayLen(file_content) THEN ArrayGet(file_content, i) ELSE ArbitrarySymbol
         /\ \A i \in 0..(BuffSz-1) :
               ArrayGet(buff', i) = IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol
         /\ length' = n /\ lo' = lo /\ dirty' = dirty
         /\ curr' = IF curr > n THEN n ELSE curr
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ n \in Nat /\ n <= MaxOffset
  BY BrafConsts, TL!SMTT("r5") DEF Offset
<1>1. /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ file_content' = TruncateOrExtendFile(file_content, n)
      /\ length' = n
      /\ curr' = IF curr > n THEN n ELSE curr
      /\ buff' = MkArray(BuffSz, [i \in 0..(BuffSz-1) |->
                    IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol])
      /\ dirty' = dirty /\ lo' = lo
  BY <1>0, TL!Zenon DEF SetLength
<1>3. /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content') = n
      /\ \A i \in 0..(n-1) :
            ArrayGet(file_content', i) =
              IF i < ArrayLen(file_content) THEN ArrayGet(file_content, i) ELSE ArbitrarySymbol
  BY <1>0, <1>1, <1>2, BrafTrunc, TL!Zenon
<1> DEFINE f == [i \in 0..(BuffSz-1) |-> IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol]
<1>4. \A i \in 0..(BuffSz-1) : ArrayGet(buff', i) = f[i]
  BY <1>2, <1>0, BrafMkArr, TL!SMTT("r30")
<1>5. \A i \in 0..(BuffSz-1) :
         ArrayGet(buff', i) = IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol
  BY <1>4, TL!SMTT("r10")
<1> QED BY <1>2, <1>3, <1>5, TL!Zenon

LEMMA BrafRefSetLength ==
  ASSUME BrafInv, NEW n \in Offset, SetLength(n)
  PROVE  RAF!SetLength(n)
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ n \in Nat /\ n <= MaxOffset
  BY BrafConsts, TL!SMTT("r5") DEF Offset
<1>1. /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ curr <= MaxOffset
      /\ lo \in Nat
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ file_content' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content') = n
      /\ \A i \in 0..(n-1) :
            ArrayGet(file_content', i) =
              IF i < ArrayLen(file_content) THEN ArrayGet(file_content, i) ELSE ArbitrarySymbol
      /\ \A i \in 0..(BuffSz-1) :
            ArrayGet(buff', i) = IF lo + i < n THEN ArrayGet(buff, i) ELSE ArbitrarySymbol
      /\ length' = n /\ lo' = lo /\ dirty' = dirty
      /\ curr' = IF curr > n THEN n ELSE curr
  BY BrafSetLengthFacts, TL!SMTT("r30")
<1>3. BrafInv'
  BY BrafStepSetLength, TL!SMTT("r30")
<1>4. /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent) = length
      /\ \A i \in 0..(length-1) :
            ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>5. /\ LogicalFileContent' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent') = n
      /\ \A i \in 0..(n-1) :
            ArrayGet(LogicalFileContent', i) = BrafLAt(lo, buff', file_content', i)
  BY <1>2, <1>3, BrafLFCNext, TL!Zenon
<1>6. /\ TruncateOrExtendFile(LogicalFileContent, n) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(TruncateOrExtendFile(LogicalFileContent, n)) = n
      /\ \A i \in 0..(n-1) :
            ArrayGet(TruncateOrExtendFile(LogicalFileContent, n), i) =
              IF i < ArrayLen(LogicalFileContent) THEN ArrayGet(LogicalFileContent, i) ELSE ArbitrarySymbol
  BY <1>0, <1>4, BrafTrunc, TL!Zenon
<1>7. /\ ArrayLen(file_content) <= length
      /\ \A j \in 0..(BuffSz-1) : lo + j >= length => ArrayGet(buff, j) = ArbitrarySymbol
  BY BrafInvFacts, TL!SMTT("r30")
<1>8. \A i \in 0..(n-1) :
         BrafLAt(lo, buff', file_content', i) =
           IF i < length THEN BrafLAt(lo, buff, file_content, i) ELSE ArbitrarySymbol
  <2> SUFFICES ASSUME NEW i \in 0..(n-1)
               PROVE  BrafLAt(lo, buff', file_content', i) =
                        IF i < length THEN BrafLAt(lo, buff, file_content, i) ELSE ArbitrarySymbol
    BY TL!Zenon
  <2>1. CASE lo <= i /\ i < lo + BuffSz
    <3>1. i - lo \in 0..(BuffSz-1) /\ lo + (i - lo) = i
      BY <2>1, <1>0, <1>1, TL!SMTT("r5")
    <3>2. ArrayGet(buff', i - lo) = ArrayGet(buff, i - lo)
      BY <3>1, <1>2, <1>0, TL!SMTT("r10")
    <3>3. ~(i < length) => ArrayGet(buff, i - lo) = ArbitrarySymbol
      BY <3>1, <1>7, <1>1, TL!SMTT("r10")
    <3> QED BY <2>1, <3>2, <3>3, TL!SMTT("r10") DEF BrafLAt
  <2>2. CASE ~(lo <= i /\ i < lo + BuffSz)
    <3>1. BrafDisk(file_content', i) =
            IF i < ArrayLen(file_content) THEN ArrayGet(file_content, i) ELSE ArbitrarySymbol
      BY <1>2, <1>0, TL!SMTT("r10") DEF BrafDisk
    <3> QED BY <2>2, <3>1, <1>7, <1>1, TL!SMTT("r10") DEF BrafLAt, BrafDisk
  <2> QED BY <2>1, <2>2, TL!SMTT("r30")
<1>9. LogicalFileContent' = TruncateOrExtendFile(LogicalFileContent, n)
  <2>1. \A i \in 0..(ArrayLen(LogicalFileContent')-1) :
           ArrayGet(LogicalFileContent', i) = ArrayGet(TruncateOrExtendFile(LogicalFileContent, n), i)
    BY <1>0, <1>1, <1>4, <1>5, <1>6, <1>8, TL!SMTT("r10")
  <2> QED BY <2>1, <1>5, <1>6, BrafArrExt, TL!Zenon
<1>10. IF ArrayLen(LogicalFileContent) > n /\ curr > n THEN curr' = n ELSE curr' \in Offset
  BY <1>0, <1>1, <1>2, <1>4, TL!SMTT("r10") DEF Offset
<1> QED BY <1>9, <1>10, BrafRAFSetLength, TL!Zenon

LEMMA BrafSingleton ==
  ASSUME NEW s \in SymbolOrArbitrary
  PROVE  /\ SeqToArray(<<s>>) \in ArrayOfAnyLength(SymbolOrArbitrary)
         /\ SeqToArray(<<s>>) \in Array(SymbolOrArbitrary, 1)
         /\ ArrayLen(SeqToArray(<<s>>)) = 1
         /\ ArrayGet(SeqToArray(<<s>>), 0) = s
  BY TL!SMTT("r10") DEF SeqToArray, ArrayOfAnyLength, Array, ArrayLen, ArrayGet

LEMMA BrafRefRead1 ==
  ASSUME BrafInv, NEW s \in SymbolOrArbitrary, Read1(s)
  PROVE  RAF!Read(SeqToArray(<<s>>))
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ length \in Nat /\ curr \in Nat /\ lo \in Nat
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ lo <= curr /\ curr < lo + BuffSz /\ curr < length
      /\ s = ArrayGet(buff, curr - lo) /\ curr' = curr + 1
      /\ lo' = lo /\ buff' = buff /\ file_content' = file_content /\ length' = length
  BY TL!Zenon DEF Read1, Inv2
<1>3. LogicalFileContent' = LogicalFileContent
  BY <1>2, BrafSameLFC, TL!SMTT("r30")
<1>4. /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent) = length
      /\ \A i \in 0..(length-1) :
            ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>5. /\ SeqToArray(<<s>>) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(SeqToArray(<<s>>)) = 1
      /\ ArrayGet(SeqToArray(<<s>>), 0) = s
  BY BrafSingleton, TL!SMTT("r30")
<1>6. Min(curr + 1, length) = curr + 1
  BY <1>1, <1>2, TL!SMTT("r5") DEF Min
<1>7. /\ ArraySlice(LogicalFileContent, curr, curr + 1) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(ArraySlice(LogicalFileContent, curr, curr + 1)) = (curr + 1) - curr
      /\ \A j \in 0..((curr + 1) - curr - 1) :
            ArrayGet(ArraySlice(LogicalFileContent, curr, curr + 1), j) = ArrayGet(LogicalFileContent, curr + j)
  <2>1. curr \in Nat /\ curr + 1 \in Nat /\ curr <= curr + 1 /\ curr + 1 <= ArrayLen(LogicalFileContent)
    BY <1>1, <1>2, <1>4, TL!SMTT("r5")
  <2> QED BY <2>1, <1>4, BrafSlice, TL!Zenon
<1>8. ArrayGet(LogicalFileContent, curr) = s
  <2>1. curr \in 0..(length-1)
    BY <1>1, <1>2, TL!SMTT("r5")
  <2>2. BrafLAt(lo, buff, file_content, curr) = ArrayGet(buff, curr - lo)
    BY <1>2, TL!SMTT("r5") DEF BrafLAt
  <2> QED BY <2>1, <2>2, <1>2, <1>4, TL!SMTT("r10")
<1>9. SeqToArray(<<s>>) = ArraySlice(LogicalFileContent, curr, curr + 1)
  <2>1. ArrayLen(ArraySlice(LogicalFileContent, curr, curr + 1)) = 1
    BY <1>7, <1>1, TL!SMTT("r5")
  <2>2. ArrayGet(ArraySlice(LogicalFileContent, curr, curr + 1), 0) = s
    BY <1>7, <1>8, <1>1, TL!SMTT("r10")
  <2>3. \A j \in 0..(ArrayLen(SeqToArray(<<s>>))-1) :
           ArrayGet(SeqToArray(<<s>>), j) = ArrayGet(ArraySlice(LogicalFileContent, curr, curr + 1), j)
    BY <1>5, <2>2, TL!SMTT("r5")
  <2> QED BY <1>5, <1>7, <2>1, <2>3, BrafArrExt, TL!Zenon
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>9, BrafRAFRead, TL!Zenon

LEMMA BrafRefWrite1 ==
  ASSUME BrafInv, NEW s \in SymbolOrArbitrary, Write1(s)
  PROVE  RAF!Write(SeqToArray(<<s>>))
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
  BY BrafConsts, TL!SMTT("r30")
<1>1. /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ lo \in Nat
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ curr + 1 <= MaxOffset /\ lo <= curr /\ curr < lo + BuffSz
      /\ buff' = ArraySet(buff, curr - lo, s)
      /\ curr' = curr + 1 /\ length' = Max(length, curr + 1)
      /\ lo' = lo /\ file_content' = file_content
  BY TL!Zenon DEF Write1, Inv2
<1>3. \A i \in 0..(BuffSz-1) : ArrayGet(buff', i) = IF i = curr - lo THEN s ELSE ArrayGet(buff, i)
  <2>1. curr - lo \in 0..(ArrayLen(buff)-1)
    BY <1>0, <1>1, <1>2, TL!SMTT("r5")
  <2>2. \A i \in 0..(ArrayLen(buff)-1) :
           ArrayGet(ArraySet(buff, curr - lo, s), i) = IF i = curr - lo THEN s ELSE ArrayGet(buff, i)
    BY <1>1, <2>1, BrafSet, TL!Zenon
  <2> QED BY <2>2, <1>1, <1>2, TL!Zenon
<1>4. BrafInv'
  BY BrafStepWrite1, TL!SMTT("r30")
<1>5. /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent) = length
      /\ \A i \in 0..(length-1) :
            ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>6. /\ LogicalFileContent' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent') = length'
      /\ \A i \in 0..(length'-1) :
            ArrayGet(LogicalFileContent', i) = BrafLAt(lo, buff', file_content, i)
  BY <1>2, <1>4, BrafLFCNext, TL!Zenon
<1> DEFINE d == SeqToArray(<<s>>)
<1>7. /\ d \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(d) = 1
      /\ ArrayGet(d, 0) = s
  BY BrafSingleton, TL!SMTT("r30")
<1>8. /\ WriteToFile(LogicalFileContent, curr, d) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(WriteToFile(LogicalFileContent, curr, d)) = Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d))
      /\ \A i \in 0..(Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d))-1) :
            ArrayGet(WriteToFile(LogicalFileContent, curr, d), i) = BrafWAt(LogicalFileContent, curr, d, i)
  BY <1>1, <1>5, <1>7, BrafWrite, TL!Zenon
<1>9. Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d)) = length'
  BY <1>2, <1>5, <1>7, TL!Zenon
<1>10. /\ ArrayLen(file_content) <= length
       /\ \A j \in 0..(BuffSz-1) : lo + j >= length => ArrayGet(buff, j) = ArbitrarySymbol
  BY BrafInvFacts, TL!SMTT("r30")
<1>11. \A i \in 0..(length'-1) :
          BrafLAt(lo, buff', file_content, i) = BrafWAt(LogicalFileContent, curr, d, i)
  <2> SUFFICES ASSUME NEW i \in 0..(length'-1)
               PROVE  BrafLAt(lo, buff', file_content, i) = BrafWAt(LogicalFileContent, curr, d, i)
    BY TL!Zenon
  <2>0. i \in Nat /\ i < length' /\ (i < length \/ i < curr + 1)
    BY <1>0, <1>1, <1>2, TL!SMTT("r10") DEF Max
  <2>1. CASE i = curr
    <3>1. curr - lo \in 0..(BuffSz-1)
      BY <1>0, <1>1, <1>2, TL!SMTT("r5")
    <3>2. BrafLAt(lo, buff', file_content, i) = s
      BY <2>1, <3>1, <1>2, <1>3, TL!SMTT("r10") DEF BrafLAt
    <3>3. BrafWAt(LogicalFileContent, curr, d, i) = s
      BY <2>1, <1>7, <1>1, TL!SMTT("r10") DEF BrafWAt
    <3> QED BY <3>2, <3>3, TL!Zenon
  <2>2. CASE i < curr
    <3>1. BrafWAt(LogicalFileContent, curr, d, i) =
            IF i < length THEN ArrayGet(LogicalFileContent, i) ELSE ArbitrarySymbol
      BY <2>2, <1>5, TL!SMTT("r10") DEF BrafWAt
    <3>2. CASE lo <= i
      <4>1. i - lo \in 0..(BuffSz-1) /\ i - lo # curr - lo /\ lo + (i - lo) = i
        BY <2>0, <2>2, <3>2, <1>0, <1>1, <1>2, TL!SMTT("r5")
      <4>2. BrafLAt(lo, buff', file_content, i) = ArrayGet(buff, i - lo)
        BY <1>0, <1>1, <4>1, <3>2, <2>2, <1>2, <1>3, TL!SMTT("r10") DEF BrafLAt
      <4>3. i < length => ArrayGet(LogicalFileContent, i) = ArrayGet(buff, i - lo)
        BY <1>0, <1>1, <4>1, <3>2, <2>2, <2>0, <1>2, <1>5, TL!SMTT("r10") DEF BrafLAt
      <4>4. ~(i < length) => ArrayGet(buff, i - lo) = ArbitrarySymbol
        BY <1>0, <1>1, <4>1, <1>10, TL!SMTT("r10")
      <4> QED BY <3>1, <4>2, <4>3, <4>4, TL!SMTT("r5")
    <3>3. CASE ~(lo <= i)
      <4>1. BrafLAt(lo, buff', file_content, i) = BrafDisk(file_content, i)
        BY <3>3, TL!SMTT("r5") DEF BrafLAt
      <4>2. i < length => ArrayGet(LogicalFileContent, i) = BrafDisk(file_content, i)
        BY <1>0, <1>1, <3>3, <2>0, <1>5, TL!SMTT("r10") DEF BrafLAt
      <4>3. ~(i < length) => BrafDisk(file_content, i) = ArbitrarySymbol
        BY <1>10, <1>1, TL!SMTT("r10") DEF BrafDisk
      <4> QED BY <3>1, <4>1, <4>2, <4>3, TL!SMTT("r5")
    <3> QED BY <3>2, <3>3, TL!SMTT("r30")
  <2>3. CASE i > curr
    <3>1. i < length /\ ~(i < curr) /\ ~(i < curr + 1)
      BY <2>0, <2>3, <1>1, TL!SMTT("r5")
    <3>2. BrafWAt(LogicalFileContent, curr, d, i) = ArrayGet(LogicalFileContent, i)
      BY <3>1, <1>7, TL!SMTT("r10") DEF BrafWAt
    <3>3. ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
      BY <1>0, <1>1, <3>1, <2>0, <1>5, TL!SMTT("r10")
    <3>4. BrafLAt(lo, buff', file_content, i) = BrafLAt(lo, buff, file_content, i)
      <4>1. CASE lo <= i /\ i < lo + BuffSz
        <5>1. i - lo \in 0..(BuffSz-1) /\ i - lo # curr - lo
          BY <4>1, <2>3, <1>0, <1>1, <1>2, <2>0, TL!SMTT("r5")
        <5>2. ArrayGet(buff', i - lo) = ArrayGet(buff, i - lo)
          BY <5>1, <1>3, TL!SMTT("r10")
        <5> QED BY <4>1, <5>2, TL!SMTT("r5") DEF BrafLAt
      <4>2. CASE ~(lo <= i /\ i < lo + BuffSz)
        BY <4>2, TL!SMTT("r5") DEF BrafLAt
      <4> QED BY <4>1, <4>2, TL!SMTT("r30")
    <3> QED BY <3>2, <3>3, <3>4, TL!Zenon
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <1>1, TL!SMTT("r5")
<1>12. LogicalFileContent' = WriteToFile(LogicalFileContent, curr, d)
  <2>1. \A i \in 0..(ArrayLen(LogicalFileContent')-1) :
           ArrayGet(LogicalFileContent', i) = ArrayGet(WriteToFile(LogicalFileContent, curr, d), i)
    BY <1>6, <1>8, <1>9, <1>11, TL!SMTT("r10")
  <2> QED BY <2>1, <1>6, <1>8, <1>9, BrafArrExt, TL!Zenon
<1> QED BY <1>2, <1>7, <1>12, BrafRAFWrite, TL!Zenon

LEMMA BrafRefRead ==
  ASSUME BrafInv, NEW ln \in 1..MaxOffset, NEW data \in Array(SymbolOrArbitrary, ln), Read(data)
  PROVE  RAF!Read(data)
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArrayLen(data) = ln /\ ln \in Nat /\ ln >= 1
      /\ data \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafConsts, BrafArrFixed, TL!SMTT("r5")
<1>1. /\ length \in Nat /\ curr \in Nat /\ lo \in Nat
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. /\ lo <= curr /\ curr < lo + BuffSz
      /\ Min(lo + BuffSz, length) - curr >= 0
      /\ data = ArraySlice(buff, curr - lo,
                  (curr - lo) + Min(ArrayLen(data), Min(lo + BuffSz, length) - curr))
      /\ curr' = curr + Min(ArrayLen(data), Min(lo + BuffSz, length) - curr)
      /\ lo' = lo /\ buff' = buff /\ file_content' = file_content /\ length' = length
  BY TL!Zenon DEF Read, Inv2
<1>3. PICK t \in Nat : t = Min(ArrayLen(data), Min(lo + BuffSz, length) - curr)
  BY <1>0, <1>1, <1>2, TL!SMTT("r10") DEF Min
<1>4. /\ t <= ln /\ curr + t <= lo + BuffSz /\ curr + t <= length
      /\ curr - lo \in Nat /\ (curr - lo) + t \in Nat
      /\ curr - lo <= (curr - lo) + t /\ (curr - lo) + t <= ArrayLen(buff)
  BY <1>0, <1>1, <1>2, <1>3, TL!SMTT("r10") DEF Min
<1>5. /\ ArraySlice(buff, curr - lo, (curr - lo) + t) \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(ArraySlice(buff, curr - lo, (curr - lo) + t)) = (curr - lo) + t - (curr - lo)
      /\ \A j \in 0..((curr - lo) + t - (curr - lo) - 1) :
            ArrayGet(ArraySlice(buff, curr - lo, (curr - lo) + t), j) = ArrayGet(buff, (curr - lo) + j)
  BY <1>1, <1>4, BrafSlice, TL!SMTT("r20")
<1>6. data = ArraySlice(buff, curr - lo, (curr - lo) + t)
  BY <1>2, <1>3, TL!Zenon
<1>7. t = ln
  BY <1>0, <1>5, <1>6, <1>1, <1>4, TL!SMTT("r10")
<1>8. /\ \A j \in 0..(ln-1) : ArrayGet(data, j) = ArrayGet(buff, (curr - lo) + j)
      /\ curr + ln <= length /\ curr + ln <= lo + BuffSz
      /\ curr' = curr + ln
  BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>1, TL!SMTT("r10")
<1>9. /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent) = length
      /\ \A i \in 0..(length-1) :
            ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>10. Min(curr + ArrayLen(data), ArrayLen(LogicalFileContent)) = curr + ln
  BY <1>0, <1>8, <1>9, <1>1, TL!SMTT("r5") DEF Min
<1>11. /\ ArraySlice(LogicalFileContent, curr, curr + ln) \in ArrayOfAnyLength(SymbolOrArbitrary)
       /\ ArrayLen(ArraySlice(LogicalFileContent, curr, curr + ln)) = (curr + ln) - curr
       /\ \A j \in 0..((curr + ln) - curr - 1) :
             ArrayGet(ArraySlice(LogicalFileContent, curr, curr + ln), j) = ArrayGet(LogicalFileContent, curr + j)
  <2>1. curr + ln \in Nat /\ curr <= curr + ln /\ curr + ln <= ArrayLen(LogicalFileContent)
    BY <1>0, <1>1, <1>8, <1>9, TL!SMTT("r5")
  <2> QED BY <2>1, <1>1, <1>9, BrafSlice, TL!Zenon
<1>12. \A j \in 0..(ln-1) : ArrayGet(LogicalFileContent, curr + j) = ArrayGet(buff, (curr - lo) + j)
  <2> SUFFICES ASSUME NEW j \in 0..(ln-1)
               PROVE  ArrayGet(LogicalFileContent, curr + j) = ArrayGet(buff, (curr - lo) + j)
    BY TL!Zenon
  <2>1. curr + j \in 0..(length-1) /\ lo <= curr + j /\ curr + j < lo + BuffSz
        /\ (curr + j) - lo = (curr - lo) + j
    BY <1>0, <1>1, <1>2, <1>8, TL!SMTT("r10")
  <2>2. BrafLAt(lo, buff, file_content, curr + j) = ArrayGet(buff, (curr - lo) + j)
    BY <2>1, TL!SMTT("r10") DEF BrafLAt
  <2> QED BY <2>1, <2>2, <1>9, TL!SMTT("r10")
<1>13. data = ArraySlice(LogicalFileContent, curr, curr + ln)
  <2>1. ArrayLen(ArraySlice(LogicalFileContent, curr, curr + ln)) = ln
    BY <1>11, <1>1, <1>0, TL!SMTT("r5")
  <2>2. \A j \in 0..(ArrayLen(data)-1) :
           ArrayGet(data, j) = ArrayGet(ArraySlice(LogicalFileContent, curr, curr + ln), j)
    BY <1>0, <1>8, <1>11, <1>12, <1>1, TL!SMTT("r10")
  <2> QED BY <1>0, <1>11, <2>1, <2>2, BrafArrExt, TL!Zenon
<1>14. LogicalFileContent' = LogicalFileContent
  BY <1>2, BrafSameLFC, TL!SMTT("r30")
<1> QED BY <1>0, <1>8, <1>10, <1>13, <1>14, BrafRAFRead, TL!Zenon

LEMMA BrafRefWriteAtMost ==
  ASSUME BrafInv, NEW ln \in 1..MaxOffset, NEW data \in Array(SymbolOrArbitrary, ln),
         WriteAtMost(data)
  PROVE  \E written \in 1..ln : RAF!Write(ArraySlice(data, 0, written))
<1>0. /\ BuffSz \in Nat /\ BuffSz >= 1 /\ MaxOffset \in Nat
      /\ ArbitrarySymbol \in SymbolOrArbitrary
      /\ ArrayLen(data) = ln /\ ln \in Nat /\ ln >= 1
      /\ data \in ArrayOfAnyLength(SymbolOrArbitrary)
  BY BrafConsts, BrafArrFixed, TL!SMTT("r5")
<1>1. /\ length \in Nat /\ length <= MaxOffset
      /\ curr \in Nat /\ lo \in Nat
      /\ buff \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(buff) = BuffSz
      /\ file_content \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(file_content) \in Nat
  BY BrafTF, BrafInvFacts, TL!SMTT("r30")
<1>2. lo <= curr /\ curr < lo + BuffSz
  BY TL!Zenon DEF WriteAtMost, Inv2
<1>3. PICK k \in Nat : k = Min(ArrayLen(data), lo + BuffSz - curr)
  BY <1>0, <1>1, <1>2, TL!SMTT("r5") DEF Min
<1>4. /\ 1 <= k /\ k <= ln /\ k <= lo + BuffSz - curr
      /\ curr - lo \in Nat /\ (curr - lo) + k <= ArrayLen(buff) /\ k <= ArrayLen(data)
      /\ 0 \in Nat /\ 0 <= k
  BY <1>0, <1>1, <1>2, <1>3, TL!SMTT("r10") DEF Min
<1>5. /\ curr + k <= MaxOffset
      /\ buff' = ArrayConcat(ArrayConcat(ArraySlice(buff, 0, curr - lo),
                                         ArraySlice(data, 0, k)),
                             ArraySlice(buff, (curr - lo) + k, ArrayLen(buff)))
      /\ curr' = curr + k /\ length' = Max(length, curr + k)
      /\ lo' = lo /\ file_content' = file_content
  BY <1>3, TL!Zenon DEF WriteAtMost
<1>6. \A i \in 0..(BuffSz-1) :
         ArrayGet(buff', i) = IF i < curr - lo THEN ArrayGet(buff, i)
                              ELSE IF i < (curr - lo) + k THEN ArrayGet(data, i - (curr - lo))
                              ELSE ArrayGet(buff, i)
  <2>1. buff' = BrafSpliceOp(buff, data, curr - lo, k)
    BY <1>5, TL!Zenon DEF BrafSpliceOp
  <2>2. \A i \in 0..(ArrayLen(buff)-1) :
           ArrayGet(BrafSpliceOp(buff, data, curr - lo, k), i) =
             IF i < curr - lo THEN ArrayGet(buff, i)
             ELSE IF i < (curr - lo) + k THEN ArrayGet(data, i - (curr - lo))
             ELSE ArrayGet(buff, i)
    BY <1>0, <1>1, <1>4, BrafSplice, TL!SMTT("r20")
  <2> QED BY <2>1, <2>2, <1>1, TL!Zenon
<1>7. BrafInv'
  BY BrafStepWriteAtMost, TL!SMTT("r30")
<1>8. /\ LogicalFileContent \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent) = length
      /\ \A i \in 0..(length-1) :
            ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
  BY BrafLFCNow, TL!SMTT("r30")
<1>9. /\ LogicalFileContent' \in ArrayOfAnyLength(SymbolOrArbitrary)
      /\ ArrayLen(LogicalFileContent') = length'
      /\ \A i \in 0..(length'-1) :
            ArrayGet(LogicalFileContent', i) = BrafLAt(lo, buff', file_content, i)
  BY <1>5, <1>7, BrafLFCNext, TL!Zenon
<1> DEFINE d == ArraySlice(data, 0, k)
<1>10. /\ d \in ArrayOfAnyLength(SymbolOrArbitrary)
       /\ ArrayLen(d) = k
       /\ \A j \in 0..(k-1) : ArrayGet(d, j) = ArrayGet(data, j)
  <2>1. /\ d \in ArrayOfAnyLength(SymbolOrArbitrary)
        /\ ArrayLen(d) = k - 0
        /\ \A j \in 0..(k - 0 - 1) : ArrayGet(d, j) = ArrayGet(data, 0 + j)
    BY <1>0, <1>4, BrafSlice, TL!Zenon
  <2> QED BY <2>1, TL!SMTT("r10")
<1>11. /\ WriteToFile(LogicalFileContent, curr, d) \in ArrayOfAnyLength(SymbolOrArbitrary)
       /\ ArrayLen(WriteToFile(LogicalFileContent, curr, d)) = Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d))
       /\ \A i \in 0..(Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d))-1) :
             ArrayGet(WriteToFile(LogicalFileContent, curr, d), i) = BrafWAt(LogicalFileContent, curr, d, i)
  BY <1>1, <1>8, <1>10, BrafWrite, TL!Zenon
<1>12. Max(ArrayLen(LogicalFileContent), curr + ArrayLen(d)) = length'
  BY <1>5, <1>8, <1>10, TL!Zenon
<1>13. /\ ArrayLen(file_content) <= length
       /\ \A j \in 0..(BuffSz-1) : lo + j >= length => ArrayGet(buff, j) = ArbitrarySymbol
  BY BrafInvFacts, TL!SMTT("r30")
<1>14. \A i \in 0..(length'-1) :
          BrafLAt(lo, buff', file_content, i) = BrafWAt(LogicalFileContent, curr, d, i)
  <2> SUFFICES ASSUME NEW i \in 0..(length'-1)
               PROVE  BrafLAt(lo, buff', file_content, i) = BrafWAt(LogicalFileContent, curr, d, i)
    BY TL!Zenon
  <2>0. i \in Nat /\ i < length' /\ (i < length \/ i < curr + k)
    BY <1>0, <1>1, <1>4, <1>5, TL!SMTT("r10") DEF Max
  <2>1. CASE i < curr
    <3>1. BrafWAt(LogicalFileContent, curr, d, i) =
            IF i < length THEN ArrayGet(LogicalFileContent, i) ELSE ArbitrarySymbol
      BY <2>1, <1>8, TL!SMTT("r10") DEF BrafWAt
    <3>2. CASE lo <= i
      <4>1. i - lo \in 0..(BuffSz-1) /\ i - lo < curr - lo /\ lo + (i - lo) = i
        BY <2>0, <2>1, <3>2, <1>0, <1>1, <1>2, TL!SMTT("r5")
      <4>2. BrafLAt(lo, buff', file_content, i) = ArrayGet(buff, i - lo)
        BY <1>0, <1>1, <4>1, <3>2, <2>1, <1>2, <1>6, TL!SMTT("r10") DEF BrafLAt
      <4>3. i < length => ArrayGet(LogicalFileContent, i) = ArrayGet(buff, i - lo)
        BY <1>0, <1>1, <4>1, <3>2, <2>1, <2>0, <1>2, <1>8, TL!SMTT("r10") DEF BrafLAt
      <4>4. ~(i < length) => ArrayGet(buff, i - lo) = ArbitrarySymbol
        BY <1>0, <1>1, <4>1, <1>13, TL!SMTT("r10")
      <4> QED BY <3>1, <4>2, <4>3, <4>4, TL!SMTT("r5")
    <3>3. CASE ~(lo <= i)
      <4>1. BrafLAt(lo, buff', file_content, i) = BrafDisk(file_content, i)
        BY <3>3, TL!SMTT("r5") DEF BrafLAt
      <4>2. i < length => ArrayGet(LogicalFileContent, i) = BrafDisk(file_content, i)
        BY <1>0, <1>1, <3>3, <2>0, <1>8, TL!SMTT("r10") DEF BrafLAt
      <4>3. ~(i < length) => BrafDisk(file_content, i) = ArbitrarySymbol
        BY <1>13, <1>1, TL!SMTT("r10") DEF BrafDisk
      <4> QED BY <3>1, <4>1, <4>2, <4>3, TL!SMTT("r5")
    <3> QED BY <3>2, <3>3, TL!SMTT("r30")
  <2>2. CASE curr <= i /\ i < curr + k
    <3>1. /\ i - curr \in 0..(k-1)
          /\ i - lo \in 0..(BuffSz-1)
          /\ ~(i - lo < curr - lo) /\ i - lo < (curr - lo) + k
          /\ (i - lo) - (curr - lo) = i - curr
          /\ lo <= i /\ i < lo + BuffSz
      BY <2>2, <1>0, <1>1, <1>2, <1>4, TL!SMTT("r10")
    <3>2. BrafWAt(LogicalFileContent, curr, d, i) = ArrayGet(data, i - curr)
      BY <1>0, <1>1, <2>2, <3>1, <1>10, TL!SMTT("r10") DEF BrafWAt
    <3>3. BrafLAt(lo, buff', file_content, i) = ArrayGet(data, i - curr)
      <4>1. ArrayGet(buff', i - lo) = ArrayGet(data, i - curr)
        BY <3>1, <1>6, TL!SMTT("r10")
      <4> QED BY <3>1, <4>1, TL!SMTT("r5") DEF BrafLAt
    <3> QED BY <3>2, <3>3, TL!Zenon
  <2>3. CASE curr + k <= i
    <3>1. i < length /\ ~(i < curr) /\ ~(i < curr + k)
      BY <2>0, <2>3, <1>1, <1>4, TL!SMTT("r5")
    <3>2. BrafWAt(LogicalFileContent, curr, d, i) = ArrayGet(LogicalFileContent, i)
      BY <3>1, <1>10, TL!SMTT("r10") DEF BrafWAt
    <3>3. ArrayGet(LogicalFileContent, i) = BrafLAt(lo, buff, file_content, i)
      BY <1>0, <1>1, <3>1, <2>0, <1>8, TL!SMTT("r10")
    <3>4. BrafLAt(lo, buff', file_content, i) = BrafLAt(lo, buff, file_content, i)
      <4>1. CASE lo <= i /\ i < lo + BuffSz
        <5>1. i - lo \in 0..(BuffSz-1) /\ ~(i - lo < curr - lo) /\ ~(i - lo < (curr - lo) + k)
          BY <4>1, <2>3, <1>0, <1>1, <1>2, <1>4, <2>0, TL!SMTT("r5")
        <5>2. ArrayGet(buff', i - lo) = ArrayGet(buff, i - lo)
          BY <5>1, <1>6, TL!SMTT("r10")
        <5> QED BY <4>1, <5>2, TL!SMTT("r5") DEF BrafLAt
      <4>2. CASE ~(lo <= i /\ i < lo + BuffSz)
        BY <4>2, TL!SMTT("r5") DEF BrafLAt
      <4> QED BY <4>1, <4>2, TL!SMTT("r30")
    <3> QED BY <3>2, <3>3, <3>4, TL!Zenon
  <2> QED BY <2>0, <2>1, <2>2, <2>3, <1>1, <1>4, TL!SMTT("r5")
<1>15. LogicalFileContent' = WriteToFile(LogicalFileContent, curr, d)
  <2>1. \A i \in 0..(ArrayLen(LogicalFileContent')-1) :
           ArrayGet(LogicalFileContent', i) = ArrayGet(WriteToFile(LogicalFileContent, curr, d), i)
    BY <1>9, <1>11, <1>12, <1>14, TL!SMTT("r10")
  <2> QED BY <2>1, <1>9, <1>11, <1>12, BrafArrExt, TL!Zenon
<1>16. RAF!Write(d)
  <2>1. curr + ArrayLen(d) <= MaxOffset /\ curr' = curr + ArrayLen(d)
    BY <1>5, <1>10, TL!Zenon
  <2> QED BY <2>1, <1>15, BrafRAFWrite, TL!Zenon
<1>17. k \in 1..ln
  BY <1>4, TL!SMTT("r5")
<1> QED BY <1>16, <1>17, TL!Zenon
\* END AGENT HELPERS

THEOREM Thm_TypeOK == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_TypeOK.tla
<1>1. BrafInv => TypeOK
  BY BrafInvTypeOK, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_TypeOK.tla

THEOREM Thm_Inv1 == Spec => []Inv1
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv1.tla
<1>1. BrafInv => Inv1
  BY BrafInvInv1, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv1.tla

THEOREM Thm_Inv3 == Spec => []Inv3
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv3.tla
<1>1. BrafInv => Inv3
  BY BrafInvInv3, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv3.tla

THEOREM Thm_Inv4 == Spec => []Inv4
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv4.tla
<1>1. BrafInv => Inv4
  BY BrafInvInv4, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv4.tla

THEOREM Thm_Inv5 == Spec => []Inv5
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv5.tla
<1>1. BrafInv => Inv5
  BY BrafInvInv5, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv5.tla

THEOREM Thm_Safety == Spec => Safety
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Safety.tla
<1>1. Init => RAF!Init
  <2> SUFFICES ASSUME Init PROVE RAF!Init
    BY TL!SMTT("r30")
  <2>1. BrafInv
    BY BrafInit, TL!SMTT("r30")
  <2>2. ~dirty /\ curr = 0 /\ file_content = EmptyArray
    BY TL!Zenon DEF Init
  <2>3. LogicalFileContent = file_content
    BY <2>1, <2>2, BrafCleanNow, TL!SMTT("r30")
  <2> QED BY <2>2, <2>3, BrafRAFInit, TL!Zenon
<1>2. BrafInv /\ [Next]_vars => [RAF!Next]_RAF!vars
  <2> SUFFICES ASSUME BrafInv, [Next]_vars PROVE [RAF!Next]_RAF!vars
    BY TL!SMTT("r30")
  <2>1. CASE FlushBuffer
    <3>1. LogicalFileContent' = LogicalFileContent /\ curr' = curr
      BY <2>1, BrafRefFlush, TL!SMTT("r30")
    <3> QED BY <3>1, TL!Zenon DEF RAF!vars
  <2>2. CASE \E offset \in Offset : Seek(offset) \/ SetLength(offset)
    <3> PICK offset \in Offset : Seek(offset) \/ SetLength(offset)
      BY <2>2, TL!SMTT("r30")
    <3>1. RAF!Seek(offset) \/ RAF!SetLength(offset)
      BY BrafRefSeek, BrafRefSetLength, TL!Zenon
    <3> QED BY <3>1, BrafRAFNext, TL!Zenon
  <2>3. CASE \E symbol \in SymbolOrArbitrary : Read1(symbol) \/ Write1(symbol)
    <3> PICK symbol \in SymbolOrArbitrary : Read1(symbol) \/ Write1(symbol)
      BY <2>3, TL!SMTT("r30")
    <3>1. 1 \in 1..MaxOffset
      <4>1. /\ curr \in Nat /\ length \in Nat /\ length <= MaxOffset
        BY BrafTF, BrafInvFacts, TL!SMTT("r30")
      <4>2. curr < length \/ curr + 1 <= MaxOffset
        BY TL!Zenon DEF Read1, Write1
      <4> QED BY <4>1, <4>2, BrafConsts, TL!SMTT("r5")
    <3>2. SeqToArray(<<symbol>>) \in Array(SymbolOrArbitrary, 1)
      BY BrafSingleton, TL!SMTT("r30")
    <3>3. RAF!Write(SeqToArray(<<symbol>>)) \/ RAF!Read(SeqToArray(<<symbol>>))
      BY BrafRefRead1, BrafRefWrite1, TL!Zenon
    <3> QED BY <3>1, <3>2, <3>3, BrafRAFNext, TL!Zenon
  <2>4. CASE \E len \in 1..MaxOffset : \E data \in Array(SymbolOrArbitrary, len) :
                WriteAtMost(data) \/ Read(data)
    <3> PICK len \in 1..MaxOffset : \E data \in Array(SymbolOrArbitrary, len) :
                WriteAtMost(data) \/ Read(data)
      BY <2>4, TL!SMTT("r30")
    <3> PICK data \in Array(SymbolOrArbitrary, len) : WriteAtMost(data) \/ Read(data)
      BY TL!SMTT("r30")
    <3>1. CASE Read(data)
      <4>1. RAF!Read(data)
        BY <3>1, BrafRefRead, TL!SMTT("r30")
      <4> QED BY <4>1, BrafRAFNext, TL!Zenon
    <3>2. CASE WriteAtMost(data)
      <4> PICK written \in 1..len : RAF!Write(ArraySlice(data, 0, written))
        BY <3>2, BrafRefWriteAtMost, TL!SMTT("r30")
      <4>1. written \in 1..MaxOffset /\ written \in Nat /\ 0 \in Nat /\ 0 <= written
        BY BrafConsts, TL!SMTT("r5")
      <4>2. /\ data \in ArrayOfAnyLength(SymbolOrArbitrary) /\ ArrayLen(data) = len
            /\ written <= ArrayLen(data)
        BY BrafArrFixed, BrafConsts, TL!SMTT("r5")
      <4>3. /\ ArraySlice(data, 0, written) \in ArrayOfAnyLength(SymbolOrArbitrary)
            /\ ArrayLen(ArraySlice(data, 0, written)) = written - 0
        BY <4>1, <4>2, BrafSlice, TL!Zenon
      <4>4. ArraySlice(data, 0, written) \in Array(SymbolOrArbitrary, written)
        <5>1. ArraySlice(data, 0, written) \in Array(SymbolOrArbitrary, ArrayLen(ArraySlice(data, 0, written)))
          BY <4>3, BrafArrToFixed, TL!Zenon
        <5>2. ArrayLen(ArraySlice(data, 0, written)) = written
          BY <4>1, <4>3, TL!SMTT("r5")
        <5> QED BY <5>1, <5>2, TL!Zenon
      <4> QED BY <4>1, <4>4, BrafRAFNext, TL!Zenon
    <3> QED BY <3>1, <3>2, TL!SMTT("r30")
  <2>5. CASE UNCHANGED vars
    <3>1. /\ length' = length /\ lo' = lo /\ buff' = buff /\ file_content' = file_content
          /\ curr' = curr
      BY <2>5, TL!Zenon DEF vars
    <3>2. LogicalFileContent' = LogicalFileContent
      BY <3>1, BrafSameLFC, TL!SMTT("r30")
    <3> QED BY <3>1, <3>2, TL!Zenon DEF RAF!vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, TL!Zenon DEF Next
<1> QED BY <1>1, <1>2, BrafInvariant, TL!PTL DEF Safety, RAF!Spec, Spec
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Safety.tla

THEOREM Thm_FlushBufferCorrect == Spec => FlushBufferCorrect
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_FlushBufferCorrect.tla
<1>1. BrafInv => (FlushBuffer => UNCHANGED RAF!vars)
  <2> SUFFICES ASSUME BrafInv, FlushBuffer PROVE UNCHANGED RAF!vars
    BY TL!SMTT("r30")
  <2>1. LogicalFileContent' = LogicalFileContent /\ curr' = curr
    BY BrafRefFlush, TL!SMTT("r30")
  <2> QED BY <2>1, TL!Zenon DEF RAF!vars
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF FlushBufferCorrect
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_FlushBufferCorrect.tla

THEOREM Thm_SeekCorrect == Spec => SeekCorrect
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_SeekCorrect.tla
<1>1. BrafInv => \A offset \in Offset: Seek(offset) => RAF!Seek(offset)
  BY BrafRefSeek, TL!Zenon
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF SeekCorrect
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_SeekCorrect.tla

THEOREM Thm_SeekEstablishesInv2 == Spec => SeekEstablishesInv2
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_SeekEstablishesInv2.tla
<1>1. BrafInv => \A offset \in Offset: Seek(offset) => Inv2'
  <2> SUFFICES ASSUME BrafInv, NEW offset \in Offset, Seek(offset) PROVE Inv2'
    BY TL!SMTT("r30")
  <2>1. TypeOK
    BY BrafInvFacts, TL!SMTT("r30")
  <2> QED BY <2>1, BrafSeekInv2, TL!SMTT("r30")
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF SeekEstablishesInv2
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_SeekEstablishesInv2.tla

THEOREM Thm_Write1Correct == Spec => Write1Correct
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Write1Correct.tla
<1>1. BrafInv => \A symbol \in SymbolOrArbitrary: Write1(symbol) => RAF!Write(SeqToArray(<<symbol>>))
  BY BrafRefWrite1, TL!Zenon
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF Write1Correct
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Write1Correct.tla

THEOREM Thm_Read1Correct == Spec => Read1Correct
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Read1Correct.tla
<1>1. BrafInv => \A symbol \in SymbolOrArbitrary: Read1(symbol) => RAF!Read(SeqToArray(<<symbol>>))
  BY BrafRefRead1, TL!Zenon
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF Read1Correct
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Read1Correct.tla

THEOREM Thm_WriteAtMostCorrect == Spec => WriteAtMostCorrect
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_WriteAtMostCorrect.tla
<1>1. BrafInv => \A len \in 1..MaxOffset: \A data \in Array(SymbolOrArbitrary, len):
                   WriteAtMost(data) => \E written \in 1..len: RAF!Write(ArraySlice(data, 0, written))
  BY BrafRefWriteAtMost, TL!Zenon
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF WriteAtMostCorrect
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_WriteAtMostCorrect.tla

THEOREM Thm_ReadCorrect == Spec => ReadCorrect
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_ReadCorrect.tla
<1>1. BrafInv => \A len \in 1..MaxOffset: \A data \in Array(SymbolOrArbitrary, len):
                   Read(data) => RAF!Read(data)
  BY BrafRefRead, TL!Zenon
<1> QED BY <1>1, BrafInvariant, TL!PTL DEF ReadCorrect
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_ReadCorrect.tla

THEOREM Thm_Inv2CanAlwaysBeRestored == Spec => Inv2CanAlwaysBeRestored
\* BEGIN AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv2CanAlwaysBeRestored.tla
<1>1. dirty => ENABLED FlushBuffer
  BY TL!ExpandENABLED, TL!Zenon
     DEF FlushBuffer, WriteToFile, MkArray, ArraySlice, ArrayLen, ArrayGet, Max, Min
<1>2. FlushBuffer => ~dirty'
  BY TL!Zenon DEF FlushBuffer
<1>3. ~dirty => ENABLED Seek(curr)
  BY TL!ExpandENABLED, TL!Zenon DEF Seek, FillBuffer, MkArray, ArrayGet, ArrayLen, Min
<1>4. BrafInv => (Seek(curr) => Inv2')
  <2> SUFFICES ASSUME BrafInv, Seek(curr) PROVE Inv2'
    BY TL!SMTT("r30")
  <2>1. TypeOK
    BY BrafInvFacts, TL!SMTT("r30")
  <2>2. curr \in Offset
    BY <2>1, TL!Zenon DEF TypeOK
  <2> QED BY <2>1, <2>2, BrafSeekInv2, TL!SMTT("r30")
<1> QED BY <1>1, <1>2, <1>3, <1>4, BrafInvariant, TL!PTL
        DEF Inv2CanAlwaysBeRestored, FlushBufferPossibleWhenDirty, FlushBufferMakesProgress,
            SeekCurrPossibleWhenNotDirty, SeekCurrRestoresInv2
\* END AGENT PROOF tlaplus_examples_braf/BufferedRandomAccessFile_Thm_Inv2CanAlwaysBeRestored.tla
====
