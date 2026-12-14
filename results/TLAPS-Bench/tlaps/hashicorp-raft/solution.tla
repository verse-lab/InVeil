---- MODULE HashicorpRaft ----
EXTENDS HashicorpRaftDefs

\* BEGIN AGENT HELPERS
LEMMA HRDomSendAll ==
  ASSUME NEW B, NEW S
  PROVE  DOMAIN (B (+) SetToBag(S)) = DOMAIN B \cup S
BY SMTT("r10") DEF SetToBag, \oplus

LEMMA HRDomDiscard ==
  ASSUME NEW B, NEW S
  PROVE  DOMAIN (B (-) SetToBag(S)) \subseteq DOMAIN B
BY SMTT("r10") DEF SetToBag, \ominus

LEMMA HRSetMaxProp ==
  ASSUME NEW S \in SUBSET Nat, NEW n \in Nat, \A x \in S : x <= n, S # {}
  PROVE  /\ SetMax(S) \in S
         /\ \A y \in S : SetMax(S) >= y
<1> USE SMTT("r30")
<1>1. \E x \in S : \A y \in S : x >= y
  <2>1. PICK s0 \in S : TRUE
    OBVIOUS
  <2> DEFINE P(k) == n - k \in S
  <2>2. P(n - s0) /\ n - s0 \in Nat
    BY <2>1
  <2>3. \E m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
    <3> HIDE DEF P
    <3> QED BY <2>2, SmallestNatural, IsaM("blast")
  <2>4. PICK m \in Nat : P(m) /\ \A k \in 0..m-1 : ~P(k)
    BY <2>3
  <2> USE <2>4
  <2>5. \A y \in S : n - m >= y
    <3> TAKE y \in S
    <3>1. CASE y > n - m
      <4>1. n - y \in 0..m-1
        BY <3>1
      <4>2. P(n - y)
        BY <3>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1
  <2> QED BY <2>5
<1> QED BY <1>1 DEF SetMax

LEMMA HRConfigIdx ==
  ASSUME NEW T, NEW s \in Seq(T)
  PROVE  /\ LastConfigIndex(s) \in 0..Len(s)
         /\ PreviousConfigIndex(s) \in 0..Len(s)
         /\ PreviousConfigIndex(s) <= LastConfigIndex(s)
         /\ \A k \in 1..Len(s) : s[k].type = ConfigEntry => k <= LastConfigIndex(s)
         /\ \A k \in 1..Len(s) : (s[k].type = ConfigEntry /\ k # LastConfigIndex(s))
                                   => k <= PreviousConfigIndex(s)
         /\ LastConfigIndex(s) # 0 => s[LastConfigIndex(s)].type = ConfigEntry
         /\ LatestConfigIn(s, Len(s)) = ConfigAt(s, LastConfigIndex(s))
<1> USE SMTT("r30")
<1> DEFINE CI == ConfigIndices(s)
<1> DEFINE Older == CI \ {LastConfigIndex(s)}
<1>0. Len(s) \in Nat
  OBVIOUS
<1>1. CI \in SUBSET (1..Len(s)) /\ \A k \in 1..Len(s) : k \in CI <=> s[k].type = ConfigEntry
  BY DEF ConfigIndices
<1> USE <1>1
<1>2. CASE CI = {}
  BY <1>2, <1>0 DEF LastConfigIndex, PreviousConfigIndex, LatestConfigIn, ConfigIndices, Min, ConfigAt
<1>3. CASE CI # {}
  <2>1. SetMax(CI) \in CI /\ \A y \in CI : SetMax(CI) >= y
    BY <1>3, HRSetMaxProp
  <2>2. LastConfigIndex(s) = SetMax(CI)
    BY <1>3 DEF LastConfigIndex
  <2> USE <2>2
  <2>3. LatestConfigIn(s, Len(s)) = s[SetMax(CI)].config
    BY <1>3, <1>0 DEF LatestConfigIn, ConfigIndices, Min
  <2>4. ConfigAt(s, LastConfigIndex(s)) = s[SetMax(CI)].config
    BY <2>1 DEF ConfigAt
  <2>5. CASE Older = {}
    BY <2>5, <2>1, <2>3, <2>4 DEF PreviousConfigIndex
  <2>6. CASE Older # {}
    BY <2>6, HRSetMaxProp, <2>1, <2>3, <2>4 DEF PreviousConfigIndex
  <2> QED BY <2>5, <2>6
<1> QED BY <1>2, <1>3

LEMMA HRFirstNew ==
  ASSUME NEW L, NEW es, NEW p \in Nat, Len(es) \in Nat, Len(L) \in Nat
  PROVE  \E k \in 1..(Len(es) + 1) :
            /\ \A j \in 1..(k-1) :
                  /\ p + j <= Len(L)
                  /\ L[p + j].term = es[j].term
            /\ \/ k = Len(es) + 1
               \/ p + k > Len(L)
               \/ L[p + k].term /= es[k].term
<1> USE SMTT("r30")
<1> DEFINE Q(k) == /\ k \in 1..(Len(es) + 1)
                   /\ \/ k = Len(es) + 1
                      \/ p + k > Len(L)
                      \/ L[p + k].term /= es[k].term
<1>1. Q(Len(es) + 1) /\ Len(es) + 1 \in Nat
  OBVIOUS
<1>2. \E m \in Nat : Q(m) /\ \A k \in 0..m-1 : ~Q(k)
  <2> HIDE DEF Q
  <2> QED BY <1>1, SmallestNatural, IsaM("blast")
<1>3. PICK m \in Nat : Q(m) /\ \A k \in 0..m-1 : ~Q(k)
  BY <1>2
<1> USE <1>3
<1>4. \A j \in 1..(m-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
  <2> TAKE j \in 1..(m-1)
  <2>1. ~Q(j)
    OBVIOUS
  <2>2. j \in 1..(Len(es) + 1)
    OBVIOUS
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4

LEMMA HRCard2 ==
  ASSUME NEW x, NEW y
  PROVE  IsFiniteSet({x, y}) /\ Cardinality({x, y}) <= 2
<1> USE SMTT("r30")
<1>1. IsFiniteSet({x}) /\ Cardinality({x}) = 1
  BY FS_Singleton
<1>2. IsFiniteSet({x} \cup {y}) /\ Cardinality({x} \cup {y}) <= 2
  BY <1>1, FS_AddElement
<1>3. {x, y} = {x} \cup {y}
  OBVIOUS
<1> QED BY <1>2, <1>3

LEMMA HRCard3 ==
  ASSUME NEW x, NEW y, NEW z
  PROVE  IsFiniteSet({x, y, z}) /\ Cardinality({x, y, z}) <= 3
<1> USE SMTT("r30")
<1>1. IsFiniteSet({x, y}) /\ Cardinality({x, y}) <= 2
  BY HRCard2
<1>2. IsFiniteSet({x, y} \cup {z}) /\ Cardinality({x, y} \cup {z}) <= 3
  BY <1>1, FS_AddElement, FS_CardinalityType
<1>3. {x, y, z} = {x, y} \cup {z}
  OBVIOUS
<1> QED BY <1>2, <1>3

LEMMA HRRolesDistinct ==
  /\ Follower # Candidate
  /\ Follower # Leader
  /\ Candidate # Leader
<1> USE SMTT("r30")
<1>1. Follower # Candidate
  <2>1. SUFFICES ASSUME Follower = Candidate PROVE FALSE
    OBVIOUS
  <2>2. {Follower, Candidate, Leader} = {Follower, Leader}
    BY <2>1
  <2> QED BY <2>2, HRCard2, RoleDomain
<1>2. Follower # Leader
  <2>1. SUFFICES ASSUME Follower = Leader PROVE FALSE
    OBVIOUS
  <2>2. {Follower, Candidate, Leader} = {Follower, Candidate}
    BY <2>1
  <2> QED BY <2>2, HRCard2, RoleDomain
<1>3. Candidate # Leader
  <2>1. SUFFICES ASSUME Candidate = Leader PROVE FALSE
    OBVIOUS
  <2>2. {Follower, Candidate, Leader} = {Follower, Candidate}
    BY <2>1
  <2> QED BY <2>2, HRCard2, RoleDomain
<1> QED BY <1>1, <1>2, <1>3

LEMMA HRMsgTypesDistinct ==
  /\ RequestVoteRequest # RequestVoteResponse
  /\ RequestVoteRequest # AppendEntriesRequest
  /\ RequestVoteRequest # AppendEntriesResponse
  /\ RequestVoteResponse # AppendEntriesRequest
  /\ RequestVoteResponse # AppendEntriesResponse
  /\ AppendEntriesRequest # AppendEntriesResponse
<1> USE SMTT("r30")
<1> DEFINE a == RequestVoteRequest
<1> DEFINE b == RequestVoteResponse
<1> DEFINE c == AppendEntriesRequest
<1> DEFINE d == AppendEntriesResponse
<1>0. Cardinality({a, b, c, d}) = 4
  BY MessageDomain
<1> USE <1>0
<1>1. a # b
  <2>1. SUFFICES ASSUME a = b PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, c, d}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1>2. a # c
  <2>1. SUFFICES ASSUME a = c PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, b, d}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1>3. a # d
  <2>1. SUFFICES ASSUME a = d PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, b, c}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1>4. b # c
  <2>1. SUFFICES ASSUME b = c PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, b, d}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1>5. b # d
  <2>1. SUFFICES ASSUME b = d PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, b, c}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1>6. c # d
  <2>1. SUFFICES ASSUME c = d PROVE FALSE
    OBVIOUS
  <2>2. {a, b, c, d} = {a, b, c}
    BY <2>1
  <2> QED BY <2>2, HRCard3
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA HRDomReply ==
  ASSUME NEW B, NEW q, NEW r
  PROVE  DOMAIN ((B (-) SetToBag({q})) (+) SetToBag({r})) \subseteq DOMAIN B \cup {r}
BY SMTT("r30"), HRDomSendAll, HRDomDiscard

HREntry == [term : Nat, type : {ValueEntry, ConfigEntry}, config : SUBSET Server,
            value : Values \cup {Nil}]

HRCfgOf(L) == ConfigAt(L, LastConfigIndex(L))

LEMMA HRCfgType ==
  ASSUME NEW L \in Seq(HREntry)
  PROVE  HRCfgOf(L) \subseteq Server
<1> USE SMTT("r30")
<1>1. /\ LastConfigIndex(L) \in 0..Len(L)
  BY HRConfigIdx
<1>2. CASE LastConfigIndex(L) = 0
  BY <1>2 DEF HRCfgOf, ConfigAt
<1>3. CASE LastConfigIndex(L) # 0
  BY <1>1, <1>3, ElementOfSeq DEF HRCfgOf, ConfigAt, HREntry
<1> QED BY <1>2, <1>3

HRPre(a, b) == Len(a) <= Len(b) /\ \A j \in 1..Len(a) : a[j] = b[j]

LEMMA HRSubPre ==
  ASSUME NEW L \in Seq(HREntry), NEW K \in Nat, K <= Len(L)
  PROVE  /\ SubSeq(L, 1, K) \in Seq(HREntry)
         /\ Len(SubSeq(L, 1, K)) = K
         /\ \A j \in 1..K : SubSeq(L, 1, K)[j] = L[j]
         /\ HRPre(SubSeq(L, 1, K), L)
<1> USE SMTT("r30")
<1>0. Len(L) \in Nat
  BY LenProperties
<1> USE <1>0
<1>1. \A k \in 1..K : L[k] \in HREntry
  <2> TAKE k \in 1..K
  <2>1. k \in 1..Len(L)
    OBVIOUS
  <2> QED BY <2>1, ElementOfSeq
<1>2. 1 \in Int /\ K \in Int
  OBVIOUS
<1>3. /\ SubSeq(L, 1, K) \in Seq(HREntry)
      /\ Len(SubSeq(L, 1, K)) = IF 1 <= K THEN K - 1 + 1 ELSE 0
      /\ \A k \in 1..K - 1 + 1 : SubSeq(L, 1, K)[k] = L[1 + k - 1]
  BY <1>1, <1>2, SubSeqProperties
<1> USE <1>3
<1>4. Len(SubSeq(L, 1, K)) = K /\ \A j \in 1..K : SubSeq(L, 1, K)[j] = L[j]
  OBVIOUS
<1> QED BY <1>4 DEF HRPre

LEMMA HRMergeChar ==
  ASSUME NEW L \in Seq(HREntry), NEW p \in Nat, NEW es \in Seq(HREntry), p <= Len(L)
  PROVE  \/ /\ MergeEntries(L, p, es) = L
            /\ \A j \in 1..Len(es) : p + j <= Len(L) /\ L[p + j].term = es[j].term
         \/ \E k \in 1..Len(es) :
               /\ MergeEntries(L, p, es) \in Seq(HREntry)
               /\ Len(MergeEntries(L, p, es)) = p + Len(es)
               /\ \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
               /\ (p + k > Len(L) \/ L[p + k].term # es[k].term)
               /\ \A r \in 1..(p + k - 1) : MergeEntries(L, p, es)[r] = L[r]
               /\ \A j \in k..Len(es) : MergeEntries(L, p, es)[p + j] = es[j]
<1> USE SMTT("r30")
<1>0. Len(L) \in Nat /\ Len(es) \in Nat
  OBVIOUS
<1>1. CASE Len(es) = 0
  BY <1>1 DEF MergeEntries
<1>2. CASE Len(es) # 0
  <2> DEFINE Cond(k) == /\ \A j \in 1..(k-1) :
                              /\ p + j <= Len(L)
                              /\ L[p + j].term = es[j].term
                        /\ \/ k = Len(es) + 1
                           \/ p + k > Len(L)
                           \/ L[p + k].term /= es[k].term
  <2> DEFINE fN == CHOOSE k \in 1..(Len(es) + 1) : Cond(k)
  <2>1. \E k \in 1..(Len(es) + 1) : Cond(k)
    BY <1>0, HRFirstNew
  <2>2. fN \in 1..(Len(es) + 1) /\ Cond(fN)
    BY <2>1
  <2>3. MergeEntries(L, p, es) = IF fN = Len(es) + 1 THEN L
                                 ELSE SubSeq(L, 1, p + fN - 1) \o SubSeq(es, fN, Len(es))
    BY <1>2, ZenonT(60) DEF MergeEntries
  <2> HIDE DEF fN
  <2>4. /\ fN \in 1..(Len(es) + 1)
        /\ \A j \in 1..(fN-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
        /\ \/ fN = Len(es) + 1
           \/ p + fN > Len(L)
           \/ L[p + fN].term /= es[fN].term
    BY <2>2
  <2> HIDE DEF Cond
  <2>5. CASE fN = Len(es) + 1
    BY <2>3, <2>4, <2>5
  <2>6. CASE fN # Len(es) + 1
    <3>0. fN \in 1..Len(es)
      BY <2>4, <2>6
    <3>1. p + fN - 1 <= Len(L)
      <4>1. CASE fN = 1
        BY <4>1
      <4>2. CASE fN > 1
        BY <4>2, <3>0, <2>4
      <4> QED BY <4>1, <4>2, <3>0
    <3> DEFINE A == SubSeq(L, 1, p + fN - 1)
    <3> DEFINE B == SubSeq(es, fN, Len(es))
    <3>2. /\ A \in Seq(HREntry)
          /\ Len(A) = p + fN - 1
          /\ \A i \in 1..(p + fN - 1) : A[i] = L[i]
      BY <3>0, <3>1, HRSubPre
    <3>3. /\ B \in Seq(HREntry)
          /\ Len(B) = Len(es) - fN + 1
          /\ \A i \in 1..(Len(es) - fN + 1) : B[i] = es[fN + i - 1]
      <4>1. \A i \in fN..Len(es) : es[i] \in HREntry
        <5> TAKE i \in fN..Len(es)
        <5>1. i \in 1..Len(es)
          BY <3>0
        <5> QED BY <5>1, ElementOfSeq
      <4>2. fN \in Int /\ Len(es) \in Int
        BY <3>0
      <4>3. /\ B \in Seq(HREntry)
            /\ Len(B) = IF fN <= Len(es) THEN Len(es) - fN + 1 ELSE 0
            /\ \A i \in 1..Len(es) - fN + 1 : B[i] = es[fN + i - 1]
        BY <4>1, <4>2, SubSeqProperties, IsaT(120)
      <4> QED BY <4>3, <3>0
    <3> USE <3>3
    <3>4. /\ A \o B \in Seq(HREntry)
          /\ Len(A \o B) = Len(A) + Len(B)
          /\ \A i \in 1 .. Len(A) + Len(B) : (A \o B)[i] = IF i <= Len(A) THEN A[i] ELSE B[i - Len(A)]
      BY <3>2, ConcatProperties
    <3>5. MergeEntries(L, p, es) = A \o B
      BY <2>3, <2>6
    <3> HIDE DEF A, B
    <3>6. Len(A \o B) = p + Len(es)
      BY <3>4, <3>2, <3>0, <1>0
    <3>7. \A r \in 1..(p + fN - 1) : (A \o B)[r] = L[r]
      BY <3>4, <3>2, <3>0
    <3>8. \A j \in fN..Len(es) : (A \o B)[p + j] = es[j]
      <4> TAKE j \in fN..Len(es)
      <4>1. p + j \in 1 .. Len(A) + Len(B) /\ ~(p + j <= Len(A))
        BY <3>2, <3>0
      <4>0. j \in Nat /\ Len(A) \in Nat /\ Len(B) \in Nat
        BY <3>2, <3>0, <1>0
      <4> USE <4>0
      <4>2. (A \o B)[p + j] = B[p + j - Len(A)]
        BY <4>1, <3>4
      <4>3. p + j - Len(A) = j - fN + 1 /\ j - fN + 1 \in 1..(Len(es) - fN + 1)
        BY <3>2, <3>0
      <4> USE <4>3
      <4>4. B[j - fN + 1] = es[fN + (j - fN + 1) - 1]
        OBVIOUS
      <4>5. fN + (j - fN + 1) - 1 = j
        BY <3>0
      <4> QED BY <4>2, <4>4, <4>5
    <3>9. /\ \A j \in 1..(fN-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
          /\ (p + fN > Len(L) \/ L[p + fN].term # es[fN].term)
      BY <2>4, <2>6
    <3> QED BY <3>0, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9
  <2> QED BY <2>5, <2>6
<1> QED BY <1>1, <1>2

LEMMA HRMergeFacts ==
  ASSUME NEW L \in Seq(HREntry), NEW p \in Nat, NEW es \in Seq(HREntry), p <= Len(L)
  PROVE  /\ MergeEntries(L, p, es) \in Seq(HREntry)
         /\ p + Len(es) <= Len(MergeEntries(L, p, es))
         /\ \A r \in 1..p : MergeEntries(L, p, es)[r] = L[r]
         /\ \A j \in 1..Len(es) : MergeEntries(L, p, es)[p + j].term = es[j].term
         /\ \A r \in 1..Len(MergeEntries(L, p, es)) :
               \/ r <= Len(L) /\ MergeEntries(L, p, es)[r] = L[r]
               \/ \E j \in 1..Len(es) : r = p + j /\ MergeEntries(L, p, es)[r] = es[j]
         /\ \A r \in (p + Len(es) + 1)..Len(MergeEntries(L, p, es)) :
               r <= Len(L) /\ MergeEntries(L, p, es)[r] = L[r]
         /\ Len(MergeEntries(L, p, es)) = Len(L) \/ Len(MergeEntries(L, p, es)) = p + Len(es)
<1> USE SMTT("r30")
<1> DEFINE NL == MergeEntries(L, p, es)
<1>0. Len(L) \in Nat /\ Len(es) \in Nat
  OBVIOUS
<1>1. CASE /\ NL = L
           /\ \A j \in 1..Len(es) : p + j <= Len(L) /\ L[p + j].term = es[j].term
  <2>1. p + Len(es) <= Len(NL)
    <3>1. CASE Len(es) = 0
      BY <1>1, <3>1, <1>0
    <3>2. CASE Len(es) > 0
      BY <3>2, <1>0, <1>1
    <3> QED BY <3>1, <3>2, <1>0
  <2> QED BY <1>1, <2>1, <1>0
<1>2. CASE \E k \in 1..Len(es) :
               /\ NL \in Seq(HREntry)
               /\ Len(NL) = p + Len(es)
               /\ \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
               /\ (p + k > Len(L) \/ L[p + k].term # es[k].term)
               /\ \A r \in 1..(p + k - 1) : NL[r] = L[r]
               /\ \A j \in k..Len(es) : NL[p + j] = es[j]
  <2>1. PICK k \in 1..Len(es) :
               /\ NL \in Seq(HREntry)
               /\ Len(NL) = p + Len(es)
               /\ \A j \in 1..(k-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
               /\ (p + k > Len(L) \/ L[p + k].term # es[k].term)
               /\ \A r \in 1..(p + k - 1) : NL[r] = L[r]
               /\ \A j \in k..Len(es) : NL[p + j] = es[j]
    BY <1>2
  <2> USE <2>1
  <2>2. p + k - 1 <= Len(L)
    <3>1. CASE k = 1
      BY <3>1
    <3>2. CASE k > 1
      BY <3>2, <1>0
    <3> QED BY <3>1, <3>2, <1>0
  <2>3. \A r \in 1..p : NL[r] = L[r]
    BY <1>0
  <2>4. \A j \in 1..Len(es) : NL[p + j].term = es[j].term
    <3> TAKE j \in 1..Len(es)
    <3>1. CASE j < k
      BY <3>1, <1>0
    <3>2. CASE j >= k
      BY <3>2, <1>0
    <3> QED BY <3>1, <3>2, <1>0
  <2>5. \A r \in 1..Len(NL) : \/ r <= Len(L) /\ NL[r] = L[r]
                              \/ \E j \in 1..Len(es) : r = p + j /\ NL[r] = es[j]
    <3> TAKE r \in 1..Len(NL)
    <3>1. CASE r <= p + k - 1
      BY <3>1, <2>2, <1>0
    <3>2. CASE r > p + k - 1
      <4>1. r - p \in k..Len(es) /\ r - p \in 1..Len(es) /\ r = p + (r - p)
        BY <3>2, <1>0
      <4> USE <4>1
      <4>2. NL[p + (r - p)] = es[r - p]
        OBVIOUS
      <4> QED BY <4>2
    <3> QED BY <3>1, <3>2
  <2>6. \A r \in (p + Len(es) + 1)..Len(NL) : r <= Len(L) /\ NL[r] = L[r]
    BY <1>0
  <2> QED BY <2>3, <2>4, <2>5, <2>6
<1> QED BY ZenonT(20), <1>1, <1>2, HRMergeChar

HRHasK(L, M, k) == k <= Len(L) /\ \A j \in 1..k : L[j] = M[j]

LEMMA HRMergeAgree ==
  ASSUME NEW L \in Seq(HREntry), NEW p \in Nat, NEW es \in Seq(HREntry), p <= Len(L),
         NEW M, NEW k \in Nat, HRHasK(L, M, k),
         \A j \in 1..Len(es) : p + j <= k => es[j] = M[p + j]
  PROVE  HRHasK(MergeEntries(L, p, es), M, k)
<1> USE SMTT("r30")
<1> DEFINE NL == MergeEntries(L, p, es)
<1>0. Len(L) \in Nat /\ Len(es) \in Nat /\ k <= Len(L) /\ \A j \in 1..k : L[j] = M[j]
  BY DEF HRHasK
<1>1. CASE NL = L
  BY <1>1, <1>0 DEF HRHasK
<1>2. CASE \E kk \in 1..Len(es) :
               /\ NL \in Seq(HREntry)
               /\ Len(NL) = p + Len(es)
               /\ \A j \in 1..(kk-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
               /\ (p + kk > Len(L) \/ L[p + kk].term # es[kk].term)
               /\ \A r \in 1..(p + kk - 1) : NL[r] = L[r]
               /\ \A j \in kk..Len(es) : NL[p + j] = es[j]
  <2>1. PICK kk \in 1..Len(es) :
               /\ NL \in Seq(HREntry)
               /\ Len(NL) = p + Len(es)
               /\ \A j \in 1..(kk-1) : p + j <= Len(L) /\ L[p + j].term = es[j].term
               /\ (p + kk > Len(L) \/ L[p + kk].term # es[kk].term)
               /\ \A r \in 1..(p + kk - 1) : NL[r] = L[r]
               /\ \A j \in kk..Len(es) : NL[p + j] = es[j]
    BY <1>2
  <2> USE <2>1
  <2>2. p + kk > k
    <3> SUFFICES ASSUME p + kk <= k PROVE FALSE
      BY <1>0
    <3>1. p + kk \in 1..k /\ p + kk <= Len(L)
      BY <1>0
    <3> USE <3>1
    <3>2. L[p + kk] = M[p + kk] /\ es[kk] = M[p + kk]
      BY <1>0
    <3> QED BY <3>2
  <2> QED BY <2>2, <1>0 DEF HRHasK
<1> QED BY ZenonT(20), <1>1, <1>2, HRMergeChar

HRSubtypes == {"replicate", "heartbeat"}

HRMsgRVReq == [mtype : {RequestVoteRequest}, mterm : Nat, mlastLogTerm : Nat,
               mlastLogIndex : Nat, msource : Server, mdest : Server]

HRMsgRVResp == [mtype : {RequestVoteResponse}, mterm : Nat, mvoteGranted : BOOLEAN,
                msource : Server, mdest : Server]

HRMsgAEReq == [mtype : {AppendEntriesRequest}, msubtype : HRSubtypes, mterm : Nat,
               mprevLogIndex : Nat, mprevLogTerm : Nat, mentries : Seq(HREntry),
               mcommitIndex : Nat, msource : Server, mdest : Server]

HRMsgAEResp == [mtype : {AppendEntriesResponse}, msubtype : HRSubtypes, mterm : Nat,
                msuccess : BOOLEAN, mmatchIndex : Nat, msource : Server, mdest : Server]

HRMsg == HRMsgRVReq \cup HRMsgRVResp \cup HRMsgAEReq \cup HRMsgAEResp

HRPending == [candidate : Server, term : Nat]

HRTypeOK ==
  /\ currentTerm \in [Server -> Nat]
  /\ votedFor \in [Server -> Server \cup {Nil}]
  /\ log \in [Server -> Seq(HREntry)]
  /\ state \in [Server -> {Follower, Candidate, Leader}]
  /\ commitIndex \in [Server -> Nat]
  /\ nextIndex \in [Server -> [Server -> Nat \ {0}]]
  /\ matchIndex \in [Server -> [Server -> Nat]]
  /\ votesGranted \in [Server -> SUBSET Server]
  /\ DOMAIN messages \subseteq HRMsg
  /\ leaseContact \in [Server -> SUBSET Server]
  /\ diskBlocked \in [Server -> BOOLEAN]
  /\ latestConfig \in [Server -> SUBSET Server]
  /\ committedConfigIndex \in [Server -> Nat]
  /\ latestConfigIndex \in [Server -> Nat]
  /\ persistedTerm \in [Server -> Nat]
  /\ persistedVoteTerm \in [Server -> Nat]
  /\ persistedVotedFor \in [Server -> Server \cup {Nil}]
  /\ pendingVote \in [Server -> HRPending \cup {Nil}]

HRRec == [server : Server, term : Nat, entries : Seq(HREntry)]

HRLogs == {log[s] : s \in Server} \cup {e.entries : e \in electionHistory}
            \cup {c.entries : c \in commitHistory}

HRInvHist == electionHistory \subseteq HRRec /\ commitHistory \subseteq HRRec

LEMMA HRLogsType ==
  ASSUME HRTypeOK, HRInvHist
  PROVE  /\ \A L \in HRLogs : L \in Seq(HREntry)
         /\ \A e \in electionHistory : e \in HRRec
         /\ \A c \in commitHistory : c \in HRRec
BY SMTT("r30") DEF HRLogs, HRInvHist, HRRec, HRTypeOK

HRAE == {m \in DOMAIN messages : m.mtype = AppendEntriesRequest}

LEMMA HRAEType ==
  ASSUME HRTypeOK, NEW m \in HRAE
  PROVE  /\ m \in DOMAIN messages /\ m.mtype = AppendEntriesRequest
         /\ m.mentries \in Seq(HREntry) /\ m.mprevLogIndex \in Nat /\ m.mterm \in Nat
         /\ m.mcommitIndex \in Nat /\ m.msource \in Server /\ m.mdest \in Server
         /\ m.mprevLogTerm \in Nat /\ m.msubtype \in HRSubtypes
<1> USE SMTT("r30")
<1>1. m \in HRMsg /\ m.mtype = AppendEntriesRequest /\ m \in DOMAIN messages
  BY DEF HRAE, HRTypeOK
<1> USE <1>1
<1>2. m \in HRMsgAEReq
  BY HRMsgTypesDistinct DEF HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp
<1> QED BY <1>2 DEF HRMsgAEReq

HRInPE(n, x) ==
  \/ \E L \in HRLogs : n \in 1..Len(L) /\ L[n] = x
  \/ \E m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x

HRInvElectU == \A a, b \in electionHistory : a.term = b.term => a = b

HREPAt(L, n) ==
  \E e \in electionHistory :
     /\ e.term = L[n].term
     /\ Len(e.entries) < n
     /\ HRPre(e.entries, L)
     /\ \A j \in (Len(e.entries)+1)..n : L[j].term = L[n].term

HRInvEP == \A L \in HRLogs : \A n \in 1..Len(L) : HREPAt(L, n)

HRInvTU == \A n \in Nat : \A x, y : (HRInPE(n, x) /\ HRInPE(n, y) /\ x.term = y.term) => x = y

LEMMA HRLM ==
  ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTU, HRInvElectU,
         NEW L1 \in HRLogs, NEW L2 \in HRLogs, NEW n \in Nat, 1 <= n, n <= Len(L1), n <= Len(L2),
         L1[n].term = L2[n].term
  PROVE  \A j \in 1..n : L1[j] = L2[j]
<1> USE SMTT("r30")
<1>0. L1 \in Seq(HREntry) /\ L2 \in Seq(HREntry)
  BY HRLogsType
<1>1. HREPAt(L1, n) /\ HREPAt(L2, n)
  BY DEF HRInvEP
<1>2. PICK e1 \in electionHistory : /\ e1.term = L1[n].term
                                    /\ Len(e1.entries) < n
                                    /\ HRPre(e1.entries, L1)
                                    /\ \A j \in (Len(e1.entries)+1)..n : L1[j].term = L1[n].term
  BY <1>1 DEF HREPAt
<1> USE <1>2
<1>3. PICK e2 \in electionHistory : /\ e2.term = L2[n].term
                                    /\ Len(e2.entries) < n
                                    /\ HRPre(e2.entries, L2)
                                    /\ \A j \in (Len(e2.entries)+1)..n : L2[j].term = L2[n].term
  BY <1>1 DEF HREPAt
<1> USE <1>3
<1>4. e1 = e2
  BY DEF HRInvElectU
<1>5. e1.entries \in Seq(HREntry)
  BY HRLogsType DEF HRRec
<1> USE <1>5
<1> TAKE j \in 1..n
<1>6. CASE j <= Len(e1.entries)
  BY <1>6, <1>4 DEF HRPre
<1>7. CASE j > Len(e1.entries)
  BY <1>7, <1>4, <1>0 DEF HRInPE, HRInvTU
<1> QED BY <1>6, <1>7

HRAnchored(c) == Len(c.entries) > 0 /\ c.entries[Len(c.entries)].term = c.term

HRACH == {c \in commitHistory : HRAnchored(c)}

LEMMA HRAnchEP ==
  ASSUME HRTypeOK, HRInvHist, HRInvEP, NEW a \in HRACH
  PROVE  /\ a \in commitHistory /\ a \in HRRec /\ a.entries \in HRLogs
         /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term
         /\ \E e \in electionHistory :
               /\ e.term = a.term /\ Len(e.entries) < Len(a.entries)
               /\ HRPre(e.entries, a.entries)
               /\ \A j \in (Len(e.entries)+1)..Len(a.entries) : a.entries[j].term = a.term
<1> USE SMTT("r30")
<1>1. a \in commitHistory /\ HRAnchored(a)
  BY DEF HRACH
<1> USE <1>1
<1>2. a \in HRRec /\ a.entries \in HRLogs
  BY HRLogsType DEF HRLogs
<1> USE <1>2
<1>3. Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ Len(a.entries) \in Nat
  BY DEF HRAnchored, HRRec
<1> USE <1>3
<1>4. HREPAt(a.entries, Len(a.entries))
  BY DEF HRInvEP
<1> QED BY <1>4 DEF HREPAt

HRLastTerm(L) == IF Len(L) > 0 THEN L[Len(L)].term ELSE 0

LEMMA HRSeqTerms ==
  ASSUME NEW L \in Seq(HREntry)
  PROVE  /\ Len(L) \in Nat
         /\ \A j \in 1..Len(L) : L[j] \in HREntry /\ L[j].term \in Nat
         /\ HRLastTerm(L) \in Nat
         /\ Len(L) > 0 => HRLastTerm(L) = L[Len(L)].term
         /\ Len(L) = 0 => HRLastTerm(L) = 0
<1>1. Len(L) \in Nat /\ \A j \in 1..Len(L) : L[j] \in HREntry
  BY ElementOfSeq, LenProperties
<1> USE <1>1
<1>2. \A j \in 1..Len(L) : L[j].term \in Nat
  BY DEF HREntry
<1> QED BY SMTT("r30"), <1>2 DEF HRLastTerm

LEMMA HRPreHasK ==
  ASSUME NEW A \in Seq(HREntry), NEW L
  PROVE  HRPre(A, L) <=> HRHasK(L, A, Len(A))
BY SMTT("r30") DEF HRPre, HRHasK

HRAdj(C1, C2) == \E x \in Server : \/ x \notin C1 /\ C2 = C1 \cup {x}
                                   \/ x \in C1 /\ C2 = C1 \ {x}

HRVFSent(v, T, c) ==
  \/ \E m \in DOMAIN messages :
        /\ m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE
        /\ m.msource = v /\ m.mdest = c /\ m.mterm = T
  \/ state[c] # Follower /\ currentTerm[c] = T /\ v \in votesGranted[c]

HRVF(v, T, c) ==
  \/ HRVFSent(v, T, c)
  \/ pendingVote[v] # Nil /\ pendingVote[v] = [candidate |-> c, term |-> T]

HRLocked(v, T, c) ==
  /\ \/ currentTerm[v] > T
     \/ /\ currentTerm[v] = T /\ votedFor[v] = c
        /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
  /\ \A c2 \in Server : HRVF(v, T, c2) => c2 = c

HRElectOK(e) ==
     /\ \E Q \in SUBSET HRCfgOf(e.entries) :
           IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
     /\ e.term >= 1 /\ e.term <= currentTerm[e.server]
     /\ currentTerm[e.server] = e.term => state[e.server] # Candidate

HRInvElectQ == \A e \in electionHistory : HRElectOK(e)

HRImplTerm(e, T, k) == IF k <= Len(e.entries) THEN e.entries[k].term ELSE T

HRMsgRec(m, e) ==
  /\ e.server = m.msource /\ e.term = m.mterm
  /\ \A j \in 1..Len(m.mentries) :
       IF m.mprevLogIndex + j <= Len(e.entries)
       THEN m.mentries[j] = e.entries[m.mprevLogIndex + j]
       ELSE m.mentries[j].term = m.mterm
  /\ m.mprevLogTerm = IF m.mprevLogIndex = 0 THEN 0
                      ELSE HRImplTerm(e, m.mterm, m.mprevLogIndex)
  /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)
  /\ m.mcommitIndex > 0 =>
       \E a \in HRACH : /\ a.term <= m.mterm
                        /\ Len(a.entries) = m.mcommitIndex
                        /\ a.entries[m.mcommitIndex].term = HRImplTerm(e, m.mterm, m.mcommitIndex)

HRInvTermBnd ==
  /\ \A s \in Server : \A j \in 1..Len(log[s]) : log[s][j].term <= currentTerm[s]
  /\ \A s \in Server : state[s] = Candidate => \A j \in 1..Len(log[s]) : log[s][j].term < currentTerm[s]
  /\ \A e \in electionHistory : \A j \in 1..Len(e.entries) : e.entries[j].term < e.term
  /\ \A c \in commitHistory : \A j \in 1..Len(c.entries) : c.entries[j].term <= c.term

HRInvLC == \A a \in HRACH : \A e \in electionHistory : a.term < e.term => HRPre(a.entries, e.entries)

HRCfgEntryOK(x, p) ==
  \E a \in HRACH :
     /\ a.term = x.term
     /\ Len(a.entries) < p
     /\ HRAdj(HRCfgOf(a.entries), x.config)
     /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = x.term /\ Len(a.entries) < r /\ r < p)
                                => z.type # ConfigEntry

HRInvCfgE == \A n \in Nat : \A x : (HRInPE(n, x) /\ x.type = ConfigEntry) => HRCfgEntryOK(x, n)

HRBase == /\ HRTypeOK /\ HRInvHist /\ HRInvEP /\ HRInvTU /\ HRInvElectU /\ HRInvElectQ
          /\ HRInvLC /\ HRInvTermBnd /\ HRInvCfgE

LEMMA HRWinAgree ==
  ASSUME HRBase, NEW m \in HRAE, NEW e \in electionHistory, HRMsgRec(m, e),
         NEW M \in HRLogs, HRPre(e.entries, M),
         \A r \in (Len(e.entries)+1)..Len(M) : M[r].term = m.mterm
  PROVE  /\ \A j \in 1..Len(m.mentries) :
               m.mprevLogIndex + j <= Len(M) => m.mentries[j] = M[m.mprevLogIndex + j]
         /\ (m.mprevLogIndex >= 1 /\ m.mprevLogIndex <= Len(M)) => M[m.mprevLogIndex].term = m.mprevLogTerm
         /\ (m.mcommitIndex >= 1 /\ m.mcommitIndex <= Len(M)) =>
               M[m.mcommitIndex].term = HRImplTerm(e, m.mterm, m.mcommitIndex)
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. /\ M \in Seq(HREntry) /\ e \in HRRec
      /\ m.mentries \in Seq(HREntry) /\ m.mprevLogIndex \in Nat /\ m.mterm \in Nat
      /\ m.mcommitIndex \in Nat
  BY HRLogsType, HRAEType
<1> USE <1>0
<1>T. /\ e.entries \in Seq(HREntry)
      /\ Len(M) \in Nat /\ Len(e.entries) \in Nat /\ Len(m.mentries) \in Nat
  BY LenProperties DEF HRRec
<1> USE <1>T
<1>TU. \A n \in Nat : \A x, y : (HRInPE(n, x) /\ HRInPE(n, y) /\ x.term = y.term) => x = y
  BY DEF HRInvTU
<1>1. \A j \in 1..Len(m.mentries) :
         m.mprevLogIndex + j <= Len(M) => m.mentries[j] = M[m.mprevLogIndex + j]
  <2> TAKE j \in 1..Len(m.mentries)
  <2> HAVE m.mprevLogIndex + j <= Len(M)
  <2> DEFINE r == m.mprevLogIndex + j
  <2>1. CASE r <= Len(e.entries)
    BY <2>1 DEF HRMsgRec, HRPre, HRRec
  <2>2. CASE r > Len(e.entries)
    <3>1. m.mentries[j].term = m.mterm
      BY <2>2 DEF HRMsgRec
    <3>0. r \in (Len(e.entries)+1)..Len(M) /\ r \in Nat
      BY <2>2
    <3> USE <3>0
    <3>2. M[r].term = m.mterm
      OBVIOUS
    <3>3. HRInPE(r, m.mentries[j]) /\ HRInPE(r, M[r])
      BY DEF HRInPE
    <3> QED BY <3>1, <3>2, <3>3, <1>TU
  <2> QED BY <2>1, <2>2 DEF HRRec
<1>2. ASSUME NEW k \in Nat, k >= 1, k <= Len(M)
      PROVE  M[k].term = HRImplTerm(e, m.mterm, k)
  <2>1. CASE k <= Len(e.entries)
    BY <1>2, <2>1 DEF HRPre, HRImplTerm
  <2>2. CASE k > Len(e.entries)
    BY <1>2, <2>2 DEF HRImplTerm
  <2> QED BY <2>1, <2>2
<1>3. (m.mprevLogIndex >= 1 /\ m.mprevLogIndex <= Len(M)) => M[m.mprevLogIndex].term = m.mprevLogTerm
  BY <1>2 DEF HRMsgRec
<1> QED BY <1>1, <1>2, <1>3

LEMMA HRWinAnch ==
  ASSUME HRBase, NEW m \in HRAE, NEW e \in electionHistory, HRMsgRec(m, e),
         NEW a \in HRACH, a.term <= m.mterm
  PROVE  \A j \in 1..Len(m.mentries) :
            m.mprevLogIndex + j <= Len(a.entries) => m.mentries[j] = a.entries[m.mprevLogIndex + j]
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. /\ a \in HRRec /\ e \in HRRec /\ a.entries \in HRLogs /\ e.entries \in HRLogs
      /\ m.mentries \in Seq(HREntry) /\ m.mprevLogIndex \in Nat /\ m.mterm \in Nat
      /\ e.term = m.mterm
  BY HRLogsType, HRAEType, HRAnchEP DEF HRLogs, HRMsgRec
<1> USE <1>0
<1>1. CASE a.term = m.mterm
  <2>1. PICK ea \in electionHistory :
           /\ ea.term = a.term /\ Len(ea.entries) < Len(a.entries)
           /\ HRPre(ea.entries, a.entries)
           /\ \A j \in (Len(ea.entries)+1)..Len(a.entries) : a.entries[j].term = a.term
    BY HRAnchEP
  <2> USE <2>1
  <2>2. ea = e
    BY <1>1 DEF HRInvElectU
  <2> QED BY <2>2, <1>1, HRWinAgree
<1>2. CASE a.term < m.mterm
  <2>1. HRPre(a.entries, e.entries)
    BY <1>2 DEF HRInvLC
  <2>2. \A j \in 1..Len(m.mentries) :
           m.mprevLogIndex + j <= Len(e.entries) => m.mentries[j] = e.entries[m.mprevLogIndex + j]
    BY HRWinAgree DEF HRPre, HRRec
  <2> QED BY <2>1, <2>2 DEF HRPre, HRRec
<1> QED BY <1>1, <1>2 DEF HRRec

LEMMA HRMergeKeep ==
  ASSUME HRBase, NEW m \in HRAE, NEW e \in electionHistory, HRMsgRec(m, e),
         NEW L \in Seq(HREntry), m.mprevLogIndex <= Len(L),
         NEW a \in HRACH, a.term <= m.mterm, HRPre(a.entries, L)
  PROVE  HRPre(a.entries, MergeEntries(L, m.mprevLogIndex, m.mentries))
<1> USE DEF HRBase
<1>0. /\ a \in HRRec /\ a.entries \in Seq(HREntry)
      /\ m.mentries \in Seq(HREntry) /\ m.mprevLogIndex \in Nat
  BY HRLogsType, HRAEType, HRAnchEP DEF HRRec
<1> USE <1>0
<1>1. HRHasK(L, a.entries, Len(a.entries))
  BY HRPreHasK
<1>2. \A j \in 1..Len(m.mentries) :
         m.mprevLogIndex + j <= Len(a.entries) => m.mentries[j] = a.entries[m.mprevLogIndex + j]
  BY HRWinAnch
<1>3. HRHasK(MergeEntries(L, m.mprevLogIndex, m.mentries), a.entries, Len(a.entries))
  BY <1>1, <1>2, HRMergeAgree
<1> QED BY <1>3, HRPreHasK

LEMMA HRMsgBasic ==
  ASSUME HRTypeOK, NEW m \in DOMAIN messages
  PROVE  /\ m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat
         /\ m.mtype \in {RequestVoteRequest, RequestVoteResponse, AppendEntriesRequest, AppendEntriesResponse}
<1>1. m \in HRMsg
  BY DEF HRTypeOK
<1> QED BY SMTT("r30"), <1>1 DEF HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp

LEMMA HRHistType ==
  ASSUME HRTypeOK, HRInvHist
  PROVE  /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                       /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
         /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                     /\ c.entries \in Seq(HREntry)
         /\ HRACH \subseteq commitHistory
<1>1. \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                 /\ e.entries \in Seq(HREntry)
  BY DEF HRInvHist, HRRec
<1> USE <1>1
<1>2. \A e \in electionHistory : HRCfgOf(e.entries) \subseteq Server
  BY HRCfgType
<1>3. \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                               /\ c.entries \in Seq(HREntry)
  BY DEF HRInvHist, HRRec
<1>4. HRACH \subseteq commitHistory
  BY DEF HRACH
<1> QED BY <1>2, <1>3, <1>4

LEMMA HRMsgKinds ==
  ASSUME HRTypeOK, NEW m \in DOMAIN messages
  PROVE  /\ m.mtype = RequestVoteRequest => m \in HRMsgRVReq
         /\ m.mtype = RequestVoteResponse => m \in HRMsgRVResp
         /\ m.mtype = AppendEntriesRequest => m \in HRMsgAEReq
         /\ m.mtype = AppendEntriesResponse => m \in HRMsgAEResp
<1>1. m \in HRMsg
  BY DEF HRTypeOK
<1> QED BY SMTT("r30"), <1>1, HRMsgTypesDistinct DEF HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp

HRTermOK(s) ==
    /\ currentTerm[s] = persistedTerm[s]
    /\ persistedVoteTerm[s] <= currentTerm[s]
    /\ pendingVote[s] # Nil =>
         /\ pendingVote[s].term <= currentTerm[s]
         /\ persistedVoteTerm[s] < pendingVote[s].term
         /\ pendingVote[s].term = currentTerm[s] => votedFor[s] = pendingVote[s].candidate
         /\ pendingVote[s].term < currentTerm[s] => votedFor[s] = Nil
    /\ state[s] # Follower => votedFor[s] = s /\ pendingVote[s] = Nil /\ currentTerm[s] >= 1

HRInvTerm == \A s \in Server : HRTermOK(s)

HRMsgTermOK(m) ==
  /\ m.mterm <= currentTerm[m.msource] /\ m.msource # m.mdest
  /\ (m.mtype = RequestVoteRequest /\ state[m.msource] = Candidate /\ m.mterm = currentTerm[m.msource])
        => m.mlastLogTerm = HRLastTerm(log[m.msource]) /\ m.mlastLogIndex = Len(log[m.msource])
  /\ (m.mtype = AppendEntriesResponse /\ m.msuccess = TRUE)
        => \E e \in electionHistory : e.server = m.mdest /\ e.term = m.mterm

HRInvMsgTerm == \A m \in DOMAIN messages : HRMsgTermOK(m)

HRInvVote ==
  /\ \A v, c \in Server, T \in Nat : HRVFSent(v, T, c) =>
        /\ T <= currentTerm[c]
        /\ \/ currentTerm[v] > T
           \/ /\ currentTerm[v] = T /\ votedFor[v] = c
              /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = c
  /\ \A v \in Server : pendingVote[v] # Nil =>
        /\ pendingVote[v].candidate # v
        /\ pendingVote[v].term <= currentTerm[pendingVote[v].candidate]
  /\ \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1) /\ HRVF(v, T, c2) => c1 = c2

HRLdrA(s) == \E e \in electionHistory : e.server = s /\ e.term = currentTerm[s]

HRLdrB(s) == \A j \in Server : nextIndex[s][j] <= Len(log[s]) + 1 /\ matchIndex[s][j] <= Len(log[s])

HRLdrC(s) == \A m \in DOMAIN messages :
                (/\ m.mtype = AppendEntriesResponse /\ m.mdest = s /\ m.mterm = currentTerm[s]
                 /\ m.msuccess = TRUE) => m.mmatchIndex <= Len(log[s])

HRLdrD(s) == \A a \in HRACH : a.term = currentTerm[s] => Len(a.entries) <= commitIndex[s]

HRLdrE(s) == \A p \in 1..Len(log[s]) :
                (/\ log[s][p].type = ConfigEntry /\ log[s][p].term = currentTerm[s]
                 /\ p # latestConfigIndex[s]) => p <= commitIndex[s]

HRInvLeader ==
  \A s \in Server : state[s] = Leader => HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)

HRMsgOK(m) == \E e \in electionHistory : HRMsgRec(m, e)

HRInvMsgOK == \A m \in HRAE : HRMsgOK(m)

HRLRefOK(e) ==
     /\ HRPre(e.entries, log[e.server])
     /\ \A j \in (Len(e.entries)+1)..Len(log[e.server]) : log[e.server][j].term = e.term
     /\ \A n \in Nat : \A x : (HRInPE(n, x) /\ x.term = e.term) => n <= Len(log[e.server])
     /\ \A m \in HRAE : m.mterm = e.term => m.mprevLogIndex + Len(m.mentries) <= Len(log[e.server])

HRInvLRef == \A e \in electionHistory : currentTerm[e.server] = e.term => HRLRefOK(e)

HRInvCI ==
  \A s \in Server : commitIndex[s] > 0 =>
     \E a \in HRACH : /\ a.term <= currentTerm[s]
                      /\ Len(a.entries) = commitIndex[s]
                      /\ HRPre(a.entries, log[s])

HRInvCRec ==
  /\ \A c \in commitHistory : \E a \in HRACH : a.term <= c.term /\ a.entries = c.entries
  /\ \A c \in commitHistory : c.term <= currentTerm[c.server]

HRInvCEP == \A c \in commitHistory : HRPre(c.entries, log[c.server])

HRHolds(v, a) == currentTerm[v] >= a.term /\ HRPre(a.entries, log[v])

HRHolderOK(v, a) ==
  /\ HRHolds(v, a)
  /\ \A c \in Server :
        (state[c] = Candidate /\ currentTerm[c] > a.term /\ HRVF(v, currentTerm[c], c))
           => HRPre(a.entries, log[c])

HRCaseB(a, C) ==
  /\ HRAdj(HRCfgOf(a.entries), C)
  /\ \E a2 \in HRACH :
       /\ a2.term = a.term
       /\ HRPre(a2.entries, a.entries)
       /\ Len(a2.entries) < Len(a.entries)
       /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
       /\ \E p \in Nat :
            /\ Len(a.entries) < p
            /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                  /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                  /\ r = p => (z.type = ConfigEntry /\ z.config = C)
            /\ \A e \in electionHistory :
                  (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])

HRCommitCfgOK(a, C) == C = HRCfgOf(a.entries) \/ HRCaseB(a, C)

HRInvHolder ==
  \A a \in HRACH :
     \E Q \in SUBSET Server, C \in SUBSET Server :
        /\ Q \subseteq C /\ IsQuorum(Q, C)
        /\ HRCommitCfgOK(a, C)
        /\ \A v \in Q : HRHolderOK(v, a)

HRAcks(l, k) ==
  {v \in Server : matchIndex[l][v] >= k}
  \cup {v \in Server : \E m \in DOMAIN messages :
          /\ m.mtype = AppendEntriesResponse /\ m.msubtype = "replicate"
          /\ m.msuccess = TRUE /\ m.msource = v /\ m.mdest = l
          /\ m.mterm = currentTerm[l] /\ m.mmatchIndex >= k}

HRTermEntry(l, k) == state[l] = Leader /\ k \in 1..Len(log[l]) /\ log[l][k].term = currentTerm[l]

HRAckLog(l, k) ==
  \A v \in HRAcks(l, k) :
     /\ currentTerm[v] >= currentTerm[l]
     /\ \/ HRHasK(log[v], log[l], k)
        \/ \E e \in electionHistory :
              currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)

HRVoteLog(l, k) ==
  \A c \in Server : (state[c] = Candidate /\ currentTerm[c] > currentTerm[l]) =>
     \A v \in HRAcks(l, k) : HRVF(v, currentTerm[c], c) =>
        \/ HRHasK(log[c], log[l], k)
        \/ \E e \in electionHistory :
              currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k)

HRElecAck(l, k) ==
  \A e \in electionHistory : (e.term > currentTerm[l] /\ ~HRHasK(e.entries, log[l], k)) =>
     \/ \E e2 \in electionHistory :
           currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
     \/ \E Q \in SUBSET HRCfgOf(e.entries) :
           /\ IsQuorum(Q, HRCfgOf(e.entries))
           /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)

HRInvAck ==
  \A l \in Server : \A k \in 1..Len(log[l]) : HRTermEntry(l, k) =>
     HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)

HRInvCfgS ==
  \A s \in Server : /\ latestConfig[s] = HRCfgOf(log[s])
                   /\ latestConfigIndex[s] = LastConfigIndex(log[s])

HRInvCfgL ==
  \A s \in Server : state[s] = Leader /\ committedConfigIndex[s] = latestConfigIndex[s] =>
     \/ latestConfigIndex[s] <= commitIndex[s]
     \/ log[s][latestConfigIndex[s]].term < currentTerm[s]

HRInv ==
  /\ HRInvHist /\ HRInvTerm /\ HRInvMsgTerm /\ HRInvVote /\ HRInvElectQ /\ HRInvElectU
  /\ HRInvLeader /\ HRInvEP /\ HRInvMsgOK /\ HRInvTU /\ HRInvLRef /\ HRInvTermBnd
  /\ HRInvCI /\ HRInvCRec /\ HRInvLC /\ HRInvCEP /\ HRInvHolder /\ HRInvAck
  /\ HRInvCfgS /\ HRInvCfgE /\ HRInvCfgL

LEMMA HRMsgPeer ==
  ASSUME HRTypeOK, HRInv, NEW m \in DOMAIN messages
  PROVE  /\ m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat /\ m.msource # m.mdest
         /\ m.mterm <= currentTerm[m.msource]
         /\ currentTerm[m.mdest] \in Nat /\ persistedTerm[m.mdest] = currentTerm[m.mdest]
<1>1. HRMsgTermOK(m)
  BY DEF HRInv, HRInvMsgTerm
<1>2. m.msource \in Server /\ m.mdest \in Server /\ m.mterm \in Nat
  BY HRMsgBasic
<1> USE <1>2
<1>3. HRTermOK(m.mdest)
  BY DEF HRInv, HRInvTerm
<1> QED BY <1>1, <1>3 DEF HRMsgTermOK, HRTermOK, HRTypeOK

LEMMA HREPAgree ==
  ASSUME HRTypeOK, HRInvHist, NEW L1 \in Seq(HREntry), NEW L2 \in Seq(HREntry), NEW n \in Nat,
         1 <= n, n <= Len(L1), n <= Len(L2), \A j \in 1..n : L1[j] = L2[j], HREPAt(L1, n)
  PROVE  HREPAt(L2, n)
<1> USE SMTT("r30")
<1>1. PICK e \in electionHistory : /\ e.term = L1[n].term /\ Len(e.entries) < n
                                   /\ HRPre(e.entries, L1)
                                   /\ \A j \in (Len(e.entries)+1)..n : L1[j].term = L1[n].term
  BY DEF HREPAt
<1> USE <1>1
<1>2. e.entries \in Seq(HREntry)
  BY HRHistType
<1>3. Len(e.entries) \in Nat /\ Len(L1) \in Nat /\ Len(L2) \in Nat
  BY <1>2, LenProperties
<1> USE <1>3
<1>4. HRPre(e.entries, L2)
  BY DEF HRPre
<1>5. /\ e.term = L2[n].term
      /\ \A j \in (Len(e.entries)+1)..n : L2[j].term = L2[n].term
  OBVIOUS
<1> QED BY <1>4, <1>5 DEF HREPAt

HRWin(L, e, K) ==
  \A r \in 1..K : /\ r <= Len(e.entries) => L[r] = e.entries[r]
                  /\ r > Len(e.entries) => L[r].term = e.term

LEMMA HRWinLog ==
  ASSUME HRBase, NEW L \in HRLogs, NEW e \in electionHistory, NEW K \in Nat, 1 <= K, K <= Len(L),
         K <= Len(e.entries) => L[K].term = e.entries[K].term,
         K > Len(e.entries) => L[K].term = e.term
  PROVE  HRWin(L, e, K)
<1> USE SMTT("r30")
<1>0. /\ L \in Seq(HREntry) /\ Len(L) \in Nat
      /\ e.entries \in Seq(HREntry) /\ Len(e.entries) \in Nat /\ e.entries \in HRLogs
      /\ e.term \in Nat
  BY HRLogsType, HRHistType, LenProperties DEF HRBase, HRLogs
<1> USE <1>0
<1>1. CASE K <= Len(e.entries)
  BY <1>1, HRLM DEF HRBase, HRWin
<1>2. CASE ~(K <= Len(e.entries))
  <2>0. K \in 1..Len(L) /\ K > Len(e.entries)
    BY <1>2
  <2> USE <2>0
  <2>1. HREPAt(L, K)
    BY DEF HRBase, HRInvEP
  <2>2. PICK e1 \in electionHistory : /\ e1.term = L[K].term /\ Len(e1.entries) < K
                                      /\ HRPre(e1.entries, L)
                                      /\ \A j \in (Len(e1.entries)+1)..K : L[j].term = L[K].term
    BY <2>1 DEF HREPAt
  <2> USE <2>2
  <2>3. L[K].term = e.term
    OBVIOUS
  <2> USE <2>3
  <2>4. e1 = e
    BY DEF HRBase, HRInvElectU
  <2>5. /\ HRPre(e.entries, L)
        /\ \A j \in (Len(e.entries)+1)..K : L[j].term = e.term
    BY <2>4
  <2> QED BY <2>5 DEF HRWin, HRPre
<1> QED BY <1>1, <1>2

LEMMA HRWinEq ==
  ASSUME HRTypeOK, HRInvHist, HRInvTU, NEW e \in electionHistory, NEW K \in Nat, NEW L1, NEW L2,
         HRWin(L1, e, K), HRWin(L2, e, K),
         \A r \in 1..K : HRInPE(r, L1[r]) /\ HRInPE(r, L2[r])
  PROVE  \A r \in 1..K : L1[r] = L2[r]
<1>0. Len(e.entries) \in Nat
  BY HRHistType, LenProperties
<1> SUFFICES ASSUME NEW r \in 1..K PROVE L1[r] = L2[r]
  OBVIOUS
<1>1. CASE r <= Len(e.entries)
  BY <1>1 DEF HRWin
<1>2. CASE ~(r <= Len(e.entries))
  BY SMTT("r30"), <1>0, <1>2 DEF HRWin, HRInvTU
<1> QED BY <1>1, <1>2

LEMMA HRWinEP ==
  ASSUME HRBase, NEW e \in electionHistory, NEW L \in Seq(HREntry), NEW K \in Nat, K <= Len(L),
         HRWin(L, e, K)
  PROVE  \A n \in 1..K : HREPAt(L, n)
<1> USE SMTT("r30")
<1>0. /\ e.entries \in Seq(HREntry) /\ Len(e.entries) \in Nat /\ Len(L) \in Nat
      /\ e.entries \in HRLogs
  BY HRHistType, LenProperties DEF HRBase, HRLogs
<1> USE <1>0
<1> SUFFICES ASSUME NEW n \in 1..K PROVE HREPAt(L, n)
  OBVIOUS
<1>1. CASE n <= Len(e.entries)
  BY <1>1, HREPAgree DEF HRBase, HRInvEP, HRWin
<1>2. CASE ~(n <= Len(e.entries))
  BY <1>2 DEF HRWin, HRPre, HREPAt
<1> QED BY <1>1, <1>2

HRLogOkAE(i, m) ==
  \/ m.mprevLogIndex = 0
  \/ /\ m.mprevLogIndex > 0
     /\ m.mprevLogIndex <= LastLogIndex(i)
     /\ LogTerm(i, m.mprevLogIndex) = m.mprevLogTerm

LEMMA HRInvAEReqC ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HandleAppendEntriesRequest(m.mdest, m), RecordEvents,
         m.mterm >= currentTerm[m.mdest], HRLogOkAE(m.mdest, m)
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1> DEFINE src == m.msource
<1> DEFINE T == m.mterm
<1> DEFINE prev == m.mprevLogIndex
<1> DEFINE ents == m.mentries
<1> DEFINE mc == m.mcommitIndex
<1> DEFINE nlog == MergeEntries(log[i], prev, ents)
<1> DEFINE K0 == prev + Len(ents)
<1> DEFINE rsp == [mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype, mterm |-> T,
                   msuccess |-> TRUE, mmatchIndex |-> K0, msource |-> i, mdest |-> src]
<1> DEFINE cnew == [server |-> i, term |-> currentTerm'[i],
                    entries |-> SubSeq(log'[i], 1, commitIndex'[i])]
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>B. HRBase
  BY DEF HRBase, HRInv
<1>0. /\ i \in Server /\ src \in Server /\ T \in Nat /\ src # i
      /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i] /\ T >= currentTerm[i]
      /\ m.mtype = AppendEntriesRequest /\ m \in HRMsgAEReq /\ m \in HRAE
      /\ prev \in Nat /\ ents \in Seq(HREntry) /\ mc \in Nat /\ Len(ents) \in Nat /\ K0 \in Nat
      /\ log[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat /\ log[i] \in HRLogs
      /\ commitIndex[i] \in Nat
  BY HRMsgPeer, HRMsgKinds, LenProperties DEF HandleAppendEntriesRequest, HRAE, HRMsgAEReq, HRTypeOK, HRLogs
<1>LO. /\ prev <= Len(log[i])
       /\ prev >= 1 => log[i][prev].term = m.mprevLogTerm
  BY <1>0 DEF HRLogOkAE, LastLogIndex, LogTerm
<1>1. /\ log' = [log EXCEPT ![i] = nlog]
      /\ commitIndex' = [commitIndex EXCEPT ![i] =
            IF mc > commitIndex[i] THEN Min(mc, Len(nlog)) ELSE commitIndex[i]]
      /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(nlog, LastConfigIndex(nlog))]
      /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(nlog)]
      /\ messages' = (messages (-) SetToBag({m})) (+) SetToBag({rsp})
      /\ currentTerm' = [currentTerm EXCEPT ![i] = T]
      /\ state' = [state EXCEPT ![i] = Follower]
      /\ votedFor' = IF T > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
      /\ persistedTerm' = IF T > currentTerm[i] THEN [persistedTerm EXCEPT ![i] = T] ELSE persistedTerm
      /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex /\ votesGranted' = votesGranted
      /\ persistedVoteTerm' = persistedVoteTerm /\ persistedVotedFor' = persistedVotedFor
      /\ pendingVote' = pendingVote
  BY <1>0 DEF HandleAppendEntriesRequest, HRLogOkAE, Reply, leaderVars, candidateVars
<1>1b. \A s \in Server : s # i => committedConfigIndex'[s] = committedConfigIndex[s]
  BY <1>0 DEF HandleAppendEntriesRequest, HRLogOkAE, Reply, leaderVars, candidateVars,
     HRTypeOK
<1>2. \A s \in Server : s # i =>
         /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s] /\ state'[s] = state[s]
         /\ commitIndex'[s] = commitIndex[s] /\ votedFor'[s] = votedFor[s]
         /\ latestConfig'[s] = latestConfig[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
  BY <1>1, <1>0 DEF HRTypeOK
<1>3. /\ log'[i] = nlog /\ currentTerm'[i] = T /\ state'[i] = Follower
      /\ latestConfig'[i] = HRCfgOf(nlog) /\ latestConfigIndex'[i] = LastConfigIndex(nlog)
      /\ commitIndex'[i] = IF mc > commitIndex[i] THEN Min(mc, Len(nlog)) ELSE commitIndex[i]
      /\ T > currentTerm[i] => votedFor'[i] = Nil
      /\ ~(T > currentTerm[i]) => votedFor' = votedFor
  BY <1>1, <1>0 DEF HRTypeOK, HRCfgOf
<1>CT2. \A s \in Server : /\ currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat
                          /\ currentTerm[s] <= currentTerm'[s]
                          /\ s # i => currentTerm'[s] = currentTerm[s]
  BY <1>1, <1>0 DEF HRTypeOK
<1>4. /\ DOMAIN messages' \subseteq DOMAIN messages \cup {rsp}
      /\ rsp.mtype = AppendEntriesResponse /\ rsp.msource = i /\ rsp.mdest = src /\ rsp.mterm = T
      /\ rsp.msuccess = TRUE /\ rsp.mmatchIndex = K0
  BY <1>1, HRDomReply
<1>MF. /\ nlog \in Seq(HREntry) /\ Len(nlog) \in Nat
       /\ K0 <= Len(nlog)
       /\ \A r \in 1..prev : nlog[r] = log[i][r]
       /\ \A j \in 1..Len(ents) : nlog[prev + j].term = ents[j].term
       /\ \A r \in 1..Len(nlog) :
             \/ r <= Len(log[i]) /\ nlog[r] = log[i][r]
             \/ \E j \in 1..Len(ents) : r = prev + j /\ nlog[r] = ents[j]
       /\ nlog = log[i] \/ Len(nlog) = K0
  BY <1>0, <1>LO, HRMergeFacts, HRMergeChar, LenProperties
<1>PE0. \A r \in 1..Len(nlog) : HRInPE(r, nlog[r])
  <2> SUFFICES ASSUME NEW r \in 1..Len(nlog) PROVE HRInPE(r, nlog[r])
    OBVIOUS
  <2>1. CASE r <= Len(log[i]) /\ nlog[r] = log[i][r]
    BY <2>1, <1>0, <1>MF DEF HRInPE
  <2>2. CASE \E j \in 1..Len(ents) : r = prev + j /\ nlog[r] = ents[j]
    BY <2>2, <1>0 DEF HRInPE
  <2> QED BY <2>1, <2>2, <1>MF
<1>EM. PICK em \in electionHistory : HRMsgRec(m, em)
  BY <1>0 DEF HRInvMsgOK, HRMsgOK, HRInv
<1>EMT. /\ em \in electionHistory /\ HRMsgRec(m, em)
        /\ em.server = src /\ em.term = T
        /\ em.entries \in Seq(HREntry) /\ Len(em.entries) \in Nat /\ em.entries \in HRLogs
        /\ \A j \in 1..Len(ents) : IF prev + j <= Len(em.entries) THEN ents[j] = em.entries[prev + j]
                                                                   ELSE ents[j].term = T
        /\ m.mprevLogTerm = IF prev = 0 THEN 0 ELSE HRImplTerm(em, T, prev)
        /\ mc <= K0
        /\ mc > 0 => \E a \in HRACH : /\ a.term <= T /\ Len(a.entries) = mc
                                       /\ a.entries[mc].term = HRImplTerm(em, T, mc)
        /\ \A j \in 1..Len(em.entries) : em.entries[j].term < T
  BY <1>EM, <1>HT, LenProperties DEF HRLogs, HRInvTermBnd, HRInv, HRMsgRec
<1>AT. \A a \in HRACH : /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                        /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
                        /\ a \in commitHistory
  <2> SUFFICES ASSUME NEW a \in HRACH
               PROVE  /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                      /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
                      /\ a \in commitHistory
    OBVIOUS
  <2>1. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a \in HRRec
        /\ a \in commitHistory
    BY <1>B, HRAnchEP DEF HRBase
  <2> USE <2>1
  <2>2. a.entries \in Seq(HREntry)
    BY <1>B, HRLogsType DEF HRBase
  <2> QED BY <2>2, LenProperties DEF HRRec
<1>LR. currentTerm[src] = T =>
          /\ HRPre(em.entries, log[src])
          /\ \A r \in (Len(em.entries)+1)..Len(log[src]) : log[src][r].term = T
          /\ K0 <= Len(log[src])
  <2> SUFFICES ASSUME currentTerm[src] = T
               PROVE  /\ HRPre(em.entries, log[src])
                      /\ \A r \in (Len(em.entries)+1)..Len(log[src]) : log[src][r].term = T
                      /\ K0 <= Len(log[src])
    OBVIOUS
  <2>1. HRLRefOK(em)
    BY <1>EMT DEF HRInvLRef, HRInv
  <2> QED BY <2>1, <1>EMT, <1>0 DEF HRLRefOK
<1>NI. \A e \in electionHistory : e.term = T => e.server # i
  BY <1>EMT, <1>0 DEF HRInvElectU, HRInv
<1>EF. \A e \in electionHistory : currentTerm'[e.server] = e.term =>
          e.server # i /\ currentTerm[e.server] = e.term
  <2> SUFFICES ASSUME NEW e \in electionHistory, currentTerm'[e.server] = e.term
               PROVE  e.server # i /\ currentTerm[e.server] = e.term
    OBVIOUS
  <2>0. e.server \in Server
    BY <1>HT
  <2>1. e.server # i
    <3> SUFFICES ASSUME e.server = i PROVE FALSE
      OBVIOUS
    <3>1. e.term = T
      BY <1>3
    <3> QED BY <3>1, <1>NI
  <2> QED BY <2>0, <2>1, <1>2
<1>ET. \A j \in 1..Len(ents) : ents[j] \in HREntry /\ ents[j].term \in Nat /\ ents[j].term <= T
  <2> SUFFICES ASSUME NEW j \in 1..Len(ents)
               PROVE  ents[j] \in HREntry /\ ents[j].term \in Nat /\ ents[j].term <= T
    OBVIOUS
  <2>1. ents[j] \in HREntry /\ ents[j].term \in Nat
    BY <1>0, HRSeqTerms
  <2>2. CASE prev + j <= Len(em.entries)
    BY <2>2, <1>EMT, <1>0, <2>1
  <2>3. CASE ~(prev + j <= Len(em.entries))
    BY <2>3, <1>EMT, <1>0, <2>1
  <2> QED BY <2>2, <2>3
<1>W0. HRWin(log[i], em, prev)
  <2>1. CASE prev = 0
    BY <2>1 DEF HRWin
  <2>2. CASE prev # 0
    BY <2>2, <1>0, <1>LO, <1>EMT, <1>B, HRWinLog DEF HRImplTerm
  <2> QED BY <2>1, <2>2
<1>W1. HRWin(nlog, em, K0)
  <2> SUFFICES ASSUME NEW r \in 1..K0
               PROVE  /\ r <= Len(em.entries) => nlog[r] = em.entries[r]
                      /\ r > Len(em.entries) => nlog[r].term = em.term
    BY DEF HRWin
  <2>0. r \in Nat /\ r >= 1 /\ r <= Len(nlog) /\ r \in 1..Len(nlog)
    BY <1>0, <1>MF
  <2> USE <2>0
  <2>1. CASE r <= prev
    BY <2>1, <1>MF, <1>0, <1>W0 DEF HRWin
  <2>2. CASE ~(r <= prev)
    <3>1. \E j \in 1..Len(ents) : r = prev + j
      <4>1. r - prev \in 1..Len(ents) /\ r = prev + (r - prev)
        BY <2>2, <1>0
      <4> QED BY <4>1
    <3>2. PICK j \in 1..Len(ents) : r = prev + j
      BY <3>1
    <3>3. nlog[r].term = ents[j].term
      BY <3>2, <1>MF
    <3>4. CASE r <= Len(em.entries)
      BY <3>2, <3>4, <1>EMT, <1>0, <1>PE0, <3>3 DEF HRInPE, HRInvTU, HRInv
    <3>5. CASE ~(r <= Len(em.entries))
      BY <3>2, <3>5, <1>EMT, <1>0, <3>3
    <3> QED BY <3>4, <3>5
  <2> QED BY <2>1, <2>2
<1>EP. \A n \in 1..Len(nlog) : HREPAt(nlog, n)
  <2>1. CASE nlog = log[i]
    BY <2>1, <1>0 DEF HRInvEP, HRInv
  <2>2. CASE Len(nlog) = K0
    BY <1>W1, <1>MF, <1>0, <1>B, <1>EMT, HRWinEP, <2>2
  <2> QED BY <2>1, <2>2, <1>MF
<1>CM. /\ mc > commitIndex[i] => commitIndex'[i] = mc
       /\ ~(mc > commitIndex[i]) => commitIndex'[i] = commitIndex[i]
       /\ commitIndex'[i] \in Nat
  BY <1>3, <1>EMT, <1>MF, <1>0 DEF Min
<1>CA. mc > commitIndex[i] =>
         \E a \in HRACH : /\ a.term <= T /\ Len(a.entries) = mc
                          /\ HRPre(a.entries, nlog) /\ a.entries = SubSeq(nlog, 1, mc)
  <2> SUFFICES ASSUME mc > commitIndex[i]
               PROVE  \E a \in HRACH : /\ a.term <= T /\ Len(a.entries) = mc
                                       /\ HRPre(a.entries, nlog) /\ a.entries = SubSeq(nlog, 1, mc)
    OBVIOUS
  <2>0. mc >= 1 /\ mc > 0 /\ mc <= K0 /\ mc <= Len(nlog)
    BY <1>0, <1>EMT, <1>MF
  <2> USE <2>0
  <2>1. PICK a \in HRACH : /\ a.term <= T /\ Len(a.entries) = mc
                           /\ a.entries[mc].term = HRImplTerm(em, T, mc)
    BY <1>EMT
  <2> USE <2>1
  <2>2. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
        /\ 1 <= mc /\ mc <= Len(a.entries)
    BY <1>AT, <1>0
  <2>3. HRWin(a.entries, em, mc)
    BY <1>EMT, <1>0, <2>2, <1>B, HRWinLog DEF HRImplTerm
  <2>4. HRWin(nlog, em, mc)
    BY <1>W1, <1>0 DEF HRWin
  <2>5. \A r \in 1..mc : HRInPE(r, a.entries[r]) /\ HRInPE(r, nlog[r])
    <3> SUFFICES ASSUME NEW r \in 1..mc PROVE HRInPE(r, a.entries[r]) /\ HRInPE(r, nlog[r])
      OBVIOUS
    <3>1. r \in 1..Len(a.entries) /\ r \in 1..Len(nlog)
      BY <2>2, <1>MF
    <3> USE <3>1
    <3>2. HRInPE(r, a.entries[r])
      BY <2>2 DEF HRInPE
    <3> QED BY <3>2, <1>PE0
  <2>6. \A r \in 1..mc : a.entries[r] = nlog[r]
    BY <2>3, <2>4, <2>5, <1>EMT, <1>0, HRWinEq DEF HRInv
  <2>7. /\ SubSeq(nlog, 1, mc) \in Seq(HREntry) /\ Len(SubSeq(nlog, 1, mc)) = mc
        /\ \A r \in 1..mc : SubSeq(nlog, 1, mc)[r] = nlog[r]
    BY <1>MF, <1>0, HRSubPre
  <2> USE <2>7
  <2>8. a.entries = SubSeq(nlog, 1, mc)
    BY <2>6, <2>2, SeqEqual
  <2>9. HRPre(a.entries, nlog)
    BY <2>6, <1>MF DEF HRPre
  <2> QED BY <2>8, <2>9
<1>RE. /\ electionHistory' = electionHistory
       /\ mc > commitIndex[i] => commitHistory' = commitHistory \cup {cnew}
       /\ ~(mc > commitIndex[i]) => commitHistory' = commitHistory
  <2>1. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {}
    BY <1>2, <1>3, HRRolesDistinct
  <2>2. electionHistory' = electionHistory
    BY <2>1, IsaM("auto") DEF RecordEvents
  <2>3. ASSUME mc > commitIndex[i] PROVE commitHistory' = commitHistory \cup {cnew}
    <3>1. {k \in Server : commitIndex'[k] > commitIndex[k]} = {i}
      BY <2>3, <1>2, <1>CM, <1>0 DEF HRTypeOK
    <3>2. {[server |-> s, term |-> currentTerm'[s], entries |-> SubSeq(log'[s], 1, commitIndex'[s])] :
             s \in {i}} = {cnew}
      BY IsaM("auto")
    <3> QED BY <3>1, <3>2, IsaM("auto") DEF RecordEvents
  <2>4. ASSUME ~(mc > commitIndex[i]) PROVE commitHistory' = commitHistory
    <3>1. {k \in Server : commitIndex'[k] > commitIndex[k]} = {}
      BY <2>4, <1>2, <1>CM, <1>0 DEF HRTypeOK
    <3> QED BY <3>1, IsaM("auto") DEF RecordEvents
  <2> QED BY <2>2, <2>3, <2>4
<1>CN. mc > commitIndex[i] =>
         /\ cnew.server = i /\ cnew.term = T
         /\ cnew.entries = SubSeq(nlog, 1, mc)
         /\ cnew \in HRRec
         /\ \E a \in HRACH : a.term <= T /\ a.entries = cnew.entries
         /\ HRPre(cnew.entries, nlog)
         /\ (HRAnchored(cnew) => \E a \in HRACH : a.term = T /\ a.entries = cnew.entries)
  <2> SUFFICES ASSUME mc > commitIndex[i]
               PROVE  /\ cnew.server = i /\ cnew.term = T
                      /\ cnew.entries = SubSeq(nlog, 1, mc)
                      /\ cnew \in HRRec
                      /\ \E a \in HRACH : a.term <= T /\ a.entries = cnew.entries
                      /\ HRPre(cnew.entries, nlog)
                      /\ (HRAnchored(cnew) => \E a \in HRACH : a.term = T /\ a.entries = cnew.entries)
    OBVIOUS
  <2>1. cnew.server = i /\ cnew.term = T /\ cnew.entries = SubSeq(nlog, 1, mc)
    BY <1>3, <1>CM
  <2> USE <2>1
  <2>2. PICK a \in HRACH : /\ a.term <= T /\ Len(a.entries) = mc
                           /\ HRPre(a.entries, nlog) /\ a.entries = SubSeq(nlog, 1, mc)
    BY <1>CA
  <2> USE <2>2
  <2>3. a.entries \in Seq(HREntry) /\ a.entries[Len(a.entries)].term = a.term
    BY <1>AT
  <2> USE <2>3
  <2>4. cnew \in HRRec
    BY <1>3, <1>0, <1>CM DEF HRRec
  <2>5. HRAnchored(cnew) => a.term = T
    BY DEF HRAnchored
  <2> QED BY <2>4, <2>5
<1>HACH. /\ HRACH \subseteq HRACH'
         /\ \A b \in HRACH' : b \in HRACH \/ (mc > commitIndex[i] /\ b = cnew)
         /\ \A b \in HRACH' : \E a \in HRACH : a.term = b.term /\ a.entries = b.entries
  <2>1. commitHistory \subseteq commitHistory'
    <3>1. CASE mc > commitIndex[i]
      BY <3>1, <1>RE
    <3>2. CASE ~(mc > commitIndex[i])
      BY <3>2, <1>RE
    <3> QED BY <3>1, <3>2
  <2>2. HRACH \subseteq HRACH'
    BY <2>1 DEF HRACH, HRAnchored
  <2>3. \A b \in HRACH' : b \in HRACH \/ (mc > commitIndex[i] /\ b = cnew)
    <3> SUFFICES ASSUME NEW b \in HRACH' PROVE b \in HRACH \/ (mc > commitIndex[i] /\ b = cnew)
      OBVIOUS
    <3>1. b \in commitHistory' /\ HRAnchored(b)
      BY DEF HRACH
    <3> USE <3>1
    <3>2. CASE mc > commitIndex[i]
      BY <3>2, <1>RE DEF HRACH
    <3>3. CASE ~(mc > commitIndex[i])
      BY <3>3, <1>RE DEF HRACH
    <3> QED BY <3>2, <3>3
  <2>4. \A b \in HRACH' : \E a \in HRACH : a.term = b.term /\ a.entries = b.entries
    <3> SUFFICES ASSUME NEW b \in HRACH' PROVE \E a \in HRACH : a.term = b.term /\ a.entries = b.entries
      OBVIOUS
    <3>1. CASE b \in HRACH
      BY <3>1
    <3>2. CASE mc > commitIndex[i] /\ b = cnew
      <4>1. HRAnchored(cnew)
        BY <3>2 DEF HRACH
      <4>2. PICK a \in HRACH : a.term = T /\ a.entries = cnew.entries
        BY <4>1, <3>2, <1>CN
      <4> QED BY <4>2, <3>2, <1>CN
    <3> QED BY <3>1, <3>2, <2>3
  <2> QED BY <2>2, <2>3, <2>4
<1>LOGS. \A L \in HRLogs' : L \in HRLogs \/ L = nlog
  <2> SUFFICES ASSUME NEW L \in HRLogs' PROVE L \in HRLogs \/ L = nlog
    OBVIOUS
  <2>1. CASE \E s \in Server : L = log'[s]
    <3>1. PICK s \in Server : L = log'[s]
      BY <2>1
    <3> USE <3>1
    <3>2. CASE s = i
      BY <3>2, <1>3
    <3>3. CASE s # i
      BY <3>3, <1>2 DEF HRLogs
    <3> QED BY <3>2, <3>3
  <2>2. CASE \E e \in electionHistory' : L = e.entries
    BY <2>2, <1>RE DEF HRLogs
  <2>3. CASE \E c \in commitHistory' : L = c.entries
    <3>1. PICK c \in commitHistory' : L = c.entries
      BY <2>3
    <3> USE <3>1
    <3>2. CASE c \in commitHistory
      BY <3>2 DEF HRLogs
    <3>3. CASE c \notin commitHistory
      <4>1. mc > commitIndex[i] /\ c = cnew
        <5>1. CASE mc > commitIndex[i]
          BY <5>1, <3>3, <1>RE
        <5>2. CASE ~(mc > commitIndex[i])
          BY <5>2, <3>3, <1>RE
        <5> QED BY <5>1, <5>2
      <4> USE <4>1
      <4>2. PICK a \in HRACH : a.term <= T /\ a.entries = cnew.entries
        BY <1>CN
      <4> USE <4>2
      <4>3. a \in commitHistory
        BY <1>AT
      <4> QED BY <4>3 DEF HRLogs
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2, <2>3 DEF HRLogs
<1>CHN. \A c \in commitHistory' : c \in commitHistory \/ (mc > commitIndex[i] /\ c = cnew)
  <2> SUFFICES ASSUME NEW c \in commitHistory' PROVE c \in commitHistory \/ (mc > commitIndex[i] /\ c = cnew)
    OBVIOUS
  <2>1. CASE mc > commitIndex[i]
    BY <2>1, <1>RE
  <2>2. CASE ~(mc > commitIndex[i])
    BY <2>2, <1>RE
  <2> QED BY <2>1, <2>2
<1>AE. HRAE' \subseteq HRAE
  BY <1>4, HRMsgTypesDistinct DEF HRAE
<1>PE. \A n, x : HRInPE(n, x)' => HRInPE(n, x)
  <2> SUFFICES ASSUME NEW n, NEW x, HRInPE(n, x)' PROVE HRInPE(n, x)
    OBVIOUS
  <2>1. CASE \E L \in HRLogs' : n \in 1..Len(L) /\ L[n] = x
    <3>1. PICK L \in HRLogs' : n \in 1..Len(L) /\ L[n] = x
      BY <2>1
    <3> USE <3>1
    <3>2. CASE L \in HRLogs
      BY <3>2 DEF HRInPE
    <3>3. CASE L = nlog
      BY <3>3, <1>PE0
    <3> QED BY <3>2, <3>3, <1>LOGS
  <2>2. CASE \E m2 \in HRAE' : \E j \in 1..Len(m2.mentries) : n = m2.mprevLogIndex + j /\ m2.mentries[j] = x
    BY <2>2, <1>AE DEF HRInPE
  <2> QED BY <2>1, <2>2 DEF HRInPE
<1>VS. \A v, c \in Server, T2 \in Nat : HRVFSent(v, T2, c)' => HRVFSent(v, T2, c)
  <2> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T2 \in Nat, HRVFSent(v, T2, c)'
               PROVE  HRVFSent(v, T2, c)
    OBVIOUS
  <2>1. CASE \E m2 \in DOMAIN messages' :
               /\ m2.mtype = RequestVoteResponse /\ m2.mvoteGranted = TRUE
               /\ m2.msource = v /\ m2.mdest = c /\ m2.mterm = T2
    <3>1. PICK m2 \in DOMAIN messages' :
               /\ m2.mtype = RequestVoteResponse /\ m2.mvoteGranted = TRUE
               /\ m2.msource = v /\ m2.mdest = c /\ m2.mterm = T2
      BY <2>1
    <3> USE <3>1
    <3>2. m2 \in DOMAIN messages
      BY <1>4, HRMsgTypesDistinct
    <3> QED BY <3>2 DEF HRVFSent
  <2>2. CASE state'[c] # Follower /\ currentTerm'[c] = T2 /\ v \in votesGranted'[c]
    BY <2>2, <1>2, <1>3, <1>1 DEF HRVFSent
  <2> QED BY <2>1, <2>2 DEF HRVFSent
<1>VF. \A v, c \in Server, T2 \in Nat : HRVF(v, T2, c)' => HRVF(v, T2, c)
  BY <1>VS, <1>1 DEF HRVF
<1>LK1. \A v, c \in Server, T2 \in Nat :
           (\/ currentTerm[v] > T2
            \/ /\ currentTerm[v] = T2 /\ votedFor[v] = c
               /\ persistedVoteTerm[v] = T2 /\ persistedVotedFor[v] = c)
           => \/ currentTerm'[v] > T2
              \/ /\ currentTerm'[v] = T2 /\ votedFor'[v] = c
                 /\ persistedVoteTerm'[v] = T2 /\ persistedVotedFor'[v] = c
  <2> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T2 \in Nat,
                      \/ currentTerm[v] > T2
                      \/ /\ currentTerm[v] = T2 /\ votedFor[v] = c
                         /\ persistedVoteTerm[v] = T2 /\ persistedVotedFor[v] = c
               PROVE  \/ currentTerm'[v] > T2
                      \/ /\ currentTerm'[v] = T2 /\ votedFor'[v] = c
                         /\ persistedVoteTerm'[v] = T2 /\ persistedVotedFor'[v] = c
    OBVIOUS
  <2>1. CASE v = i /\ T > currentTerm[i]
    BY <2>1, <1>CT2, <1>3, <1>0
  <2>2. CASE ~(v = i /\ T > currentTerm[i])
    <3>1. currentTerm'[v] = currentTerm[v] /\ votedFor'[v] = votedFor[v]
      <4>1. CASE v = i
        BY <2>2, <4>1, <1>3, <1>0
      <4>2. CASE v # i
        BY <4>2, <1>2
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <1>1
  <2> QED BY <2>1, <2>2
<1>LK. \A v, c \in Server, T2 \in Nat : HRLocked(v, T2, c) => HRLocked(v, T2, c)'
  BY <1>LK1, <1>VF DEF HRLocked
<1>CB. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
  <2> SUFFICES ASSUME NEW a \in HRACH, NEW C, HRCaseB(a, C) PROVE HRCaseB(a, C)'
    OBVIOUS
  <2>1. PICK a2 \in HRACH :
           /\ a2.term = a.term
           /\ HRPre(a2.entries, a.entries)
           /\ Len(a2.entries) < Len(a.entries)
           /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
           /\ \E p \in Nat :
                /\ Len(a.entries) < p
                /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                      /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                      /\ r = p => (z.type = ConfigEntry /\ z.config = C)
                /\ \A e \in electionHistory :
                      (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
    BY DEF HRCaseB
  <2> USE <2>1
  <2>2. PICK p \in Nat :
           /\ Len(a.entries) < p
           /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                 /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                 /\ r = p => (z.type = ConfigEntry /\ z.config = C)
           /\ \A e \in electionHistory :
                 (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
    OBVIOUS
  <2> USE <2>2
  <2>3. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
           /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
           /\ r = p => (z.type = ConfigEntry /\ z.config = C)
    BY <1>PE
  <2>4. \A e \in electionHistory' :
           (e.term = a.term /\ currentTerm'[e.server] = a.term) => p <= Len(log'[e.server])
    <3> SUFFICES ASSUME NEW e \in electionHistory', e.term = a.term, currentTerm'[e.server] = a.term
                 PROVE  p <= Len(log'[e.server])
      OBVIOUS
    <3>1. e \in electionHistory /\ e.server \in Server
      BY <1>RE, <1>HT
    <3> USE <3>1
    <3>2. e.server # i /\ currentTerm[e.server] = e.term
      BY <1>EF
    <3>3. log'[e.server] = log[e.server] /\ currentTerm[e.server] = a.term
      BY <3>2, <1>2
    <3> QED BY <3>3
  <2>5. a2 \in HRACH'
    BY <1>HACH
  <2> QED BY <2>3, <2>4, <2>5 DEF HRCaseB
<1>HV. \A a \in HRACH : \A v \in Server : HRHolderOK(v, a) => HRHolderOK(v, a)'
  <2> SUFFICES ASSUME NEW a \in HRACH, NEW v \in Server, HRHolderOK(v, a) PROVE HRHolderOK(v, a)'
    OBVIOUS
  <2>0. a.term \in Nat /\ currentTerm[v] >= a.term /\ HRPre(a.entries, log[v])
    BY <1>AT DEF HRHolderOK, HRHolds
  <2> USE <2>0
  <2>1. HRHolds(v, a)'
    <3>1. CASE v # i
      BY <3>1, <1>2 DEF HRHolds
    <3>2. CASE v = i
      BY <3>2, <1>0, <1>B, <1>EMT, <1>LO, HRMergeKeep, <1>3 DEF HRHolds
    <3> QED BY <3>1, <3>2
  <2>2. ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
               T2 > a.term, HRVF(v, T2, c)'
        PROVE  HRPre(a.entries, log'[c])
    BY <2>2, <1>2, <1>3, <1>VF, HRRolesDistinct DEF HRHolderOK
  <2> QED BY <2>1, <2>2, <1>CT2 DEF HRHolderOK
<1>20. HRInvHist'
  BY <1>RE, <1>CHN, <1>CN DEF HRInvHist, HRInv
<1>21. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2>2. CASE s # i
    BY <2>2, <1>2, <1>1, <1>0, <2>1 DEF HRTypeOK, HRTermOK
  <2>3. CASE s = i
    <3>0. /\ currentTerm[i] = persistedTerm[i] /\ persistedVoteTerm[i] <= currentTerm[i]
          /\ pendingVote[i] # Nil =>
               /\ pendingVote[i].term <= currentTerm[i]
               /\ persistedVoteTerm[i] < pendingVote[i].term
               /\ pendingVote[i].term = currentTerm[i] => votedFor[i] = pendingVote[i].candidate
               /\ pendingVote[i].term < currentTerm[i] => votedFor[i] = Nil
      BY <2>1, <2>3 DEF HRTermOK
    <3> USE <3>0
    <3>T. persistedVoteTerm[i] \in Nat
      BY <1>0 DEF HRTypeOK
    <3>1. currentTerm'[i] = persistedTerm'[i]
      BY <1>1, <1>3, <1>0 DEF HRTypeOK
    <3>2. persistedVoteTerm'[i] <= currentTerm'[i]
      BY <3>T, <1>1, <1>3, <1>0
    <3>3. ASSUME pendingVote'[i] # Nil
          PROVE  /\ pendingVote'[i].term <= currentTerm'[i]
                 /\ persistedVoteTerm'[i] < pendingVote'[i].term
                 /\ pendingVote'[i].term = currentTerm'[i] => votedFor'[i] = pendingVote'[i].candidate
                 /\ pendingVote'[i].term < currentTerm'[i] => votedFor'[i] = Nil
      <4>1. pendingVote[i] # Nil /\ pendingVote[i].term \in Nat /\ pendingVote'[i] = pendingVote[i]
        BY <3>3, <1>1, <1>0 DEF HRTypeOK, HRPending
      <4> USE <4>1
      <4>2. CASE T > currentTerm[i]
        BY <4>2, <1>3, <3>T, <1>0, <1>1
      <4>3. CASE ~(T > currentTerm[i])
        BY <4>3, <1>3, <1>0, <3>T, <1>1
      <4> QED BY <4>2, <4>3
    <3>4. state'[i] = Follower
      BY <1>3
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>3, HRRolesDistinct DEF HRTermOK
  <2> QED BY <2>2, <2>3
<1>22. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m2 \in DOMAIN messages' PROVE HRMsgTermOK(m2)'
    BY DEF HRInvMsgTerm
  <2>1. CASE m2 \in DOMAIN messages
    <3>1. HRMsgTermOK(m2) /\ m2.msource \in Server /\ m2.mterm \in Nat
      BY <2>1, HRMsgBasic DEF HRInvMsgTerm, HRInv
    <3> USE <3>1
    <3>2. m2.mterm <= currentTerm'[m2.msource]
      BY <1>CT2 DEF HRMsgTermOK
    <3>3. (m2.mtype = RequestVoteRequest /\ state'[m2.msource] = Candidate
           /\ m2.mterm = currentTerm'[m2.msource])
             => m2.mlastLogTerm = HRLastTerm(log'[m2.msource]) /\ m2.mlastLogIndex = Len(log'[m2.msource])
      <4> SUFFICES ASSUME m2.mtype = RequestVoteRequest, state'[m2.msource] = Candidate,
                          m2.mterm = currentTerm'[m2.msource]
                   PROVE  m2.mlastLogTerm = HRLastTerm(log'[m2.msource])
                          /\ m2.mlastLogIndex = Len(log'[m2.msource])
        OBVIOUS
      <4>1. m2.msource # i
        BY <1>3, HRRolesDistinct
      <4>2. state[m2.msource] = Candidate /\ currentTerm'[m2.msource] = currentTerm[m2.msource]
            /\ log'[m2.msource] = log[m2.msource]
        BY <4>1, <1>2
      <4> QED BY <4>2 DEF HRMsgTermOK
    <3>4. (m2.mtype = AppendEntriesResponse /\ m2.msuccess = TRUE)
             => \E e \in electionHistory' : e.server = m2.mdest /\ e.term = m2.mterm
      BY <1>RE DEF HRMsgTermOK
    <3>5. m2.msource # m2.mdest
      BY DEF HRMsgTermOK
    <3> QED BY <3>2, <3>3, <3>4, <3>5 DEF HRMsgTermOK
  <2>2. CASE m2 = rsp
    BY <1>EMT, <1>RE, <1>3, <1>0, HRMsgTypesDistinct, <2>2 DEF HRMsgTermOK
  <2> QED BY <2>1, <2>2, <1>4
<1>23. HRInvVote'
  <2>1. \A v, c \in Server, T2 \in Nat : HRVFSent(v, T2, c)' =>
           /\ T2 <= currentTerm'[c]
           /\ \/ currentTerm'[v] > T2
              \/ /\ currentTerm'[v] = T2 /\ votedFor'[v] = c
                 /\ persistedVoteTerm'[v] = T2 /\ persistedVotedFor'[v] = c
    <3> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T2 \in Nat, HRVFSent(v, T2, c)'
                 PROVE  /\ T2 <= currentTerm'[c]
                        /\ \/ currentTerm'[v] > T2
                           \/ /\ currentTerm'[v] = T2 /\ votedFor'[v] = c
                              /\ persistedVoteTerm'[v] = T2 /\ persistedVotedFor'[v] = c
      OBVIOUS
    <3>1. HRVFSent(v, T2, c)
      BY <1>VS
    <3>2. /\ T2 <= currentTerm[c]
          /\ \/ currentTerm[v] > T2
             \/ /\ currentTerm[v] = T2 /\ votedFor[v] = c
                /\ persistedVoteTerm[v] = T2 /\ persistedVotedFor[v] = c
      BY <3>1 DEF HRInvVote, HRInv
    <3> USE <3>2
    <3>3. T2 <= currentTerm'[c]
      BY <1>CT2
    <3>4. \/ currentTerm'[v] > T2
          \/ /\ currentTerm'[v] = T2 /\ votedFor'[v] = c
             /\ persistedVoteTerm'[v] = T2 /\ persistedVotedFor'[v] = c
      BY <1>LK1
    <3> QED BY <3>3, <3>4
  <2>2. \A v \in Server : pendingVote'[v] # Nil =>
           /\ pendingVote'[v].candidate # v
           /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
    <3> SUFFICES ASSUME NEW v \in Server, pendingVote'[v] # Nil
                 PROVE  /\ pendingVote'[v].candidate # v
                        /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
      OBVIOUS
    <3>1. pendingVote[v] # Nil /\ pendingVote'[v] = pendingVote[v]
      BY <1>1
    <3> USE <3>1
    <3>2. pendingVote[v].candidate # v /\ pendingVote[v].term <= currentTerm[pendingVote[v].candidate]
      BY DEF HRInvVote, HRInv
    <3>3. pendingVote[v].candidate \in Server /\ pendingVote[v].term \in Nat
      BY DEF HRTypeOK, HRPending
    <3> QED BY <3>2, <3>3, <1>CT2
  <2>3. \A v, c1, c2 \in Server, T2 \in Nat : HRVF(v, T2, c1)' /\ HRVF(v, T2, c2)' => c1 = c2
    BY <1>VF DEF HRInvVote, HRInv
  <2> QED BY <2>1, <2>2, <2>3 DEF HRInvVote
<1>24. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>RE, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
           IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2>3. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <2>2, <1>LK
  <2>4. e.term >= 1 /\ e.term <= currentTerm'[e.server]
    BY <1>CT2 DEF HRElectOK
  <2>5. currentTerm'[e.server] = e.term => state'[e.server] # Candidate
    <3> SUFFICES ASSUME currentTerm'[e.server] = e.term PROVE state'[e.server] # Candidate
      OBVIOUS
    <3>1. CASE e.server = i
      BY <3>1, <1>3, HRRolesDistinct
    <3>2. CASE e.server # i
      BY <3>2, <1>2 DEF HRElectOK
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF HRElectOK
<1>25. HRInvElectU'
  BY <1>RE DEF HRInvElectU, HRInv
<1>26. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE  HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>0. /\ s # i /\ state[s] = Leader /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
        /\ commitIndex'[s] = commitIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
    BY <1>3, HRRolesDistinct, <1>2
  <2> USE <2>0
  <2>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>1
  <2>2. HRLdrA(s)'
    BY <1>RE DEF HRLdrA
  <2>3. HRLdrB(s)'
    BY <1>1 DEF HRLdrB
  <2>4. HRLdrC(s)'
    <3> SUFFICES ASSUME NEW m2 \in DOMAIN messages', m2.mtype = AppendEntriesResponse, m2.mdest = s,
                        m2.mterm = currentTerm'[s], m2.msuccess = TRUE
                 PROVE  m2.mmatchIndex <= Len(log'[s])
      BY DEF HRLdrC
    <3>1. CASE m2 \in DOMAIN messages
      BY <3>1 DEF HRLdrC
    <3>2. CASE m2 = rsp
      BY <3>2, <1>LR
    <3> QED BY <3>1, <3>2, <1>4
  <2>5. HRLdrD(s)'
    <3> SUFFICES ASSUME NEW b \in HRACH', b.term = currentTerm'[s] PROVE Len(b.entries) <= commitIndex'[s]
      BY DEF HRLdrD
    <3>1. PICK a \in HRACH : a.term = b.term /\ a.entries = b.entries
      BY <1>HACH
    <3> QED BY <3>1 DEF HRLdrD
  <2>6. HRLdrE(s)'
    BY DEF HRLdrE
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <2>6
<1>27. HRInvEP'
  <2> SUFFICES ASSUME NEW L \in HRLogs', NEW n \in 1..Len(L) PROVE HREPAt(L, n)'
    BY DEF HRInvEP
  <2>0. HREPAt(L, n)' <=> HREPAt(L, n)
    BY <1>RE DEF HREPAt
  <2> USE <2>0
  <2>1. CASE L \in HRLogs
    BY <2>1 DEF HRInvEP, HRInv
  <2>2. CASE L = nlog
    BY <2>2, <1>EP
  <2> QED BY <2>1, <2>2, <1>LOGS
<1>28. HRInvMsgOK'
  <2> SUFFICES ASSUME NEW m2 \in HRAE' PROVE HRMsgOK(m2)'
    BY DEF HRInvMsgOK
  <2>1. m2 \in HRAE
    BY <1>AE
  <2>2. PICK e \in electionHistory : HRMsgRec(m2, e)
    BY <2>1 DEF HRInvMsgOK, HRMsgOK, HRInv
  <2> USE <2>2
  <2>3. HRMsgRec(m2, e)'
    BY <1>HACH DEF HRMsgRec, HRImplTerm
  <2> QED BY <2>3, <1>RE DEF HRMsgOK
<1>29. HRInvTU'
  BY <1>PE DEF HRInvTU, HRInv
<1>30. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>0. e \in electionHistory /\ e.server \in Server
    BY <1>RE, <1>HT
  <2> USE <2>0
  <2>1. e.server # i /\ currentTerm[e.server] = e.term
    BY <1>EF
  <2> USE <2>1
  <2>2. log'[e.server] = log[e.server]
    BY <1>2
  <2>3. HRLRefOK(e)
    BY DEF HRInvLRef, HRInv
  <2> QED BY <2>2, <2>3, <1>PE, <1>AE DEF HRLRefOK
<1>31. HRInvTermBnd'
  <2>1. \A s \in Server : \A j \in 1..Len(log'[s]) : log'[s][j].term <= currentTerm'[s]
    <3> SUFFICES ASSUME NEW s \in Server, NEW j \in 1..Len(log'[s]) PROVE log'[s][j].term <= currentTerm'[s]
      OBVIOUS
    <3>1. CASE s # i
      BY <3>1, <1>2 DEF HRInvTermBnd, HRInv
    <3>2. CASE s = i
      <4>1. j \in 1..Len(nlog)
        BY <3>2, <1>3
      <4>2. CASE j <= Len(log[i]) /\ nlog[j] = log[i][j]
        BY <4>1, <4>2, <1>0, <1>MF, HRSeqTerms, <3>2, <1>3 DEF HRInvTermBnd, HRInv
      <4>3. CASE \E k \in 1..Len(ents) : j = prev + k /\ nlog[j] = ents[k]
        <5>1. PICK k \in 1..Len(ents) : j = prev + k /\ nlog[j] = ents[k]
          BY <4>3
        <5> USE <5>1
        <5>2. ents[k].term <= T /\ ents[k].term \in Nat
          BY <1>ET
        <5> QED BY <5>2, <3>2, <1>3, <1>0
      <4> QED BY <4>1, <4>2, <4>3, <1>MF
    <3> QED BY <3>1, <3>2
  <2>2. \A s \in Server : state'[s] = Candidate =>
           \A j \in 1..Len(log'[s]) : log'[s][j].term < currentTerm'[s]
    <3> SUFFICES ASSUME NEW s \in Server, state'[s] = Candidate
                 PROVE  \A j \in 1..Len(log'[s]) : log'[s][j].term < currentTerm'[s]
      OBVIOUS
    <3>1. s # i
      BY <1>3, HRRolesDistinct
    <3>2. state[s] = Candidate /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
      BY <3>1, <1>2
    <3> QED BY <3>2 DEF HRInvTermBnd, HRInv
  <2>3. \A e \in electionHistory' : \A j \in 1..Len(e.entries) : e.entries[j].term < e.term
    BY <1>RE DEF HRInvTermBnd, HRInv
  <2>4. \A c \in commitHistory' : \A j \in 1..Len(c.entries) : c.entries[j].term <= c.term
    <3> SUFFICES ASSUME NEW c \in commitHistory', NEW j \in 1..Len(c.entries)
                 PROVE  c.entries[j].term <= c.term
      OBVIOUS
    <3>1. CASE c \in commitHistory
      BY <3>1 DEF HRInvTermBnd, HRInv
    <3>2. CASE mc > commitIndex[i] /\ c = cnew
      <4>1. PICK a \in HRACH : a.term <= T /\ a.entries = cnew.entries
        BY <3>2, <1>CN
      <4> USE <4>1
      <4>2. a \in commitHistory /\ a.term \in Nat /\ a.entries \in Seq(HREntry)
        BY <1>AT
      <4> USE <4>2
      <4>3. j \in 1..Len(a.entries)
        BY <3>2
      <4> USE <4>3
      <4>4. a.entries[j].term <= a.term
        BY DEF HRInvTermBnd, HRInv
      <4>5. a.entries[j].term \in Nat
        BY HRSeqTerms
      <4>6. c.term = T /\ c.entries[j] = a.entries[j]
        BY <3>2, <1>CN
      <4> QED BY <4>4, <4>5, <4>6, <1>0
    <3> QED BY <3>1, <3>2, <1>CHN
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF HRInvTermBnd
<1>32. HRInvCI'
  <2> SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
               PROVE  \E a \in HRACH' : /\ a.term <= currentTerm'[s] /\ Len(a.entries) = commitIndex'[s]
                                        /\ HRPre(a.entries, log'[s])
    BY DEF HRInvCI
  <2>1. CASE s # i
    <3>1. commitIndex'[s] = commitIndex[s] /\ currentTerm'[s] = currentTerm[s] /\ log'[s] = log[s]
      BY <2>1, <1>2
    <3> USE <3>1
    <3>2. commitIndex[s] > 0
      OBVIOUS
    <3>3. PICK a \in HRACH : a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                             /\ HRPre(a.entries, log[s])
      BY <3>2 DEF HRInvCI, HRInv
    <3> QED BY <3>3, <1>HACH
  <2>2. CASE s = i /\ mc > commitIndex[i]
    <3>1. PICK a \in HRACH : a.term <= T /\ Len(a.entries) = mc /\ HRPre(a.entries, nlog)
                             /\ a.entries = SubSeq(nlog, 1, mc)
      BY <2>2, <1>CA
    <3>2. commitIndex'[i] = mc /\ currentTerm'[i] = T /\ log'[i] = nlog
      BY <2>2, <1>CM, <1>3
    <3> QED BY <3>1, <3>2, <2>2, <1>HACH
  <2>3. CASE s = i /\ ~(mc > commitIndex[i])
    <3>1. commitIndex'[i] = commitIndex[i] /\ commitIndex[i] > 0
      BY <2>3, <1>CM
    <3> USE <3>1
    <3>2. PICK a \in HRACH : a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                             /\ HRPre(a.entries, log[i])
      BY <1>0 DEF HRInvCI, HRInv
    <3> USE <3>2
    <3>3. a.term <= T /\ a.term \in Nat
      BY <1>AT, <1>0
    <3> USE <3>3
    <3>4. HRPre(a.entries, nlog)
      BY <1>B, <1>0, <1>EMT, <1>LO, HRMergeKeep
    <3>5. currentTerm'[i] = T /\ log'[i] = nlog
      BY <1>3
    <3> QED BY <3>4, <3>5, <2>3, <1>HACH
  <2> QED BY <2>1, <2>2, <2>3
<1>33. HRInvCRec'
  <2>1. \A c \in commitHistory' : \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
    <3> SUFFICES ASSUME NEW c \in commitHistory'
                 PROVE  \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
      OBVIOUS
    <3>1. CASE c \in commitHistory
      BY <3>1, <1>HACH DEF HRInvCRec, HRInv
    <3>2. CASE mc > commitIndex[i] /\ c = cnew
      <4>1. PICK a \in HRACH : a.term <= T /\ a.entries = cnew.entries
        BY <3>2, <1>CN
      <4>2. c.term = T
        BY <3>2, <1>CN
      <4> QED BY <4>1, <4>2, <3>2, <1>HACH
    <3> QED BY <3>1, <3>2, <1>CHN
  <2>2. \A c \in commitHistory' : c.term <= currentTerm'[c.server]
    <3> SUFFICES ASSUME NEW c \in commitHistory' PROVE c.term <= currentTerm'[c.server]
      OBVIOUS
    <3>1. CASE c \in commitHistory
      BY <3>1, <1>HT, <1>CT2 DEF HRInvCRec, HRInv
    <3>2. CASE mc > commitIndex[i] /\ c = cnew
      BY <3>2, <1>CN, <1>3, <1>0
    <3> QED BY <3>1, <3>2, <1>CHN
  <2> QED BY <2>1, <2>2 DEF HRInvCRec
<1>34. HRInvLC'
  <2> SUFFICES ASSUME NEW b \in HRACH', NEW e \in electionHistory', b.term < e.term
               PROVE  HRPre(b.entries, e.entries)
    BY DEF HRInvLC
  <2>1. PICK a \in HRACH : a.term = b.term /\ a.entries = b.entries
    BY <1>HACH
  <2>2. e \in electionHistory
    BY <1>RE
  <2> QED BY <2>1, <2>2 DEF HRInvLC, HRInv
<1>35. HRInvCEP'
  <2> SUFFICES ASSUME NEW c \in commitHistory' PROVE HRPre(c.entries, log'[c.server])
    BY DEF HRInvCEP
  <2>1. CASE c \in commitHistory
    <3>1. HRPre(c.entries, log[c.server]) /\ c.server \in Server
      BY <2>1, <1>HT DEF HRInvCEP, HRInv
    <3>2. CASE c.server # i
      BY <3>1, <3>2, <1>2
    <3>3. CASE c.server = i
      <4>1. PICK a \in HRACH : a.term <= c.term /\ a.entries = c.entries
        BY <2>1 DEF HRInvCRec, HRInv
      <4> USE <4>1
      <4>2. c.term <= currentTerm[i] /\ c.term \in Nat /\ a.term \in Nat
        BY <2>1, <3>3, <1>HT, <1>AT DEF HRInvCRec, HRInv
      <4>3. a.term <= T
        BY <4>2, <1>0
      <4>4. HRPre(a.entries, log[i])
        BY <3>1, <3>3
      <4>5. HRPre(a.entries, nlog)
        BY <4>3, <4>4, <1>B, <1>0, <1>EMT, <1>LO, HRMergeKeep
      <4> QED BY <4>5, <3>3, <1>3
    <3> QED BY <3>2, <3>3
  <2>2. CASE mc > commitIndex[i] /\ c = cnew
    BY <2>2, <1>CN, <1>3
  <2> QED BY <2>1, <2>2, <1>CHN
<1>36. HRInvHolder'
  <2> SUFFICES ASSUME NEW b \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(b, C)'
                         /\ \A v \in Q : HRHolderOK(v, b)'
    BY DEF HRInvHolder
  <2>1. PICK a \in HRACH : a.term = b.term /\ a.entries = b.entries
    BY <1>HACH
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2>3. HRCommitCfgOK(a, C)'
    <3>1. CASE C = HRCfgOf(a.entries)
      BY <3>1 DEF HRCommitCfgOK
    <3>2. CASE HRCaseB(a, C)
      BY <3>2, <1>CB DEF HRCommitCfgOK
    <3> QED BY <2>2, <3>1, <3>2 DEF HRCommitCfgOK
  <2>4. HRCommitCfgOK(b, C)'
    <3>1. CASE C = HRCfgOf(a.entries)
      BY <3>1 DEF HRCommitCfgOK
    <3>2. CASE HRCaseB(a, C)'
      BY <3>2 DEF HRCommitCfgOK, HRCaseB
    <3> QED BY <2>3, <3>1, <3>2 DEF HRCommitCfgOK
  <2>5. \A v \in Q : HRHolderOK(v, b)'
    <3> SUFFICES ASSUME NEW v \in Q PROVE HRHolderOK(v, b)'
      OBVIOUS
    <3>1. HRHolderOK(v, a)'
      BY <2>2, <1>HV
    <3> QED BY <3>1 DEF HRHolderOK, HRHolds
  <2> QED BY <2>2, <2>4, <2>5
<1>37. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>0. /\ l # i /\ state[l] = Leader /\ log'[l] = log[l] /\ currentTerm'[l] = currentTerm[l]
        /\ k \in 1..Len(log[l]) /\ k \in Nat /\ currentTerm[l] \in Nat /\ HRTermEntry(l, k)
    BY <1>3, HRRolesDistinct, <1>2, <1>CT2 DEF HRTermEntry
  <2> USE <2>0
  <2>1. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY DEF HRInvAck, HRInv
  <2>2. \A v \in HRAcks(l, k)' : v \in HRAcks(l, k) \/ (v = i /\ l = src /\ currentTerm[l] = T /\ k <= K0)
    <3> SUFFICES ASSUME NEW v \in HRAcks(l, k)', v \notin HRAcks(l, k)
                 PROVE  v = i /\ l = src /\ currentTerm[l] = T /\ k <= K0
      OBVIOUS
    <3>1. v \in Server /\ ~(matchIndex[l][v] >= k)
      BY <1>1 DEF HRAcks
    <3> USE <3>1
    <3>2. PICK m2 \in DOMAIN messages' :
             /\ m2.mtype = AppendEntriesResponse /\ m2.msubtype = "replicate"
             /\ m2.msuccess = TRUE /\ m2.msource = v /\ m2.mdest = l
             /\ m2.mterm = currentTerm'[l] /\ m2.mmatchIndex >= k
      BY <1>1 DEF HRAcks
    <3> USE <3>2
    <3>3. m2 \notin DOMAIN messages
      BY DEF HRAcks
    <3>4. m2 = rsp
      BY <3>3, <1>4
    <3>5. v = i /\ l = src /\ currentTerm[l] = T /\ K0 >= k
      BY <3>4
    <3> QED BY <3>5, <1>0
  <2>3. HRAckLog(l, k)'
    <3> SUFFICES ASSUME NEW v \in HRAcks(l, k)'
                 PROVE  /\ currentTerm'[v] >= currentTerm'[l]
                        /\ \/ HRHasK(log'[v], log'[l], k)
                           \/ \E e \in electionHistory' :
                                 currentTerm'[l] < e.term /\ e.term <= currentTerm'[v]
                                 /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRAckLog
    <3>0. v \in Server
      BY DEF HRAcks
    <3>1. CASE v \in HRAcks(l, k)
      <4>1. /\ currentTerm[v] >= currentTerm[l]
            /\ \/ HRHasK(log[v], log[l], k)
               \/ \E e \in electionHistory :
                     currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
        BY <3>1, <2>1 DEF HRAckLog
      <4>2. currentTerm'[v] >= currentTerm'[l]
        BY <4>1, <3>0, <1>CT2
      <4>3. CASE \E e \in electionHistory :
                    currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
        <5>1. PICK e \in electionHistory :
                 currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
          BY <4>3
        <5> USE <5>1
        <5>2. e.term \in Nat
          BY <1>HT
        <5>3. e.term <= currentTerm'[v] /\ e \in electionHistory'
          BY <5>2, <3>0, <1>CT2, <1>RE
        <5> QED BY <5>3, <4>2
      <4>4. CASE HRHasK(log[v], log[l], k) /\ v # i
        BY <4>4, <4>2, <3>0, <1>2
      <4>5. CASE HRHasK(log[v], log[l], k) /\ v = i
        <5>0. T >= currentTerm[l] /\ HRHasK(log[i], log[l], k)
          BY <4>1, <4>5, <1>0
        <5>1. CASE T = currentTerm[l]
          <6>1. src = l
            <7>1. PICK el \in electionHistory : el.server = l /\ el.term = currentTerm[l]
              BY DEF HRInvLeader, HRLdrA, HRInv
            <7> USE <7>1
            <7>2. el = em
              BY <5>1, <1>EMT DEF HRInvElectU, HRInv
            <7> QED BY <7>2, <1>EMT
          <6>2. currentTerm[src] = T
            BY <6>1, <5>1
          <6>3. /\ HRPre(em.entries, log[l])
                /\ \A r \in (Len(em.entries)+1)..Len(log[l]) : log[l][r].term = T
            BY <6>1, <6>2, <1>LR
          <6>4. log[l] \in HRLogs
            BY DEF HRLogs
          <6>5. \A j \in 1..Len(ents) : prev + j <= Len(log[l]) => ents[j] = log[l][prev + j]
            BY <6>3, <6>4, <1>B, <1>0, <1>EMT, HRWinAgree
          <6>6. \A j \in 1..Len(ents) : prev + j <= k => ents[j] = log[l][prev + j]
            BY LenProperties, <6>5, <1>0 DEF HRTypeOK
          <6>7. HRHasK(nlog, log[l], k)
            BY <6>6, <5>0, <1>0, <1>LO, HRMergeAgree
          <6> QED BY <6>7, <4>2, <4>5, <1>3
        <5>2. CASE T > currentTerm[l]
          <6>1. CASE ~HRHasK(em.entries, log[l], k)
            BY <5>2, <1>EMT, <1>RE, <1>3, <1>0, <6>1, <4>2, <4>5
          <6>2. CASE HRHasK(em.entries, log[l], k)
            <7>1. \A j \in 1..Len(ents) : prev + j <= k => ents[j] = log[l][prev + j]
              <8> SUFFICES ASSUME NEW j \in 1..Len(ents), prev + j <= k PROVE ents[j] = log[l][prev + j]
                OBVIOUS
              <8>1. k <= Len(em.entries) /\ \A r \in 1..k : em.entries[r] = log[l][r]
                BY <6>2 DEF HRHasK
              <8> USE <8>1
              <8>2. prev + j <= Len(em.entries) /\ prev + j \in 1..k
                BY <1>0, <1>EMT
              <8> USE <8>2
              <8>3. ents[j] = em.entries[prev + j]
                BY <1>EMT
              <8> QED BY <8>3
            <7>2. HRHasK(nlog, log[l], k)
              BY <7>1, <5>0, <1>0, <1>LO, HRMergeAgree
            <7> QED BY <7>2, <4>2, <4>5, <1>3
          <6> QED BY <6>1, <6>2
        <5>3. T = currentTerm[l] \/ T > currentTerm[l]
          BY <5>0, <1>0
        <5> QED BY <5>1, <5>2, <5>3
      <4> QED BY <4>1, <4>3, <4>4, <4>5
    <3>2. CASE v \notin HRAcks(l, k)
      <4>1. v = i /\ l = src /\ currentTerm[l] = T /\ k <= K0
        BY <3>2, <2>2
      <4>2. currentTerm'[i] = T /\ log'[i] = nlog
        BY <1>3
      <4>3. currentTerm[src] = T /\ log'[l] = log[src]
        BY <4>1
      <4>4. /\ HRPre(em.entries, log[src])
            /\ \A r \in (Len(em.entries)+1)..Len(log[src]) : log[src][r].term = T
        BY <4>3, <1>LR
      <4>5. k <= Len(log[src]) /\ k <= Len(nlog) /\ k \in Nat /\ k <= K0
        BY <4>1, <1>MF, <1>0
      <4> USE <4>5
      <4>5b. log[src] \in Seq(HREntry) /\ Len(log[src]) \in Nat
        BY <1>0, LenProperties DEF HRTypeOK
      <4>6. HRWin(log[src], em, k)
        BY <4>4, <4>5b, <1>EMT DEF HRWin, HRPre
      <4>7. HRWin(nlog, em, k)
        BY <1>W1, <1>0 DEF HRWin
      <4>8. \A r \in 1..k : HRInPE(r, nlog[r]) /\ HRInPE(r, log[src][r])
        <5> SUFFICES ASSUME NEW r \in 1..k PROVE HRInPE(r, nlog[r]) /\ HRInPE(r, log[src][r])
          OBVIOUS
        <5>1. r \in 1..Len(nlog) /\ r \in 1..Len(log[src])
          BY <4>5b, <1>MF
        <5> USE <5>1
        <5>2. log[src] \in HRLogs
          BY <1>0 DEF HRLogs
        <5>3. HRInPE(r, log[src][r])
          BY <5>2 DEF HRInPE
        <5> QED BY <5>3, <1>PE0
      <4>9. \A r \in 1..k : nlog[r] = log[src][r]
        BY <4>6, <4>7, <4>8, <1>EMT, HRWinEq DEF HRInv
      <4>10. HRHasK(log'[v], log'[l], k)
        BY <4>1, <4>2, <4>3, <4>9 DEF HRHasK
      <4>11. currentTerm'[v] >= currentTerm'[l]
        BY <4>1, <4>2, <1>0
      <4> QED BY <4>10, <4>11
    <3> QED BY <3>1, <3>2
  <2>4. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                        T2 > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T2, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T2 /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>CT2 DEF HRVoteLog
    <3>0. v \in Server
      BY DEF HRAcks
    <3>1. c # i /\ state[c] = Candidate /\ currentTerm[c] = T2 /\ log'[c] = log[c] /\ HRVF(v, T2, c)
      BY <1>3, HRRolesDistinct, <3>0, <1>2, <1>VF
    <3>2. CASE v \in HRAcks(l, k)
      BY <3>1, <3>2, <2>1, <1>RE DEF HRVoteLog
    <3>3. CASE v \notin HRAcks(l, k)
      <4>1. v = i /\ currentTerm[l] = T
        BY <3>3, <2>2
      <4>2. T2 > T /\ T >= currentTerm[i] /\ currentTerm[i] \in Nat
        BY <4>1, <1>0
      <4>3. HRVF(i, T2, c)
        BY <3>1, <4>1
      <4>4. CASE HRVFSent(i, T2, c)
        BY <4>4, <1>0, <4>2 DEF HRInvVote, HRInv
      <4>5. CASE pendingVote[i] # Nil /\ pendingVote[i] = [candidate |-> c, term |-> T2]
        BY <4>5, <1>0, <4>2 DEF HRInvTerm, HRTermOK, HRInv
      <4> QED BY <4>3, <4>4, <4>5 DEF HRVF
    <3> QED BY <3>2, <3>3
  <2>5. HRElecAck(l, k)'
    <3> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l],
                        ~HRHasK(e.entries, log'[l], k)
                 PROVE  \/ \E e2 \in electionHistory' :
                              currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                        \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                              /\ IsQuorum(Q, HRCfgOf(e.entries))
                              /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
      BY DEF HRElecAck
    <3>0. e \in electionHistory /\ HRCfgOf(e.entries) \subseteq Server
      BY <1>RE, <1>HT
    <3>1. \/ \E e2 \in electionHistory :
                currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
          \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                /\ IsQuorum(Q, HRCfgOf(e.entries))
                /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
      BY <3>0, <2>1 DEF HRElecAck
    <3>2. \A v \in Server : (currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k))
                             => (currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)')
      <4> SUFFICES ASSUME NEW v \in Server, currentTerm[v] > currentTerm[l], v \notin HRAcks(l, k)
                   PROVE  currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
        OBVIOUS
      <4>1. currentTerm'[v] > currentTerm'[l]
        BY <1>CT2
      <4>2. v \notin HRAcks(l, k)'
        <5> SUFFICES ASSUME v \in HRAcks(l, k)' PROVE FALSE
          OBVIOUS
        <5>1. v = i /\ currentTerm[l] = T
          BY <2>2
        <5> QED BY <5>1, <1>0
      <4> QED BY <4>1, <4>2
    <3>3. CASE \E e2 \in electionHistory :
                  currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
      BY <3>3, <1>RE
    <3>4. CASE \E Q \in SUBSET HRCfgOf(e.entries) :
                  /\ IsQuorum(Q, HRCfgOf(e.entries))
                  /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
      <4>1. PICK Q \in SUBSET HRCfgOf(e.entries) :
                  /\ IsQuorum(Q, HRCfgOf(e.entries))
                  /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
        BY <3>4
      <4> USE <4>1
      <4>2. \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
        BY <3>0, <3>2
      <4> QED BY <4>2
    <3> QED BY <3>1, <3>3, <3>4
  <2> QED BY <2>3, <2>4, <2>5
<1>38. HRInvCfgS'
  <2> SUFFICES ASSUME NEW s \in Server
               PROVE  latestConfig'[s] = HRCfgOf(log'[s]) /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
    BY DEF HRInvCfgS
  <2>1. CASE s = i
    BY <2>1, <1>3
  <2>2. CASE s # i
    BY <2>2, <1>2 DEF HRInvCfgS, HRInv
  <2> QED BY <2>1, <2>2
<1>39. HRInvCfgE'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW x, HRInPE(n, x)', x.type = ConfigEntry PROVE HRCfgEntryOK(x, n)'
    BY DEF HRInvCfgE
  <2>1. HRInPE(n, x)
    BY <1>PE
  <2>2. PICK a \in HRACH :
           /\ a.term = x.term
           /\ Len(a.entries) < n
           /\ HRAdj(HRCfgOf(a.entries), x.config)
           /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = x.term /\ Len(a.entries) < r /\ r < n)
                                       => z.type # ConfigEntry
    BY <2>1 DEF HRInvCfgE, HRCfgEntryOK, HRInv
  <2> USE <2>2
  <2>3. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = x.term /\ Len(a.entries) < r /\ r < n)
                                 => z.type # ConfigEntry
    BY <1>PE
  <2>4. a \in HRACH'
    BY <1>HACH
  <2> QED BY <2>3, <2>4 DEF HRCfgEntryOK
<1>40. HRInvCfgL'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
               PROVE  \/ latestConfigIndex'[s] <= commitIndex'[s]
                      \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
    BY DEF HRInvCfgL
  <2>1. s # i
    BY <1>3, HRRolesDistinct
  <2> USE <2>1
  <2>2. /\ state[s] = Leader
        /\ committedConfigIndex'[s] = committedConfigIndex[s] /\ latestConfigIndex'[s] = latestConfigIndex[s]
        /\ commitIndex'[s] = commitIndex[s] /\ log'[s] = log[s] /\ currentTerm'[s] = currentTerm[s]
    BY <1>1b, <1>2
  <2> QED BY <2>2 DEF HRInvCfgL, HRInv
<1> QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30,
           <1>31, <1>32, <1>33, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40 DEF HRInv

LEMMA HRCfgNone ==
  ASSUME NEW L \in Seq(HREntry), \A k \in 1..Len(L) : L[k].type # ConfigEntry
  PROVE  HRCfgOf(L) = Server
<1> USE SMTT("r30")
<1>1. /\ LastConfigIndex(L) \in 0..Len(L)
      /\ LastConfigIndex(L) # 0 => L[LastConfigIndex(L)].type = ConfigEntry
  BY HRConfigIdx
<1>2. LastConfigIndex(L) = 0
  BY <1>1
<1> QED BY <1>2 DEF HRCfgOf, ConfigAt

LEMMA HRCfgLast ==
  ASSUME NEW L \in Seq(HREntry), NEW q \in 1..Len(L), L[q].type = ConfigEntry,
         \A k \in (q+1)..Len(L) : L[k].type # ConfigEntry
  PROVE  HRCfgOf(L) = L[q].config
<1> USE SMTT("r30")
<1>1. /\ LastConfigIndex(L) \in 0..Len(L)
      /\ \A k \in 1..Len(L) : L[k].type = ConfigEntry => k <= LastConfigIndex(L)
      /\ LastConfigIndex(L) # 0 => L[LastConfigIndex(L)].type = ConfigEntry
  BY HRConfigIdx
<1>2. LastConfigIndex(L) = q
  BY <1>1
<1> QED BY <1>2 DEF HRCfgOf, ConfigAt

LEMMA HRCfgPrefix ==
  ASSUME NEW A \in Seq(HREntry), NEW L \in Seq(HREntry), HRPre(A, L),
         \A k \in (Len(A)+1)..Len(L) : L[k].type # ConfigEntry
  PROVE  HRCfgOf(A) = HRCfgOf(L)
<1> USE SMTT("r30")
<1>0. Len(A) \in Nat /\ Len(L) \in Nat /\ Len(A) <= Len(L) /\ \A k \in 1..Len(A) : A[k] = L[k]
  BY DEF HRPre
<1>1. CASE \A k \in 1..Len(A) : A[k].type # ConfigEntry
  BY <1>0, <1>1, HRCfgNone
<1>2. CASE \E k \in 1..Len(A) : A[k].type = ConfigEntry
  <2> DEFINE q == LastConfigIndex(A)
  <2>1. /\ q \in 0..Len(A)
        /\ \A k \in 1..Len(A) : A[k].type = ConfigEntry => k <= q
        /\ q # 0 => A[q].type = ConfigEntry
    BY HRConfigIdx
  <2>2. q \in 1..Len(A) /\ A[q].type = ConfigEntry /\ \A k \in (q+1)..Len(A) : A[k].type # ConfigEntry
    BY <2>1, <1>2
  <2> USE <2>2
  <2>3. HRCfgOf(A) = A[q].config
    BY HRCfgLast
  <2>4. q \in 1..Len(L) /\ L[q].type = ConfigEntry /\ \A k \in (q+1)..Len(L) : L[k].type # ConfigEntry
    BY <1>0
  <2>5. HRCfgOf(L) = L[q].config
    BY <2>4, HRCfgLast
  <2> QED BY <2>3, <2>5, <1>0
<1> QED BY <1>1, <1>2

HRClose(C1, C2) == C1 = C2 \/ HRAdj(C1, C2)

LEMMA HRQuorumInt ==
  ASSUME NEW C1 \in SUBSET Server, NEW C2 \in SUBSET Server, HRClose(C1, C2),
         NEW Q1 \in SUBSET C1, NEW Q2 \in SUBSET C2, IsQuorum(Q1, C1), IsQuorum(Q2, C2)
  PROVE  \E v \in Q1 : v \in Q2
<1> USE SMTT("r30")
<1>0. IsFiniteSet(Server)
  BY ServerDomain
<1>1. /\ IsFiniteSet(C1) /\ IsFiniteSet(C2) /\ IsFiniteSet(Q1) /\ IsFiniteSet(Q2)
      /\ Cardinality(Q1) <= Cardinality(C1) /\ Cardinality(Q2) <= Cardinality(C2)
  BY <1>0, FS_Subset
<1> USE <1>1
<1>2. /\ Cardinality(C1) \in Nat /\ Cardinality(C2) \in Nat
      /\ Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat
  BY FS_CardinalityType
<1>3. Cardinality(Q1) * 2 > Cardinality(C1) /\ Cardinality(Q2) * 2 > Cardinality(C2)
  BY DEF IsQuorum
<1>4. CASE C1 = C2
  <2>1. Cardinality(Q1) + Cardinality(Q2) > Cardinality(C1)
    BY <1>2, <1>3, <1>4
  <2>2. Q1 \cap Q2 # {}
    BY <2>1, <1>4, FS_MajoritiesIntersect
  <2> QED BY <2>2
<1>5. ASSUME NEW x \in Server, x \notin C1, C2 = C1 \cup {x}
      PROVE  \E v \in Q1 : v \in Q2
  <2>1. Cardinality(C2) = Cardinality(C1) + 1
    BY <1>5, FS_AddElement
  <2>2. Cardinality(Q1) + Cardinality(Q2) > Cardinality(C2)
    BY <1>2, <1>3, <2>1
  <2>3. Q1 \subseteq C2
    BY <1>5
  <2>4. Q1 \cap Q2 # {}
    BY <2>2, <2>3, FS_MajoritiesIntersect
  <2> QED BY <2>4
<1>6. ASSUME NEW x \in Server, x \in C1, C2 = C1 \ {x}
      PROVE  \E v \in Q1 : v \in Q2
  <2>1. Cardinality(C2) = Cardinality(C1) - 1
    BY <1>6, FS_RemoveElement
  <2>2. Cardinality(Q1) + Cardinality(Q2) > Cardinality(C1)
    BY <1>2, <1>3, <2>1
  <2>3. Q2 \subseteq C1
    BY <1>6
  <2>4. Q1 \cap Q2 # {}
    BY <2>2, <2>3, FS_MajoritiesIntersect
  <2> QED BY <2>4
<1> QED BY <1>4, <1>5, <1>6 DEF HRClose, HRAdj

LEMMA HRMono ==
  ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTermBnd,
         NEW L \in HRLogs, NEW i \in Nat, NEW j \in Nat, 1 <= i, i <= j, j <= Len(L)
  PROVE  L[i].term <= L[j].term
<1> USE SMTT("r30")
<1>0. L \in Seq(HREntry)
  BY HRLogsType
<1>1. PICK e \in electionHistory : /\ e.term = L[j].term
                                   /\ Len(e.entries) < j
                                   /\ HRPre(e.entries, L)
                                   /\ \A k \in (Len(e.entries)+1)..j : L[k].term = L[j].term
  BY DEF HRInvEP, HREPAt
<1> USE <1>1
<1>2. e \in HRRec
  BY HRLogsType
<1> USE <1>2
<1>3. L[i] \in HREntry /\ L[j] \in HREntry
  BY <1>0, ElementOfSeq
<1>4. CASE i > Len(e.entries)
  BY <1>4 DEF HRRec
<1>5. CASE i <= Len(e.entries)
  BY <1>5, <1>3 DEF HRPre, HRRec, HRInvTermBnd, HREntry
<1> QED BY <1>4, <1>5 DEF HRRec

LEMMA HRAnchIn ==
  ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTU, HRInvElectU,
         NEW a \in HRACH, NEW L \in HRLogs, Len(a.entries) <= Len(L),
         L[Len(a.entries)].term = a.term
  PROVE  HRPre(a.entries, L)
<1> USE SMTT("r30")
<1>1. /\ a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term
      /\ a \in HRRec
  BY HRAnchEP
<1> USE <1>1
<1>2. Len(a.entries) \in Nat
  BY DEF HRRec
<1>3. \A j \in 1..Len(a.entries) : a.entries[j] = L[j]
  BY <1>2, HRLM
<1> QED BY <1>3 DEF HRPre

LEMMA HRAnchChain ==
  ASSUME HRTypeOK, HRInvHist, HRInvEP, HRInvTU, HRInvElectU, HRInvLC,
         NEW a \in HRACH, NEW b \in HRACH, Len(a.entries) <= Len(b.entries)
  PROVE  HRPre(a.entries, b.entries) /\ a.term <= b.term
<1> USE SMTT("r30")
<1>1. PICK ea \in electionHistory :
        /\ ea.term = a.term /\ Len(ea.entries) < Len(a.entries)
        /\ HRPre(ea.entries, a.entries)
        /\ \A j \in (Len(ea.entries)+1)..Len(a.entries) : a.entries[j].term = a.term
  BY HRAnchEP
<1>2. PICK eb \in electionHistory :
        /\ eb.term = b.term /\ Len(eb.entries) < Len(b.entries)
        /\ HRPre(eb.entries, b.entries)
        /\ \A j \in (Len(eb.entries)+1)..Len(b.entries) : b.entries[j].term = b.term
  BY HRAnchEP
<1> USE <1>2
<1>3. /\ a \in HRRec /\ b \in HRRec /\ ea \in HRRec /\ eb \in HRRec
      /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term
      /\ a.entries \in HRLogs /\ b.entries \in HRLogs
  BY HRAnchEP, HRLogsType
<1> USE <1>3
<1>4. a.term <= b.term
  <2> SUFFICES ASSUME a.term > b.term PROVE FALSE
    BY DEF HRRec
  <2>1. HRPre(b.entries, ea.entries)
    BY <1>1 DEF HRInvLC
  <2> QED BY <2>1, <1>1 DEF HRPre, HRRec
<1> USE <1>4
<1>5. CASE a.term < b.term
  BY <1>5 DEF HRInvLC, HRPre, HRRec
<1>6. CASE a.term = b.term
  BY <1>1, <1>6, HRAnchIn DEF HRInvElectU, HRRec
<1> QED BY <1>5, <1>6 DEF HRRec

LEMMA HRAdjSym ==
  ASSUME NEW C1, NEW C2, HRAdj(C1, C2)
  PROVE  HRAdj(C2, C1)
<1>1. PICK x \in Server : \/ x \notin C1 /\ C2 = C1 \cup {x}
                          \/ x \in C1 /\ C2 = C1 \ {x}
  BY DEF HRAdj
<1>2. \/ x \notin C2 /\ C1 = C2 \cup {x}
      \/ x \in C2 /\ C1 = C2 \ {x}
  BY SMTT("r30"), <1>1
<1> QED BY <1>2 DEF HRAdj

LEMMA HRAnchorOfCfg ==
  ASSUME HRBase, NEW L \in HRLogs, NEW q \in 1..Len(L), L[q].type = ConfigEntry
  PROVE  \E aq \in HRACH :
            /\ aq.term = L[q].term
            /\ Len(aq.entries) < q
            /\ HRAdj(HRCfgOf(aq.entries), L[q].config)
            /\ HRPre(aq.entries, L)
            /\ \A k \in (Len(aq.entries)+1)..(q-1) : L[k].type # ConfigEntry
            /\ \A k \in Len(aq.entries)..q : L[k].term = L[q].term
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. L \in Seq(HREntry) /\ Len(L) \in Nat
  BY HRLogsType
<1>1. HRInPE(q, L[q])
  BY <1>0 DEF HRInPE
<1>2. HRCfgEntryOK(L[q], q)
  <2>1. q \in Nat /\ L[q].type = ConfigEntry
    BY <1>0
  <2>2. \A n \in Nat : \A x : (HRInPE(n, x) /\ x.type = ConfigEntry) => HRCfgEntryOK(x, n)
    BY DEF HRInvCfgE
  <2> QED BY <2>1, <2>2, <1>1
<1>3. PICK aq \in HRACH :
         /\ aq.term = L[q].term
         /\ Len(aq.entries) < q
         /\ HRAdj(HRCfgOf(aq.entries), L[q].config)
         /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = L[q].term /\ Len(aq.entries) < r /\ r < q)
                                     => z.type # ConfigEntry
  BY <1>2 DEF HRCfgEntryOK
<1> USE <1>3
<1>4. PICK eq \in electionHistory : /\ eq.term = L[q].term
                                    /\ Len(eq.entries) < q
                                    /\ HRPre(eq.entries, L)
                                    /\ \A j \in (Len(eq.entries)+1)..q : L[j].term = L[q].term
  BY DEF HRInvEP, HREPAt
<1>5. PICK ea \in electionHistory :
         /\ ea.term = aq.term /\ Len(ea.entries) < Len(aq.entries)
         /\ HRPre(ea.entries, aq.entries)
         /\ \A j \in (Len(ea.entries)+1)..Len(aq.entries) : aq.entries[j].term = aq.term
  BY HRAnchEP
<1>6. ea = eq
  BY <1>4, <1>5 DEF HRInvElectU
<1>7. /\ aq \in HRRec /\ Len(aq.entries) >= 1 /\ ea \in HRRec
  BY HRAnchEP, HRLogsType
<1> USE <1>7
<1>8. \A k \in Len(aq.entries)..q : L[k].term = L[q].term
  BY <1>4, <1>5, <1>6, <1>0 DEF HRRec
<1> USE <1>8
<1>9. HRPre(aq.entries, L)
  BY <1>0, HRAnchIn DEF HRRec
<1>10. \A k \in (Len(aq.entries)+1)..(q-1) : L[k].type # ConfigEntry
  <2> TAKE k \in (Len(aq.entries)+1)..(q-1)
  <2>1. HRInPE(k, L[k]) /\ L[k].term = L[q].term /\ k \in Nat
    BY <1>0 DEF HRInPE, HRRec
  <2> QED BY <2>1 DEF HRRec
<1> QED BY <1>9, <1>10

LEMMA HRCfgBeyond ==
  ASSUME HRBase, NEW L \in HRLogs, NEW n0 \in Nat, n0 <= Len(L), NEW a0, NEW C0,
         \/ n0 = 0 /\ C0 = Server
         \/ a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, L) /\ C0 = HRCfgOf(a0.entries),
         \A a \in HRACH : HRPre(a.entries, L) /\ Len(a.entries) < Len(L) => Len(a.entries) <= n0
  PROVE  \/ /\ \A k \in (n0+1)..Len(L) : L[k].type # ConfigEntry
            /\ HRCfgOf(L) = C0
         \/ \E q \in (n0+1)..Len(L) :
               /\ L[q].type = ConfigEntry /\ n0 >= 1 /\ a0 \in HRACH /\ L[q].term = a0.term
               /\ \A k \in (n0+1)..Len(L) : L[k].type = ConfigEntry => k = q
               /\ HRCfgOf(L) = L[q].config
               /\ HRAdj(C0, L[q].config)
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. L \in Seq(HREntry) /\ Len(L) \in Nat
  BY HRLogsType
<1>1. ASSUME NEW q \in (n0+1)..Len(L), L[q].type = ConfigEntry
      PROVE  /\ n0 >= 1 /\ a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, L)
             /\ C0 = HRCfgOf(a0.entries)
             /\ L[q].term = a0.term
             /\ \A k \in (n0+1)..(q-1) : L[k].type # ConfigEntry
             /\ HRAdj(C0, L[q].config)
  <2>1. PICK aq \in HRACH :
            /\ aq.term = L[q].term
            /\ Len(aq.entries) < q
            /\ HRAdj(HRCfgOf(aq.entries), L[q].config)
            /\ HRPre(aq.entries, L)
            /\ \A k \in (Len(aq.entries)+1)..(q-1) : L[k].type # ConfigEntry
            /\ \A k \in Len(aq.entries)..q : L[k].term = L[q].term
    BY <1>1, <1>0, HRAnchorOfCfg
  <2> USE <2>1
  <2>2. aq \in HRRec /\ Len(aq.entries) >= 1 /\ aq.entries[Len(aq.entries)].term = aq.term
    BY HRAnchEP
  <2> USE <2>2
  <2>3. Len(aq.entries) <= n0
    BY <1>0 DEF HRRec
  <2> USE <2>3
  <2>4. n0 >= 1 /\ a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, L) /\ C0 = HRCfgOf(a0.entries)
    BY DEF HRRec
  <2> USE <2>4
  <2>5. a0 \in HRRec /\ a0.entries[Len(a0.entries)].term = a0.term
    BY HRAnchEP
  <2> USE <2>5
  <2>6. L[n0] = a0.entries[n0]
    BY DEF HRPre, HRRec
  <2>7. L[q].term = a0.term
    BY <2>6 DEF HRRec
  <2>8. HRCfgOf(aq.entries) = HRCfgOf(a0.entries)
    BY HRCfgPrefix DEF HRPre, HRRec
  <2> QED BY <2>7, <2>8 DEF HRRec
<1>2. CASE \A k \in (n0+1)..Len(L) : L[k].type # ConfigEntry
  <2>1. HRCfgOf(L) = C0
    <3>1. CASE n0 = 0
      BY <3>1, HRAnchEP, <1>2, <1>0, HRCfgNone DEF HRRec
    <3>2. CASE n0 # 0
      BY <3>2, HRAnchEP, <1>2, <1>0, HRCfgPrefix DEF HRRec
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>2, <2>1
<1>3. CASE \E q \in (n0+1)..Len(L) : L[q].type = ConfigEntry
  <2>1. PICK q \in (n0+1)..Len(L) : L[q].type = ConfigEntry /\ \A k \in (q+1)..Len(L) : L[k].type # ConfigEntry
    <3>1. PICK q0 \in (n0+1)..Len(L) : L[q0].type = ConfigEntry
      BY <1>3
    <3> DEFINE P(d) == d \in Nat /\ q0 + d <= Len(L) /\ L[Len(L) - d].type = ConfigEntry
    <3>2. P(Len(L) - q0)
      BY <3>1, <1>0
    <3>3. \E d \in Nat : P(d) /\ \A d2 \in 0..d-1 : ~P(d2)
      <4>1. Len(L) - q0 \in Nat
        BY <3>1, <1>0
      <4> HIDE DEF P
      <4> QED BY <3>2, <4>1, SmallestNatural, IsaM("blast")
    <3>4. PICK d \in Nat : P(d) /\ \A d2 \in 0..d-1 : ~P(d2)
      BY <3>3
    <3> USE <3>4
    <3>5. Len(L) - d \in (n0+1)..Len(L) /\ L[Len(L) - d].type = ConfigEntry
      BY <3>1, <1>0
    <3> USE <3>5
    <3>6. \A k \in (Len(L) - d + 1)..Len(L) : L[k].type # ConfigEntry
      <4> TAKE k \in (Len(L) - d + 1)..Len(L)
      <4>1. Len(L) - k \in 0..d-1 /\ Len(L) - (Len(L) - k) = k
        BY <1>0
      <4> USE <4>1
      <4>2. ~P(Len(L) - k)
        OBVIOUS
      <4>3. q0 + (Len(L) - k) <= Len(L)
        BY <1>0
      <4> QED BY <4>2, <4>3, <1>0
    <3> QED BY <3>6
  <2> USE <2>1
  <2>2. \A k \in (n0+1)..Len(L) : L[k].type = ConfigEntry => k = q
    <3> TAKE k \in (n0+1)..Len(L)
    <3> SUFFICES ASSUME L[k].type = ConfigEntry, k # q PROVE FALSE
      OBVIOUS
    <3>1. k < q
      BY <1>0
    <3>2. \A kk \in (n0+1)..(q-1) : L[kk].type # ConfigEntry
      BY <1>1
    <3> QED BY <3>1, <3>2
  <2>3. HRCfgOf(L) = L[q].config
    BY <1>0, HRCfgLast
  <2>4. /\ n0 >= 1 /\ a0 \in HRACH /\ L[q].term = a0.term /\ HRAdj(C0, L[q].config)
    BY <1>1
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>2, <1>3

LEMMA HRCfgSamePos ==
  ASSUME HRBase, NEW L \in HRLogs, NEW M \in HRLogs, NEW a0 \in HRACH,
         HRPre(a0.entries, L), HRPre(a0.entries, M),
         NEW q \in (Len(a0.entries)+1)..Len(L), NEW q2 \in (Len(a0.entries)+1)..Len(M),
         L[q].type = ConfigEntry, M[q2].type = ConfigEntry,
         L[q].term = a0.term, M[q2].term = a0.term,
         \A k \in (Len(a0.entries)+1)..Len(L) : L[k].type = ConfigEntry => k = q,
         \A k \in (Len(a0.entries)+1)..Len(M) : M[k].type = ConfigEntry => k = q2
  PROVE  q = q2 /\ L[q] = M[q2]
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. /\ L \in Seq(HREntry) /\ M \in Seq(HREntry) /\ a0 \in HRRec
      /\ Len(a0.entries) >= 1 /\ a0.entries[Len(a0.entries)].term = a0.term
  BY HRLogsType, HRAnchEP
<1> DEFINE n0 == Len(a0.entries)
<1>1. n0 \in Nat /\ L[n0].term = a0.term /\ M[n0].term = a0.term
  BY <1>0 DEF HRPre, HRRec
<1>2. ASSUME NEW A \in HRLogs, NEW B \in HRLogs, HRPre(a0.entries, A), HRPre(a0.entries, B),
             NEW i \in (n0+1)..Len(A), NEW i2 \in (n0+1)..Len(B), i < i2,
             A[i].type = ConfigEntry, A[i].term = a0.term, B[i2].term = a0.term,
             \A k \in (n0+1)..Len(B) : B[k].type = ConfigEntry => k = i2
      PROVE  FALSE
  <2>0. A \in Seq(HREntry) /\ B \in Seq(HREntry)
    BY HRLogsType
  <2>1. B[n0].term = a0.term
    BY <1>0, <1>2 DEF HRPre, HRRec
  <2>8. Len(A) \in Nat /\ Len(B) \in Nat
    BY <2>0, LenProperties
  <2>9. i \in Nat /\ i2 \in Nat /\ n0 >= 1 /\ n0 <= i /\ i <= i2 /\ i2 <= Len(B) /\ i <= Len(A)
        /\ i <= Len(B) /\ 1 <= i /\ n0 \in Nat
    BY <1>0, <1>1, <1>2, <2>8 DEF HRRec
  <2> USE <2>9
  <2>2. B[n0].term <= B[i].term /\ B[i].term <= B[i2].term
    <3>1. B[n0].term <= B[i].term
      BY <1>2, HRMono
    <3>2. B[i].term <= B[i2].term
      BY <1>2, HRMono
    <3> QED BY <3>1, <3>2
  <2>3. B[i].term = A[i].term
    BY <2>1, <2>2, <1>2, <2>0, <1>0, ElementOfSeq DEF HREntry, HRRec
  <2>4. HRInPE(i, A[i]) /\ HRInPE(i, B[i])
    BY <1>2, <2>0, <1>1 DEF HRInPE
  <2>5. A[i] = B[i]
    BY <2>3, <2>4 DEF HRInvTU
  <2> QED BY <2>5, <1>2, <2>0, <1>1
<1>3. ~(q < q2)
  BY <1>2
<1>4. ~(q2 < q)
  BY <1>2
<1>5. q = q2
  BY <1>3, <1>4, <1>1
<1> USE <1>5
<1>6. HRInPE(q, L[q]) /\ HRInPE(q, M[q]) /\ q \in Nat
  BY <1>0, <1>1 DEF HRInPE
<1>7. \A n \in Nat : \A x, y : (HRInPE(n, x) /\ HRInPE(n, y) /\ x.term = y.term) => x = y
  BY DEF HRInvTU
<1> QED BY <1>6, <1>7

LEMMA HRCC ==
  ASSUME HRBase, NEW L \in HRLogs, NEW M \in HRLogs, NEW n0 \in Nat, n0 <= Len(L), n0 <= Len(M),
         NEW a0,
         n0 = 0 \/ (a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, L) /\ HRPre(a0.entries, M)),
         \A a \in HRACH : HRPre(a.entries, L) /\ Len(a.entries) < Len(L) => Len(a.entries) <= n0,
         \A a \in HRACH : HRPre(a.entries, M) /\ Len(a.entries) < Len(M) => Len(a.entries) <= n0
  PROVE  HRClose(HRCfgOf(L), HRCfgOf(M))
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1> DEFINE C0 == IF n0 = 0 THEN Server ELSE HRCfgOf(a0.entries)
<1>1. \/ n0 = 0 /\ C0 = Server
      \/ a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, L) /\ C0 = HRCfgOf(a0.entries)
  OBVIOUS
<1>2. \/ n0 = 0 /\ C0 = Server
      \/ a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, M) /\ C0 = HRCfgOf(a0.entries)
  OBVIOUS
<1> HIDE DEF C0
<1>3. \/ /\ \A k \in (n0+1)..Len(L) : L[k].type # ConfigEntry
         /\ HRCfgOf(L) = C0
      \/ \E q \in (n0+1)..Len(L) :
            /\ L[q].type = ConfigEntry /\ n0 >= 1 /\ a0 \in HRACH /\ L[q].term = a0.term
            /\ \A k \in (n0+1)..Len(L) : L[k].type = ConfigEntry => k = q
            /\ HRCfgOf(L) = L[q].config
            /\ HRAdj(C0, L[q].config)
  BY <1>1, HRCfgBeyond
<1>4. \/ /\ \A k \in (n0+1)..Len(M) : M[k].type # ConfigEntry
         /\ HRCfgOf(M) = C0
      \/ \E q \in (n0+1)..Len(M) :
            /\ M[q].type = ConfigEntry /\ n0 >= 1 /\ a0 \in HRACH /\ M[q].term = a0.term
            /\ \A k \in (n0+1)..Len(M) : M[k].type = ConfigEntry => k = q
            /\ HRCfgOf(M) = M[q].config
            /\ HRAdj(C0, M[q].config)
  BY <1>2, HRCfgBeyond
<1>5. CASE HRCfgOf(L) = C0 /\ HRCfgOf(M) = C0
  BY <1>5 DEF HRClose
<1>6. CASE HRCfgOf(L) = C0 /\ HRAdj(C0, HRCfgOf(M))
  BY <1>6 DEF HRClose
<1>7. CASE HRAdj(C0, HRCfgOf(L)) /\ HRCfgOf(M) = C0
  BY <1>7, HRAdjSym DEF HRClose
<1>8. ASSUME NEW q \in (n0+1)..Len(L), NEW q2 \in (n0+1)..Len(M),
             L[q].type = ConfigEntry, n0 >= 1, a0 \in HRACH, L[q].term = a0.term,
             \A k \in (n0+1)..Len(L) : L[k].type = ConfigEntry => k = q,
             HRCfgOf(L) = L[q].config,
             M[q2].type = ConfigEntry, M[q2].term = a0.term,
             \A k \in (n0+1)..Len(M) : M[k].type = ConfigEntry => k = q2,
             HRCfgOf(M) = M[q2].config
      PROVE  HRClose(HRCfgOf(L), HRCfgOf(M))
  BY <1>8, HRCfgSamePos DEF HRClose
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8

LEMMA HRLeaderRec ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, state[i] = Leader
  PROVE  \E e0 \in electionHistory :
            /\ e0.server = i /\ e0.term = currentTerm[i]
            /\ e0.entries \in Seq(HREntry) /\ HRPre(e0.entries, log[i])
            /\ \A r \in (Len(e0.entries)+1)..Len(log[i]) : log[i][r].term = e0.term
            /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = e0.term) => n <= Len(log[i])
            /\ \A m \in HRAE : m.mterm = e0.term => m.mprevLogIndex + Len(m.mentries) <= Len(log[i])
            /\ \A e \in electionHistory : e.term = currentTerm[i] => e = e0
<1>1. HRLdrA(i)
  BY DEF HRInv, HRInvLeader
<1>2. PICK e0 \in electionHistory : e0.server = i /\ e0.term = currentTerm[i]
  BY <1>1 DEF HRLdrA
<1> USE <1>2
<1>3. HRLRefOK(e0)
  BY DEF HRInv, HRInvLRef
<1>4. e0.entries \in Seq(HREntry)
  BY HRHistType DEF HRInv
<1>5. \A e \in electionHistory : e.term = currentTerm[i] => e = e0
  BY DEF HRInv, HRInvElectU
<1> QED BY <1>3, <1>4, <1>5 DEF HRLRefOK

LEMMA HRLongestAnch ==
  ASSUME HRBase, NEW M \in HRLogs
  PROVE  \E n0 \in Nat : \E a0 :
            /\ n0 <= Len(M)
            /\ n0 = 0 \/ (a0 \in HRACH /\ Len(a0.entries) = n0 /\ HRPre(a0.entries, M))
            /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
<1> USE DEF HRBase
<1>0. M \in Seq(HREntry) /\ Len(M) \in Nat
  BY HRLogsType, LenProperties
<1>1. \A a \in HRACH : a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
  <2> SUFFICES ASSUME NEW a \in HRACH PROVE a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
    OBVIOUS
  <2>1. a.entries \in HRLogs
    BY HRAnchEP
  <2> QED BY <2>1, HRLogsType, LenProperties
<1> DEFINE S == {Len(b.entries) : b \in {c \in HRACH : HRPre(c.entries, M)}}
<1>2. S \subseteq Nat /\ \A y \in S : y <= Len(M)
  BY <1>1 DEF HRPre
<1>3. CASE S = {}
  BY <1>3, <1>0
<1>4. CASE S # {}
  <2>1. SetMax(S) \in S /\ \A y \in S : SetMax(S) >= y
    BY <1>2, <1>4, <1>0, HRSetMaxProp
  <2> USE <2>1
  <2>2. PICK a0 \in HRACH : HRPre(a0.entries, M) /\ Len(a0.entries) = SetMax(S)
    OBVIOUS
  <2>3. \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= SetMax(S)
    BY <1>1
  <2>4. SetMax(S) \in Nat /\ SetMax(S) <= Len(M)
    BY <1>2
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>3, <1>4

LEMMA HRAnchPreTerm ==
  ASSUME HRBase, NEW a \in HRACH, NEW L \in HRLogs, HRPre(a.entries, L), NEW k \in 1..Len(L),
         Len(a.entries) <= k
  PROVE  a.term <= L[k].term /\ L[Len(a.entries)].term = a.term
<1> USE DEF HRBase
<1>1. Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.entries \in HRLogs
  BY HRAnchEP
<1> USE <1>1
<1>2. a.entries \in Seq(HREntry) /\ L \in Seq(HREntry)
  BY HRLogsType
<1>3. Len(a.entries) \in Nat /\ Len(L) \in Nat
  BY <1>2, LenProperties
<1> USE <1>3
<1>4. L[Len(a.entries)] = a.entries[Len(a.entries)] /\ Len(a.entries) \in 1..Len(L)
  BY SMTT("r30") DEF HRPre
<1> USE <1>4
<1>5. L[Len(a.entries)].term <= L[k].term
  BY HRMono
<1> QED BY <1>5

LEMMA HREPPre ==
  ASSUME HRTypeOK, HRInvHist, NEW L \in Seq(HREntry), NEW A \in Seq(HREntry), HRPre(A, L),
         NEW n \in 1..Len(A), HREPAt(L, n)
  PROVE  HREPAt(A, n)
<1> USE SMTT("r30")
<1>1. PICK e \in electionHistory :
         /\ e.term = L[n].term
         /\ Len(e.entries) < n
         /\ HRPre(e.entries, L)
         /\ \A j \in (Len(e.entries)+1)..n : L[j].term = L[n].term
  BY DEF HREPAt
<1> USE <1>1
<1>2. e.entries \in Seq(HREntry) /\ Len(e.entries) \in Nat /\ Len(A) \in Nat /\ Len(L) \in Nat
  BY HRHistType, LenProperties
<1> USE <1>2
<1>3. \A j \in 1..n : A[j] = L[j]
  BY DEF HRPre
<1> USE <1>3
<1>4. HRPre(e.entries, A)
  BY DEF HRPre
<1>5. e.term = A[n].term /\ \A j \in (Len(e.entries)+1)..n : A[j].term = A[n].term
  OBVIOUS
<1> QED BY <1>4, <1>5 DEF HREPAt

LEMMA HRLeaderAnch ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, state[i] = Leader, NEW a \in HRACH, a.term = currentTerm[i]
  PROVE  HRPre(a.entries, log[i]) /\ Len(a.entries) <= commitIndex[i]
<1> USE SMTT("r30")
<1>B. HRBase
  BY DEF HRInv, HRBase
<1> USE <1>B
<1>1. Len(a.entries) <= commitIndex[i]
  BY DEF HRInv, HRInvLeader, HRLdrD
<1>2. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
  BY HRAnchEP, HRLogsType, LenProperties DEF HRBase
<1>3. commitIndex[i] \in Nat /\ commitIndex[i] > 0
  BY <1>1, <1>2 DEF HRTypeOK
<1>4. PICK a2 \in HRACH : /\ a2.term <= currentTerm[i] /\ Len(a2.entries) = commitIndex[i]
                          /\ HRPre(a2.entries, log[i])
  BY <1>3 DEF HRInv, HRInvCI
<1> USE <1>4
<1>5. HRPre(a.entries, a2.entries)
  BY <1>1, HRAnchChain DEF HRBase
<1>6. a2.entries \in Seq(HREntry) /\ log[i] \in Seq(HREntry)
  BY HRAnchEP, HRLogsType DEF HRBase, HRTypeOK
<1> QED BY <1>5, <1>1, <1>2, <1>6, LenProperties DEF HRPre

LEMMA HRCommitLC ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, state[i] = Leader,
         NEW N \in 1..Len(log[i]), log[i][N].term = currentTerm[i],
         IsQuorum(({i} \cup {s \in Server : matchIndex[i][s] >= N}) \cap latestConfig[i], latestConfig[i])
  PROVE  \A e \in electionHistory : e.term > currentTerm[i] => HRHasK(e.entries, log[i], N)
<1> USE SMTT("r30")
<1> DEFINE T == currentTerm[i]
<1> DEFINE M == log[i]
<1> DEFINE C == latestConfig[i]
<1> DEFINE Q == ({i} \cup {s \in Server : matchIndex[i][s] >= N}) \cap C
<1>B. HRBase
  BY DEF HRInv, HRBase
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ T \in Nat /\ M \in HRLogs /\ M \in Seq(HREntry) /\ Len(M) \in Nat
      /\ N \in Nat /\ 1 <= N /\ N <= Len(M)
      /\ C = HRCfgOf(M) /\ C \subseteq Server /\ Q \subseteq C /\ IsQuorum(Q, C)
      /\ HRTermEntry(i, N)
  BY LenProperties DEF HRTypeOK, HRLogs, HRInv, HRInvCfgS, HRTermEntry
<1>AK. HRAckLog(i, N) /\ HRVoteLog(i, N) /\ HRElecAck(i, N)
  BY <1>0 DEF HRInv, HRInvAck
<1>QA. \A v \in Q : v = i \/ v \in HRAcks(i, N)
  BY DEF HRAcks
<1>ER. PICK ei \in electionHistory :
          /\ ei.server = i /\ ei.term = T /\ ei.entries \in Seq(HREntry)
          /\ HRPre(ei.entries, M) /\ \A r \in (Len(ei.entries)+1)..Len(M) : M[r].term = ei.term
          /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = ei.term) => n <= Len(M)
  BY HRLeaderRec
<1>AT. \A a \in HRACH : /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                        /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
  <2> SUFFICES ASSUME NEW a \in HRACH
               PROVE  /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                      /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
    OBVIOUS
  <2>1. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a \in HRRec
    BY <1>B, HRAnchEP DEF HRBase
  <2> USE <2>1
  <2>2. a.entries \in Seq(HREntry)
    BY <1>B, HRLogsType DEF HRBase
  <2> QED BY <2>2, LenProperties DEF HRRec
<1>PT. \A A, B, D : HRPre(A, B) /\ HRPre(B, D) /\ Len(A) \in Nat /\ Len(B) \in Nat /\ Len(D) \in Nat
                     => HRPre(A, D)
  BY DEF HRPre
<1>L0. \E n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>B, <1>0, HRLongestAnch
<1>L1. PICK n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L0
<1>L. PICK a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L1
<1> SUFFICES ASSUME NEW e \in electionHistory, e.term > T, ~HRHasK(e.entries, M, N) PROVE FALSE
  OBVIOUS
<1> DEFINE P(t) == \E ee \in electionHistory : ee.term = t /\ t > T /\ ~HRHasK(ee.entries, M, N)
<1>M. PICK b \in electionHistory :
         /\ b.term > T /\ ~HRHasK(b.entries, M, N)
         /\ \A b2 \in electionHistory : (b2.term > T /\ b2.term < b.term) => HRHasK(b2.entries, M, N)
  <2>1. e.term \in Nat /\ P(e.term)
    BY <1>HT
  <2>2. \E k \in Nat : P(k) /\ \A k2 \in 0..k-1 : ~P(k2)
    <3> HIDE DEF P
    <3> QED BY <2>1, SmallestNatural, IsaM("blast")
  <2>3. PICK k \in Nat : P(k) /\ \A k2 \in 0..k-1 : ~P(k2)
    BY <2>2
  <2> USE <2>3
  <2>4. PICK b \in electionHistory : b.term = k /\ k > T /\ ~HRHasK(b.entries, M, N)
    OBVIOUS
  <2> USE <2>4
  <2>5. \A b2 \in electionHistory : (b2.term > T /\ b2.term < b.term) => HRHasK(b2.entries, M, N)
    <3> SUFFICES ASSUME NEW b2 \in electionHistory, b2.term > T, b2.term < b.term
                 PROVE  HRHasK(b2.entries, M, N)
      OBVIOUS
    <3>1. b2.term \in 0..k-1
      BY <1>HT, <1>0
    <3>2. ~P(b2.term)
      BY <3>1
    <3> QED BY <3>2
  <2> QED BY <2>5
<1>BT. /\ b.entries \in HRLogs /\ b.entries \in Seq(HREntry) /\ Len(b.entries) \in Nat
       /\ HRCfgOf(b.entries) \subseteq Server /\ b.term \in Nat
       /\ \A j \in 1..Len(b.entries) : b.entries[j].term < b.term
  BY <1>HT, LenProperties DEF HRLogs, HRInv, HRInvTermBnd
<1>QB. PICK Qb \in SUBSET HRCfgOf(b.entries) :
          /\ IsQuorum(Qb, HRCfgOf(b.entries))
          /\ \A v \in Qb : currentTerm[v] > T /\ v \notin HRAcks(i, N)
  BY <1>AK, <1>M DEF HRElecAck
<1>4. n0 >= 1 => /\ a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
                 /\ HRPre(a1.entries, b.entries)
  <2> SUFFICES ASSUME n0 >= 1
               PROVE  /\ a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
                      /\ HRPre(a1.entries, b.entries)
    OBVIOUS
  <2>1. a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
    BY <1>L
  <2> USE <2>1
  <2>2. a1.term <= M[n0].term
    BY <1>L, <1>0, <1>B, HRAnchPreTerm
  <2>3. a1.term < b.term
    BY <1>L, <1>0, <1>AT, HRSeqTerms, <2>2, <1>M, <1>BT DEF HRInv, HRInvTermBnd
  <2> QED BY <2>3 DEF HRInv, HRInvLC
<1>5. \A a \in HRACH : HRPre(a.entries, b.entries) /\ Len(a.entries) < Len(b.entries)
                         => Len(a.entries) <= n0
  <2> SUFFICES ASSUME NEW a \in HRACH, HRPre(a.entries, b.entries), Len(a.entries) < Len(b.entries)
               PROVE  Len(a.entries) <= n0
    OBVIOUS
  <2>0. /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
        /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
    BY <1>AT
  <2> USE <2>0
  <2>1. a.term < b.term
    BY <1>BT, <1>B, HRAnchPreTerm, HRSeqTerms
  <2>2. HRPre(a.entries, M)
    <3>1. CASE a.term < T
      BY <3>1, <1>ER, LenProperties, <1>PT, <1>0 DEF HRInv, HRInvLC
    <3>2. CASE a.term = T
      <4>1. PICK e1 \in electionHistory :
               /\ e1.term = a.term /\ Len(e1.entries) < Len(a.entries)
               /\ HRPre(e1.entries, a.entries)
               /\ \A j \in (Len(e1.entries)+1)..Len(a.entries) : a.entries[j].term = a.term
        BY <1>B, HRAnchEP DEF HRBase
      <4>2. e1 = ei
        BY <4>1, <3>2, <1>ER DEF HRInv, HRInvElectU
      <4>3. HRInPE(Len(a.entries), a.entries[Len(a.entries)])
        BY DEF HRInPE
      <4>4. Len(a.entries) <= Len(M)
        BY <4>3, <3>2, <1>ER
      <4> USE <4>4
      <4>5. M[Len(a.entries)].term = a.term
        BY <4>1, <4>2, <1>ER, <1>0, LenProperties, <3>2
      <4> QED BY <4>5, <1>B, <1>0, HRAnchIn DEF HRBase
    <3>3. CASE a.term > T
      <4>1. PICK e1 \in electionHistory :
               /\ e1.term = a.term /\ Len(e1.entries) < Len(a.entries)
               /\ HRPre(e1.entries, a.entries)
        BY <1>B, HRAnchEP DEF HRBase
      <4> USE <4>1
      <4>2. HRHasK(e1.entries, M, N)
        BY <3>3, <2>1, <1>M
      <4>3. HRHasK(b.entries, M, N)
        BY <1>HT, LenProperties, <4>2, <1>BT, <1>0 DEF HRHasK, HRPre
      <4> QED BY <4>3, <1>M
    <3> QED BY <3>1, <3>2, <3>3, <1>0
  <2> QED BY <2>2, <1>L
<1>6. HRClose(HRCfgOf(b.entries), HRCfgOf(M))
  <2>1. \A a \in HRACH : HRPre(a.entries, M) /\ Len(a.entries) < Len(M) => Len(a.entries) <= n0
    BY <1>L
  <2>2. n0 <= Len(b.entries) /\ n0 <= Len(M)
    <3>1. CASE n0 >= 1
      BY <3>1, <1>4, <1>L, <1>BT, <1>AT DEF HRPre
    <3>2. CASE ~(n0 >= 1)
      BY <3>2, <1>BT, <1>L
    <3> QED BY <3>1, <3>2
  <2>3. n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, b.entries)
                   /\ HRPre(a1.entries, M))
    BY <1>4, <1>L
  <2> QED BY <1>B, <1>BT, <1>0, <1>5, <2>1, <2>2, <2>3, HRCC
<1>7. \E v \in Qb : v \in Q
  BY <1>6, <1>QB, <1>BT, <1>0, HRQuorumInt
<1>8. PICK v \in Qb : v \in Q
  BY <1>7
<1>9. currentTerm[v] > T /\ v \notin HRAcks(i, N) /\ (v = i \/ v \in HRAcks(i, N))
  BY <1>8, <1>QB, <1>QA
<1> QED BY <1>9, <1>0

LEMMA HRInvAdvance ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, AdvanceCommitIndex(i), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE T == currentTerm[i]
<1> DEFINE ag(idx) == {i} \cup {s \in Server : matchIndex[i][s] >= idx}
<1> DEFINE aIdx == {idx \in (commitIndex[i]+1)..LastLogIndex(i) :
                       /\ IsQuorum(ag(idx) \cap latestConfig[i], latestConfig[i])
                       /\ log[i][idx].term = currentTerm[i]}
<1> DEFINE N == SetMax(aIdx)
<1> DEFINE cnew == [server |-> i, term |-> T, entries |-> SubSeq(log[i], 1, N)]
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>B. HRBase
  BY DEF HRBase, HRInv
<1>0. /\ state[i] = Leader /\ aIdx # {}
      /\ commitIndex' = [commitIndex EXCEPT ![i] = N]
      /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
            IF latestConfigIndex[i] <= N THEN latestConfigIndex[i] ELSE committedConfigIndex[i]]
      /\ \/ state' = state
         \/ state' = [state EXCEPT ![i] = Follower]
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ log' = log
      /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex /\ votesGranted' = votesGranted
      /\ messages' = messages /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY DEF AdvanceCommitIndex, leaderVars, candidateVars, persistVars
<1>CT. /\ T \in Nat /\ log[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat /\ commitIndex[i] \in Nat
       /\ log[i] \in HRLogs
       /\ \A s \in Server : currentTerm[s] \in Nat
       /\ latestConfig[i] \subseteq Server
       /\ \A j \in 1..Len(log[i]) : log[i][j].term \in Nat
  BY LenProperties, HRSeqTerms DEF HRTypeOK, HRLogs
<1>1. /\ N \in aIdx
      /\ N \in Nat /\ N >= 1 /\ N > commitIndex[i] /\ N <= Len(log[i]) /\ N \in 1..Len(log[i])
      /\ IsQuorum(ag(N) \cap latestConfig[i], latestConfig[i])
      /\ log[i][N].term = T
  <2>1. aIdx \subseteq Nat /\ \A x \in aIdx : x <= Len(log[i])
    BY <1>CT DEF LastLogIndex
  <2>2. N \in aIdx
    <3>1. /\ aIdx \in SUBSET Nat /\ Len(log[i]) \in Nat
          /\ \A x \in aIdx : x <= Len(log[i])
          /\ aIdx # {}
      BY <2>1, <1>0, <1>CT
    <3> HIDE DEF aIdx
    <3> QED BY <3>1, HRSetMaxProp
  <2>3. \A x \in aIdx : /\ x \in Nat /\ x >= 1 /\ x > commitIndex[i] /\ x <= Len(log[i])
                        /\ x \in 1..Len(log[i])
                        /\ IsQuorum(ag(x) \cap latestConfig[i], latestConfig[i])
                        /\ log[i][x].term = T
    BY <1>CT DEF LastLogIndex
  <2> HIDE DEF N, aIdx
  <2> QED BY ZenonT(30), <2>2, <2>3
<1>ST. \A s \in Server : state'[s] = state[s] \/ (s = i /\ state'[s] = Follower)
  BY <1>0 DEF HRTypeOK
<1>STC. \A s \in Server : /\ state'[s] = Candidate => state[s] = Candidate
                          /\ state'[s] = Leader => state[s] = Leader
                          /\ state'[s] # Follower => state[s] # Follower
  BY <1>ST, HRRolesDistinct
<1>2. /\ commitIndex'[i] = N
      /\ \A s \in Server : s # i => commitIndex'[s] = commitIndex[s]
  BY <1>0 DEF HRTypeOK
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory \cup {cnew}
  <2> HIDE DEF N
  <2> DEFINE cp == [server |-> i, term |-> currentTerm'[i], entries |-> SubSeq(log'[i], 1, commitIndex'[i])]
  <2>1. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {}
    BY <1>STC
  <2>2. {k \in Server : commitIndex'[k] > commitIndex[k]} = {i}
    BY <1>1, <1>2, <1>CT DEF HRTypeOK
  <2>3. {[server |-> s, term |-> currentTerm'[s], entries |-> SubSeq(log'[s], 1, commitIndex'[s])] : s \in {i}}
          = {cp}
    BY IsaM("auto")
  <2>4. cp = cnew
    BY <1>0, <1>2
  <2>5. electionHistory' = electionHistory
    BY <2>1, IsaM("auto") DEF RecordEvents
  <2>6. commitHistory' = commitHistory \cup {cp}
    BY <2>2, <2>3, IsaM("auto") DEF RecordEvents
  <2> QED BY <2>4, <2>5, <2>6
<1>4. /\ cnew \in HRRec
      /\ cnew.entries \in Seq(HREntry) /\ Len(cnew.entries) = N
      /\ \A j \in 1..N : cnew.entries[j] = log[i][j]
      /\ HRPre(cnew.entries, log[i])
      /\ HRAnchored(cnew)
  BY <1>1, <1>CT, HRSubPre DEF HRRec, HRAnchored
<1>AT. \A a \in HRACH : /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                        /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
  <2> SUFFICES ASSUME NEW a \in HRACH
               PROVE  /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                      /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
    OBVIOUS
  <2>1. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a \in HRRec
    BY <1>B, HRAnchEP DEF HRBase
  <2> USE <2>1
  <2>2. a.entries \in Seq(HREntry)
    BY <1>B, HRLogsType DEF HRBase
  <2> QED BY <2>2, LenProperties DEF HRRec
<1>5. /\ HRLogs' = HRLogs \cup {cnew.entries}
      /\ HRACH' = HRACH \cup {cnew}
      /\ HRAE' = HRAE
  <2>1. HRLogs' = HRLogs \cup {cnew.entries}
    BY <1>0, <1>3, IsaM("auto") DEF HRLogs
  <2>2. HRACH' = HRACH \cup {cnew}
    BY <1>3, <1>4, IsaM("auto") DEF HRACH
  <2>3. HRAE' = HRAE
    BY <1>0 DEF HRAE
  <2> QED BY <2>1, <2>2, <2>3
<1>6. \A n, x : HRInPE(n, x)' <=> HRInPE(n, x)
  BY <1>4, <1>1, <1>CT, <1>5 DEF HRInPE
<1>7. \A v, c \in Server, T2 \in Nat : HRVFSent(v, T2, c)' => HRVFSent(v, T2, c)
  BY <1>0, <1>STC DEF HRVFSent
<1>8. \A v, c \in Server, T2 \in Nat : HRVF(v, T2, c)' => HRVF(v, T2, c)
  BY <1>7, <1>0 DEF HRVF
<1>9. \A v, c \in Server, T2 \in Nat : HRLocked(v, T2, c) => HRLocked(v, T2, c)'
  BY <1>8, <1>0 DEF HRLocked
<1>LC. \A e \in electionHistory : e.term > T => HRHasK(e.entries, log[i], N)
  <2>1. /\ state[i] = Leader /\ N \in 1..Len(log[i]) /\ log[i][N].term = currentTerm[i]
        /\ IsQuorum(({i} \cup {s \in Server : matchIndex[i][s] >= N}) \cap latestConfig[i], latestConfig[i])
    BY <1>0, <1>1
  <2> HIDE DEF N
  <2> QED BY ZenonT(30), <2>1, HRCommitLC
<1>LCP. \A e \in electionHistory : e.term > T => HRPre(cnew.entries, e.entries)
  <2> SUFFICES ASSUME NEW e \in electionHistory, e.term > T PROVE HRPre(cnew.entries, e.entries)
    OBVIOUS
  <2>1. HRHasK(e.entries, log[i], N) /\ Len(e.entries) \in Nat
    BY <1>LC, <1>HT, LenProperties
  <2> QED BY <2>1, <1>4, <1>1, <1>CT DEF HRHasK, HRPre
<1>HC. ASSUME NEW a, a = cnew, NEW Cc, Cc = latestConfig[i], NEW Qc, Qc = ag(N) \cap latestConfig[i]
       PROVE  /\ Qc \in SUBSET Server /\ Cc \in SUBSET Server
              /\ Qc \subseteq Cc /\ IsQuorum(Qc, Cc)
              /\ HRCommitCfgOK(a, Cc)'
              /\ \A v \in Qc : HRHolderOK(v, a)'
  <2>0. /\ Qc \in SUBSET Server /\ Cc \in SUBSET Server /\ Qc \subseteq Cc /\ IsQuorum(Qc, Cc)
        /\ Cc = HRCfgOf(log[i])
        /\ a.term = T /\ a.entries \in Seq(HREntry) /\ Len(a.entries) = N
        /\ \A j \in 1..N : a.entries[j] = log[i][j]
        /\ HRPre(a.entries, log[i])
    BY <1>HC, <1>1, <1>4, <1>CT DEF HRInvCfgS, HRInv
  <2>1. HRCommitCfgOK(a, Cc)'
    <3> DEFINE lci == latestConfigIndex[i]
    <3>0. /\ lci = LastConfigIndex(log[i]) /\ lci \in 0..Len(log[i])
          /\ \A k \in 1..Len(log[i]) : log[i][k].type = ConfigEntry => k <= lci
          /\ lci # 0 => log[i][lci].type = ConfigEntry
          /\ Cc = ConfigAt(log[i], lci)
      BY <2>0, <1>CT, HRConfigIdx DEF HRInvCfgS, HRInv, HRCfgOf
    <3>1. CASE lci <= N
      BY <3>0, <3>1, <1>1, <1>CT, <2>0, HRCfgPrefix DEF HRCommitCfgOK
    <3>2. CASE ~(lci <= N)
      <4>0. lci \in Nat /\ N < lci /\ lci <= Len(log[i]) /\ lci # 0 /\ lci \in 1..Len(log[i])
        BY <3>0, <3>2, <1>1, <1>CT
      <4>1. log[i][lci].type = ConfigEntry /\ Cc = log[i][lci].config
        BY <4>0, <3>0 DEF ConfigAt
      <4>2. log[i][lci].term = T
        BY <4>0, <1>1, <1>B, <1>CT, HRMono DEF HRBase, HRInvTermBnd, HRInv
      <4>3. HRCfgEntryOK(log[i][lci], lci)
        BY <4>0, <1>CT, <4>1 DEF HRInPE, HRInvCfgE, HRInv
      <4>4. PICK a2 \in HRACH :
               /\ a2.term = T
               /\ Len(a2.entries) < lci
               /\ HRAdj(HRCfgOf(a2.entries), log[i][lci].config)
               /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = T /\ Len(a2.entries) < r /\ r < lci)
                                          => z.type # ConfigEntry
        BY <4>3, <4>2 DEF HRCfgEntryOK
      <4>5. HRPre(a2.entries, log[i]) /\ Len(a2.entries) <= commitIndex[i]
        BY <4>4, <1>0, HRLeaderAnch
      <4>6. /\ a2.entries \in Seq(HREntry) /\ Len(a2.entries) \in Nat /\ Len(a2.entries) >= 1
            /\ Len(a2.entries) < N
        BY <4>5, <1>AT, <1>1, <1>CT
      <4>7. \A k \in (Len(a2.entries)+1)..N : log[i][k].term = T
        <5> SUFFICES ASSUME NEW k \in (Len(a2.entries)+1)..N PROVE log[i][k].term = T
          OBVIOUS
        <5>0. k \in 1..Len(log[i]) /\ Len(a2.entries) <= k /\ Len(a2.entries) \in 1..Len(log[i])
          BY <4>6, <1>1, <1>CT
        <5> USE <5>0
        <5>1. log[i][Len(a2.entries)].term = T
          BY <4>4, <4>5, <1>B, <1>CT, HRAnchPreTerm
        <5>2. log[i][Len(a2.entries)].term <= log[i][k].term
          BY <4>6, <1>B, <1>CT, HRMono DEF HRBase
        <5>3. log[i][k].term <= T
          BY DEF HRInvTermBnd, HRInv
        <5> QED BY <5>1, <5>2, <5>3, <1>CT
      <4>8. \A k \in (Len(a2.entries)+1)..N : log[i][k].type # ConfigEntry
        <5> SUFFICES ASSUME NEW k \in (Len(a2.entries)+1)..N PROVE log[i][k].type # ConfigEntry
          OBVIOUS
        <5>1. k \in Nat /\ k \in 1..Len(log[i]) /\ Len(a2.entries) < k /\ k < lci
          BY <4>6, <4>0, <1>1, <1>CT
        <5> USE <5>1
        <5>2. HRInPE(k, log[i][k])
          BY <1>CT DEF HRInPE
        <5> QED BY <5>2, <4>7, <4>4
      <4>9. HRCfgOf(a.entries) = HRCfgOf(a2.entries)
        BY <4>5, <4>6, <2>0, <1>1, <1>CT, <4>8, HRCfgPrefix DEF HRPre
      <4>10. HRCaseB(a, Cc)'
        <5>1. HRAdj(HRCfgOf(a.entries), Cc)
          BY <4>9, <4>4, <4>1
        <5>2. /\ a2 \in HRACH' /\ a2.term = a.term /\ HRPre(a2.entries, a.entries)
              /\ Len(a2.entries) < Len(a.entries)
              /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
          BY <1>5, <4>5, <4>6, <2>0, <1>1, <1>CT, <4>4, <4>8 DEF HRPre
        <5>3. lci \in Nat /\ Len(a.entries) < lci
          BY <4>0, <2>0
        <5>4. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
                 /\ (Len(a2.entries) < r /\ r < lci) => z.type # ConfigEntry
                 /\ r = lci => (z.type = ConfigEntry /\ z.config = Cc)
          <6> SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = a.term
                       PROVE  /\ (Len(a2.entries) < r /\ r < lci) => z.type # ConfigEntry
                              /\ r = lci => (z.type = ConfigEntry /\ z.config = Cc)
            OBVIOUS
          <6>1. HRInPE(r, z) /\ z.term = T
            BY <1>6, <2>0
          <6> USE <6>1
          <6>2. (Len(a2.entries) < r /\ r < lci) => z.type # ConfigEntry
            BY <4>4
          <6>3. r = lci => z = log[i][lci]
            <7>1. HRInPE(lci, log[i][lci])
              BY <4>0, <1>CT DEF HRInPE
            <7> SUFFICES ASSUME r = lci PROVE z = log[i][lci]
              OBVIOUS
            <7> QED BY <7>1, <4>2, <4>0 DEF HRInvTU, HRInv
          <6> QED BY <6>2, <6>3, <4>1
        <5>5. \A e \in electionHistory' : (e.term = a.term /\ currentTerm'[e.server] = a.term)
                                            => lci <= Len(log'[e.server])
          <6> SUFFICES ASSUME NEW e \in electionHistory', e.term = a.term, currentTerm'[e.server] = a.term
                       PROVE  lci <= Len(log'[e.server])
            OBVIOUS
          <6>1. PICK ei \in electionHistory : ei.server = i /\ ei.term = T
            BY <1>0 DEF HRInvLeader, HRLdrA, HRInv
          <6> USE <6>1
          <6>2. e = ei
            BY <1>3, <2>0 DEF HRInvElectU, HRInv
          <6> QED BY <6>2, <4>0, <1>0
        <5> QED BY <5>1, <5>2, <5>3, <5>4, <5>5 DEF HRCaseB
      <4> QED BY <4>10 DEF HRCommitCfgOK
    <3> QED BY <3>1, <3>2
  <2>2. \A v \in Qc : HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Qc PROVE HRHolderOK(v, a)'
      OBVIOUS
    <3>0. v \in Server /\ (v = i \/ matchIndex[i][v] >= N)
      BY <2>0, <1>HC
    <3>1. CASE v = i
      <4>1. HRHolds(v, a)'
        BY <3>1, <2>0, <1>0, <1>CT DEF HRHolds
      <4>2. \A c \in Server : \A T2 \in Nat :
               (state'[c] = Candidate /\ currentTerm'[c] = T2 /\ T2 > a.term /\ HRVF(v, T2, c)')
                  => HRPre(a.entries, log'[c])
        <5> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                            T2 > a.term, HRVF(v, T2, c)'
                     PROVE  FALSE
          OBVIOUS
        <5>1. HRVF(i, T2, c) /\ T2 > T
          BY <1>8, <3>1, <2>0
        <5>2. pendingVote[i] = Nil
          BY <1>0, HRRolesDistinct DEF HRInvTerm, HRInv, HRTermOK
        <5>3. HRVFSent(i, T2, c)
          BY <5>1, <5>2 DEF HRVF
        <5>4. currentTerm[i] >= T2
          BY <5>3, <1>CT DEF HRInvVote, HRInv
        <5> QED BY <5>4, <5>1, <1>CT
      <4> QED BY <4>1, <4>2, <1>0, <1>CT DEF HRHolderOK
    <3>2. CASE v # i
      <4>1. v \in HRAcks(i, N)
        BY <3>0, <3>2 DEF HRAcks
      <4>2. HRAckLog(i, N) /\ HRVoteLog(i, N)
        BY <1>0, <1>1 DEF HRTermEntry, HRInvAck, HRInv
      <4>3. currentTerm[v] >= T /\ HRHasK(log[v], log[i], N)
        BY <4>1, <4>2, <1>LC DEF HRAckLog
      <4>4. HRHolds(v, a)'
        <5>1. HRPre(a.entries, log[v])
          BY <3>0, LenProperties, <4>3, <2>0, <1>1, <1>CT DEF HRTypeOK, HRHasK, HRPre
        <5> QED BY <5>1, <4>3, <2>0, <1>0 DEF HRHolds
      <4>5. \A c \in Server : \A T2 \in Nat :
               (state'[c] = Candidate /\ currentTerm'[c] = T2 /\ T2 > a.term /\ HRVF(v, T2, c)')
                  => HRPre(a.entries, log'[c])
        <5> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                            T2 > a.term, HRVF(v, T2, c)'
                     PROVE  HRPre(a.entries, log'[c])
          OBVIOUS
        <5>1. state[c] = Candidate /\ currentTerm[c] = T2 /\ T2 > T /\ HRVF(v, T2, c)
          BY <1>8, <1>STC, <1>0, <2>0, <3>0
        <5>2. \/ HRHasK(log[c], log[i], N)
              \/ \E e \in electionHistory : T < e.term /\ e.term <= T2 /\ ~HRHasK(e.entries, log[i], N)
          BY <5>1, <4>1, <4>2 DEF HRVoteLog
        <5>3. HRHasK(log[c], log[i], N)
          BY <5>2, <1>LC
        <5>4. Len(log[c]) \in Nat
          BY LenProperties DEF HRTypeOK
        <5> QED BY <5>3, <5>4, <2>0, <1>1, <1>CT, <1>0 DEF HRHasK, HRPre
      <4> QED BY <4>4, <4>5, <1>0, <1>CT DEF HRHolderOK
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>0, <2>1, <2>2
<1>20. HRInvHist'
  BY <1>3, <1>4 DEF HRInvHist, HRInv
<1>21. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> QED BY <2>1, <1>0, <1>STC DEF HRTermOK
<1>22. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. HRMsgTermOK(m) /\ m \in DOMAIN messages /\ m.msource \in Server
    BY <1>0, HRMsgBasic DEF HRInvMsgTerm, HRInv
  <2> QED BY <2>1, <1>0, <1>3, <1>STC DEF HRMsgTermOK
<1>23. HRInvVote'
  BY <1>7, <1>0, <1>8 DEF HRInvVote, HRInv
<1>24. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>3, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>9
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY <1>0, <1>STC DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>25. HRInvElectU'
  BY <1>3 DEF HRInvElectU, HRInv
<1>26. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. state[s] = Leader
    BY <1>STC
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY <2>1 DEF HRInvLeader, HRInv
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)'
    BY <2>2, <1>0, <1>3 DEF HRLdrA, HRLdrB, HRLdrC
  <2>4. commitIndex[s] <= commitIndex'[s] /\ commitIndex[s] \in Nat /\ commitIndex'[s] \in Nat
    BY <1>1, <1>2, <1>CT DEF HRTypeOK
  <2>5. HRLdrE(s)'
    BY <2>2, <2>4, <1>0 DEF HRLdrE
  <2>6. HRLdrD(s)'
    <3> SUFFICES ASSUME NEW a \in HRACH', a.term = currentTerm'[s] PROVE Len(a.entries) <= commitIndex'[s]
      BY DEF HRLdrD
    <3>1. CASE a \in HRACH
      BY <3>1, <2>2, <1>0, <1>AT, <2>4 DEF HRLdrD
    <3>2. CASE a = cnew
      <4>1. s = i
        <5>1. PICK es \in electionHistory : es.server = s /\ es.term = currentTerm[s]
          BY <2>2 DEF HRLdrA
        <5> USE <5>1
        <5>2. PICK ei \in electionHistory : ei.server = i /\ ei.term = T
          BY <1>0 DEF HRInvLeader, HRLdrA, HRInv
        <5> USE <5>2
        <5>3. es.term = ei.term
          BY <3>2, <1>0
        <5> QED BY <5>3 DEF HRInvElectU, HRInv
      <4> QED BY <4>1, <3>2, <1>2, <1>4, <1>1
    <3> QED BY <3>1, <3>2, <1>5
  <2> QED BY <2>3, <2>5, <2>6
<1>27. HRInvEP'
  <2> SUFFICES ASSUME NEW L \in HRLogs', NEW n \in 1..Len(L) PROVE HREPAt(L, n)'
    BY DEF HRInvEP
  <2>1. \A L2, n2 : HREPAt(L2, n2)' <=> HREPAt(L2, n2)
    BY <1>3 DEF HREPAt
  <2>2. CASE L \in HRLogs
    BY <2>2, <2>1 DEF HRInvEP, HRInv
  <2>3. CASE L = cnew.entries
    <3>1. n \in 1..Len(log[i]) /\ HREPAt(log[i], n)
      BY <2>3, <1>4, <1>1, <1>CT DEF HRInvEP, HRInv
    <3>2. HREPAt(cnew.entries, n)
      BY <3>1, <2>3, <1>4, <1>CT, HREPPre DEF HRInv
    <3> QED BY <3>2, <2>1, <2>3
  <2> QED BY <2>2, <2>3, <1>5
<1>28. HRInvMsgOK'
  BY <1>5, <1>3 DEF HRMsgRec, HRInvMsgOK, HRMsgOK, HRInv
<1>29. HRInvTU'
  BY <1>6 DEF HRInvTU, HRInv
<1>30. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. HRLRefOK(e) /\ e \in electionHistory
    BY <1>3, <1>0 DEF HRInvLRef, HRInv
  <2> QED BY <2>1, <1>0, <1>5, <1>6 DEF HRLRefOK
<1>31. HRInvTermBnd'
  <2>1. \A j \in 1..Len(cnew.entries) : cnew.entries[j].term <= cnew.term
    BY <1>4, <1>1, <1>CT DEF HRInvTermBnd, HRInv
  <2>2. \A c \in commitHistory' : \A j \in 1..Len(c.entries) : c.entries[j].term <= c.term
    BY <2>1, <1>3 DEF HRInvTermBnd, HRInv
  <2> QED BY <2>2, <1>0, <1>3, <1>STC DEF HRInvTermBnd, HRInv
<1>32. HRInvCI'
  <2> SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
               PROVE  \E a \in HRACH' : /\ a.term <= currentTerm'[s]
                                        /\ Len(a.entries) = commitIndex'[s]
                                        /\ HRPre(a.entries, log'[s])
    BY DEF HRInvCI
  <2>1. CASE s = i
    BY <1>5, <1>4, <1>2, <1>0, <1>CT, <2>1
  <2>2. CASE s # i
    <3>1. commitIndex'[s] = commitIndex[s] /\ commitIndex[s] > 0
      BY <2>2, <1>2
    <3> USE <3>1
    <3>2. PICK a \in HRACH : /\ a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                             /\ HRPre(a.entries, log[s])
      BY DEF HRInvCI, HRInv
    <3> QED BY <3>2, <1>5, <1>0
  <2> QED BY <2>1, <2>2
<1>33. HRInvCRec'
  <2>1. \A c \in commitHistory' : \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
    <3> SUFFICES ASSUME NEW c \in commitHistory'
                 PROVE  \E a \in HRACH' : a.term <= c.term /\ a.entries = c.entries
      OBVIOUS
    <3>1. CASE c = cnew
      BY <3>1, <1>5, <1>CT
    <3>2. CASE c \in commitHistory
      <4>1. PICK a \in HRACH : a.term <= c.term /\ a.entries = c.entries
        BY <3>2 DEF HRInvCRec, HRInv
      <4> QED BY <4>1, <1>5
    <3> QED BY <3>1, <3>2, <1>3
  <2>2. \A c \in commitHistory' : c.term <= currentTerm'[c.server]
    <3> SUFFICES ASSUME NEW c \in commitHistory' PROVE c.term <= currentTerm'[c.server]
      OBVIOUS
    <3>1. CASE c = cnew
      BY <3>1, <1>0, <1>CT
    <3>2. CASE c \in commitHistory
      BY <3>2, <1>0 DEF HRInvCRec, HRInv
    <3> QED BY <3>1, <3>2, <1>3
  <2> QED BY <2>1, <2>2 DEF HRInvCRec
<1>34. HRInvLC'
  <2> SUFFICES ASSUME NEW a \in HRACH', NEW e \in electionHistory', a.term < e.term
               PROVE  HRPre(a.entries, e.entries)
    BY DEF HRInvLC
  <2>1. CASE a \in HRACH
    BY <2>1, <1>3 DEF HRInvLC, HRInv
  <2>2. CASE a = cnew
    BY <2>2, <1>3, <1>LCP
  <2> QED BY <2>1, <2>2, <1>5
<1>35. HRInvCEP'
  <2> SUFFICES ASSUME NEW c \in commitHistory' PROVE HRPre(c.entries, log'[c.server])
    BY DEF HRInvCEP
  <2>1. CASE c = cnew
    BY <2>1, <1>4, <1>0
  <2>2. CASE c \in commitHistory
    BY <2>2, <1>0 DEF HRInvCEP, HRInv
  <2> QED BY <2>1, <2>2, <1>3
<1>36. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a) PROVE HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>0 DEF HRHolderOK, HRHolds
    <3>2. \A c \in Server : \A T2 \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T2 /\ T2 > a.term /\ HRVF(v, T2, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                          T2 > a.term, HRVF(v, T2, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T2, c) /\ state[c] = Candidate /\ currentTerm[c] = T2
        BY <1>8, <1>STC, <1>0
      <4> QED BY <4>1, <1>0 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>0, <1>CT DEF HRHolderOK
  <2>2. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
    <3> SUFFICES ASSUME NEW a \in HRACH, NEW C, HRCaseB(a, C) PROVE HRCaseB(a, C)'
      OBVIOUS
    <3> QED BY <1>0, <1>3, <1>5, <1>6 DEF HRCaseB
  <2>3. \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
    BY <2>2 DEF HRCommitCfgOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>5. CASE a \in HRACH
    <3>1. PICK Q \in SUBSET Server, C \in SUBSET Server :
             /\ Q \subseteq C /\ IsQuorum(Q, C)
             /\ HRCommitCfgOK(a, C)
             /\ \A v \in Q : HRHolderOK(v, a)
      BY <2>5 DEF HRInvHolder, HRInv
    <3> QED BY <3>1, <2>5, <2>1, <2>3
  <2>6. CASE a = cnew
    <3>1. PICK Cc : Cc = latestConfig[i]
      OBVIOUS
    <3>2. PICK Qc : Qc = ag(N) \cap latestConfig[i]
      OBVIOUS
    <3>3. /\ Qc \in SUBSET Server /\ Cc \in SUBSET Server /\ Qc \subseteq Cc /\ IsQuorum(Qc, Cc)
          /\ HRCommitCfgOK(a, Cc)' /\ \A v \in Qc : HRHolderOK(v, a)'
      BY <3>1, <3>2, <2>6, <1>HC
    <3> QED BY <3>3
  <2> QED BY <2>5, <2>6, <1>5
<1>37. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. HRTermEntry(l, k) /\ k \in 1..Len(log[l])
    BY <1>0, <1>STC DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2> USE <2>2
  <2>3. HRAcks(l, k)' = HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <1>0 DEF HRAcks
  <2> USE <2>3
  <2>4. HRAckLog(l, k)'
    BY <1>0, <1>3 DEF HRAckLog
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                        T2 > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T2, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T2 /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>0, <1>CT DEF HRVoteLog
    <3>1. v \in HRAcks(l, k) /\ v \in Server /\ HRVF(v, T2, c) /\ state[c] = Candidate /\ currentTerm[c] = T2
      BY <1>8, <1>STC, <1>0
    <3> QED BY <3>1, <1>0, <1>3 DEF HRVoteLog
  <2>6. HRElecAck(l, k)'
    BY <1>0, <1>3 DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>38. HRInvCfgS'
  BY <1>0 DEF HRInvCfgS, HRInv
<1>39. HRInvCfgE'
  BY <1>5, <1>6 DEF HRCfgEntryOK, HRInvCfgE, HRInv
<1>40. HRInvCfgL'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
               PROVE  \/ latestConfigIndex'[s] <= commitIndex'[s]
                      \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
    BY DEF HRInvCfgL
  <2>1. state[s] = Leader
    BY <1>STC
  <2>2. CASE s # i
    BY <2>2, <1>0, <1>2, <2>1 DEF HRTypeOK, HRInvCfgL, HRInv
  <2>3. CASE s = i
    <3>1. CASE latestConfigIndex[i] <= N
      BY <3>1, <2>3, <1>0, <1>2
    <3>2. CASE ~(latestConfigIndex[i] <= N)
      BY <3>2, <1>0, <2>3, <2>1, <1>1, <1>CT, <1>2 DEF HRTypeOK, HRInvCfgL, HRInv
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3
<1> QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31,
           <1>32, <1>33, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40 DEF HRInv

HRAppendHyp(i, x) ==
  /\ state[i] = Leader
  /\ x \in HREntry /\ x.term = currentTerm[i]
  /\ log' = [log EXCEPT ![i] = Append(log[i], x)]
  /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
  /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex
  /\ votesGranted' = votesGranted /\ messages' = messages
  /\ committedConfigIndex' = committedConfigIndex
  /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
  /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  /\ \A s \in Server : s # i => /\ matchIndex'[s] = matchIndex[s]
                                /\ latestConfig'[s] = latestConfig[s]
                                /\ latestConfigIndex'[s] = latestConfigIndex[s]
  /\ \A v \in Server : matchIndex'[i][v] <= matchIndex[i][v]

LEMMA HRInvAppendCore ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, NEW x, HRAppendHyp(i, x)
  PROVE  /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
         /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
         /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
         /\ \A s \in Server : state'[s] = Leader => HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
         /\ \A s \in Server : s # i /\ state'[s] = Leader => HRLdrE(s)'
         /\ \A s \in Server : s # i => /\ latestConfig'[s] = HRCfgOf(log'[s])
                                       /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
         /\ \A s \in Server : s # i =>
               (state'[s] = Leader /\ committedConfigIndex'[s] = latestConfigIndex'[s] =>
                  \/ latestConfigIndex'[s] <= commitIndex'[s]
                  \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s])
         /\ \A n, y : HRInPE(n, y)' <=> (HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x))
         /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.type = ConfigEntry) => HRCfgEntryOK(y, n)'
         /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = currentTerm[i]) => n <= Len(log[i])
         /\ HRACH' = HRACH
<1> USE SMTT("r30")
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ state[i] = Leader /\ x \in HREntry /\ x.term = currentTerm[i]
      /\ log' = [log EXCEPT ![i] = Append(log[i], x)]
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
      /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex
      /\ votesGranted' = votesGranted /\ messages' = messages
      /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
      /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY DEF HRAppendHyp
<1>0b. /\ \A s \in Server : s # i => /\ matchIndex'[s] = matchIndex[s]
                                      /\ latestConfig'[s] = latestConfig[s]
                                      /\ latestConfigIndex'[s] = latestConfigIndex[s]
       /\ \A v \in Server : matchIndex'[i][v] <= matchIndex[i][v]
  BY DEF HRAppendHyp
<1>CT. /\ \A s \in Server : currentTerm[s] \in Nat /\ log[s] \in Seq(HREntry)
       /\ matchIndex' \in [Server -> [Server -> Nat]] /\ matchIndex \in [Server -> [Server -> Nat]]
       /\ log \in [Server -> Seq(HREntry)]
  BY DEF HRTypeOK
<1>A. /\ log'[i] = Append(log[i], x) /\ \A s \in Server : s # i => log'[s] = log[s]
      /\ log'[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat /\ Len(log'[i]) = Len(log[i]) + 1
      /\ \A j \in 1..Len(log[i]) : log'[i][j] = log[i][j]
      /\ log'[i][Len(log[i]) + 1] = x
  BY <1>CT, <1>0, AppendProperties, LenProperties
<1>E. PICK e0 \in electionHistory :
            /\ e0.server = i /\ e0.term = currentTerm[i]
            /\ e0.entries \in Seq(HREntry) /\ HRPre(e0.entries, log[i])
            /\ \A r \in (Len(e0.entries)+1)..Len(log[i]) : log[i][r].term = e0.term
            /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = e0.term) => n <= Len(log[i])
            /\ \A m \in HRAE : m.mterm = e0.term => m.mprevLogIndex + Len(m.mentries) <= Len(log[i])
            /\ \A e \in electionHistory : e.term = currentTerm[i] => e = e0
  BY <1>0, HRLeaderRec
<1>L1. \A s \in Server : \A A \in Seq(HREntry) : HRPre(A, log[s]) => HRPre(A, log'[s])
  <2> SUFFICES ASSUME NEW s \in Server, NEW A \in Seq(HREntry), HRPre(A, log[s]) PROVE HRPre(A, log'[s])
    OBVIOUS
  <2>1. Len(A) \in Nat
    BY LenProperties
  <2>2. CASE s = i
    BY <2>1, <2>2, <1>A DEF HRPre
  <2>3. CASE s # i
    BY <2>3, <1>A
  <2> QED BY <2>2, <2>3
<1>L2. \A s \in Server : \A M : \A k \in Nat : HRHasK(log[s], M, k) => HRHasK(log'[s], M, k)
  <2> SUFFICES ASSUME NEW s \in Server, NEW M, NEW k \in Nat, HRHasK(log[s], M, k)
               PROVE  HRHasK(log'[s], M, k)
    OBVIOUS
  <2>1. CASE s = i
    BY <2>1, <1>A DEF HRHasK
  <2>2. CASE s # i
    BY <2>2, <1>A
  <2> QED BY <2>1, <2>2
<1>L3. \A L : \A k \in Nat : k <= Len(log[i]) => (HRHasK(L, log'[i], k) <=> HRHasK(L, log[i], k))
  BY <1>A DEF HRHasK
<1>G. \A L \in HRLogs' : L \in HRLogs \/ L = log'[i]
  BY <1>0, <1>A DEF HRLogs
<1>AE. HRAE' = HRAE
  BY <1>0 DEF HRAE
<1>ACH. HRACH' = HRACH
  BY <1>0 DEF HRACH, HRAnchored
<1>P. \A n, y : HRInPE(n, y)' <=> (HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x))
  <2>1. ASSUME NEW n, NEW y, HRInPE(n, y)' PROVE HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x)
    <3>1. CASE \E L \in HRLogs' : n \in 1..Len(L) /\ L[n] = y
      <4>1. PICK L \in HRLogs' : n \in 1..Len(L) /\ L[n] = y
        BY <3>1
      <4> USE <4>1
      <4>2. CASE L \in HRLogs
        BY <4>2 DEF HRInPE
      <4>3. CASE L = log'[i]
        <5>1. CASE n <= Len(log[i])
          BY <4>3, <5>1, <1>A DEF HRLogs, HRInPE
        <5>2. CASE ~(n <= Len(log[i]))
          BY <4>3, <5>2, <1>A
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>2, <4>3, <1>G
    <3>2. CASE \E m \in HRAE' : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = y
      BY <3>2, <1>AE DEF HRInPE
    <3> QED BY <3>1, <3>2, <2>1 DEF HRInPE
  <2>2. ASSUME NEW n, NEW y, HRInPE(n, y) PROVE HRInPE(n, y)'
    <3>1. CASE \E L \in HRLogs : n \in 1..Len(L) /\ L[n] = y
      <4>1. PICK L \in HRLogs : n \in 1..Len(L) /\ L[n] = y
        BY <3>1
      <4> USE <4>1
      <4>2. CASE L = log[i]
        BY <4>2, <1>A DEF HRLogs, HRInPE
      <4>3. CASE L # log[i]
        BY <4>3, <1>0, <1>A DEF HRLogs, HRInPE
      <4> QED BY <4>2, <4>3
    <3>2. CASE \E m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = y
      BY <3>2, <1>AE DEF HRInPE
    <3> QED BY <3>1, <3>2, <2>2 DEF HRInPE
  <2>3. ASSUME NEW n, NEW y, n = Len(log[i]) + 1, y = x PROVE HRInPE(n, y)'
    BY <2>3, <1>A DEF HRLogs, HRInPE
  <2> QED BY <2>1, <2>2, <2>3
<1>NO. \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = currentTerm[i]) => n <= Len(log[i])
  BY <1>E
<1>4. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' <=> HRVFSent(v, T, c)
  BY <1>0 DEF HRVFSent
<1>5. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' <=> HRVF(v, T, c)
  BY <1>4, <1>0 DEF HRVF
<1>6. \A v, c \in Server, T \in Nat : HRLocked(v, T, c)' <=> HRLocked(v, T, c)
  BY <1>5, <1>0 DEF HRLocked
<1>7. \A l \in Server : \A k : l # i => HRAcks(l, k)' = HRAcks(l, k)
  BY <1>0, <1>0b DEF HRAcks
<1>8. \A k \in Nat : HRAcks(i, k)' \subseteq HRAcks(i, k)
  BY <1>0, <1>0b, <1>CT DEF HRAcks
<1>9. \A k \in Nat : k = Len(log[i]) + 1 => \A v \in Server : v \notin HRAcks(i, k)'
  <2> SUFFICES ASSUME NEW k \in Nat, k = Len(log[i]) + 1, NEW v \in Server
               PROVE  v \notin HRAcks(i, k)'
    OBVIOUS
  <2>1. HRLdrB(i) /\ HRLdrC(i)
    BY <1>0 DEF HRInvLeader, HRInv
  <2>2. ~(matchIndex'[i][v] >= k)
    BY <2>1, <1>CT, <1>0b, <1>A DEF HRLdrB
  <2>3. ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesResponse, m.mdest = i,
               m.mterm = currentTerm'[i], m.msuccess = TRUE
        PROVE  ~(m.mmatchIndex >= k)
    BY <2>3, <1>0, HRMsgKinds, <2>1, <1>A DEF HRLdrC, HRMsgAEResp
  <2> QED BY <2>2, <2>3 DEF HRAcks
<1>10. HRInvHist' /\ HRInvTerm' /\ HRInvElectU'
  BY <1>0 DEF HRInvHist, HRInvTerm, HRTermOK, HRInvElectU, HRInv
<1>11. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. HRMsgTermOK(m) /\ m \in DOMAIN messages /\ m.msource \in Server
    BY <1>0, HRMsgBasic DEF HRInvMsgTerm, HRInv
  <2> USE <2>1
  <2>2. state[m.msource] = Candidate => log'[m.msource] = log[m.msource]
    BY <1>0, <1>A, HRRolesDistinct
  <2> QED BY <2>2, <1>0 DEF HRMsgTermOK
<1>12. HRInvVote'
  BY <1>0, <1>4, <1>5 DEF HRInvVote, HRInv
<1>13. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>0, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2>2. \A v \in HRCfgOf(e.entries) : HRLocked(v, e.term, e.server)' <=> HRLocked(v, e.term, e.server)
    BY <1>6
  <2> QED BY <2>1, <2>2, <1>0 DEF HRElectOK
<1>14. HRInvEP'
  <2> SUFFICES ASSUME NEW L \in HRLogs', NEW n \in 1..Len(L) PROVE HREPAt(L, n)'
    BY DEF HRInvEP
  <2>0. \A M, r : HREPAt(M, r)' <=> HREPAt(M, r)
    BY <1>0 DEF HREPAt
  <2>1. CASE L \in HRLogs
    BY <2>1, <2>0 DEF HRInvEP, HRInv
  <2>2. CASE L = log'[i] /\ n <= Len(log[i])
    <3>0. n \in 1..Len(log[i]) /\ log[i] \in HRLogs
      BY <2>2, <1>A DEF HRLogs
    <3>1. HREPAt(log[i], n)
      BY <3>0 DEF HRInvEP, HRInv
    <3>2. PICK e \in electionHistory : /\ e.term = log[i][n].term /\ Len(e.entries) < n
                                       /\ HRPre(e.entries, log[i])
                                       /\ \A j \in (Len(e.entries)+1)..n : log[i][j].term = log[i][n].term
      BY <3>1 DEF HREPAt
    <3> USE <3>2
    <3>3. e.entries \in Seq(HREntry) /\ Len(e.entries) \in Nat
      BY <1>HT, LenProperties
    <3> USE <3>3
    <3>4. HRPre(e.entries, log'[i])
      BY <1>L1
    <3>5. /\ e.term = log'[i][n].term
          /\ \A j \in (Len(e.entries)+1)..n : log'[i][j].term = log'[i][n].term
      BY <3>0, <2>2, <1>A
    <3> QED BY <3>4, <3>5, <2>0, <2>2 DEF HREPAt
  <2>3. CASE L = log'[i] /\ ~(n <= Len(log[i]))
    BY <1>E, LenProperties, <2>3, <1>A, <1>L1, <1>0, <2>0 DEF HRPre, HREPAt
  <2> QED BY <2>1, <2>2, <2>3, <1>G
<1>15. HRInvMsgOK'
  BY <1>ACH, <1>AE, <1>0 DEF HRMsgRec, HRInvMsgOK, HRMsgOK, HRInv
<1>16. HRInvTU'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW y1, NEW y2, HRInPE(n, y1)', HRInPE(n, y2)', y1.term = y2.term
               PROVE  y1 = y2
    BY DEF HRInvTU
  <2>1. HRInPE(n, y1) \/ (n = Len(log[i]) + 1 /\ y1 = x)
    BY <1>P
  <2>2. HRInPE(n, y2) \/ (n = Len(log[i]) + 1 /\ y2 = x)
    BY <1>P
  <2>3. /\ (HRInPE(n, y1) /\ y1.term = currentTerm[i]) => n <= Len(log[i])
        /\ (HRInPE(n, y2) /\ y2.term = currentTerm[i]) => n <= Len(log[i])
    BY <1>NO
  <2>4. (HRInPE(n, y1) /\ HRInPE(n, y2)) => y1 = y2
    BY DEF HRInvTU, HRInv
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>0, <1>A
<1>17. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. /\ e \in electionHistory /\ currentTerm[e.server] = e.term /\ HRLRefOK(e)
        /\ e.server \in Server /\ e.entries \in Seq(HREntry) /\ e.term \in Nat
    BY <1>0, <1>HT DEF HRInvLRef, HRInv
  <2>2. CASE e.server = i
    <3>1. e = e0
      BY <2>1, <2>2, <1>E
    <3>2. HRPre(e0.entries, log'[i])
      BY <1>E, <1>L1
    <3>3. \A j \in (Len(e0.entries)+1)..Len(log'[i]) : log'[i][j].term = e0.term
      BY <1>E, LenProperties, <1>A, <1>0
    <3>4. \A n \in Nat : \A y : (HRInPE(n, y)' /\ y.term = e0.term) => n <= Len(log'[i])
      <4> SUFFICES ASSUME NEW n \in Nat, NEW y, HRInPE(n, y)', y.term = e0.term
                   PROVE  n <= Len(log'[i])
        OBVIOUS
      <4>1. HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x)
        BY <1>P
      <4>2. HRInPE(n, y) => n <= Len(log[i])
        BY <1>E
      <4> QED BY <4>1, <4>2, <1>A
    <3>5. \A m \in HRAE' : m.mterm = e0.term => m.mprevLogIndex + Len(m.mentries) <= Len(log'[i])
      <4> SUFFICES ASSUME NEW m \in HRAE', m.mterm = e0.term
                   PROVE  m.mprevLogIndex + Len(m.mentries) <= Len(log'[i])
        OBVIOUS
      <4>1. m \in HRAE /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry)
        BY <1>AE, HRAEType
      <4> USE <4>1
      <4>2. Len(m.mentries) \in Nat
        BY LenProperties
      <4> QED BY <4>2, <1>E, <1>A
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <2>2 DEF HRLRefOK
  <2>3. CASE e.server # i
    <3>1. log'[e.server] = log[e.server]
      BY <2>1, <2>3, <1>A
    <3>2. \A n \in Nat : \A y : (HRInPE(n, y)' /\ y.term = e.term) => n <= Len(log[e.server])
      <4> SUFFICES ASSUME NEW n \in Nat, NEW y, HRInPE(n, y)', y.term = e.term
                   PROVE  n <= Len(log[e.server])
        OBVIOUS
      <4>1. HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x)
        BY <1>P
      <4>2. y # x
        BY <2>1, <2>3, <1>E, <1>0
      <4> QED BY <4>1, <4>2, <2>1 DEF HRLRefOK
    <3> QED BY <3>1, <3>2, <2>1, <1>AE DEF HRLRefOK
  <2> QED BY <2>2, <2>3
<1>18. HRInvTermBnd'
  <2>1. \A j \in 1..Len(log'[i]) : log'[i][j].term <= currentTerm[i]
    BY <1>CT, <1>A, <1>0 DEF HRInvTermBnd, HRInv
  <2>2. \A s \in Server : state[s] = Candidate => s # i
    BY <1>0, HRRolesDistinct
  <2> QED BY <2>1, <2>2, <1>0, <1>A DEF HRInvTermBnd, HRInv
<1>19. HRInvCI' /\ HRInvCEP'
  <2>1. HRInvCI'
    <3> SUFFICES ASSUME NEW s \in Server, commitIndex'[s] > 0
                 PROVE  \E a \in HRACH' : /\ a.term <= currentTerm'[s] /\ Len(a.entries) = commitIndex'[s]
                                          /\ HRPre(a.entries, log'[s])
      BY DEF HRInvCI
    <3>1. PICK a \in HRACH : /\ a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                             /\ HRPre(a.entries, log[s])
      BY <1>0 DEF HRInvCI, HRInv
    <3>2. a.entries \in Seq(HREntry)
      BY <1>HT
    <3> QED BY <3>1, <3>2, <1>L1, <1>0, <1>ACH
  <2>2. HRInvCEP'
    <3> SUFFICES ASSUME NEW c \in commitHistory' PROVE HRPre(c.entries, log'[c.server])
      BY DEF HRInvCEP
    <3>1. c \in commitHistory /\ c.entries \in Seq(HREntry) /\ c.server \in Server
      BY <1>0, <1>HT
    <3> USE <3>1
    <3>2. HRPre(c.entries, log[c.server])
      BY DEF HRInvCEP, HRInv
    <3> QED BY <3>2, <1>L1
  <2> QED BY <2>1, <2>2
<1>20. HRInvCRec' /\ HRInvLC'
  BY <1>0, <1>ACH DEF HRInvCRec, HRInvLC, HRInv
<1>21. HRInvHolder'
  <2>1. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
    <3> SUFFICES ASSUME NEW a \in HRACH, NEW C, HRCaseB(a, C) PROVE HRCaseB(a, C)'
      OBVIOUS
    <3>0. a.term \in Nat
      BY <1>HT
    <3>1. PICK a2 \in HRACH :
             /\ a2.term = a.term
             /\ HRPre(a2.entries, a.entries)
             /\ Len(a2.entries) < Len(a.entries)
             /\ \A k \in (Len(a2.entries)+1)..Len(a.entries) : a.entries[k].type # ConfigEntry
             /\ \E p \in Nat :
                  /\ Len(a.entries) < p
                  /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                        /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                        /\ r = p => (z.type = ConfigEntry /\ z.config = C)
                  /\ \A e \in electionHistory :
                        (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
      BY DEF HRCaseB
    <3>2. PICK p \in Nat :
                  /\ Len(a.entries) < p
                  /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = a.term) =>
                        /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                        /\ r = p => (z.type = ConfigEntry /\ z.config = C)
                  /\ \A e \in electionHistory :
                        (e.term = a.term /\ currentTerm[e.server] = a.term) => p <= Len(log[e.server])
      BY <3>1
    <3> USE <3>2
    <3>3. a.term = currentTerm[i] => p <= Len(log[i])
      BY <1>E
    <3>4. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = a.term) =>
             /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
             /\ r = p => (z.type = ConfigEntry /\ z.config = C)
      <4> SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = a.term
                   PROVE  /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                          /\ r = p => (z.type = ConfigEntry /\ z.config = C)
        OBVIOUS
      <4>1. HRInPE(r, z) \/ (r = Len(log[i]) + 1 /\ z = x)
        BY <1>P
      <4>2. CASE HRInPE(r, z)
        BY <4>2
      <4>3. CASE r = Len(log[i]) + 1 /\ z = x
        BY <4>3, <3>3, <1>0, <1>A
      <4> QED BY <4>1, <4>2, <4>3
    <3>5. \A e \in electionHistory' :
             (e.term = a.term /\ currentTerm'[e.server] = a.term) => p <= Len(log'[e.server])
      <4> SUFFICES ASSUME NEW e \in electionHistory', e.term = a.term, currentTerm'[e.server] = a.term
                   PROVE  p <= Len(log'[e.server])
        OBVIOUS
      <4>1. e \in electionHistory /\ e.server \in Server /\ p <= Len(log[e.server])
        BY <1>0, <1>HT
      <4> QED BY <4>1, <1>A
    <3> QED BY <3>1, <3>4, <3>5, <1>ACH DEF HRCaseB
  <2>2. \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
    BY <2>1 DEF HRCommitCfgOK
  <2>3. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a) PROVE HRHolderOK(v, a)'
      OBVIOUS
    <3>0. a.entries \in Seq(HREntry)
      BY <1>HT
    <3>1. HRHolds(v, a)'
      BY <3>0, <1>L1, <1>0 DEF HRHolderOK, HRHolds
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. c # i /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>0, HRRolesDistinct
      <4> USE <4>1
      <4>2. HRVF(v, T, c)
        BY <1>5
      <4>3. HRPre(a.entries, log[c])
        BY <4>2 DEF HRHolderOK
      <4> QED BY <4>3, <1>A
    <3> QED BY <3>1, <3>2, <1>0, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>ACH
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>2, <2>3
<1>22. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>0. state[l] = Leader /\ k \in Nat /\ currentTerm[l] \in Nat
    BY <1>0, <1>CT DEF HRTermEntry
  <2>1. CASE l # i
    <3>1. log'[l] = log[l] /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l])
      BY <2>1, <1>A, <1>0 DEF HRTermEntry
    <3>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
      BY <3>1 DEF HRInvAck, HRInv
    <3>3. HRAcks(l, k)' = HRAcks(l, k)
      BY <2>1, <1>7
    <3>4. HRAckLog(l, k)'
      <4> SUFFICES ASSUME NEW v \in HRAcks(l, k)'
                   PROVE  /\ currentTerm'[v] >= currentTerm'[l]
                          /\ \/ HRHasK(log'[v], log'[l], k)
                             \/ \E e \in electionHistory' :
                                   currentTerm'[l] < e.term /\ e.term <= currentTerm'[v]
                                   /\ ~HRHasK(e.entries, log'[l], k)
        BY DEF HRAckLog
      <4>1. v \in Server /\ v \in HRAcks(l, k)
        BY <3>3 DEF HRAcks
      <4> USE <4>1
      <4>2. /\ currentTerm[v] >= currentTerm[l]
            /\ \/ HRHasK(log[v], log[l], k)
               \/ \E e \in electionHistory :
                     currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
        BY <3>2 DEF HRAckLog
      <4> QED BY <4>2, <3>1, <2>0, <1>L2, <1>0
    <3>5. HRVoteLog(l, k)'
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                   PROVE  \/ HRHasK(log'[c], log'[l], k)
                          \/ \E e \in electionHistory' :
                                currentTerm'[l] < e.term /\ e.term <= T
                                /\ ~HRHasK(e.entries, log'[l], k)
        BY <1>0, <1>CT DEF HRVoteLog
      <4>1. v \in Server /\ v \in HRAcks(l, k) /\ c # i /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <3>3, <1>0, HRRolesDistinct DEF HRAcks
      <4> USE <4>1
      <4>2. HRVF(v, currentTerm[c], c)
        BY <1>5
      <4>3. \/ HRHasK(log[c], log[l], k)
            \/ \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k)
        BY <4>2, <3>2, <1>0 DEF HRVoteLog
      <4> QED BY <4>3, <3>1, <1>A, <1>0
    <3>6. HRElecAck(l, k)'
      BY <3>2, <3>3, <3>1, <1>0 DEF HRElecAck
    <3> QED BY <3>4, <3>5, <3>6
  <2>2. CASE l = i /\ k <= Len(log[i])
    <3>1. HRTermEntry(i, k) /\ k \in 1..Len(log[i])
      BY <2>2, <2>0, <1>A, <1>0 DEF HRTermEntry
    <3>2. HRAckLog(i, k) /\ HRVoteLog(i, k) /\ HRElecAck(i, k)
      BY <3>1 DEF HRInvAck, HRInv
    <3>3. HRAcks(i, k)' \subseteq HRAcks(i, k)
      BY <2>0, <1>8
    <3>4. \A L : HRHasK(L, log'[i], k) <=> HRHasK(L, log[i], k)
      BY <2>0, <2>2, <1>L3
    <3>5. HRAckLog(i, k)'
      <4> SUFFICES ASSUME NEW v \in HRAcks(i, k)'
                   PROVE  /\ currentTerm'[v] >= currentTerm'[i]
                          /\ \/ HRHasK(log'[v], log'[i], k)
                             \/ \E e \in electionHistory' :
                                   currentTerm'[i] < e.term /\ e.term <= currentTerm'[v]
                                   /\ ~HRHasK(e.entries, log'[i], k)
        BY <2>2 DEF HRAckLog
      <4>1. v \in Server /\ v \in HRAcks(i, k)
        BY <3>3 DEF HRAcks
      <4> USE <4>1
      <4>2. /\ currentTerm[v] >= currentTerm[i]
            /\ \/ HRHasK(log[v], log[i], k)
               \/ \E e \in electionHistory :
                     currentTerm[i] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[i], k)
        BY <3>2 DEF HRAckLog
      <4>3. HRHasK(log[v], log[i], k) => HRHasK(log'[v], log'[i], k)
        BY <2>0, <1>L2, <3>4
      <4> QED BY <4>2, <4>3, <3>4, <1>0
    <3>6. HRVoteLog(i, k)'
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > currentTerm'[i], NEW v \in HRAcks(i, k)', HRVF(v, T, c)'
                   PROVE  \/ HRHasK(log'[c], log'[i], k)
                          \/ \E e \in electionHistory' :
                                currentTerm'[i] < e.term /\ e.term <= T
                                /\ ~HRHasK(e.entries, log'[i], k)
        BY <2>2, <1>0, <1>CT DEF HRVoteLog
      <4>1. v \in Server /\ v \in HRAcks(i, k) /\ c # i /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <3>3, <1>0, HRRolesDistinct DEF HRAcks
      <4> USE <4>1
      <4>2. HRVF(v, currentTerm[c], c)
        BY <1>5
      <4>3. \/ HRHasK(log[c], log[i], k)
            \/ \E e \in electionHistory :
                  currentTerm[i] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[i], k)
        BY <4>2, <3>2, <1>0 DEF HRVoteLog
      <4> QED BY <4>3, <3>4, <1>A, <1>0
    <3>7. HRElecAck(i, k)'
      <4> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[i],
                          ~HRHasK(e.entries, log'[i], k)
                   PROVE  \/ \E e2 \in electionHistory' :
                                currentTerm'[i] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[i], k)
                          \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                                /\ IsQuorum(Q, HRCfgOf(e.entries))
                                /\ \A v \in Q : currentTerm'[v] > currentTerm'[i] /\ v \notin HRAcks(i, k)'
        BY <2>2 DEF HRElecAck
      <4>1. \/ \E e2 \in electionHistory :
                  currentTerm[i] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[i], k)
            \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                  /\ IsQuorum(Q, HRCfgOf(e.entries))
                  /\ \A v \in Q : currentTerm[v] > currentTerm[i] /\ v \notin HRAcks(i, k)
        BY <3>2, <3>4, <1>0 DEF HRElecAck
      <4>2. \A v \in HRCfgOf(e.entries) : v \notin HRAcks(i, k) => v \notin HRAcks(i, k)'
        BY <3>3
      <4> QED BY <4>1, <4>2, <3>4, <1>0
    <3> QED BY <3>5, <3>6, <3>7, <2>2
  <2>3. CASE l = i /\ ~(k <= Len(log[i]))
    <3>1. k = Len(log[i]) + 1
      BY <2>3, <1>A
    <3>2. \A v \in Server : v \notin HRAcks(i, k)'
      BY <3>1, <1>9, <2>0
    <3>3. \A v \in HRAcks(i, k)' : FALSE
      BY <3>2 DEF HRAcks
    <3>4. HRAckLog(i, k)' /\ HRVoteLog(i, k)'
      BY <3>3 DEF HRAckLog, HRVoteLog
    <3>5. HRElecAck(i, k)'
      <4> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[i]
                   PROVE  \E Q \in SUBSET HRCfgOf(e.entries) :
                             /\ IsQuorum(Q, HRCfgOf(e.entries))
                             /\ \A v \in Q : currentTerm'[v] > currentTerm'[i] /\ v \notin HRAcks(i, k)'
        BY <2>3 DEF HRElecAck
      <4>0. e \in electionHistory /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
        BY <1>0, <1>HT
      <4> USE <4>0
      <4>1. PICK Q \in SUBSET HRCfgOf(e.entries) :
              IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
        BY DEF HRInvElectQ, HRElectOK, HRInv
      <4> USE <4>1
      <4>2. \A v \in Q : currentTerm[v] >= e.term
        BY <1>CT DEF HRLocked
      <4>3. \A v \in Q : currentTerm'[v] > currentTerm'[i] /\ v \notin HRAcks(i, k)'
        BY <4>2, <3>2, <1>CT, <1>0
      <4> QED BY <4>3
    <3> QED BY <3>4, <3>5, <2>3
  <2> QED BY <2>1, <2>2, <2>3
<1>23. \A s \in Server : state'[s] = Leader => HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE  HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
    OBVIOUS
  <2>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s)
    BY <1>0 DEF HRInvLeader, HRInv
  <2> USE <2>1
  <2>2. HRLdrA(s)' /\ HRLdrD(s)'
    BY <1>0, <1>ACH DEF HRLdrA, HRLdrD
  <2>3. CASE s # i
    BY <2>3, <1>0, <1>0b, <1>A, <2>2 DEF HRLdrB, HRLdrC
  <2>4. CASE s = i
    <3>1. HRLdrB(i)'
      BY <2>4, <1>0, <1>0b, <1>A DEF HRTypeOK, HRLdrB
    <3>2. HRLdrC(i)'
      <4> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesResponse, m.mdest = i,
                          m.mterm = currentTerm'[i], m.msuccess = TRUE
                   PROVE  m.mmatchIndex <= Len(log'[i])
        BY <2>4 DEF HRLdrC
      <4>1. m \in HRMsgAEResp /\ m \in DOMAIN messages
        BY <1>0, HRMsgKinds
      <4>2. m.mmatchIndex \in Nat /\ m.mmatchIndex <= Len(log[i])
        BY <4>1, <2>4, <1>0 DEF HRLdrC, HRMsgAEResp
      <4> QED BY <4>2, <1>A
    <3> QED BY <2>2, <3>1, <3>2, <2>4
  <2> QED BY <2>2, <2>3, <2>4
<1>24. \A s \in Server : s # i /\ state'[s] = Leader => HRLdrE(s)'
  <2> SUFFICES ASSUME NEW s \in Server, s # i, state'[s] = Leader PROVE HRLdrE(s)'
    OBVIOUS
  <2>1. HRLdrE(s)
    BY <1>0 DEF HRInvLeader, HRInv
  <2> QED BY <2>1, <1>0, <1>0b, <1>A DEF HRLdrE
<1>25. \A s \in Server : s # i => /\ latestConfig'[s] = HRCfgOf(log'[s])
                                   /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
  BY <1>0b, <1>A DEF HRInvCfgS, HRInv
<1>26. \A s \in Server : s # i =>
          (state'[s] = Leader /\ committedConfigIndex'[s] = latestConfigIndex'[s] =>
             \/ latestConfigIndex'[s] <= commitIndex'[s]
             \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s])
  BY <1>0, <1>0b, <1>A DEF HRInvCfgL, HRInv
<1>27. \A n \in Nat : \A y : (HRInPE(n, y) /\ y.type = ConfigEntry) => HRCfgEntryOK(y, n)'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW y, HRInPE(n, y), y.type = ConfigEntry PROVE HRCfgEntryOK(y, n)'
    OBVIOUS
  <2>1. PICK a \in HRACH :
           /\ a.term = y.term
           /\ Len(a.entries) < n
           /\ HRAdj(HRCfgOf(a.entries), y.config)
           /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = y.term /\ Len(a.entries) < r /\ r < n)
                                       => z.type # ConfigEntry
    BY DEF HRInvCfgE, HRCfgEntryOK, HRInv
  <2>2. y.term = currentTerm[i] => n <= Len(log[i])
    BY <1>NO
  <2>3. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = y.term /\ Len(a.entries) < r /\ r < n)
                                 => z.type # ConfigEntry
    <3> SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = y.term, Len(a.entries) < r, r < n
                 PROVE  z.type # ConfigEntry
      OBVIOUS
    <3>1. HRInPE(r, z) \/ (r = Len(log[i]) + 1 /\ z = x)
      BY <1>P
    <3>2. CASE HRInPE(r, z)
      BY <3>2, <2>1
    <3>3. CASE r = Len(log[i]) + 1 /\ z = x
      BY <3>3, <2>2, <1>0, <1>A
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>3, <1>ACH DEF HRCfgEntryOK
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22,
           <1>23, <1>24, <1>25, <1>26, <1>27, <1>P, <1>NO, <1>ACH

LEMMA HRPETermRec ==
  ASSUME HRTypeOK, HRInv, NEW n, NEW x, HRInPE(n, x)
  PROVE  \E e \in electionHistory : e.term = x.term
<1>1. CASE \E L \in HRLogs : n \in 1..Len(L) /\ L[n] = x
  <2>1. PICK L \in HRLogs : n \in 1..Len(L) /\ L[n] = x
    BY <1>1
  <2> USE <2>1
  <2>2. HREPAt(L, n)
    BY DEF HRInv, HRInvEP
  <2> QED BY <2>2 DEF HREPAt
<1>2. CASE \E m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x
  <2>1. PICK m \in HRAE : \E j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x
    BY <1>2
  <2>2. PICK j \in 1..Len(m.mentries) : n = m.mprevLogIndex + j /\ m.mentries[j] = x
    BY <2>1
  <2>3. PICK e \in electionHistory : HRMsgRec(m, e)
    BY <2>1 DEF HRInv, HRInvMsgOK, HRMsgOK
  <2>4. /\ m.mprevLogIndex + j <= Len(e.entries) => x = e.entries[n]
        /\ ~(m.mprevLogIndex + j <= Len(e.entries)) => x.term = e.term
    BY <2>2, <2>3 DEF HRMsgRec
  <2>5. CASE m.mprevLogIndex + j <= Len(e.entries)
    BY SMTT("r30"), <2>1, HRAEType, <2>2, <2>4, <2>5 DEF HRLogs, HRInv, HRInvEP, HREPAt
  <2>6. CASE ~(m.mprevLogIndex + j <= Len(e.entries))
    BY <2>4, <2>6
  <2> QED BY <2>5, <2>6
<1> QED BY <1>1, <1>2 DEF HRInPE

LEMMA HRNewLeaderLC ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, state[i] = Candidate,
         IsQuorum(votesGranted[i] \cap latestConfig[i], latestConfig[i])
  PROVE  \A a \in HRACH : a.term < currentTerm[i] => HRPre(a.entries, log[i])
<1> USE SMTT("r30")
<1> DEFINE T == currentTerm[i]
<1> DEFINE M == log[i]
<1> DEFINE Q == votesGranted[i] \cap latestConfig[i]
<1> DEFINE C == latestConfig[i]
<1>B. HRBase
  BY DEF HRInv, HRBase
<1>0. /\ T \in Nat /\ M \in HRLogs /\ M \in Seq(HREntry) /\ Len(M) \in Nat
      /\ C = HRCfgOf(M) /\ C \subseteq Server /\ Q \subseteq C /\ IsQuorum(Q, C)
      /\ \A v \in Q : HRVF(v, T, i)
  BY HRRolesDistinct, LenProperties DEF HRTypeOK, HRLogs, HRInv, HRInvCfgS, HRVF, HRVFSent
<1>K. ASSUME NEW a \in HRACH, a.term < T, NEW Ca \in SUBSET Server, NEW Qa \in SUBSET Ca,
             IsQuorum(Qa, Ca), \A v \in Qa : HRHolderOK(v, a), HRClose(Ca, C)
      PROVE  HRPre(a.entries, M)
  <2>1. \E v \in Qa : v \in Q
    BY <1>K, <1>0, HRQuorumInt
  <2>2. PICK v \in Qa : v \in Q
    BY <2>1
  <2>3. HRHolderOK(v, a) /\ HRVF(v, T, i) /\ v \in Server
    BY <2>2, <1>K, <1>0
  <2> QED BY <2>3, <1>K, <1>0 DEF HRHolderOK
<1>L0. \E n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>B, <1>0, HRLongestAnch
<1>L1. PICK n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L0
<1>L. PICK a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L1
<1>AT. \A a \in HRACH : /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                        /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
  <2> SUFFICES ASSUME NEW a \in HRACH
               PROVE  /\ a.entries \in HRLogs /\ a.entries \in Seq(HREntry) /\ Len(a.entries) \in Nat
                      /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a.term \in Nat
    OBVIOUS
  <2>1. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.entries[Len(a.entries)].term = a.term /\ a \in HRRec
    BY <1>B, HRAnchEP DEF HRBase
  <2> USE <2>1
  <2>2. a.entries \in Seq(HREntry)
    BY <1>B, HRLogsType DEF HRBase
  <2> QED BY <2>2, LenProperties DEF HRRec
<1>PT. \A A, B, D : HRPre(A, B) /\ HRPre(B, D) /\ Len(A) \in Nat /\ Len(B) \in Nat /\ Len(D) \in Nat
                     => HRPre(A, D)
  BY DEF HRPre
<1> SUFFICES ASSUME NEW a \in HRACH, a.term < T, ~HRPre(a.entries, M) PROVE FALSE
  OBVIOUS
<1> DEFINE P(n) == \E bb \in HRACH : Len(bb.entries) = n /\ bb.term < T /\ ~HRPre(bb.entries, M)
<1>M. PICK b \in HRACH : /\ b.term < T /\ ~HRPre(b.entries, M)
                         /\ \A b2 \in HRACH : (b2.term < T /\ Len(b2.entries) < Len(b.entries))
                                                 => HRPre(b2.entries, M)
  <2>1. Len(a.entries) \in Nat /\ P(Len(a.entries))
    BY <1>AT
  <2>2. \E k \in Nat : P(k) /\ \A k2 \in 0..k-1 : ~P(k2)
    <3> HIDE DEF P
    <3> QED BY <2>1, SmallestNatural, IsaM("blast")
  <2>3. PICK k \in Nat : P(k) /\ \A k2 \in 0..k-1 : ~P(k2)
    BY <2>2
  <2> USE <2>3
  <2>4. PICK b \in HRACH : Len(b.entries) = k /\ b.term < T /\ ~HRPre(b.entries, M)
    OBVIOUS
  <2> USE <2>4
  <2>5. \A b2 \in HRACH : (b2.term < T /\ Len(b2.entries) < Len(b.entries)) => HRPre(b2.entries, M)
    <3> SUFFICES ASSUME NEW b2 \in HRACH, b2.term < T, Len(b2.entries) < Len(b.entries)
                 PROVE  HRPre(b2.entries, M)
      OBVIOUS
    <3>1. Len(b2.entries) \in 0..k-1
      BY <1>AT
    <3>2. ~P(Len(b2.entries))
      BY <3>1
    <3> QED BY <3>2
  <2> QED BY <2>5
<1>BT. /\ b.entries \in HRLogs /\ b.entries \in Seq(HREntry) /\ Len(b.entries) \in Nat
       /\ Len(b.entries) >= 1 /\ b.entries[Len(b.entries)].term = b.term /\ b.term \in Nat
  BY <1>AT
<1>N. /\ n0 < Len(b.entries)
      /\ n0 >= 1 => /\ a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
                    /\ HRPre(a1.entries, b.entries)
  <2>1. CASE n0 >= 1
    <3>1. a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
      BY <2>1, <1>L
    <3> USE <3>1
    <3>2. n0 < Len(b.entries)
      <4> SUFFICES ASSUME Len(b.entries) <= n0 PROVE FALSE
        BY <1>BT
      <4>0. Len(b.entries) <= Len(a1.entries)
        OBVIOUS
      <4>1. HRPre(b.entries, a1.entries)
        BY <4>0, <1>B, HRAnchChain DEF HRBase
      <4>2. HRPre(b.entries, M)
        BY <4>1, <1>PT, <1>AT, <1>0
      <4> QED BY <4>2, <1>M
    <3> USE <3>2
    <3>3a. Len(a1.entries) <= Len(b.entries)
      BY <1>BT
    <3>3. HRPre(a1.entries, b.entries)
      BY <3>3a, <1>B, HRAnchChain DEF HRBase
    <3> QED BY <3>3
  <2>2. CASE ~(n0 >= 1)
    BY <2>2, <1>BT
  <2> QED BY <2>1, <2>2
<1>HB. PICK Qa \in SUBSET Server, Ca \in SUBSET Server :
          /\ Qa \subseteq Ca /\ IsQuorum(Qa, Ca)
          /\ HRCommitCfgOK(b, Ca)
          /\ \A v \in Qa : HRHolderOK(v, b)
  BY DEF HRInv, HRInvHolder
<1>1. HRClose(Ca, C)
  <2>1. CASE Ca = HRCfgOf(b.entries)
    <3>1. \A a2 \in HRACH : HRPre(a2.entries, b.entries) /\ Len(a2.entries) < Len(b.entries)
                               => Len(a2.entries) <= n0
      <4> SUFFICES ASSUME NEW a2 \in HRACH, HRPre(a2.entries, b.entries), Len(a2.entries) < Len(b.entries)
                   PROVE  Len(a2.entries) <= n0
        OBVIOUS
      <4>1. a2.term <= b.entries[Len(b.entries)].term
        BY <1>BT, <1>AT, <1>B, HRAnchPreTerm
      <4>2. a2.term < T
        BY <4>1, <1>BT, <1>M, <1>AT, <1>0
      <4>3. HRPre(a2.entries, M)
        BY <4>2, <1>M
      <4> QED BY <4>3, <1>L
    <3>2. \A a2 \in HRACH : HRPre(a2.entries, M) /\ Len(a2.entries) < Len(M) => Len(a2.entries) <= n0
      BY <1>L
    <3>3. n0 <= Len(b.entries) /\ n0 <= Len(M)
      BY <1>N, <1>L, <1>BT
    <3>4. n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, b.entries)
                     /\ HRPre(a1.entries, M))
      BY <1>N
    <3>5. HRClose(HRCfgOf(b.entries), HRCfgOf(M))
      BY <1>B, <1>BT, <1>0, <3>1, <3>2, <3>3, <3>4, HRCC
    <3> QED BY <3>5, <2>1, <1>0
  <2>2. CASE HRCaseB(b, Ca)
    <3>1. PICK a2 \in HRACH :
             /\ a2.term = b.term
             /\ HRPre(a2.entries, b.entries)
             /\ Len(a2.entries) < Len(b.entries)
             /\ \A k \in (Len(a2.entries)+1)..Len(b.entries) : b.entries[k].type # ConfigEntry
             /\ \E p \in Nat :
                  /\ Len(b.entries) < p
                  /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = b.term) =>
                        /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                        /\ r = p => (z.type = ConfigEntry /\ z.config = Ca)
                  /\ \A e \in electionHistory :
                        (e.term = b.term /\ currentTerm[e.server] = b.term) => p <= Len(log[e.server])
      BY <2>2 DEF HRCaseB
    <3>2. HRAdj(HRCfgOf(b.entries), Ca)
      BY <2>2 DEF HRCaseB
    <3>3. PICK p \in Nat :
                  /\ Len(b.entries) < p
                  /\ \A r \in Nat : \A z : (HRInPE(r, z) /\ z.term = b.term) =>
                        /\ (Len(a2.entries) < r /\ r < p) => z.type # ConfigEntry
                        /\ r = p => (z.type = ConfigEntry /\ z.config = Ca)
      BY <3>1
    <3>4. HRPre(a2.entries, M)
      BY <3>1, <1>M
    <3>5. /\ Len(a2.entries) <= n0 /\ n0 >= 1
          /\ a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M) /\ HRPre(a1.entries, b.entries)
      BY <3>4, <3>1, <1>L, <1>AT, <1>L1, <1>N
    <3> USE <3>5
    <3>6. a1.term = b.term
      <4>1. a1.term <= b.term
        BY <1>BT, <1>N, <1>B, HRAnchPreTerm
      <4>2. a2.term <= a1.term
        BY <1>B, HRAnchChain DEF HRBase
      <4> QED BY <4>1, <4>2, <3>1, <1>AT
    <3>7. HRCfgOf(a1.entries) = HRCfgOf(b.entries)
      BY <3>1, <1>AT, <1>BT, HRCfgPrefix
    <3>8. \/ /\ \A k \in (n0+1)..Len(M) : M[k].type # ConfigEntry
             /\ HRCfgOf(M) = HRCfgOf(a1.entries)
          \/ \E q \in (n0+1)..Len(M) :
                /\ M[q].type = ConfigEntry /\ n0 >= 1 /\ a1 \in HRACH /\ M[q].term = a1.term
                /\ \A k \in (n0+1)..Len(M) : M[k].type = ConfigEntry => k = q
                /\ HRCfgOf(M) = M[q].config
                /\ HRAdj(HRCfgOf(a1.entries), M[q].config)
      BY <1>L, <1>B, <1>0, HRCfgBeyond
    <3>9. CASE /\ \A k \in (n0+1)..Len(M) : M[k].type # ConfigEntry
               /\ HRCfgOf(M) = HRCfgOf(a1.entries)
      BY <3>9, <3>7, <3>2, <1>0, HRAdjSym DEF HRClose
    <3>10. ASSUME NEW q \in (n0+1)..Len(M),
                  M[q].type = ConfigEntry, M[q].term = a1.term,
                  \A k \in (n0+1)..Len(M) : M[k].type = ConfigEntry => k = q,
                  HRCfgOf(M) = M[q].config
           PROVE  HRClose(Ca, C)
      <4>0. q \in Nat /\ q \in 1..Len(M) /\ M[q].term = b.term
        BY <3>10, <3>6, <1>0
      <4> USE <4>0
      <4>1. HRInPE(q, M[q])
        BY <1>0 DEF HRInPE
      <4>2. ~(Len(a2.entries) < q /\ q < p)
        BY <4>1, <3>3, <3>10
      <4>3. p <= q
        BY <4>2, <3>10, <1>AT
      <4>4. CASE p = q
        BY <4>4, <4>1, <3>3, <3>10, <1>0 DEF HRClose
      <4>5. CASE p # q
        <5>1. p \in (n0+1)..Len(M) /\ p \in 1..Len(M)
          BY <4>3, <4>5, <3>3, <3>10, <1>N, <1>BT, <1>L1, <1>0
        <5> USE <5>1
        <5>2. M[n0].term = a1.term
          BY <1>L, <1>B, <1>0, HRAnchPreTerm
        <5>3. M[n0].term <= M[p].term /\ M[p].term <= M[q].term
          BY <4>3, <1>0, <1>B, HRMono DEF HRBase
        <5>4. M[p].term = b.term
          BY <1>0, HRSeqTerms, <5>2, <5>3, <3>6
        <5>5. HRInPE(p, M[p])
          BY <1>0 DEF HRInPE
        <5>6. M[p].type = ConfigEntry
          BY <5>4, <5>5, <3>3
        <5> QED BY <5>6, <4>5, <3>10
      <4> QED BY <4>4, <4>5
    <3> QED BY <3>8, <3>9, <3>10
  <2> QED BY <2>1, <2>2, <1>HB DEF HRCommitCfgOK
<1>2. HRPre(b.entries, M)
  BY <1>1, <1>HB, <1>M, <1>K
<1> QED BY <1>2, <1>M

LEMMA HRNoRival ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, state[i] = Candidate,
         IsQuorum(votesGranted[i] \cap latestConfig[i], latestConfig[i])
  PROVE  \A e \in electionHistory : e.term # currentTerm[i]
<1> USE SMTT("r30")
<1> DEFINE T == currentTerm[i]
<1> DEFINE M == log[i]
<1> DEFINE Q == votesGranted[i] \cap latestConfig[i]
<1> DEFINE C == latestConfig[i]
<1>B. HRBase
  BY DEF HRInv, HRBase
<1>0. /\ T \in Nat /\ M \in HRLogs /\ M \in Seq(HREntry) /\ Len(M) \in Nat
      /\ C = HRCfgOf(M) /\ C \subseteq Server /\ Q \subseteq C /\ IsQuorum(Q, C)
      /\ \A v \in Q : HRVF(v, T, i)
      /\ \A j \in 1..Len(M) : M[j].term < T
  BY HRRolesDistinct, LenProperties DEF HRTypeOK, HRLogs, HRInv, HRInvCfgS, HRVF, HRVFSent, HRInvTermBnd
<1>LC. \A a \in HRACH : a.term < T => HRPre(a.entries, M)
  BY HRNewLeaderLC
<1> SUFFICES ASSUME NEW e \in electionHistory, e.term = T PROVE FALSE
  OBVIOUS
<1>1. e.server # i
  BY DEF HRInv, HRInvElectQ, HRElectOK
<1>2. PICK Qe \in SUBSET HRCfgOf(e.entries) :
          IsQuorum(Qe, HRCfgOf(e.entries)) /\ \A v \in Qe : HRLocked(v, T, e.server)
  BY DEF HRInv, HRInvElectQ, HRElectOK
<1>3. /\ e.entries \in HRLogs /\ e.entries \in Seq(HREntry) /\ Len(e.entries) \in Nat
      /\ HRCfgOf(e.entries) \subseteq Server /\ e.server \in Server
      /\ \A j \in 1..Len(e.entries) : e.entries[j].term < T
  BY HRHistType, LenProperties DEF HRInv, HRLogs, HRInvTermBnd
<1>L0. \E n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>B, <1>0, HRLongestAnch
<1>L1. PICK n0 \in Nat : \E a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L0
<1>L. PICK a1 :
          /\ n0 <= Len(M)
          /\ n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M))
          /\ \A a \in HRACH : HRPre(a.entries, M) => Len(a.entries) <= n0
  BY <1>L1
<1> USE <1>L
<1>4. n0 >= 1 => HRPre(a1.entries, e.entries)
  <2> SUFFICES ASSUME n0 >= 1 PROVE HRPre(a1.entries, e.entries)
    OBVIOUS
  <2>1. a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, M)
    OBVIOUS
  <2> USE <2>1
  <2>2. a1.term <= M[n0].term
    BY <1>B, <1>0, HRAnchPreTerm
  <2>3. a1.term < T
    BY <1>0, HRSeqTerms, HRHistType, <2>2 DEF HRInv
  <2> QED BY <2>3 DEF HRInv, HRInvLC
<1>5. HRClose(HRCfgOf(e.entries), HRCfgOf(M))
  <2>1. \A a \in HRACH : HRPre(a.entries, e.entries) /\ Len(a.entries) < Len(e.entries)
                           => Len(a.entries) <= n0
    <3> SUFFICES ASSUME NEW a \in HRACH, HRPre(a.entries, e.entries), Len(a.entries) < Len(e.entries)
                 PROVE  Len(a.entries) <= n0
      OBVIOUS
    <3>0. a.entries \in HRLogs /\ Len(a.entries) >= 1 /\ a.term \in Nat
      BY HRAnchEP, HRHistType DEF HRInv
    <3> USE <3>0
    <3>1. Len(a.entries) \in 1..Len(e.entries)
      BY <1>3, HRLogsType, LenProperties DEF HRInv
    <3> USE <3>1
    <3>2. a.term <= e.entries[Len(a.entries)].term
      BY <1>B, <1>3, HRAnchPreTerm
    <3>3. a.term < T
      BY <3>2, <1>3, <1>0, HRSeqTerms
    <3> QED BY <3>3, <1>LC
  <2>2. \A a \in HRACH : HRPre(a.entries, M) /\ Len(a.entries) < Len(M) => Len(a.entries) <= n0
    OBVIOUS
  <2>3. n0 <= Len(e.entries) /\ n0 <= Len(M)
    <3>1. CASE n0 >= 1
      BY <3>1, <1>4 DEF HRPre
    <3>2. CASE ~(n0 >= 1)
      BY <3>2, <1>3
    <3> QED BY <3>1, <3>2
  <2>4. n0 = 0 \/ (a1 \in HRACH /\ Len(a1.entries) = n0 /\ HRPre(a1.entries, e.entries)
                   /\ HRPre(a1.entries, M))
    BY <1>4
  <2> QED BY <1>B, <1>3, <1>0, <2>1, <2>2, <2>3, <2>4, HRCC
<1>6. \E v \in Qe : v \in Q
  BY <1>5, <1>2, <1>3, <1>0, HRQuorumInt
<1>7. PICK v \in Qe : v \in Q
  BY <1>6
<1>8. HRVF(v, T, i) /\ HRLocked(v, T, e.server) /\ v \in Server
  BY <1>7, <1>2, <1>3, <1>0
<1> QED BY <1>8, <1>1, <1>3 DEF HRLocked

LEMMA HRInvBecome ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, BecomeLeader(i), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE T == currentTerm[i]
<1> DEFINE enew == [server |-> i, term |-> T, entries |-> log[i]]
<1> DEFINE Q == votesGranted[i] \cap latestConfig[i]
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ state[i] = Candidate /\ IsQuorum(Q, latestConfig[i])
      /\ state' = [state EXCEPT ![i] = Leader]
      /\ nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> Len(log[i]) + 1]]
      /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ log' = log /\ commitIndex' = commitIndex
      /\ votesGranted' = votesGranted /\ messages' = messages
      /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY DEF BecomeLeader, LastLogIndex, candidateVars, logVars, configVars, persistVars
<1>CT. /\ \A s \in Server : currentTerm[s] \in Nat /\ log[s] \in Seq(HREntry) /\ commitIndex[s] \in Nat
       /\ state \in [Server -> {Follower, Candidate, Leader}]
       /\ nextIndex \in [Server -> [Server -> Nat \ {0}]] /\ matchIndex \in [Server -> [Server -> Nat]]
       /\ latestConfig[i] \subseteq Server /\ votesGranted[i] \subseteq Server
  BY DEF HRTypeOK
<1>1. /\ \A s \in Server : s # i => /\ state'[s] = state[s] /\ nextIndex'[s] = nextIndex[s]
                                     /\ matchIndex'[s] = matchIndex[s]
      /\ state'[i] = Leader
      /\ \A j \in Server : nextIndex'[i][j] = Len(log[i]) + 1 /\ matchIndex'[i][j] = 0
  BY <1>0, <1>CT
<1>2. electionHistory' = electionHistory \cup {enew} /\ commitHistory' = commitHistory
  <2>1. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {i}
    BY <1>0, <1>1, HRRolesDistinct
  <2>2. {k \in Server : commitIndex'[k] > commitIndex[k]} = {}
    BY <1>0, <1>CT
  <2>3. {[server |-> s, term |-> currentTerm'[s], entries |-> log'[s]] : s \in {i}} = {enew}
    BY <1>0, IsaM("auto")
  <2>4. [server |-> i, term |-> currentTerm'[i], entries |-> log'[i]] = enew
    BY <1>0
  <2> QED BY <2>1, <2>2, <2>3, <2>4, IsaM("auto") DEF RecordEvents
<1>3. /\ \A a \in HRACH : a.term < T => HRPre(a.entries, log[i])
      /\ \A e \in electionHistory : e.term # T
  BY <1>0, HRNewLeaderLC, HRNoRival
<1>4. /\ T \in Nat /\ T >= 1 /\ votedFor[i] = i /\ pendingVote[i] = Nil
      /\ \A j \in 1..Len(log[i]) : log[i][j].term < T
      /\ latestConfig[i] = HRCfgOf(log[i]) /\ latestConfigIndex[i] = LastConfigIndex(log[i])
      /\ log[i] \in HRLogs /\ Len(log[i]) \in Nat
  BY <1>0, <1>CT, LenProperties, HRRolesDistinct DEF HRInvTerm, HRInv, HRInvTermBnd, HRInvCfgS, HRLogs, HRTermOK
<1>5. enew \in HRRec
  BY <1>4, <1>CT DEF HRRec
<1>6. HRLogs' = HRLogs /\ HRACH' = HRACH /\ HRAE' = HRAE
  BY <1>0, <1>2, <1>4 DEF HRLogs, HRACH, HRAnchored, HRAE
<1>7. \A n, x : HRInPE(n, x)' <=> HRInPE(n, x)
  BY <1>6 DEF HRInPE
<1>8. \A v, c \in Server, T2 \in Nat : HRVFSent(v, T2, c)' <=> HRVFSent(v, T2, c)
  BY <1>0, <1>1, HRRolesDistinct DEF HRVFSent
<1>9. /\ \A v, c \in Server, T2 \in Nat : HRVF(v, T2, c)' <=> HRVF(v, T2, c)
      /\ \A v, c \in Server, T2 \in Nat : HRLocked(v, T2, c)' <=> HRLocked(v, T2, c)
  BY <1>8, <1>0 DEF HRVF, HRLocked
<1>10. \A n, x : HRInPE(n, x) => x.term # T
  <2> SUFFICES ASSUME NEW n, NEW x, HRInPE(n, x) PROVE x.term # T
    OBVIOUS
  <2>1. \E e \in electionHistory : e.term = x.term
    BY HRPETermRec
  <2> QED BY <2>1, <1>3
<1>11. \A m \in HRAE : m.mterm # T
  <2> SUFFICES ASSUME NEW m \in HRAE PROVE m.mterm # T
    OBVIOUS
  <2>1. \E e \in electionHistory : HRMsgRec(m, e)
    BY DEF HRInvMsgOK, HRMsgOK, HRInv
  <2> QED BY <2>1, <1>3 DEF HRMsgRec
<1>12. \A a \in HRACH : a.term # T
  <2> SUFFICES ASSUME NEW a \in HRACH PROVE a.term # T
    OBVIOUS
  <2>1. \E e \in electionHistory : e.term = a.term
    BY HRAnchEP DEF HRInv
  <2> QED BY <2>1, <1>3
<1>13. \A v \in Q : /\ HRVFSent(v, T, i) /\ HRVF(v, T, i) /\ v \in Server
                    /\ HRLocked(v, T, i) /\ currentTerm[v] >= T
  <2> SUFFICES ASSUME NEW v \in Q
               PROVE  /\ HRVFSent(v, T, i) /\ HRVF(v, T, i) /\ v \in Server
                      /\ HRLocked(v, T, i) /\ currentTerm[v] >= T
    OBVIOUS
  <2>1. HRVFSent(v, T, i) /\ v \in Server
    BY <1>0, <1>CT, HRRolesDistinct DEF HRVFSent
  <2> USE <2>1
  <2>2. HRVF(v, T, i)
    BY DEF HRVF
  <2> USE <2>2
  <2>3. \/ currentTerm[v] > T
        \/ /\ currentTerm[v] = T /\ votedFor[v] = i
           /\ persistedVoteTerm[v] = T /\ persistedVotedFor[v] = i
    BY <1>4 DEF HRInvVote, HRInv
  <2> USE <2>3
  <2>4. \A c2 \in Server : HRVF(v, T, c2) => c2 = i
    BY <1>4 DEF HRInvVote, HRInv
  <2>5. currentTerm[v] >= T
    BY <1>CT, <1>4
  <2> QED BY <2>4, <2>5 DEF HRLocked
<1>20. HRInvHist'
  BY <1>2, <1>5 DEF HRInvHist, HRInv
<1>21. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> USE <2>1
  <2>2. CASE s = i
    BY <2>2, <1>0, <1>1, <1>4 DEF HRTermOK
  <2>3. CASE s # i
    BY <2>3, <1>0, <1>1 DEF HRTermOK
  <2> QED BY <2>2, <2>3
<1>22. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. HRMsgTermOK(m) /\ m \in DOMAIN messages /\ m.msource \in Server
    BY <1>0, HRMsgBasic DEF HRInvMsgTerm, HRInv
  <2> USE <2>1
  <2>2. state'[m.msource] = Candidate => state[m.msource] = Candidate
    BY <1>1, HRRolesDistinct
  <2> QED BY <2>2, <1>0, <1>2 DEF HRMsgTermOK
<1>23. HRInvVote'
  BY <1>0, <1>8, <1>9 DEF HRInvVote, HRInv
<1>24. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>1. CASE e \in electionHistory
    <3>0. e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
      BY <2>1, <1>HT
    <3>1. HRElectOK(e)
      BY <2>1 DEF HRInvElectQ, HRInv
    <3> USE <3>1
    <3>2. \A v \in HRCfgOf(e.entries) : HRLocked(v, e.term, e.server)' <=> HRLocked(v, e.term, e.server)
      BY <3>0, <1>9
    <3>3. currentTerm'[e.server] = e.term => state'[e.server] # Candidate
      <4>1. CASE e.server = i
        BY <4>1, <1>1, HRRolesDistinct
      <4>2. CASE e.server # i
        BY <4>2, <3>0, <1>0, <1>1 DEF HRElectOK
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>2, <3>3, <1>0 DEF HRElectOK
  <2>2. CASE e = enew
    <3>1. Q \subseteq HRCfgOf(log[i]) /\ IsQuorum(Q, HRCfgOf(log[i]))
      BY <1>0, <1>4
    <3>2. \A t \in Nat : t = T => \A v \in Q : HRLocked(v, t, i)'
      <4> SUFFICES ASSUME NEW t \in Nat, t = T, NEW v \in Q PROVE HRLocked(v, t, i)'
        OBVIOUS
      <4>1. HRLocked(v, t, i) /\ v \in Server
        BY <1>13
      <4> QED BY <4>1, <1>9
    <3>3. T >= 1 /\ T <= currentTerm'[i] /\ (currentTerm'[i] = T => state'[i] # Candidate)
      BY <1>4, <1>0, <1>1, HRRolesDistinct
    <3> QED BY <3>1, <3>2, <3>3, <2>2, <1>4 DEF HRElectOK
  <2> QED BY <2>1, <2>2, <1>2
<1>25. HRInvElectU'
  BY <1>2, <1>3 DEF HRInvElectU, HRInv
<1>26. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. CASE s # i
    BY <2>1, <1>1, <1>0, <1>2, <1>6 DEF HRInvLeader, HRInv, HRLdrA, HRLdrB, HRLdrC, HRLdrD, HRLdrE
  <2>2. CASE s = i
    <3>1. HRLdrA(i)'
      BY <1>2, <1>0 DEF HRLdrA
    <3>2. HRLdrB(i)'
      BY <1>1, <1>0, <1>4 DEF HRLdrB
    <3>3. HRLdrC(i)'
      <4> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesResponse, m.mdest = i,
                          m.mterm = currentTerm'[i], m.msuccess = TRUE
                   PROVE  FALSE
        BY DEF HRLdrC
      <4>1. HRMsgTermOK(m) /\ m \in DOMAIN messages
        BY <1>0 DEF HRInvMsgTerm, HRInv
      <4>2. \E e \in electionHistory : e.server = i /\ e.term = T
        BY <4>1, <1>0 DEF HRMsgTermOK
      <4> QED BY <4>2, <1>3
    <3>4. HRLdrD(i)'
      BY <1>12, <1>6, <1>0 DEF HRLdrD
    <3>5. HRLdrE(i)'
      BY <1>4, <1>0 DEF HRLdrE
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <2>2
  <2> QED BY <2>1, <2>2
<1>27. HRInvEP'
  BY <1>0, <1>2, <1>6 DEF HREPAt, HRInvEP, HRInv
<1>28. HRInvMsgOK'
  BY <1>6, <1>2 DEF HRMsgRec, HRInvMsgOK, HRMsgOK, HRInv
<1>29. HRInvTU'
  BY <1>7 DEF HRInvTU, HRInv
<1>30. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. CASE e \in electionHistory
    BY <2>1, <1>0, <1>6, <1>7 DEF HRInvLRef, HRInv, HRLRefOK
  <2>2. CASE e = enew
    BY <1>4, <1>7, <1>10, <1>6, <1>11, <2>2, <1>0 DEF HRPre, HRLRefOK
  <2> QED BY <2>1, <2>2, <1>2
<1>31. HRInvTermBnd'
  BY <1>1, HRRolesDistinct, <1>4, <1>0, <1>2 DEF HRInvTermBnd, HRInv
<1>32. HRInvCI' /\ HRInvCRec' /\ HRInvCEP' /\ HRInvCfgS'
  BY <1>0, <1>2, <1>6 DEF HRInvCI, HRInvCRec, HRInvCEP, HRInvCfgS, HRInv
<1>33. HRInvLC'
  BY <1>2, <1>3, <1>6 DEF HRInvLC, HRInv
<1>34. HRInvHolder'
  <2>1. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
    <3> SUFFICES ASSUME NEW a \in HRACH, NEW C, HRCaseB(a, C) PROVE HRCaseB(a, C)'
      OBVIOUS
    <3>1. a.term # T
      BY <1>12
    <3> QED BY <3>1, <1>0, <1>2, <1>6, <1>7 DEF HRCaseB
  <2>2. \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
    BY <2>1 DEF HRCommitCfgOK
  <2>3. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a) PROVE HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>0 DEF HRHolderOK, HRHolds
    <3>2. \A c \in Server : \A T2 \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T2 /\ T2 > a.term /\ HRVF(v, T2, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                          T2 > a.term, HRVF(v, T2, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. state[c] = Candidate /\ currentTerm[c] = T2 /\ HRVF(v, T2, c)
        BY <1>1, <1>0, <1>9, HRRolesDistinct
      <4> QED BY <4>1, <1>0 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>0, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E QQ \in SUBSET Server, C \in SUBSET Server :
                         /\ QQ \subseteq C /\ IsQuorum(QQ, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in QQ : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>6
  <2> USE <2>4
  <2>5. PICK QQ \in SUBSET Server, C \in SUBSET Server :
           /\ QQ \subseteq C /\ IsQuorum(QQ, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in QQ : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>2, <2>3
<1>35. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. l # i
    BY <1>4, <1>0 DEF HRTermEntry
  <2>2. state[l] = Leader /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ currentTerm[l] \in Nat
    BY <2>1, <1>0, <1>1, <1>CT DEF HRTermEntry
  <2>3. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>2 DEF HRInvAck, HRInv
  <2>4. HRAcks(l, k)' = HRAcks(l, k)
    BY <2>1, <1>0, <1>1 DEF HRAcks
  <2>5. HRAckLog(l, k)'
    BY <2>3, <2>4, <1>0, <1>2 DEF HRAckLog
  <2>6. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T2 \in Nat, state'[c] = Candidate, currentTerm'[c] = T2,
                        T2 > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T2, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T2 /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>0, <1>CT DEF HRVoteLog
    <3>1. state[c] = Candidate /\ currentTerm[c] = T2 /\ HRVF(v, T2, c) /\ v \in HRAcks(l, k)
          /\ v \in Server
      BY <1>1, <1>0, <1>9, <2>4, HRRolesDistinct DEF HRAcks
    <3> QED BY <3>1, <2>3, <1>0, <1>2 DEF HRVoteLog
  <2>7. HRElecAck(l, k)'
    <3> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l],
                        ~HRHasK(e.entries, log'[l], k)
                 PROVE  \/ \E e2 \in electionHistory' :
                              currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                        \/ \E QQ \in SUBSET HRCfgOf(e.entries) :
                              /\ IsQuorum(QQ, HRCfgOf(e.entries))
                              /\ \A v \in QQ : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
      BY DEF HRElecAck
    <3>1. CASE e \in electionHistory
      BY <3>1, <2>3, <2>4, <1>0, <1>2 DEF HRElecAck
    <3>2. CASE e = enew
      <4>0. T > currentTerm[l] /\ ~HRHasK(log[i], log[l], k)
        BY <3>2, <1>0
      <4>1. CASE \E v \in Q : v \in HRAcks(l, k)
        <5>1. PICK v \in Q : v \in HRAcks(l, k)
          BY <4>1
        <5>2. \/ HRHasK(log[i], log[l], k)
              \/ \E e2 \in electionHistory :
                    currentTerm[l] < e2.term /\ e2.term <= T /\ ~HRHasK(e2.entries, log[l], k)
          BY <5>1, <4>0, <1>13, <1>0, <2>3 DEF HRVoteLog
        <5>3. PICK e2 \in electionHistory :
                 currentTerm[l] < e2.term /\ e2.term <= T /\ ~HRHasK(e2.entries, log[l], k)
          BY <5>2, <4>0
        <5> USE <5>3
        <5>4. e2.term < T /\ e2.term \in Nat
          BY <1>3, <1>HT, <1>4
        <5> QED BY <5>4, <3>2, <1>0, <1>2
      <4>2. CASE ~\E v \in Q : v \in HRAcks(l, k)
        <5>1. Q \subseteq HRCfgOf(enew.entries) /\ IsQuorum(Q, HRCfgOf(enew.entries))
          BY <1>0, <1>4
        <5>2. \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
          <6> SUFFICES ASSUME NEW v \in Q PROVE currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
            OBVIOUS
          <6>1. currentTerm[v] >= T /\ v \in Server
            BY <1>13
          <6>2. currentTerm'[v] > currentTerm'[l]
            BY <6>1, <4>0, <2>2, <1>0, <1>CT, <1>4
          <6>3. v \notin HRAcks(l, k)
            BY <4>2
          <6> QED BY <6>2, <6>3, <2>4
        <5> QED BY <5>1, <5>2, <3>2
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <1>2
  <2> QED BY <2>5, <2>6, <2>7
<1>36. HRInvCfgE'
  BY <1>6, <1>7 DEF HRCfgEntryOK, HRInvCfgE, HRInv
<1>37. HRInvCfgL'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
               PROVE  \/ latestConfigIndex'[s] <= commitIndex'[s]
                      \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
    BY DEF HRInvCfgL
  <2>1. CASE s # i
    BY <2>1, <1>0, <1>1 DEF HRInvCfgL, HRInv
  <2>2. CASE s = i
    BY <1>CT, HRConfigIdx, <2>2, <1>0, <1>4
  <2> QED BY <2>1, <2>2
<1> QED BY <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31,
           <1>32, <1>33, <1>34, <1>35, <1>36, <1>37 DEF HRInv

LEMMA HRUTD ==
  ASSUME HRBase, NEW v \in Server, NEW c \in Server, NEW M \in HRLogs, NEW k \in Nat, k >= 1,
         k <= Len(M), HRHasK(log[v], M, k),
         \/ HRLastTerm(log[c]) > HRLastTerm(log[v])
         \/ HRLastTerm(log[c]) = HRLastTerm(log[v]) /\ Len(log[c]) >= Len(log[v])
  PROVE  \/ HRHasK(log[c], M, k)
         \/ \E e \in electionHistory : /\ M[k].term < e.term /\ e.term <= HRLastTerm(log[c])
                                       /\ ~HRHasK(e.entries, M, k)
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>0. /\ log[v] \in HRLogs /\ log[c] \in HRLogs
      /\ log[v] \in Seq(HREntry) /\ log[c] \in Seq(HREntry) /\ M \in Seq(HREntry)
  BY HRLogsType DEF HRLogs
<1>T. /\ Len(log[v]) \in Nat /\ Len(log[c]) \in Nat /\ Len(M) \in Nat
      /\ \A j \in 1..Len(log[v]) : log[v][j].term \in Nat
      /\ \A j \in 1..Len(log[c]) : log[c][j].term \in Nat
      /\ \A j \in 1..Len(M) : M[j].term \in Nat
      /\ HRLastTerm(log[v]) \in Nat /\ HRLastTerm(log[c]) \in Nat
      /\ Len(log[v]) > 0 => HRLastTerm(log[v]) = log[v][Len(log[v])].term
      /\ Len(log[c]) > 0 => HRLastTerm(log[c]) = log[c][Len(log[c])].term
      /\ Len(log[c]) = 0 => HRLastTerm(log[c]) = 0
  BY <1>0, HRSeqTerms
<1> USE <1>T
<1>EP. \A L \in HRLogs : \A n \in 1..Len(L) : HREPAt(L, n)
  BY DEF HRInvEP
<1>EQ. \A e \in electionHistory : e.term >= 1
  BY DEF HRInvElectQ, HRElectOK
<1>1. k <= Len(log[v]) /\ log[v][k] = M[k] /\ \A j \in 1..k : log[v][j] = M[j]
      /\ k \in 1..Len(log[v]) /\ k \in 1..Len(M)
  BY DEF HRHasK
<1>2. PICK ev \in electionHistory : /\ ev.term = log[v][k].term
                                    /\ Len(ev.entries) < k
  BY <1>EP, <1>1, <1>0 DEF HREPAt
<1>3. M[k].term >= 1 /\ M[k].term \in Nat
  BY <1>EQ, <1>1, <1>2
<1>4. HRLastTerm(log[v]) >= M[k].term /\ Len(log[v]) >= 1
  <2>0. Len(log[v]) >= 1 /\ k <= Len(log[v])
    BY <1>1
  <2> USE <2>0
  <2>1. log[v][k].term <= log[v][Len(log[v])].term
    BY <1>0, HRMono
  <2> QED BY <2>1, <1>1
<1>5. Len(log[c]) >= 1 /\ HRLastTerm(log[c]) = log[c][Len(log[c])].term
      /\ HRLastTerm(log[c]) >= M[k].term
  BY <1>3, <1>4
<1>6. PICK ec \in electionHistory : /\ ec.term = log[c][Len(log[c])].term
                                    /\ Len(ec.entries) < Len(log[c])
                                    /\ HRPre(ec.entries, log[c])
                                    /\ \A j \in (Len(ec.entries)+1)..Len(log[c]) :
                                          log[c][j].term = log[c][Len(log[c])].term
  BY <1>5, <1>EP, <1>0 DEF HREPAt
<1>7. ec \in HRRec /\ Len(ec.entries) \in Nat /\ ec.entries \in Seq(HREntry)
  BY LenProperties DEF HRInvHist, HRRec
<1>8. CASE HRLastTerm(log[c]) > M[k].term
  <2>1. CASE HRHasK(ec.entries, M, k)
    BY <2>1, <1>6, <1>7 DEF HRHasK, HRPre
  <2>2. CASE ~HRHasK(ec.entries, M, k)
    BY <1>8, <1>6, <1>5, <1>3, <2>2
  <2> QED BY <2>1, <2>2
<1>9. CASE HRLastTerm(log[c]) <= M[k].term
  <2>1. Len(log[c]) >= Len(log[v]) /\ HRLastTerm(log[c]) = M[k].term
    BY <1>9, <1>4, <1>5, <1>3
  <2>2. PICK em \in electionHistory : /\ em.term = M[k].term
                                      /\ Len(em.entries) < k
    BY <1>EP, <1>1 DEF HREPAt
  <2>3. em = ec
    BY <2>2, <1>6, <1>5, <2>1 DEF HRInvElectU
  <2>4. log[c][k].term = M[k].term /\ k <= Len(log[c])
    BY <2>3, <2>2, <2>1, <1>1, <1>7, <1>6, <1>5
  <2> USE <2>4
  <2>5. \A j \in 1..k : log[c][j] = M[j]
    BY <1>1, <1>0, HRLM
  <2> QED BY <2>5 DEF HRHasK
<1> QED BY <1>8, <1>9, <1>5, <1>3

LEMMA HRRecNoop ==
  ASSUME HRTypeOK, HRTypeOK', RecordEvents,
         \A s \in Server : state'[s] = Leader => state[s] = Leader,
         \A s \in Server : commitIndex'[s] <= commitIndex[s]
  PROVE  electionHistory' = electionHistory /\ commitHistory' = commitHistory
<1> USE SMTT("r30")
<1>1. {s \in Server : state[s] # Leader /\ state'[s] = Leader} = {}
  OBVIOUS
<1>2. {s \in Server : commitIndex'[s] > commitIndex[s]} = {}
  BY DEF HRTypeOK
<1> QED BY <1>1, <1>2, IsaM("auto") DEF RecordEvents

HRLogFrameHyp ==
  /\ log' = log /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  /\ HRAE' \subseteq HRAE
  /\ \A s \in Server : currentTerm'[s] \in Nat /\ currentTerm[s] <= currentTerm'[s]
  /\ \A s \in Server : state'[s] = Candidate => state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]
  /\ \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0

LEMMA HRInvLogFrame ==
  ASSUME HRTypeOK, HRInv, HRLogFrameHyp
  PROVE  /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
         /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
         /\ HRLogs' = HRLogs /\ HRACH' = HRACH
         /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
         /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
         /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
         /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
         /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
<1> USE SMTT("r30")
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. log' = log /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory /\ HRAE' \subseteq HRAE
  BY DEF HRLogFrameHyp
<1> USE <1>0
<1>1a. \A s \in Server : currentTerm'[s] \in Nat /\ currentTerm[s] <= currentTerm'[s]
  BY DEF HRLogFrameHyp
<1>1b. \A s \in Server : state'[s] = Candidate => state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]
  BY DEF HRLogFrameHyp
<1>1c. \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0
  BY DEF HRLogFrameHyp
<1>CT. \A s \in Server : currentTerm[s] \in Nat
  BY DEF HRTypeOK
<1>3. HRLogs' = HRLogs /\ HRACH' = HRACH
  BY DEF HRLogs, HRACH, HRAnchored
<1> USE <1>3
<1>4. \A n, x : HRInPE(n, x)' => HRInPE(n, x)
  BY DEF HRInPE
<1>8. \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
  BY <1>HT, <1>1a, <1>CT DEF HRInvElectQ, HRElectOK, HRInv
<1>10. HRInvHist' /\ HRInvElectU' /\ HRInvLC' /\ HRInvCEP'
  BY DEF HRInvHist, HRInvElectU, HRInvLC, HRInvCEP, HRInv
<1>17. HRInvEP'
  BY DEF HREPAt, HRInvEP, HRInv
<1>18. HRInvMsgOK'
  BY DEF HRMsgRec, HRInvMsgOK, HRMsgOK, HRInv
<1>19. HRInvTU'
  BY <1>4 DEF HRInvTU, HRInv
<1>20. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. e \in electionHistory /\ currentTerm[e.server] = e.term
    BY <1>8
  <2>2. HRLRefOK(e)
    BY <2>1 DEF HRInvLRef, HRInv
  <2> QED BY <2>2, <1>4 DEF HRLRefOK
<1>T. \A s \in Server : \A j \in 1..Len(log[s]) : log[s][j].term \in Nat
  <2> SUFFICES ASSUME NEW s \in Server PROVE \A j \in 1..Len(log[s]) : log[s][j].term \in Nat
    OBVIOUS
  <2>1. log[s] \in Seq(HREntry)
    BY DEF HRTypeOK
  <2> QED BY <2>1, HRSeqTerms
<1>21. HRInvTermBnd'
  BY <1>1a, <1>1b, <1>T, <1>HT DEF HRInvTermBnd, HRTypeOK, HRInv
<1>22. HRInvCI'
  BY <1>1a, <1>1c, <1>HT, <1>CT DEF HRInvCI, HRInv
<1>23. HRInvCRec'
  BY <1>1a, <1>HT, <1>CT DEF HRInvCRec, HRInv
<1>28. HRInvCfgE'
  BY <1>4 DEF HRCfgEntryOK, HRInvCfgE, HRInv
<1>30. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
  BY <1>4, <1>8 DEF HRCaseB
<1>31. \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
  BY <1>30 DEF HRCommitCfgOK
<1>32. \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>1a, <1>HT, <1>CT DEF HRHolds
<1> QED BY <1>10, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>28, <1>4, <1>8,
           <1>30, <1>31, <1>32

LEMMA HRVoteHolds ==
  ASSUME HRBase, NEW v \in Server, NEW c \in Server, NEW a \in HRACH, HRPre(a.entries, log[v]),
         \/ HRLastTerm(log[c]) > HRLastTerm(log[v])
         \/ HRLastTerm(log[c]) = HRLastTerm(log[v]) /\ Len(log[c]) >= Len(log[v])
  PROVE  HRPre(a.entries, log[c])
<1> USE DEF HRBase
<1>0. /\ a \in HRRec /\ a.entries \in HRLogs /\ Len(a.entries) >= 1
      /\ a.entries[Len(a.entries)].term = a.term /\ a.entries \in Seq(HREntry)
  BY HRAnchEP, HRLogsType
<1> USE <1>0
<1>1. HRHasK(log[v], a.entries, Len(a.entries))
  BY HRPreHasK
<1>2. Len(a.entries) \in Nat /\ Len(a.entries) <= Len(a.entries)
  BY LenProperties
<1>3. \/ HRHasK(log[c], a.entries, Len(a.entries))
      \/ \E e \in electionHistory : /\ a.entries[Len(a.entries)].term < e.term
                                    /\ e.term <= HRLastTerm(log[c])
                                    /\ ~HRHasK(e.entries, a.entries, Len(a.entries))
  BY <1>1, <1>2, HRUTD
<1>4. \A e \in electionHistory : a.term < e.term => HRHasK(e.entries, a.entries, Len(a.entries))
  <2> SUFFICES ASSUME NEW e \in electionHistory, a.term < e.term
               PROVE  HRHasK(e.entries, a.entries, Len(a.entries))
    OBVIOUS
  <2>1. HRPre(a.entries, e.entries)
    BY DEF HRInvLC
  <2> QED BY <2>1, HRPreHasK
<1>5. HRHasK(log[c], a.entries, Len(a.entries))
  BY <1>3, <1>4
<1> QED BY <1>5, HRPreHasK

LEMMA HRVoteAck ==
  ASSUME HRBase, NEW v \in Server, NEW c \in Server, NEW l \in Server, NEW k \in Nat,
         HRTermEntry(l, k),
         \/ HRHasK(log[v], log[l], k)
         \/ \E e \in electionHistory :
               currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k),
         \/ HRLastTerm(log[c]) > HRLastTerm(log[v])
         \/ HRLastTerm(log[c]) = HRLastTerm(log[v]) /\ Len(log[c]) >= Len(log[v])
  PROVE  \/ HRHasK(log[c], log[l], k)
         \/ \E e \in electionHistory :
               currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k)
<1> USE SMTT("r30")
<1> USE DEF HRBase
<1>1. CASE \E e \in electionHistory :
              currentTerm[l] < e.term /\ e.term <= currentTerm[c] /\ ~HRHasK(e.entries, log[l], k)
  BY <1>1
<1>2. CASE HRHasK(log[v], log[l], k)
  <2>0. /\ log[l] \in HRLogs /\ k >= 1 /\ k <= Len(log[l]) /\ log[l][k].term = currentTerm[l]
        /\ log[c] \in Seq(HREntry) /\ currentTerm[c] \in Nat
    BY DEF HRTermEntry, HRLogs, HRTypeOK
  <2> USE <2>0
  <2>1. \/ HRHasK(log[c], log[l], k)
        \/ \E e \in electionHistory : /\ log[l][k].term < e.term /\ e.term <= HRLastTerm(log[c])
                                      /\ ~HRHasK(e.entries, log[l], k)
    BY <1>2, HRUTD
  <2>2. HRLastTerm(log[c]) <= currentTerm[c] /\ HRLastTerm(log[c]) \in Nat
    BY HRSeqTerms DEF HRInvTermBnd
  <2>3. \A e \in electionHistory : e.term \in Nat
    BY DEF HRInvHist, HRRec
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA HRLastTermLog ==
  ASSUME HRTypeOK, NEW i \in Server
  PROVE  LastLogTerm(i) = HRLastTerm(log[i]) /\ LastLogIndex(i) = Len(log[i])
BY DEF LastLogTerm, LastLogIndex, HRLastTerm

HRCanGrant(i, m) ==
  /\ LogUpToDate(m.mlastLogTerm, m.mlastLogIndex, LastLogTerm(i), LastLogIndex(i))
  /\ \/ m.mterm > currentTerm[i]
     \/ /\ m.mterm = currentTerm[i]
        /\ votedFor[i] \in {Nil, m.msource}

HRRVD(i, m) ==
  /\ m.mterm > currentTerm[i]
  /\ HRCanGrant(i, m)
  /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
  /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
  /\ state' = [state EXCEPT ![i] = Follower]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
  /\ pendingVote' = [pendingVote EXCEPT ![i] =
        [candidate |-> m.msource, term |-> m.mterm]]
  /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor>>
  /\ Discard(m)
  /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                 leaseVars, diskVars, configVars>>

LEMMA HRInvRVReqD ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
         pendingVote[m.mdest] = Nil, HRRVD(m.mdest, m), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1> DEFINE src == m.msource
<1> DEFINE T1 == m.mterm
<1> DEFINE pv == [candidate |-> src, term |-> T1]
<1>B. HRBase
  BY DEF HRBase, HRInv
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ i \in Server /\ src \in Server /\ T1 \in Nat /\ src # i /\ currentTerm[i] \in Nat
      /\ T1 > currentTerm[i] /\ T1 <= currentTerm[src] /\ HRMsgTermOK(m)
  BY HRMsgPeer DEF HRInvMsgTerm, HRInv, HRRVD
<1>1. /\ currentTerm' = [currentTerm EXCEPT ![i] = T1]
      /\ votedFor' = [votedFor EXCEPT ![i] = src]
      /\ state' = [state EXCEPT ![i] = Follower]
      /\ persistedTerm' = [persistedTerm EXCEPT ![i] = T1]
      /\ pendingVote' = [pendingVote EXCEPT ![i] = pv]
      /\ persistedVoteTerm' = persistedVoteTerm /\ persistedVotedFor' = persistedVotedFor
      /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
      /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
      /\ DOMAIN messages' \subseteq DOMAIN messages
  BY HRDomDiscard DEF HRRVD, Discard, logVars, leaderVars, candidateVars, configVars
<1>2. LogUpToDate(m.mlastLogTerm, m.mlastLogIndex, HRLastTerm(log[i]), Len(log[i]))
  BY <1>0, HRLastTermLog DEF HRRVD, HRCanGrant
<1>3. /\ \A s \in Server : s # i => /\ currentTerm'[s] = currentTerm[s] /\ votedFor'[s] = votedFor[s]
                                     /\ state'[s] = state[s] /\ persistedTerm'[s] = persistedTerm[s]
                                     /\ pendingVote'[s] = pendingVote[s]
      /\ currentTerm'[i] = T1 /\ votedFor'[i] = src /\ state'[i] = Follower /\ persistedTerm'[i] = T1
      /\ pendingVote'[i] = pv
      /\ \A s \in Server : currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat /\ currentTerm[s] <= currentTerm'[s]
  BY <1>0, <1>1 DEF HRTypeOK
<1>4. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY <1>1, <1>3, HRRecNoop, HRRolesDistinct DEF HRTypeOK
<1>5. HRAE' \subseteq HRAE
  BY <1>1 DEF HRAE
<1>6. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>1, <1>3, <1>4, <1>5, HRRolesDistinct, HRInvLogFrame DEF HRLogFrameHyp
<1>7. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c)
  BY <1>1, <1>3, HRRolesDistinct DEF HRVFSent
<1>8. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c) \/ (v = i /\ T = T1 /\ c = src)
  BY <1>7, <1>3 DEF HRVF
<1>9. \A c2 \in Server : ~HRVF(i, T1, c2)
  BY <1>0 DEF HRInvVote, HRVF, HRInv
<1>10. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>1, <1>3, <1>8, <1>0 DEF HRLocked
<1>11. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2>2. CASE s # i
    BY <2>1, <2>2, <1>1, <1>3 DEF HRTermOK
  <2>3. CASE s = i
    <3>1. persistedVoteTerm[i] \in Nat
      BY <1>0 DEF HRTypeOK
    <3>2. /\ currentTerm'[i] = T1 /\ persistedTerm'[i] = T1 /\ pendingVote'[i] = pv /\ votedFor'[i] = src
          /\ state'[i] = Follower /\ persistedVoteTerm'[i] = persistedVoteTerm[i]
      BY <1>1, <1>3
    <3> USE <3>2
    <3>3. persistedVoteTerm[i] <= currentTerm[i]
      BY <2>1, <2>3 DEF HRTermOK
    <3>4. HRTermOK(i)'
      BY <3>1, <3>3, <1>0 DEF HRTermOK
    <3> QED BY <3>4, <2>3
  <2> QED BY <2>2, <2>3
<1>12. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. mm \in DOMAIN messages /\ mm.msource \in Server /\ mm.mterm \in Nat
    BY <1>1, HRMsgBasic
  <2> USE <2>1
  <2>2. HRMsgTermOK(mm)
    BY DEF HRInvMsgTerm, HRInv
  <2> QED BY <2>2, <1>1, <1>3, <1>4, HRRolesDistinct DEF HRMsgTermOK
<1>13. HRInvVote'
  <2>1. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' =>
           /\ T <= currentTerm'[c]
           /\ \/ currentTerm'[v] > T
              \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                 /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
    BY <1>7, <1>1, <1>3, <1>0 DEF HRInvVote, HRInv
  <2>2. \A v \in Server : pendingVote'[v] # Nil =>
           /\ pendingVote'[v].candidate # v
           /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
    BY <1>0, <1>1, <1>3 DEF HRInvVote, HRTypeOK, HRPending, HRInv
  <2>3. \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1)' /\ HRVF(v, T, c2)' => c1 = c2
    BY <1>8, <1>9 DEF HRInvVote, HRInv
  <2> QED BY <2>1, <2>2, <2>3 DEF HRInvVote
<1>14. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>4, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>10
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY <1>3, HRRolesDistinct DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>15. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. s # i /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s]
    BY <1>3, HRRolesDistinct
  <2> USE <2>1
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>1, <1>4, <1>6 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY <1>1 DEF HRLdrC
  <2> QED BY <2>3, <2>4
<1>16. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>6 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>0. c # i /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>3, HRRolesDistinct
      <4>1. CASE HRVF(v, T, c)
        BY <4>0, <4>1, <1>1 DEF HRHolderOK
      <4>2. CASE v = i /\ T = T1 /\ c = src
        BY <4>0, <4>2, <1>0, <1>2, <1>B, HRVoteHolds, <1>1 DEF HRMsgTermOK, LogUpToDate, HRHolderOK, HRHolds
      <4> QED BY <4>1, <4>2, <1>8
    <3> QED BY <3>1, <3>2, <1>3 DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>6
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>6
<1>17. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. l # i /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HRTermEntry(l, k)
        /\ k \in 1..Len(log[l]) /\ k \in Nat
    BY <1>1, <1>3, HRRolesDistinct DEF HRTermEntry
  <2> USE <2>1
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY DEF HRInvAck, HRInv
  <2>3. HRAcks(l, k)' \subseteq HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <1>1 DEF HRAcks
  <2>4. HRAckLog(l, k)'
    <3> SUFFICES ASSUME NEW v \in HRAcks(l, k)'
                 PROVE  /\ currentTerm'[v] >= currentTerm'[l]
                        /\ \/ HRHasK(log'[v], log'[l], k)
                           \/ \E e \in electionHistory' :
                                 /\ currentTerm'[l] < e.term /\ e.term <= currentTerm'[v]
                                 /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRAckLog
    <3>1. v \in HRAcks(l, k) /\ v \in Server
      BY <2>3
    <3> USE <3>1
    <3>2. /\ currentTerm[v] >= currentTerm[l]
          /\ \/ HRHasK(log[v], log[l], k)
             \/ \E e \in electionHistory :
                   currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
      BY <2>2 DEF HRAckLog
    <3>3. currentTerm[v] <= currentTerm'[v] /\ currentTerm'[v] \in Nat /\ currentTerm[v] \in Nat
          /\ currentTerm[l] \in Nat
      BY <1>3 DEF HRTypeOK
    <3> QED BY <3>2, <3>3, <1>1, <1>4, <1>HT
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>3 DEF HRVoteLog
    <3>0. /\ v \in HRAcks(l, k) /\ v \in Server /\ c # i /\ state[c] = Candidate /\ currentTerm[c] = T
          /\ T > currentTerm[l]
      BY <2>3, <1>3, HRRolesDistinct
    <3> USE <3>0
    <3>1. CASE HRVF(v, T, c)
      BY <3>1, <2>2, <1>1, <1>4 DEF HRVoteLog
    <3>2. CASE v = i /\ T = T1 /\ c = src
      <4>1. m.mlastLogTerm = HRLastTerm(log[src]) /\ m.mlastLogIndex = Len(log[src])
        BY <3>2, <1>0 DEF HRMsgTermOK
      <4>2. \/ HRLastTerm(log[src]) > HRLastTerm(log[i])
            \/ HRLastTerm(log[src]) = HRLastTerm(log[i]) /\ Len(log[src]) >= Len(log[i])
        BY <4>1, <1>2 DEF LogUpToDate
      <4>3. \/ HRHasK(log[i], log[l], k)
            \/ \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[src] /\ ~HRHasK(e.entries, log[l], k)
        BY <3>2, <2>2, <1>HT, <1>0 DEF HRAckLog
      <4>4. \/ HRHasK(log[src], log[l], k)
            \/ \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[src] /\ ~HRHasK(e.entries, log[l], k)
        BY <4>2, <4>3, <1>B, <1>0, HRVoteAck
      <4> QED BY <4>4, <3>2, <1>1, <1>4
    <3> QED BY <3>1, <3>2, <1>8
  <2>6. HRElecAck(l, k)'
    <3> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l],
                        ~HRHasK(e.entries, log'[l], k)
                 PROVE  \/ \E e2 \in electionHistory' :
                              currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                        \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                              /\ IsQuorum(Q, HRCfgOf(e.entries))
                              /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
      BY DEF HRElecAck
    <3>0. e \in electionHistory /\ HRCfgOf(e.entries) \subseteq Server
      BY <1>4, <1>HT
    <3> USE <3>0
    <3>1. \/ \E e2 \in electionHistory :
                currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
          \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                /\ IsQuorum(Q, HRCfgOf(e.entries))
                /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
      BY <2>2, <1>1 DEF HRElecAck
    <3> QED BY <3>1, <2>3, <1>1, <1>3, <1>4
  <2> QED BY <2>4, <2>5, <2>6
<1>18. HRInvCfgS' /\ HRInvCfgL'
  BY <1>1, <1>3, HRRolesDistinct DEF HRInvCfgS, HRInvCfgL, HRInv
<1> QED BY <1>6, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18 DEF HRInv

LEMMA HRInvTimeout ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, Timeout(i), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE nt == currentTerm[i] + 1
<1> DEFINE RVs == {[mtype        |-> RequestVoteRequest,
                    mterm        |-> nt,
                    mlastLogTerm |-> LastLogTerm(i),
                    mlastLogIndex |-> LastLogIndex(i),
                    msource      |-> i,
                    mdest        |-> j] : j \in latestConfig[i] \ {i}}
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ currentTerm[i] \in Nat /\ nt \in Nat /\ nt > currentTerm[i] /\ nt >= 1
      /\ state[i] \in {Follower, Candidate} /\ pendingVote[i] = Nil
  BY DEF Timeout, HRTypeOK
<1>1. /\ currentTerm' = [currentTerm EXCEPT ![i] = nt]
      /\ state' = [state EXCEPT ![i] = Candidate]
      /\ votedFor' = [votedFor EXCEPT ![i] = i]
      /\ votesGranted' = [votesGranted EXCEPT ![i] = {i}]
      /\ persistedTerm' = [persistedTerm EXCEPT ![i] = nt]
      /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = nt]
      /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = i]
      /\ pendingVote' = pendingVote
      /\ DOMAIN messages' = DOMAIN messages \cup RVs
      /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ committedConfigIndex' = committedConfigIndex
  BY HRDomSendAll DEF Timeout, SendAll, leaderVars, configVars
<1>2. /\ \A s \in Server : s # i => /\ currentTerm'[s] = currentTerm[s] /\ state'[s] = state[s]
                                     /\ votedFor'[s] = votedFor[s] /\ votesGranted'[s] = votesGranted[s]
                                     /\ persistedTerm'[s] = persistedTerm[s]
                                     /\ persistedVoteTerm'[s] = persistedVoteTerm[s]
                                     /\ persistedVotedFor'[s] = persistedVotedFor[s]
      /\ currentTerm'[i] = nt /\ state'[i] = Candidate /\ votedFor'[i] = i /\ votesGranted'[i] = {i}
      /\ persistedTerm'[i] = nt /\ persistedVoteTerm'[i] = nt /\ persistedVotedFor'[i] = i
      /\ \A s \in Server : currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat /\ currentTerm[s] <= currentTerm'[s]
  BY <1>0, <1>1 DEF HRTypeOK
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY <1>1, <1>2, HRRecNoop, HRRolesDistinct DEF HRTypeOK
<1>4. \A r \in RVs : /\ r.mtype = RequestVoteRequest /\ r.msource = i /\ r.mterm = nt
                     /\ r.mdest \in Server /\ r.mdest # i
                     /\ r.mlastLogTerm = HRLastTerm(log[i]) /\ r.mlastLogIndex = Len(log[i])
  BY DEF LastLogTerm, LastLogIndex, HRLastTerm, HRTypeOK
<1>5. HRAE' = HRAE
  BY <1>1, <1>4, HRMsgTypesDistinct DEF HRAE
<1>6a. \A s \in Server : state'[s] = Candidate => state[s] = Candidate \/ currentTerm'[s] > currentTerm[s]
  BY <1>0, <1>2
<1>6b. \A s \in Server : commitIndex'[s] = commitIndex[s] \/ commitIndex'[s] = 0
  BY <1>1
<1>6. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>1, <1>2, <1>3, <1>5, <1>6a, <1>6b, HRInvLogFrame DEF HRLogFrameHyp
<1>7. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c) \/ (v = i /\ c = i /\ T = nt)
  BY <1>1, <1>2, <1>4, HRMsgTypesDistinct DEF HRVFSent
<1>8. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c) \/ (v = i /\ c = i /\ T = nt)
  BY <1>7, <1>1 DEF HRVF
<1>9. \A v, c \in Server : ~HRVF(v, nt, i) /\ ~HRVF(i, nt, c)
  BY <1>0 DEF HRInvVote, HRVF, HRTypeOK, HRPending, HRInv
<1>10. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>2, <1>8, <1>0 DEF HRLocked
<1>11. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2>2. CASE s # i
    BY <2>1, <2>2, <1>1, <1>2 DEF HRTermOK
  <2>3. CASE s = i
    BY <2>3, <1>0, <1>1, <1>2, HRRolesDistinct DEF HRTermOK
  <2> QED BY <2>2, <2>3
<1>12. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. CASE m \in RVs
    BY <2>1, <1>4, <1>1, <1>2, HRMsgTypesDistinct DEF HRMsgTermOK
  <2>2. CASE m \in DOMAIN messages
    BY <2>2, HRMsgBasic, <1>0, <1>1, <1>2, <1>3 DEF HRInvMsgTerm, HRInv, HRMsgTermOK
  <2> QED BY <2>1, <2>2, <1>1
<1>13. HRInvVote'
  <2>1. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' =>
           /\ T <= currentTerm'[c]
           /\ \/ currentTerm'[v] > T
              \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                 /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
    BY <1>7, <1>2, <1>0 DEF HRInvVote, HRInv
  <2>2. \A v \in Server : pendingVote'[v] # Nil =>
           /\ pendingVote'[v].candidate # v
           /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
    BY <1>1, <1>2 DEF HRInvVote, HRTypeOK, HRPending, HRInv
  <2>3. \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1)' /\ HRVF(v, T, c2)' => c1 = c2
    BY <1>8, <1>9 DEF HRInvVote, HRInv
  <2> QED BY <2>1, <2>2, <2>3 DEF HRInvVote
<1>14. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>3, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>10
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY <1>2, <1>0 DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>15. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. s # i /\ state[s] = Leader /\ currentTerm'[s] = currentTerm[s]
    BY <1>2, HRRolesDistinct
  <2> USE <2>1
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>1, <1>3, <1>6 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY <1>1, <1>4, HRMsgTypesDistinct DEF HRLdrC
  <2> QED BY <2>3, <2>4
<1>16. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>6 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. CASE c = i
        BY <4>1, <1>2, <1>8, <1>9, <1>1 DEF HRHolderOK, HRHolds
      <4>2. CASE c # i
        BY <4>2, <1>2, <1>8, <1>1 DEF HRHolderOK
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <1>2 DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>6
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>6
<1>17. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. l # i /\ state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HRTermEntry(l, k)
        /\ k \in 1..Len(log[l])
    BY <1>1, <1>2, HRRolesDistinct DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2>3. HRAcks(l, k)' = HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <2>1, <1>1, <1>4, HRMsgTypesDistinct DEF HRAcks
  <2>4. HRAckLog(l, k)'
    <3> SUFFICES ASSUME NEW v \in HRAcks(l, k)
                 PROVE  /\ currentTerm'[v] >= currentTerm'[l]
                        /\ \/ HRHasK(log'[v], log'[l], k)
                           \/ \E e \in electionHistory' :
                                 /\ currentTerm'[l] < e.term /\ e.term <= currentTerm'[v]
                                 /\ ~HRHasK(e.entries, log'[l], k)
      BY <2>3 DEF HRAckLog
    <3>1. /\ v \in Server /\ currentTerm[v] >= currentTerm[l]
          /\ \/ HRHasK(log[v], log[l], k)
             \/ \E e \in electionHistory :
                   currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
      BY <2>2, <2>3 DEF HRAckLog
    <3> USE <3>1
    <3>2. /\ currentTerm[v] <= currentTerm'[v] /\ currentTerm[v] \in Nat /\ currentTerm'[v] \in Nat
          /\ currentTerm'[l] = currentTerm[l] /\ currentTerm[l] \in Nat
      BY <2>1, <1>2
    <3> USE <3>2
    <3>3. CASE HRHasK(log[v], log[l], k)
      BY <3>3, <1>1
    <3>4. CASE \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
      <4>1. PICK e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
        BY <3>4
      <4>2. e.term \in Nat
        BY <1>HT
      <4> QED BY <4>1, <4>2, <1>1, <1>3
    <3> QED BY <3>3, <3>4
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>2 DEF HRVoteLog
    <3>0. v \in HRAcks(l, k) /\ v \in Server
      BY <2>3
    <3> USE <3>0
    <3>1. CASE c = i
      BY <3>1, <1>2, <1>8, <1>9, <2>2, <2>1, <1>1, <1>3, <1>0, <1>HT DEF HRAckLog
    <3>2. CASE c # i
      BY <3>2, <1>2, <1>8, <2>1, <2>2, <1>1, <1>3 DEF HRVoteLog
    <3> QED BY <3>1, <3>2
  <2>6. HRElecAck(l, k)'
    BY <2>2, <2>3, <2>1, <1>1, <1>2, <1>3, <1>HT DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>18. HRInvCfgS' /\ HRInvCfgL'
  BY <1>1, <1>2, HRRolesDistinct DEF HRInvCfgS, HRInvCfgL, HRInv
<1> QED BY <1>6, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18 DEF HRInv

HRQuietStep(i, nt) ==
  /\ nt >= currentTerm[i]
  /\ currentTerm' = [currentTerm EXCEPT ![i] = nt]
  /\ persistedTerm' = [persistedTerm EXCEPT ![i] = nt]
  /\ state' \in [Server -> {Follower, Candidate, Leader}]
  /\ \A s \in Server : s # i => state'[s] = state[s]
  /\ state'[i] = Follower \/ (state'[i] = state[i] /\ nt = currentTerm[i])
  /\ votedFor' = IF nt > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
  /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
  /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
  /\ committedConfigIndex' = committedConfigIndex /\ persistedVoteTerm' = persistedVoteTerm
  /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  /\ \A s \in Server : \A v \in votesGranted'[s] : v \in votesGranted[s] \/ HRVFSent(v, currentTerm[s], s)
  /\ \A r \in DOMAIN messages' : r \notin DOMAIN messages =>
        /\ r.mtype \in {RequestVoteResponse, AppendEntriesResponse}
        /\ r.mterm <= currentTerm'[r.msource] /\ r.msource # r.mdest
        /\ r.mtype = RequestVoteResponse => r.mvoteGranted = FALSE
        /\ r.mtype = AppendEntriesResponse => r.msuccess = FALSE

LEMMA HRInvQuiet ==
  ASSUME HRTypeOK, HRInv, NEW i \in Server, NEW nt \in Nat, HRQuietStep(i, nt)
  PROVE  HRInv'
<1> USE SMTT("r30")
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ committedConfigIndex' = committedConfigIndex /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
      /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY DEF HRQuietStep
<1> USE <1>0
<1>M. \A r \in DOMAIN messages' : r \notin DOMAIN messages =>
         /\ r.mtype \in {RequestVoteResponse, AppendEntriesResponse}
         /\ r.mterm <= currentTerm'[r.msource] /\ r.msource # r.mdest
         /\ r.mtype = RequestVoteResponse => r.mvoteGranted = FALSE
         /\ r.mtype = AppendEntriesResponse => r.msuccess = FALSE
  BY DEF HRQuietStep
<1>VG. \A s \in Server : \A v \in votesGranted'[s] : v \in votesGranted[s] \/ HRVFSent(v, currentTerm[s], s)
  BY DEF HRQuietStep
<1>Q. /\ nt >= currentTerm[i]
      /\ currentTerm' = [currentTerm EXCEPT ![i] = nt]
      /\ persistedTerm' = [persistedTerm EXCEPT ![i] = nt]
      /\ state' \in [Server -> {Follower, Candidate, Leader}]
      /\ \A s \in Server : s # i => state'[s] = state[s]
      /\ state'[i] = Follower \/ (state'[i] = state[i] /\ nt = currentTerm[i])
      /\ votedFor' = IF nt > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
  BY DEF HRQuietStep
<1>1a. \A s \in Server : currentTerm[s] \in Nat /\ currentTerm'[s] \in Nat /\ currentTerm[s] <= currentTerm'[s]
  BY <1>Q DEF HRTypeOK
<1>1b. \A s \in Server : currentTerm'[s] = currentTerm[s] => votedFor'[s] = votedFor[s]
  BY <1>Q DEF HRTypeOK
<1>1c. \A s \in Server : state'[s] # Follower => state'[s] = state[s] /\ currentTerm'[s] = currentTerm[s]
  BY <1>Q DEF HRTypeOK
<1>1d. \A s \in Server : s # i => /\ currentTerm'[s] = currentTerm[s] /\ votedFor'[s] = votedFor[s]
                                  /\ persistedTerm'[s] = persistedTerm[s] /\ state'[s] = state[s]
  BY <1>Q DEF HRTypeOK
<1>1e. /\ currentTerm'[i] = nt /\ persistedTerm'[i] = nt /\ nt >= currentTerm[i]
       /\ nt > currentTerm[i] => votedFor'[i] = Nil /\ state'[i] = Follower
       /\ nt = currentTerm[i] => votedFor'[i] = votedFor[i]
       /\ state'[i] # Follower => state'[i] = state[i]
  BY <1>Q DEF HRTypeOK
<1>1f. /\ \A s \in Server : state'[s] = Leader => state[s] = Leader /\ currentTerm'[s] = currentTerm[s]
       /\ \A s \in Server : state'[s] = Candidate => state[s] = Candidate /\ currentTerm'[s] = currentTerm[s]
  BY <1>1c, HRRolesDistinct
<1>2. HRAE' \subseteq HRAE
  BY <1>M, HRMsgTypesDistinct DEF HRAE
<1>3. HRLogs' = HRLogs /\ HRACH' = HRACH
  BY DEF HRLogs, HRACH, HRAnchored
<1>4. \A n, x : HRInPE(n, x)' => HRInPE(n, x)
  BY <1>2, <1>3 DEF HRInPE
<1>5. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c)
  <2> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
               PROVE  HRVFSent(v, T, c)
    OBVIOUS
  <2>1. CASE \E m \in DOMAIN messages' :
                /\ m.mtype = RequestVoteResponse /\ m.mvoteGranted = TRUE
                /\ m.msource = v /\ m.mdest = c /\ m.mterm = T
    BY <2>1, <1>M DEF HRVFSent
  <2>2. CASE state'[c] # Follower /\ currentTerm'[c] = T /\ v \in votesGranted'[c]
    BY <2>2, <1>1c, <1>VG DEF HRVFSent
  <2> QED BY <2>1, <2>2 DEF HRVFSent
<1>6. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c)
  BY <1>5 DEF HRVF
<1>7. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>1a, <1>1b, <1>6 DEF HRLocked
<1>8. \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
  BY <1>1a, <1>HT DEF HRInvElectQ, HRElectOK, HRInv
<1>10. HRInvHist'
  BY DEF HRInvHist, HRInv
<1>11. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> USE <2>1
  <2>2. CASE s # i
    BY <2>2, <1>1d DEF HRTermOK
  <2>3. CASE s = i /\ nt = currentTerm[i]
    BY <2>3, <1>1e DEF HRTermOK
  <2>4. CASE s = i /\ nt > currentTerm[i]
    BY <2>4, <1>1e, HRRolesDistinct DEF HRTypeOK, HRTermOK, HRPending
  <2>5. currentTerm[i] \in Nat
    BY DEF HRTypeOK
  <2> QED BY <2>2, <2>3, <2>4, <2>5, <1>1e
<1>12. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE HRMsgTermOK(m)'
    BY DEF HRInvMsgTerm
  <2>1. CASE m \notin DOMAIN messages
    BY <2>1, <1>M, HRMsgTypesDistinct DEF HRMsgTermOK
  <2>2. CASE m \in DOMAIN messages
    BY <2>2, HRMsgBasic, <1>1a, <1>1f DEF HRInvMsgTerm, HRInv, HRMsgTermOK
  <2> QED BY <2>1, <2>2
<1>13. HRInvVote'
  BY <1>5, <1>1a, <1>1b, <1>6 DEF HRInvVote, HRInv, HRTypeOK, HRPending
<1>14. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>7
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY <1>1a, <1>1f, <1>8 DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>15. HRInvElectU'
  BY DEF HRInvElectU, HRInv
<1>16. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. state[s] = Leader /\ currentTerm'[s] = currentTerm[s]
    BY <1>1f
  <2> USE <2>1
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>3 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY <1>M DEF HRLdrC
  <2> QED BY <2>3, <2>4
<1>17. HRInvEP'
  BY <1>3 DEF HREPAt, HRInvEP, HRInv
<1>18. HRInvMsgOK'
  BY <1>3, <1>2 DEF HRMsgRec, HRInvMsgOK, HRMsgOK, HRInv
<1>19. HRInvTU'
  BY <1>4 DEF HRInvTU, HRInv
<1>20. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. e \in electionHistory /\ currentTerm[e.server] = e.term
    BY <1>8
  <2>2. HRLRefOK(e)
    BY <2>1 DEF HRInvLRef, HRInv
  <2> QED BY <2>2, <1>2, <1>4 DEF HRLRefOK
<1>T. \A s \in Server : \A j \in 1..Len(log[s]) : log[s][j].term \in Nat
  <2> SUFFICES ASSUME NEW s \in Server PROVE \A j \in 1..Len(log[s]) : log[s][j].term \in Nat
    OBVIOUS
  <2>1. log[s] \in Seq(HREntry)
    BY DEF HRTypeOK
  <2> QED BY <2>1, HRSeqTerms
<1>21. HRInvTermBnd'
  BY <1>1a, <1>1f, <1>T DEF HRInvTermBnd, HRInv
<1>22. HRInvCI'
  BY <1>1a, <1>3, <1>HT DEF HRInvCI, HRInv
<1>23. HRInvCRec'
  BY <1>1a, <1>3, <1>HT DEF HRInvCRec, HRInv
<1>24. HRInvLC' /\ HRInvCEP'
  BY <1>3 DEF HRInvLC, HRInvCEP, HRInv
<1>25. HRInvHolder'
  <2>1. \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
    BY <1>3, <1>4, <1>8 DEF HRCaseB
  <2>2. \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
    BY <2>1 DEF HRCommitCfgOK
  <2>3. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>1a, <1>HT DEF HRHolderOK, HRHolds
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>6, <1>1f
      <4> QED BY <4>1 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>1a DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>3
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>2, <2>3
<1>26. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. state[l] = Leader /\ currentTerm'[l] = currentTerm[l] /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l])
    BY <1>1f DEF HRTermEntry
  <2> USE <2>1
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY DEF HRInvAck, HRInv
  <2>3. HRAcks(l, k)' \subseteq HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <1>M DEF HRAcks
  <2>4. HRAckLog(l, k)'
    <3> SUFFICES ASSUME NEW v \in HRAcks(l, k)'
                 PROVE  /\ currentTerm'[v] >= currentTerm'[l]
                        /\ \/ HRHasK(log'[v], log'[l], k)
                           \/ \E e \in electionHistory' :
                                 /\ currentTerm'[l] < e.term /\ e.term <= currentTerm'[v]
                                 /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRAckLog
    <3>1. v \in HRAcks(l, k) /\ v \in Server
      BY <2>3
    <3> USE <3>1
    <3>2. /\ currentTerm[v] >= currentTerm[l]
          /\ \/ HRHasK(log[v], log[l], k)
             \/ \E e \in electionHistory :
                   currentTerm[l] < e.term /\ e.term <= currentTerm[v] /\ ~HRHasK(e.entries, log[l], k)
      BY <2>2 DEF HRAckLog
    <3>3. currentTerm[v] <= currentTerm'[v] /\ currentTerm'[v] \in Nat /\ currentTerm[v] \in Nat
          /\ currentTerm[l] \in Nat
      BY <1>1a DEF HRTypeOK
    <3> QED BY <3>2, <3>3, <1>HT
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY <1>1a DEF HRVoteLog
    <3>0. v \in HRAcks(l, k) /\ v \in Server
      BY <2>3
    <3> USE <3>0
    <3>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
      BY <1>6, <1>1f
    <3> QED BY <3>1, <2>2 DEF HRVoteLog
  <2>6. HRElecAck(l, k)'
    <3> SUFFICES ASSUME NEW e \in electionHistory', e.term > currentTerm'[l],
                        ~HRHasK(e.entries, log'[l], k)
                 PROVE  \/ \E e2 \in electionHistory' :
                              currentTerm'[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log'[l], k)
                        \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                              /\ IsQuorum(Q, HRCfgOf(e.entries))
                              /\ \A v \in Q : currentTerm'[v] > currentTerm'[l] /\ v \notin HRAcks(l, k)'
      BY DEF HRElecAck
    <3>0. e \in electionHistory /\ HRCfgOf(e.entries) \subseteq Server
      BY <1>HT
    <3> USE <3>0
    <3>1. \/ \E e2 \in electionHistory :
                currentTerm[l] < e2.term /\ e2.term < e.term /\ ~HRHasK(e2.entries, log[l], k)
          \/ \E Q \in SUBSET HRCfgOf(e.entries) :
                /\ IsQuorum(Q, HRCfgOf(e.entries))
                /\ \A v \in Q : currentTerm[v] > currentTerm[l] /\ v \notin HRAcks(l, k)
      BY <2>2 DEF HRElecAck
    <3> QED BY <3>1, <2>3, <1>1a
  <2> QED BY <2>4, <2>5, <2>6
<1>27. HRInvCfgS'
  BY DEF HRInvCfgS, HRInv
<1>28. HRInvCfgE'
  BY <1>3, <1>4 DEF HRCfgEntryOK, HRInvCfgE, HRInv
<1>29. HRInvCfgL'
  BY <1>1f DEF HRInvCfgL, HRInv
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20,
           <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29 DEF HRInv

HRRVC(i, m) ==
  /\ m.mterm = currentTerm[i]
  /\ HRCanGrant(i, m)
  /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
  /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = m.mterm]
  /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = m.msource]
  /\ Reply([mtype        |-> RequestVoteResponse,
            mterm        |-> currentTerm[i],
            mvoteGranted |-> TRUE,
            msource      |-> i,
            mdest        |-> m.msource], m)
  /\ UNCHANGED <<currentTerm, state, persistedTerm, pendingVote>>
  /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                 leaseVars, diskVars, configVars>>

LEMMA HRInvRVReqC ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
         pendingVote[m.mdest] = Nil, HRRVC(m.mdest, m), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1> DEFINE src == m.msource
<1> DEFINE T0 == currentTerm[i]
<1> DEFINE resp == [mtype |-> RequestVoteResponse, mterm |-> T0, mvoteGranted |-> TRUE,
                    msource |-> i, mdest |-> src]
<1>B. HRBase
  BY DEF HRBase, HRInv
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>CT. \A s \in Server : currentTerm[s] \in Nat
  BY DEF HRTypeOK
<1>0. /\ i \in Server /\ src \in Server /\ m.mterm \in Nat /\ src # i /\ T0 \in Nat
      /\ persistedTerm[i] = T0 /\ m.mterm = T0 /\ m.mterm <= currentTerm[src]
      /\ HRMsgTermOK(m)
  BY HRMsgPeer DEF HRInvMsgTerm, HRInv, HRRVC
<1>1. /\ votedFor' = [votedFor EXCEPT ![i] = src]
      /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = T0]
      /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = src]
      /\ currentTerm' = currentTerm /\ state' = state /\ persistedTerm' = persistedTerm
      /\ pendingVote' = pendingVote
      /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
      /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
      /\ DOMAIN messages' \subseteq DOMAIN messages \cup {resp}
  BY <1>0, HRDomReply DEF HRRVC, Reply, logVars, leaderVars, candidateVars, configVars
<1> USE <1>1
<1>2. /\ votedFor[i] \in {Nil, src}
      /\ LogUpToDate(m.mlastLogTerm, m.mlastLogIndex, HRLastTerm(log[i]), Len(log[i]))
  BY <1>0, HRLastTermLog DEF HRRVC, HRCanGrant
<1>3. state[i] = Follower /\ Nil \notin Server
  BY <1>0, SentinelDomain, <1>2 DEF HRInvTerm, HRInv, HRTermOK
<1>4. /\ \A s \in Server : s # i => /\ votedFor'[s] = votedFor[s]
                                     /\ persistedVoteTerm'[s] = persistedVoteTerm[s]
                                     /\ persistedVotedFor'[s] = persistedVotedFor[s]
      /\ votedFor'[i] = src /\ persistedVoteTerm'[i] = T0 /\ persistedVotedFor'[i] = src
  BY <1>0 DEF HRTypeOK
<1>5. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY HRRecNoop DEF HRTypeOK
<1>6. HRAE' \subseteq HRAE
  BY HRMsgTypesDistinct DEF HRAE
<1>7. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>5, <1>6, HRInvLogFrame DEF HRLogFrameHyp, HRTypeOK
<1>8. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c) \/ (v = i /\ T = T0 /\ c = src)
  BY DEF HRVFSent
<1>9. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c) \/ (v = i /\ T = T0 /\ c = src)
  BY <1>8 DEF HRVF
<1>10. \A c2 \in Server : HRVF(i, T0, c2) => c2 = src
  BY <1>0, <1>2, <1>3 DEF HRInvVote, HRVF, HRInv
<1>11. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  <2> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRLocked(v, T, c)
               PROVE  HRLocked(v, T, c)'
    OBVIOUS
  <2>1. CASE v # i
    BY <2>1, <1>4, <1>9 DEF HRLocked
  <2>2. CASE v = i
    BY <1>2, <1>3, <2>2, <1>4, <1>9 DEF HRLocked
  <2> QED BY <2>1, <2>2
<1>12. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> USE <2>1
  <2>2. CASE s # i
    BY <2>2, <1>4 DEF HRTermOK
  <2>3. CASE s = i
    BY <2>3, <1>0, <1>3, <1>4 DEF HRTermOK
  <2> QED BY <2>2, <2>3
<1>13. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. CASE mm = resp
    BY <2>1, <1>0, HRMsgTypesDistinct DEF HRMsgTermOK
  <2>2. CASE mm \in DOMAIN messages
    BY <2>2, <1>5 DEF HRInvMsgTerm, HRInv, HRMsgTermOK
  <2> QED BY <2>1, <2>2
<1>14. HRInvVote'
  <2>1. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' =>
           /\ T <= currentTerm'[c]
           /\ \/ currentTerm'[v] > T
              \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                 /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
    <3> SUFFICES ASSUME NEW v \in Server, NEW c \in Server, NEW T \in Nat, HRVFSent(v, T, c)'
                 PROVE  /\ T <= currentTerm'[c]
                        /\ \/ currentTerm'[v] > T
                           \/ /\ currentTerm'[v] = T /\ votedFor'[v] = c
                              /\ persistedVoteTerm'[v] = T /\ persistedVotedFor'[v] = c
      OBVIOUS
    <3>1. CASE v = i /\ T = T0 /\ c = src
      BY <3>1, <1>0, <1>4
    <3>2. CASE HRVFSent(v, T, c)
      BY <3>2, <1>2, <1>3, <1>4 DEF HRInvVote, HRInv
    <3> QED BY <3>1, <3>2, <1>8
  <2>2. \A v \in Server : pendingVote'[v] # Nil =>
           /\ pendingVote'[v].candidate # v
           /\ pendingVote'[v].term <= currentTerm'[pendingVote'[v].candidate]
    BY DEF HRInvVote, HRInv
  <2>3. \A v, c1, c2 \in Server, T \in Nat : HRVF(v, T, c1)' /\ HRVF(v, T, c2)' => c1 = c2
    BY <1>9, <1>10 DEF HRInvVote, HRInv
  <2> QED BY <2>1, <2>2, <2>3 DEF HRInvVote
<1>15. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>5, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>11
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>16. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>5, <1>7 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY HRMsgTypesDistinct DEF HRLdrC
  <2> QED BY <2>3, <2>4
<1>17. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>7 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>0. state[c] = Candidate /\ currentTerm[c] = T
        OBVIOUS
      <4>1. CASE HRVF(v, T, c)
        BY <4>0, <4>1 DEF HRHolderOK
      <4>2. CASE v = i /\ T = T0 /\ c = src
        BY <4>0, <4>2, <1>0, <1>2, <1>B, HRVoteHolds DEF HRMsgTermOK, LogUpToDate, HRHolderOK, HRHolds
      <4> QED BY <4>1, <4>2, <1>9
    <3> QED BY <3>1, <3>2, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>7
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>7
<1>18. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ k \in Nat
    BY DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2>3. HRAcks(l, k)' \subseteq HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY HRMsgTypesDistinct DEF HRAcks
  <2>4. HRAckLog(l, k)'
    BY <2>2, <2>3, <1>5 DEF HRAckLog
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRVoteLog, HRTypeOK
    <3>0. v \in HRAcks(l, k) /\ v \in Server /\ state[c] = Candidate /\ currentTerm[c] = T
      BY <2>3
    <3> USE <3>0
    <3>1. CASE HRVF(v, T, c)
      BY <3>1, <2>2, <1>5 DEF HRVoteLog
    <3>2. CASE v = i /\ T = T0 /\ c = src
      <4>1. m.mlastLogTerm = HRLastTerm(log[src]) /\ m.mlastLogIndex = Len(log[src])
        BY <3>2, <1>0 DEF HRMsgTermOK
      <4>2. \/ HRLastTerm(log[src]) > HRLastTerm(log[i])
            \/ HRLastTerm(log[src]) = HRLastTerm(log[i]) /\ Len(log[src]) >= Len(log[i])
        BY <4>1, <1>2 DEF LogUpToDate
      <4>3. \/ HRHasK(log[i], log[l], k)
            \/ \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[src] /\ ~HRHasK(e.entries, log[l], k)
        BY <3>2, <2>2 DEF HRAckLog
      <4>4. \/ HRHasK(log[src], log[l], k)
            \/ \E e \in electionHistory :
                  currentTerm[l] < e.term /\ e.term <= currentTerm[src] /\ ~HRHasK(e.entries, log[l], k)
        BY <4>2, <4>3, <2>1, <1>B, <1>0, HRVoteAck
      <4> QED BY <4>4, <3>2, <1>5
    <3> QED BY <3>1, <3>2, <1>9
  <2>6. HRElecAck(l, k)'
    BY <2>2, <2>3, <1>5 DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>19. HRInvCfgS' /\ HRInvCfgL'
  BY DEF HRInvCfgS, HRInvCfgL, HRInv
<1> QED BY <1>7, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19 DEF HRInv

LEMMA HRCommitLen ==
  ASSUME HRTypeOK, HRInv, NEW s \in Server
  PROVE  /\ commitIndex[s] \in Nat /\ commitIndex[s] <= Len(log[s])
         /\ commitIndex[s] > 0 =>
              \E a \in HRACH : /\ a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                               /\ HRPre(a.entries, log[s])
<1>1. commitIndex[s] \in Nat /\ log[s] \in Seq(HREntry)
  BY DEF HRTypeOK
<1> USE <1>1
<1>2. commitIndex[s] > 0 =>
        \E a \in HRACH : /\ a.term <= currentTerm[s] /\ Len(a.entries) = commitIndex[s]
                         /\ HRPre(a.entries, log[s])
  BY DEF HRInv, HRInvCI
<1> USE <1>2
<1>3. commitIndex[s] <= Len(log[s])
  <2>1. CASE commitIndex[s] = 0
    BY <2>1, LenProperties
  <2>2. CASE commitIndex[s] > 0
    BY <2>2 DEF HRPre
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3

LEMMA HRInvPropose ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, NEW j \in Server, ProposeConfigChange(i, j), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE NC == IF j \in latestConfig[i] THEN latestConfig[i] \ {j} ELSE latestConfig[i] \cup {j}
<1> DEFINE x == [term |-> currentTerm[i], type |-> ConfigEntry, config |-> NC, value |-> Nil]
<1>1. /\ state[i] = Leader /\ committedConfigIndex[i] = latestConfigIndex[i]
      /\ commitIndex[i] > 0 /\ log[i][commitIndex[i]].term = currentTerm[i]
      /\ log' = [log EXCEPT ![i] = Append(log[i], x)]
      /\ latestConfig' = [latestConfig EXCEPT ![i] = NC]
      /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = Len(log'[i])]
      /\ matchIndex' = [matchIndex EXCEPT ![i] =
            [jj \in Server |-> IF jj \in NC \cap latestConfig[i] THEN matchIndex[i][jj] ELSE 0]]
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
      /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex
      /\ votesGranted' = votesGranted /\ messages' = messages
      /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY DEF ProposeConfigChange, serverVars, candidateVars, persistVars
<1>2. /\ x \in HREntry /\ x.term = currentTerm[i] /\ x.type = ConfigEntry /\ x.config = NC
      /\ HRAdj(latestConfig[i], NC)
  BY DEF HRTypeOK, HRAdj, HREntry
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY <1>1, HRRecNoop DEF HRTypeOK
<1>4. HRAppendHyp(i, x)
  BY <1>1, <1>2, <1>3 DEF HRTypeOK, HRAppendHyp
<1>C. /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
      /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
      /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
      /\ \A s \in Server : state'[s] = Leader => HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
      /\ \A s \in Server : s # i /\ state'[s] = Leader => HRLdrE(s)'
      /\ \A s \in Server : s # i => /\ latestConfig'[s] = HRCfgOf(log'[s])
                                    /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
      /\ \A s \in Server : s # i =>
            (state'[s] = Leader /\ committedConfigIndex'[s] = latestConfigIndex'[s] =>
               \/ latestConfigIndex'[s] <= commitIndex'[s]
               \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s])
      /\ \A n, y : HRInPE(n, y)' <=> (HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x))
      /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.type = ConfigEntry) => HRCfgEntryOK(y, n)'
      /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = currentTerm[i]) => n <= Len(log[i])
      /\ HRACH' = HRACH
  BY <1>4, HRInvAppendCore
<1>6. /\ log[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat
      /\ log'[i] = Append(log[i], x) /\ log'[i] \in Seq(HREntry) /\ Len(log'[i]) = Len(log[i]) + 1
      /\ \A k \in 1..Len(log[i]) : log'[i][k] = log[i][k]
      /\ log'[i][Len(log[i]) + 1] = x
  BY <1>2, AppendProperties, LenProperties, <1>1 DEF HRTypeOK
<1>7. /\ \A s \in Server : latestConfig[s] = HRCfgOf(log[s]) /\ latestConfigIndex[s] = LastConfigIndex(log[s])
      /\ LastConfigIndex(log[i]) \in 0..Len(log[i])
      /\ \A k \in 1..Len(log[i]) : log[i][k].type = ConfigEntry => k <= LastConfigIndex(log[i])
      /\ commitIndex[i] \in Nat /\ currentTerm[i] \in Nat
  BY <1>6, HRConfigIdx DEF HRInv, HRInvCfgS, HRTypeOK
<1>8. /\ latestConfigIndex[i] <= commitIndex[i]
      /\ commitIndex[i] <= Len(log[i]) /\ commitIndex[i] \in Nat
  <2>1. \/ latestConfigIndex[i] <= commitIndex[i]
        \/ log[i][latestConfigIndex[i]].term < currentTerm[i]
    BY <1>1 DEF HRInv, HRInvCfgL
  <2>2. commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
    BY HRCommitLen
  <2> USE <2>2
  <2>3. CASE ~(latestConfigIndex[i] <= commitIndex[i])
    <3>1. latestConfigIndex[i] \in 1..Len(log[i]) /\ commitIndex[i] \in 1..Len(log[i])
          /\ commitIndex[i] <= latestConfigIndex[i]
      BY <2>3, <1>1, <1>7
    <3> USE <3>1
    <3>2. log[i][commitIndex[i]].term <= log[i][latestConfigIndex[i]].term
      BY HRMono DEF HRLogs, HRInv
    <3>3. log[i][latestConfigIndex[i]].term \in Nat
      BY <1>6, HRSeqTerms
    <3> QED BY <2>1, <2>3, <3>2, <3>3, <1>1, <1>7
  <2> QED BY <2>3
<1>9. \A k \in (commitIndex[i]+1)..Len(log[i]) : log[i][k].type # ConfigEntry
  BY <1>7, <1>8
<1>10. PICK a \in HRACH : /\ a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                          /\ HRPre(a.entries, log[i])
  BY <1>1, HRCommitLen
<1>11. a.term = currentTerm[i] /\ a.entries \in Seq(HREntry)
  BY HRAnchEP, HRLogsType, <1>10, <1>1, <1>8 DEF HRInv, HRPre
<1>12. HRCfgOf(a.entries) = latestConfig[i]
  BY <1>9, <1>10, <1>11, <1>6, HRCfgPrefix, <1>7
<1>13. \A n \in Nat : \A y : (n = Len(log[i]) + 1 /\ y = x) => HRCfgEntryOK(y, n)'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW y, n = Len(log[i]) + 1, y = x PROVE HRCfgEntryOK(y, n)'
    OBVIOUS
  <2>1. \A r \in Nat : \A z : (HRInPE(r, z)' /\ z.term = y.term /\ Len(a.entries) < r /\ r < n)
                                 => z.type # ConfigEntry
    <3> SUFFICES ASSUME NEW r \in Nat, NEW z, HRInPE(r, z)', z.term = y.term, Len(a.entries) < r, r < n
                 PROVE  z.type # ConfigEntry
      OBVIOUS
    <3>0. z.term = x.term /\ r < Len(log[i]) + 1 /\ r # Len(log[i]) + 1
      BY <1>6
    <3>1. HRInPE(r, z)
      BY <3>0, <1>C, <1>6
    <3>2. r \in 1..Len(log[i]) /\ commitIndex[i] < r
      BY <1>10, <1>6, <1>8
    <3> USE <3>2
    <3>3. log[i][r].term = currentTerm[i]
      BY <1>8, <1>1, HRMono, <1>6, HRSeqTerms, <1>7 DEF HRLogs, HRInv, HRInvTermBnd
    <3>4. HRInPE(r, log[i][r])
      BY DEF HRLogs, HRInPE
    <3>5. z = log[i][r]
      BY <3>0, <3>1, <3>3, <3>4, <1>2 DEF HRInv, HRInvTU
    <3> QED BY <3>5, <1>9, <1>8
  <2>2. Len(a.entries) < n
    BY <1>10, <1>8, <1>6
  <2>3. a \in HRACH' /\ a.term = y.term /\ HRAdj(HRCfgOf(a.entries), y.config)
    BY <1>10, <1>11, <1>12, <1>2, <1>C
  <2> QED BY <2>1, <2>2, <2>3 DEF HRCfgEntryOK
<1>14. HRInvCfgE'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW y, HRInPE(n, y)', y.type = ConfigEntry PROVE HRCfgEntryOK(y, n)'
    BY DEF HRInvCfgE
  <2>1. HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x)
    BY <1>C
  <2> QED BY <2>1, <1>13, <1>C
<1>15. LastConfigIndex(log'[i]) = Len(log'[i]) /\ HRCfgOf(log'[i]) = NC
  BY <1>6, HRConfigIdx, <1>2 DEF HRCfgOf, ConfigAt
<1>16. HRInvCfgS'
  <2> SUFFICES ASSUME NEW s \in Server
               PROVE  latestConfig'[s] = HRCfgOf(log'[s]) /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
    BY DEF HRInvCfgS
  <2>1. CASE s = i
    BY <1>1, <1>15, <2>1 DEF HRTypeOK
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2> QED BY <2>1, <2>2
<1>17. HRInvCfgL'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
               PROVE  \/ latestConfigIndex'[s] <= commitIndex'[s]
                      \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
    BY DEF HRInvCfgL
  <2>1. CASE s = i
    BY <1>1, <1>6, <1>7, <2>1 DEF HRTypeOK
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2> QED BY <2>1, <2>2
<1>18. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
    BY <1>C
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2>3. CASE s = i
    <3>1. HRLdrE(i)'
      <4> SUFFICES ASSUME NEW p \in 1..Len(log'[i]), log'[i][p].type = ConfigEntry,
                          log'[i][p].term = currentTerm'[i], p # latestConfigIndex'[i]
                   PROVE  p <= commitIndex'[i]
        BY DEF HRLdrE
      <4>1. latestConfigIndex'[i] = Len(log[i]) + 1
        BY <1>1, <1>6 DEF HRTypeOK
      <4>2. p \in 1..Len(log[i]) /\ log[i][p].type = ConfigEntry
        BY <4>1, <1>6
      <4> QED BY <4>2, <1>7, <1>8, <1>1
    <3> QED BY <2>1, <3>1, <2>3
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>C, <1>14, <1>16, <1>17, <1>18 DEF HRInv

LEMMA HRInvRepRespB ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HandleReplicateResponse(m.mdest, m), RecordEvents, m.mterm = currentTerm[m.mdest]
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1> DEFINE src == m.msource
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>CT. /\ \A s \in Server : currentTerm[s] \in Nat /\ Len(log[s]) \in Nat
       /\ nextIndex \in [Server -> [Server -> Nat \ {0}]] /\ matchIndex \in [Server -> [Server -> Nat]]
  BY LenProperties DEF HRTypeOK
<1>0. /\ i \in Server /\ src \in Server /\ m.mterm \in Nat /\ src # i
      /\ currentTerm[i] \in Nat
      /\ m.mtype = AppendEntriesResponse /\ m.msubtype = "replicate" /\ state[i] = Leader
      /\ m \in HRMsgAEResp /\ m.mmatchIndex \in Nat /\ m.msuccess \in BOOLEAN
  BY HRMsgPeer, HRMsgKinds DEF HandleReplicateResponse, HRMsgAEResp
<1>1. /\ IF m.msuccess
         THEN /\ nextIndex'  = [nextIndex  EXCEPT ![i][src] = Max(nextIndex[i][src], m.mmatchIndex + 1)]
              /\ matchIndex' = [matchIndex EXCEPT ![i][src] = Max(matchIndex[i][src], m.mmatchIndex)]
         ELSE /\ nextIndex' = [nextIndex EXCEPT ![i][src] = Max(1, nextIndex[i][src] - 1)]
              /\ matchIndex' = matchIndex
      /\ messages' = messages (-) SetToBag({m})
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
      /\ log' = log /\ commitIndex' = commitIndex /\ votesGranted' = votesGranted
      /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY <1>0 DEF HandleReplicateResponse, Discard, serverVars, logVars, candidateVars,
     configVars, persistVars
<1> USE <1>1
<1>2. DOMAIN messages' \subseteq DOMAIN messages
  BY HRDomDiscard
<1>3. /\ \A s \in Server : s # i => nextIndex'[s] = nextIndex[s] /\ matchIndex'[s] = matchIndex[s]
      /\ \A v \in Server : v # src => nextIndex'[i][v] = nextIndex[i][v] /\ matchIndex'[i][v] = matchIndex[i][v]
      /\ m.msuccess = TRUE => /\ nextIndex'[i][src] = Max(nextIndex[i][src], m.mmatchIndex + 1)
                              /\ matchIndex'[i][src] = Max(matchIndex[i][src], m.mmatchIndex)
      /\ m.msuccess = FALSE => /\ nextIndex'[i][src] = Max(1, nextIndex[i][src] - 1)
                               /\ matchIndex'[i][src] = matchIndex[i][src]
  BY <1>0, <1>CT
<1>4. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY HRRecNoop DEF HRTypeOK
<1>5. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>2, <1>4, <1>CT, HRInvLogFrame DEF HRAE, HRLogFrameHyp
<1>6. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c)
  BY <1>2 DEF HRVFSent
<1>7. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c)
  BY <1>6 DEF HRVF
<1>8. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>7 DEF HRLocked
<1>9. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> QED BY <2>1 DEF HRTermOK
<1>10. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. HRMsgTermOK(mm)
    BY <1>2 DEF HRInvMsgTerm, HRInv
  <2> QED BY <2>1, <1>4 DEF HRMsgTermOK
<1>11. HRInvVote'
  BY <1>6, <1>7 DEF HRInvVote, HRInv
<1>12. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>4, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>8
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>13. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>4, <1>5 DEF HRLdrA, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY <1>2 DEF HRLdrC
  <2>5. HRLdrB(s)'
    <3>1. CASE s # i
      BY <3>1, <1>3 DEF HRLdrB
    <3>2. CASE s = i
      BY <3>2, <1>0, <1>3, <1>CT DEF HRLdrC, HRLdrB, Max
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>3, <2>4, <2>5
<1>14. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>5 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>7
      <4> QED BY <4>1 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>5
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>5
<1>AK. \A l \in Server : \A k \in Nat : HRAcks(l, k)' \subseteq HRAcks(l, k)
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in Nat, NEW v \in HRAcks(l, k)'
               PROVE  v \in HRAcks(l, k)
    OBVIOUS
  <2>0. v \in Server
    BY DEF HRAcks
  <2> USE <2>0
  <2>1. CASE matchIndex'[l][v] >= k
    <3>1. CASE l # i \/ v # src
      BY <3>1, <1>3, <2>1 DEF HRAcks
    <3>2. CASE l = i /\ v = src
      <4>1. CASE m.msuccess = TRUE
        <5>1. matchIndex[i][src] >= k \/ m.mmatchIndex >= k
          BY <4>1, <3>2, <2>1, <1>3, <1>0, <1>CT DEF Max
        <5>2. CASE matchIndex[i][src] >= k
          BY <5>2, <3>2 DEF HRAcks
        <5>3. CASE m.mmatchIndex >= k
          BY <5>3, <4>1, <3>2, <1>0 DEF HRAcks
        <5> QED BY <5>1, <5>2, <5>3
      <4>2. CASE m.msuccess = FALSE
        BY <4>2, <1>3, <2>1, <3>2 DEF HRAcks
      <4> QED BY <4>1, <4>2, <1>0
    <3> QED BY <3>1, <3>2
  <2>2. CASE ~(matchIndex'[l][v] >= k)
    BY <2>2, <1>2 DEF HRAcks
  <2> QED BY <2>1, <2>2
<1>15. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. HRTermEntry(l, k) /\ k \in 1..Len(log[l]) /\ k \in Nat
    BY DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2> USE <2>2
  <2>3. HRAcks(l, k)' \subseteq HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <2>1, <1>AK DEF HRAcks
  <2> USE <2>3
  <2>4. HRAckLog(l, k)'
    BY <1>4 DEF HRAckLog
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRVoteLog, HRTypeOK
    <3>1. v \in HRAcks(l, k) /\ v \in Server /\ HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
      BY <1>7
    <3> QED BY <3>1, <1>4 DEF HRVoteLog
  <2>6. HRElecAck(l, k)'
    BY <1>4 DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>16. HRInvCfgS' /\ HRInvCfgL'
  BY DEF HRInvCfgS, HRInvCfgL, HRInv
<1> QED BY <1>5, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF HRInv

HRSameExMsg ==
  /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state /\ log' = log
  /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
  /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
  /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
  /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
  /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote

LEMMA HRInvNewAE ==
  ASSUME HRTypeOK, HRInv, HRSameExMsg,
         electionHistory' = electionHistory, commitHistory' = commitHistory,
         NEW i \in Server, NEW am, NEW e0 \in electionHistory,
         DOMAIN messages' = DOMAIN messages \cup {am},
         am.mtype = AppendEntriesRequest, am.msource = i, am.mterm = currentTerm[i],
         am.mdest \in Server, am.mdest # i,
         e0.server = i, e0.term = currentTerm[i], HRMsgRec(am, e0),
         am.mprevLogIndex \in Nat, am.mentries \in Seq(HREntry),
         am.mprevLogIndex + Len(am.mentries) <= Len(log[i]),
         \A j \in 1..Len(am.mentries) : am.mentries[j] = log[i][am.mprevLogIndex + j]
  PROVE  HRInv'
<1> USE SMTT("r30")
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>0. /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state /\ log' = log
      /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
      /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY DEF HRSameExMsg
<1> USE <1>0
<1>CT. \A s \in Server : currentTerm[s] \in Nat /\ log[s] \in Seq(HREntry)
  BY DEF HRTypeOK
<1>1. HRAE' = HRAE \cup {am}
  BY DEF HRAE
<1>2. HRLogs' = HRLogs /\ HRACH' = HRACH
  BY DEF HRLogs, HRACH, HRAnchored
<1>3. \A n, x : HRInPE(n, x)' <=> HRInPE(n, x)
  <2>1. \A n, x : HRInPE(n, x) => HRInPE(n, x)'
    BY <1>1, <1>2 DEF HRInPE
  <2>2. ASSUME NEW n, NEW x,
               \E j \in 1..Len(am.mentries) : n = am.mprevLogIndex + j /\ am.mentries[j] = x
        PROVE  HRInPE(n, x)
    <3>1. PICK j \in 1..Len(am.mentries) : n = am.mprevLogIndex + j /\ am.mentries[j] = x
      BY <2>2
    <3>2. Len(log[i]) \in Nat /\ Len(am.mentries) \in Nat
      BY <1>CT, LenProperties
    <3>3. n \in 1..Len(log[i]) /\ log[i][n] = x
      BY <3>1, <3>2
    <3>4. log[i] \in HRLogs
      BY DEF HRLogs
    <3> QED BY <3>3, <3>4 DEF HRInPE
  <2>3. \A n, x : HRInPE(n, x)' => HRInPE(n, x)
    BY <2>2, <1>1, <1>2 DEF HRInPE
  <2> QED BY <2>1, <2>3
<1>4. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' <=> HRVFSent(v, T, c)
  BY HRMsgTypesDistinct DEF HRVFSent
<1>5. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' <=> HRVF(v, T, c)
  BY <1>4 DEF HRVF
<1>6. \A v, c \in Server, T \in Nat : HRLocked(v, T, c)' <=> HRLocked(v, T, c)
  BY <1>5 DEF HRLocked
<1>7. \A l \in Server : \A k : HRAcks(l, k)' = HRAcks(l, k)
  BY HRMsgTypesDistinct DEF HRAcks
<1>10. HRInvHist' /\ HRInvTerm' /\ HRInvElectU' /\ HRInvTermBnd'
  BY DEF HRInvHist, HRInvTerm, HRTermOK, HRInvElectU, HRInvTermBnd, HRInv
<1>11. HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgS' /\ HRInvCfgL'
  BY <1>2 DEF HRInvCI, HRInvCRec, HRInvLC, HRInvCEP, HRInvCfgS, HRInvCfgL, HRInv
<1>12. HRInvEP'
  BY <1>2 DEF HREPAt, HRInvEP, HRInv
<1>13. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. CASE mm = am
    BY <2>1, <1>CT, HRMsgTypesDistinct DEF HRMsgTermOK
  <2>2. CASE mm \in DOMAIN messages
    BY <2>2 DEF HRInvMsgTerm, HRInv, HRMsgTermOK
  <2> QED BY <2>1, <2>2
<1>14. HRInvVote'
  BY <1>4, <1>5 DEF HRInvVote, HRInv
<1>15. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2>2. \A v \in HRCfgOf(e.entries) : HRLocked(v, e.term, e.server)' <=> HRLocked(v, e.term, e.server)
    BY <1>6
  <2> QED BY <2>1, <2>2 DEF HRElectOK
<1>16. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>1
  <2>2. HRLdrC(s)'
    BY HRMsgTypesDistinct DEF HRLdrC
  <2> QED BY <2>2, <1>2 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
<1>17. HRInvMsgOK'
  BY <1>2, <1>1 DEF HRMsgRec, HRMsgOK, HRInvMsgOK, HRInv
<1>18. HRInvTU'
  BY <1>3 DEF HRInvTU, HRInv
<1>19. HRInvLRef'
  <2> SUFFICES ASSUME NEW e \in electionHistory', currentTerm'[e.server] = e.term PROVE HRLRefOK(e)'
    BY DEF HRInvLRef
  <2>1. e \in electionHistory /\ currentTerm[e.server] = e.term /\ HRLRefOK(e)
    BY DEF HRInvLRef, HRInv
  <2> USE <2>1
  <2>2. am.mterm = e.term => e = e0
    BY DEF HRInvElectU, HRInv
  <2>3. \A m \in HRAE' : m.mterm = e.term => m.mprevLogIndex + Len(m.mentries) <= Len(log'[e.server])
    BY <2>2, <1>1 DEF HRLRefOK
  <2> QED BY <2>3, <1>3 DEF HRLRefOK
<1>20. HRInvHolder'
  <2>1. \A a \in HRACH : \A C : HRCaseB(a, C)' <=> HRCaseB(a, C)
    BY <1>2, <1>3 DEF HRCaseB
  <2>2. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a) PROVE HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY DEF HRHolderOK, HRHolds
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>5
      <4> QED BY <4>1 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>2
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> USE <2>5
  <2>6. HRCommitCfgOK(a, C)'
    BY <2>1 DEF HRCommitCfgOK
  <2> QED BY <2>2, <2>6
<1>21. HRInvAck'
  <2>1. \A l \in Server : \A k : HRAckLog(l, k)' <=> HRAckLog(l, k)
    BY <1>7 DEF HRAckLog
  <2>2. \A l \in Server : \A k : HRVoteLog(l, k)' <=> HRVoteLog(l, k)
    <3> SUFFICES ASSUME NEW l \in Server, NEW k PROVE HRVoteLog(l, k)' <=> HRVoteLog(l, k)
      OBVIOUS
    <3>0. HRAcks(l, k) \subseteq Server
      BY DEF HRAcks
    <3>1. HRAcks(l, k)' = HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
      BY <3>0, <1>7
    <3>2. \A c \in Server : \A v \in HRAcks(l, k) :
             HRVF(v, currentTerm[c], c)' <=> HRVF(v, currentTerm[c], c)
      BY <3>1, <1>5, <1>CT
    <3> QED BY <3>1, <3>2 DEF HRVoteLog
  <2>3. \A l \in Server : \A k : HRElecAck(l, k)' <=> HRElecAck(l, k)
    BY <1>7 DEF HRElecAck
  <2> QED BY <2>1, <2>2, <2>3 DEF HRInvAck, HRTermEntry, HRInv
<1>22. HRInvCfgE'
  BY <1>2, <1>3 DEF HRCfgEntryOK, HRInvCfgE, HRInv
<1> QED BY <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22
        DEF HRInv

LEMMA HRLatestCfgIn ==
  ASSUME NEW L \in Seq(HREntry)
  PROVE  LatestConfigIn(L, Len(L)) = HRCfgOf(L)
<1> USE SMTT("r30")
<1>1. Len(L) \in Nat
  BY LenProperties
<1>2. Min(Len(L), Len(L)) = Len(L)
  BY <1>1 DEF Min
<1>3. {k \in 1..Min(Len(L), Len(L)) : L[k].type = ConfigEntry} = ConfigIndices(L)
  BY <1>2 DEF ConfigIndices
<1>4. CASE ConfigIndices(L) = {}
  BY <1>4, <1>3 DEF LastConfigIndex, LatestConfigIn, HRCfgOf, ConfigAt
<1>5. CASE ConfigIndices(L) # {}
  BY <1>1, <1>5, HRSetMaxProp, <1>3 DEF ConfigIndices, LastConfigIndex, LatestConfigIn, HRCfgOf, ConfigAt
<1> QED BY <1>4, <1>5

LEMMA HRInvCrash ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, Crash(i), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>CT. \A s \in Server : currentTerm[s] \in Nat
  BY DEF HRTypeOK
<1>0. /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i] /\ log[i] \in Seq(HREntry)
      /\ currentTerm \in [Server -> Nat]
  BY DEF HRInvTerm, HRInv, HRTermOK, HRTypeOK
<1>1. /\ state' = [state EXCEPT ![i] = Follower]
      /\ commitIndex' = [commitIndex EXCEPT ![i] = 0]
      /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
      /\ nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]
      /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
      /\ currentTerm' = currentTerm
      /\ votedFor' = [votedFor EXCEPT ![i] = IF persistedVoteTerm[i] = persistedTerm[i]
                                             THEN persistedVotedFor[i] ELSE Nil]
      /\ pendingVote' = [pendingVote EXCEPT ![i] = Nil]
      /\ latestConfig' = [latestConfig EXCEPT ![i] = LatestConfigIn(log[i], Len(log[i]))]
      /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(log[i])]
      /\ log' = log /\ messages' = messages /\ persistedTerm' = persistedTerm
      /\ persistedVoteTerm' = persistedVoteTerm /\ persistedVotedFor' = persistedVotedFor
  BY <1>0 DEF Crash
<1> USE <1>1
<1>2. /\ \A s \in Server : s # i => /\ state'[s] = state[s] /\ commitIndex'[s] = commitIndex[s]
                                     /\ matchIndex'[s] = matchIndex[s] /\ nextIndex'[s] = nextIndex[s]
                                     /\ votesGranted'[s] = votesGranted[s] /\ votedFor'[s] = votedFor[s]
                                     /\ pendingVote'[s] = pendingVote[s] /\ latestConfig'[s] = latestConfig[s]
                                     /\ latestConfigIndex'[s] = latestConfigIndex[s]
                                     /\ committedConfigIndex'[s] = committedConfigIndex[s]
      /\ state'[i] = Follower /\ commitIndex'[i] = 0 /\ pendingVote'[i] = Nil
      /\ votedFor'[i] = IF persistedVoteTerm[i] = persistedTerm[i] THEN persistedVotedFor[i] ELSE Nil
      /\ latestConfig'[i] = LatestConfigIn(log[i], Len(log[i]))
      /\ latestConfigIndex'[i] = LastConfigIndex(log[i])
  BY DEF Crash, HRTypeOK
<1> USE <1>2
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY HRRecNoop, HRRolesDistinct DEF HRTypeOK
<1>4. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>3, HRRolesDistinct, HRInvLogFrame DEF HRLogFrameHyp, HRTypeOK, HRAE
<1>5. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' => HRVFSent(v, T, c)
  BY DEF HRVFSent
<1>6. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c)
  BY <1>5 DEF HRVF
<1>7. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>0, <1>6 DEF HRLocked
<1>8. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> QED BY <2>1, <1>0, HRRolesDistinct DEF HRTermOK
<1>9. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. mm \in DOMAIN messages /\ mm.msource \in Server /\ mm.mterm \in Nat
    BY HRMsgBasic
  <2> USE <2>1
  <2>2. HRMsgTermOK(mm)
    BY DEF HRInvMsgTerm, HRInv
  <2> QED BY <2>2, <1>3, HRRolesDistinct DEF HRMsgTermOK
<1>10. HRInvVote'
  BY <1>5, <1>0, <1>6 DEF HRInvVote, HRInv
<1>11. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>3, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>7
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY HRRolesDistinct DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>12. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. s # i /\ state[s] = Leader
    BY HRRolesDistinct
  <2> USE <2>1
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <2>2, <1>3, <1>4 DEF HRLdrA, HRLdrB, HRLdrC, HRLdrD, HRLdrE
  <2> QED BY <2>3
<1>13. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>4 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>6, HRRolesDistinct
      <4> QED BY <4>1 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>4
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>4
<1>14. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. l # i /\ HRTermEntry(l, k) /\ k \in 1..Len(log[l])
    BY HRRolesDistinct DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2> USE <2>2
  <2>3. HRAcks(l, k)' = HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY <2>1 DEF HRAcks
  <2> USE <2>3
  <2>4. HRAckLog(l, k)'
    BY <1>3 DEF HRAckLog
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRVoteLog, HRTypeOK
    <3>1. v \in HRAcks(l, k) /\ v \in Server /\ HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
      BY <1>6, HRRolesDistinct
    <3> QED BY <3>1, <1>3 DEF HRVoteLog
  <2>6. HRElecAck(l, k)'
    BY <1>3 DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>15. HRInvCfgS'
  <2> SUFFICES ASSUME NEW s \in Server
               PROVE  latestConfig'[s] = HRCfgOf(log'[s]) /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
    BY DEF HRInvCfgS
  <2>1. CASE s = i
    BY <1>0, HRLatestCfgIn, <2>1
  <2>2. CASE s # i
    BY <2>2 DEF HRInvCfgS, HRInv
  <2> QED BY <2>1, <2>2
<1>16. HRInvCfgL'
  BY HRRolesDistinct DEF HRInvCfgL, HRInv
<1> QED BY <1>4, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF HRInv

LEMMA HRInvCPV ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, CompletePersistVote(i), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE pv == pendingVote[i]
<1> DEFINE resp == [mtype |-> RequestVoteResponse, mterm |-> pv.term, mvoteGranted |-> TRUE,
                    msource |-> i, mdest |-> pv.candidate]
<1>HT. /\ \A e \in electionHistory : /\ e \in HRRec /\ e.server \in Server /\ e.term \in Nat
                                     /\ e.entries \in Seq(HREntry) /\ HRCfgOf(e.entries) \subseteq Server
       /\ \A c \in commitHistory : /\ c \in HRRec /\ c.server \in Server /\ c.term \in Nat
                                   /\ c.entries \in Seq(HREntry)
       /\ HRACH \subseteq commitHistory
  BY HRHistType DEF HRInv
<1>CT. \A s \in Server : currentTerm[s] \in Nat
  BY DEF HRTypeOK
<1>0. /\ pv # Nil /\ pv \in HRPending /\ pv.term \in Nat /\ pv.candidate \in Server
      /\ pv.candidate # i /\ pv.term <= currentTerm[i] /\ persistedVoteTerm[i] < pv.term
      /\ (pv.term = currentTerm[i] => votedFor[i] = pv.candidate)
      /\ pv.term <= currentTerm[pv.candidate] /\ state[i] = Follower
      /\ pv = [candidate |-> pv.candidate, term |-> pv.term]
      /\ currentTerm[i] \in Nat /\ persistedVoteTerm[i] \in Nat
  BY HRRolesDistinct DEF CompletePersistVote, HRInvTerm, HRInv, HRInvVote, HRTypeOK, HRTermOK, HRPending
<1>1. /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = pv.term]
      /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = pv.candidate]
      /\ pendingVote' = [pendingVote EXCEPT ![i] = Nil]
      /\ DOMAIN messages' = DOMAIN messages \cup {resp}
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
      /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
      /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm
  BY HRDomSendAll DEF CompletePersistVote, Send, serverVars, logVars, leaderVars,
     candidateVars, configVars
<1> USE <1>1
<1>2. /\ \A s \in Server : s # i => /\ persistedVoteTerm'[s] = persistedVoteTerm[s]
                                     /\ persistedVotedFor'[s] = persistedVotedFor[s]
                                     /\ pendingVote'[s] = pendingVote[s]
      /\ persistedVoteTerm'[i] = pv.term /\ persistedVotedFor'[i] = pv.candidate /\ pendingVote'[i] = Nil
  BY DEF HRTypeOK
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY HRRecNoop DEF HRTypeOK
<1>4. HRAE' \subseteq HRAE
  BY HRMsgTypesDistinct DEF HRAE
<1>5. /\ HRInvHist' /\ HRInvElectU' /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef'
      /\ HRInvTermBnd' /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvCfgE'
      /\ HRLogs' = HRLogs /\ HRACH' = HRACH
      /\ \A n, x : HRInPE(n, x)' => HRInPE(n, x)
      /\ \A e \in electionHistory : currentTerm'[e.server] = e.term => currentTerm[e.server] = e.term
      /\ \A a \in HRACH : \A C : HRCaseB(a, C) => HRCaseB(a, C)'
      /\ \A a \in HRACH : \A C : HRCommitCfgOK(a, C) => HRCommitCfgOK(a, C)'
      /\ \A v \in Server : \A a \in HRACH : HRHolds(v, a) => HRHolds(v, a)'
  BY <1>3, <1>4, HRInvLogFrame DEF HRLogFrameHyp, HRTypeOK
<1>6. \A v, c \in Server, T \in Nat : HRVFSent(v, T, c)' =>
         HRVFSent(v, T, c) \/ (v = i /\ T = pv.term /\ c = pv.candidate)
  BY DEF HRVFSent
<1>7. \A v, c \in Server, T \in Nat : HRVF(v, T, c)' => HRVF(v, T, c)
  BY <1>6, <1>0, <1>2 DEF HRVF
<1>8. \A v, c \in Server, T \in Nat : HRLocked(v, T, c) => HRLocked(v, T, c)'
  BY <1>0, <1>2, <1>7 DEF HRLocked
<1>9. HRInvTerm'
  <2> SUFFICES ASSUME NEW s \in Server PROVE HRTermOK(s)'
    BY DEF HRInvTerm
  <2>1. HRTermOK(s)
    BY DEF HRInvTerm, HRInv
  <2> QED BY <2>1, <1>0, <1>2 DEF HRTermOK
<1>10. HRInvMsgTerm'
  <2> SUFFICES ASSUME NEW mm \in DOMAIN messages' PROVE HRMsgTermOK(mm)'
    BY DEF HRInvMsgTerm
  <2>1. CASE mm = resp
    BY <2>1, <1>0, HRMsgTypesDistinct DEF HRMsgTermOK
  <2>2. CASE mm \in DOMAIN messages
    BY <2>2, <1>3 DEF HRInvMsgTerm, HRInv, HRMsgTermOK
  <2> QED BY <2>1, <2>2
<1>11. HRInvVote'
  BY <1>6, <1>0, <1>2, <1>7 DEF HRInvVote, HRInv
<1>12. HRInvElectQ'
  <2> SUFFICES ASSUME NEW e \in electionHistory' PROVE HRElectOK(e)'
    BY DEF HRInvElectQ
  <2>0. e \in electionHistory /\ e.server \in Server /\ e.term \in Nat /\ HRCfgOf(e.entries) \subseteq Server
    BY <1>3, <1>HT
  <2> USE <2>0
  <2>1. HRElectOK(e)
    BY DEF HRInvElectQ, HRInv
  <2> USE <2>1
  <2>2. PICK Q \in SUBSET HRCfgOf(e.entries) :
            IsQuorum(Q, HRCfgOf(e.entries)) /\ \A v \in Q : HRLocked(v, e.term, e.server)
    BY DEF HRElectOK
  <2> USE <2>2
  <2>4. \A v \in Q : HRLocked(v, e.term, e.server)'
    BY <1>8
  <2>5. e.term >= 1 /\ e.term <= currentTerm'[e.server]
        /\ (currentTerm'[e.server] = e.term => state'[e.server] # Candidate)
    BY DEF HRElectOK
  <2> QED BY <2>4, <2>5 DEF HRElectOK
<1>13. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>2. HRLdrA(s) /\ HRLdrB(s) /\ HRLdrC(s) /\ HRLdrD(s) /\ HRLdrE(s)
    BY DEF HRInvLeader, HRInv
  <2> USE <2>2
  <2>3. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY <1>3, <1>5 DEF HRLdrA, HRLdrB, HRLdrD, HRLdrE
  <2>4. HRLdrC(s)'
    BY HRMsgTypesDistinct DEF HRLdrC
  <2> QED BY <2>3, <2>4
<1>14. HRInvHolder'
  <2>1. \A v \in Server : \A a \in HRACH : HRHolderOK(v, a) => HRHolderOK(v, a)'
    <3> SUFFICES ASSUME NEW v \in Server, NEW a \in HRACH, HRHolderOK(v, a)
                 PROVE  HRHolderOK(v, a)'
      OBVIOUS
    <3>1. HRHolds(v, a)'
      BY <1>5 DEF HRHolderOK
    <3>2. \A c \in Server : \A T \in Nat :
             (state'[c] = Candidate /\ currentTerm'[c] = T /\ T > a.term /\ HRVF(v, T, c)')
                => HRPre(a.entries, log'[c])
      <4> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                          T > a.term, HRVF(v, T, c)'
                   PROVE  HRPre(a.entries, log'[c])
        OBVIOUS
      <4>1. HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
        BY <1>7
      <4> QED BY <4>1 DEF HRHolderOK
    <3> QED BY <3>1, <3>2, <1>CT DEF HRHolderOK
  <2> SUFFICES ASSUME NEW a \in HRACH'
               PROVE  \E Q \in SUBSET Server, C \in SUBSET Server :
                         /\ Q \subseteq C /\ IsQuorum(Q, C)
                         /\ HRCommitCfgOK(a, C)'
                         /\ \A v \in Q : HRHolderOK(v, a)'
    BY DEF HRInvHolder
  <2>4. a \in HRACH
    BY <1>5
  <2> USE <2>4
  <2>5. PICK Q \in SUBSET Server, C \in SUBSET Server :
           /\ Q \subseteq C /\ IsQuorum(Q, C)
           /\ HRCommitCfgOK(a, C)
           /\ \A v \in Q : HRHolderOK(v, a)
    BY DEF HRInvHolder, HRInv
  <2> QED BY <2>5, <2>1, <1>5
<1>15. HRInvAck'
  <2> SUFFICES ASSUME NEW l \in Server, NEW k \in 1..Len(log'[l]), HRTermEntry(l, k)'
               PROVE  HRAckLog(l, k)' /\ HRVoteLog(l, k)' /\ HRElecAck(l, k)'
    BY DEF HRInvAck
  <2>1. HRTermEntry(l, k) /\ k \in 1..Len(log[l])
    BY DEF HRTermEntry
  <2>2. HRAckLog(l, k) /\ HRVoteLog(l, k) /\ HRElecAck(l, k)
    BY <2>1 DEF HRInvAck, HRInv
  <2> USE <2>2
  <2>3. HRAcks(l, k)' \subseteq HRAcks(l, k) /\ HRAcks(l, k) \subseteq Server
    BY HRMsgTypesDistinct DEF HRAcks
  <2> USE <2>3
  <2>4. HRAckLog(l, k)'
    BY <1>3 DEF HRAckLog
  <2>5. HRVoteLog(l, k)'
    <3> SUFFICES ASSUME NEW c \in Server, NEW T \in Nat, state'[c] = Candidate, currentTerm'[c] = T,
                        T > currentTerm'[l], NEW v \in HRAcks(l, k)', HRVF(v, T, c)'
                 PROVE  \/ HRHasK(log'[c], log'[l], k)
                        \/ \E e \in electionHistory' :
                              currentTerm'[l] < e.term /\ e.term <= T /\ ~HRHasK(e.entries, log'[l], k)
      BY DEF HRVoteLog, HRTypeOK
    <3>1. v \in HRAcks(l, k) /\ v \in Server /\ HRVF(v, T, c) /\ state[c] = Candidate /\ currentTerm[c] = T
      BY <1>7
    <3> QED BY <3>1, <1>3 DEF HRVoteLog
  <2>6. HRElecAck(l, k)'
    BY <1>3 DEF HRElecAck
  <2> QED BY <2>4, <2>5, <2>6
<1>16. HRInvCfgS' /\ HRInvCfgL'
  BY DEF HRInvCfgS, HRInvCfgL, HRInv
<1> QED BY <1>5, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF HRInv

LEMMA HRInvClient ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, NEW v \in Values, ClientRequest(i, v), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE x == [term |-> currentTerm[i], type |-> ValueEntry, config |-> {}, value |-> v]
<1>1. /\ state[i] = Leader /\ log' = [log EXCEPT ![i] = Append(log[i], x)]
      /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state
      /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
      /\ votesGranted' = votesGranted /\ messages' = messages
      /\ latestConfig' = latestConfig /\ latestConfigIndex' = latestConfigIndex
      /\ committedConfigIndex' = committedConfigIndex
      /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
      /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
  BY DEF ClientRequest, serverVars, leaderVars, candidateVars, configVars, persistVars
<1>2. x \in HREntry /\ x.term = currentTerm[i] /\ x.type # ConfigEntry
  BY EntryDomain DEF HREntry, HRTypeOK
<1>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY <1>1, HRRecNoop DEF HRTypeOK
<1>4. HRAppendHyp(i, x)
  BY <1>1, <1>2, <1>3 DEF HRTypeOK, HRAppendHyp
<1>C. /\ HRInvHist' /\ HRInvTerm' /\ HRInvMsgTerm' /\ HRInvVote' /\ HRInvElectQ' /\ HRInvElectU'
      /\ HRInvEP' /\ HRInvMsgOK' /\ HRInvTU' /\ HRInvLRef' /\ HRInvTermBnd'
      /\ HRInvCI' /\ HRInvCRec' /\ HRInvLC' /\ HRInvCEP' /\ HRInvHolder' /\ HRInvAck'
      /\ \A s \in Server : state'[s] = Leader => HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
      /\ \A s \in Server : s # i /\ state'[s] = Leader => HRLdrE(s)'
      /\ \A s \in Server : s # i => /\ latestConfig'[s] = HRCfgOf(log'[s])
                                    /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
      /\ \A s \in Server : s # i =>
            (state'[s] = Leader /\ committedConfigIndex'[s] = latestConfigIndex'[s] =>
               \/ latestConfigIndex'[s] <= commitIndex'[s]
               \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s])
      /\ \A n, y : HRInPE(n, y)' <=> (HRInPE(n, y) \/ (n = Len(log[i]) + 1 /\ y = x))
      /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.type = ConfigEntry) => HRCfgEntryOK(y, n)'
      /\ \A n \in Nat : \A y : (HRInPE(n, y) /\ y.term = currentTerm[i]) => n <= Len(log[i])
      /\ HRACH' = HRACH
  BY <1>4, HRInvAppendCore
<1>6. /\ log[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat
      /\ log'[i] = Append(log[i], x) /\ log'[i] \in Seq(HREntry) /\ Len(log'[i]) = Len(log[i]) + 1
      /\ \A k \in 1..Len(log[i]) : log'[i][k] = log[i][k]
      /\ log'[i][Len(log[i]) + 1] = x
  BY <1>2, AppendProperties, LenProperties, <1>1 DEF HRTypeOK
<1>7. /\ \A s \in Server : latestConfig[s] = HRCfgOf(log[s]) /\ latestConfigIndex[s] = LastConfigIndex(log[s])
      /\ LastConfigIndex(log[i]) \in 0..Len(log[i])
      /\ \A k \in 1..Len(log[i]) : log[i][k].type = ConfigEntry => k <= LastConfigIndex(log[i])
      /\ commitIndex[i] \in Nat /\ currentTerm[i] \in Nat
  BY <1>6, HRConfigIdx DEF HRInv, HRInvCfgS, HRTypeOK
<1>8. LastConfigIndex(log'[i]) = LastConfigIndex(log[i]) /\ HRCfgOf(log'[i]) = HRCfgOf(log[i])
  BY <1>6, <1>2, <1>7 DEF ConfigIndices, LastConfigIndex, HRCfgOf, ConfigAt
<1>9. HRInvCfgS'
  <2> SUFFICES ASSUME NEW s \in Server
               PROVE  latestConfig'[s] = HRCfgOf(log'[s]) /\ latestConfigIndex'[s] = LastConfigIndex(log'[s])
    BY DEF HRInvCfgS
  <2>1. CASE s = i
    BY <2>1, <1>1, <1>7, <1>8
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2> QED BY <2>1, <2>2
<1>10. HRInvCfgL'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader, committedConfigIndex'[s] = latestConfigIndex'[s]
               PROVE  \/ latestConfigIndex'[s] <= commitIndex'[s]
                      \/ log'[s][latestConfigIndex'[s]].term < currentTerm'[s]
    BY DEF HRInvCfgL
  <2>1. CASE s = i
    BY <2>1, <1>1, <1>6, <1>7 DEF HRInv, HRInvCfgL
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2> QED BY <2>1, <2>2
<1>11. HRInvLeader'
  <2> SUFFICES ASSUME NEW s \in Server, state'[s] = Leader
               PROVE HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)' /\ HRLdrE(s)'
    BY DEF HRInvLeader
  <2>1. HRLdrA(s)' /\ HRLdrB(s)' /\ HRLdrC(s)' /\ HRLdrD(s)'
    BY <1>C
  <2>2. CASE s # i
    BY <2>2, <1>C
  <2>3. CASE s = i
    <3>1. HRLdrE(i)
      BY <1>1 DEF HRInv, HRInvLeader
    <3>2. HRLdrE(i)'
      <4> SUFFICES ASSUME NEW p \in 1..Len(log'[i]), log'[i][p].type = ConfigEntry,
                          log'[i][p].term = currentTerm'[i], p # latestConfigIndex'[i]
                   PROVE  p <= commitIndex'[i]
        BY DEF HRLdrE
      <4>1. p \in 1..Len(log[i])
        BY <1>6, <1>2
      <4> USE <4>1
      <4>2. log[i][p].type = ConfigEntry /\ log[i][p].term = currentTerm[i] /\ p # latestConfigIndex[i]
        BY <1>6, <1>1
      <4> QED BY <4>2, <3>1, <1>1 DEF HRLdrE
    <3> QED BY <2>1, <3>2, <2>3
  <2> QED BY <2>1, <2>2, <2>3
<1>12. HRInvCfgE'
  <2> SUFFICES ASSUME NEW n \in Nat, NEW y, HRInPE(n, y)', y.type = ConfigEntry PROVE HRCfgEntryOK(y, n)'
    BY DEF HRInvCfgE
  <2>1. HRInPE(n, y)
    BY <1>C, <1>2
  <2> QED BY <2>1, <1>C
<1> QED BY <1>C, <1>9, <1>10, <1>11, <1>12 DEF HRInv

LEMMA HRLogLast ==
  ASSUME HRTypeOK, NEW i \in Server
  PROVE  /\ LastLogTerm(i) \in Nat
         /\ LastLogIndex(i) \in Nat
         /\ \A k \in Int : LogTerm(i, k) \in Nat
         /\ \A k \in 1..Len(log[i]) : log[i][k] \in HREntry
<1> USE SMTT("r30")
<1>1. log[i] \in Seq(HREntry)
  BY DEF HRTypeOK
<1> USE <1>1
<1>2. \A k \in 1..Len(log[i]) : log[i][k] \in HREntry
  BY ElementOfSeq
<1> QED BY <1>2 DEF LastLogTerm, LastLogIndex, LogTerm, HREntry

LEMMA HRInvSameExMsg ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, RecordEvents, HRSameExMsg, NEW i \in Server,
         \A r \in DOMAIN messages' : r \notin DOMAIN messages =>
            /\ r.mtype \in {RequestVoteResponse, AppendEntriesResponse}
            /\ r.mterm <= currentTerm'[r.msource] /\ r.msource # r.mdest
            /\ r.mtype = RequestVoteResponse => r.mvoteGranted = FALSE
            /\ r.mtype = AppendEntriesResponse => r.msuccess = FALSE
  PROVE  HRInv'
<1> USE SMTT("r30")
<1>0. currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
  BY DEF HRInv, HRInvTerm, HRTypeOK, HRTermOK
<1> USE <1>0
<1>1. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY HRRecNoop DEF HRTypeOK, HRSameExMsg
<1>2. HRQuietStep(i, currentTerm[i])
  BY <1>1 DEF HRQuietStep, HRTypeOK, HRSameExMsg
<1> QED BY <1>2, HRInvQuiet

HRRVA(i, m) ==
  /\ state[i] = Follower
  /\ Reply([mtype        |-> RequestVoteResponse,
            mterm        |-> currentTerm[i],
            mvoteGranted |-> FALSE,
            msource      |-> i,
            mdest        |-> m.msource], m)
  /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                 leaseVars, diskVars, configVars, persistVars>>

HRRVB(i, m) ==
  /\ \/ m.mterm < currentTerm[i]
     \/ /\ m.mterm >= currentTerm[i]
        /\ ~HRCanGrant(i, m)
  /\ Reply([mtype        |-> RequestVoteResponse,
            mterm        |-> Max(currentTerm[i], m.mterm),
            mvoteGranted |-> FALSE,
            msource      |-> i,
            mdest        |-> m.msource], m)
  /\ IF m.mterm > currentTerm[i]
     THEN /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
          /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
          /\ state' = [state EXCEPT ![i] = Follower]
          /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
          /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor, pendingVote>>
     ELSE UNCHANGED <<serverVars, persistVars>>
  /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                 leaseVars, diskVars, configVars>>

LEMMA HRInvRVReqAB ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HRRVA(m.mdest, m) \/ HRRVB(m.mdest, m), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1>0. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat /\ m.msource # i
      /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
  BY HRMsgPeer
<1> USE <1>0
<1>1. CASE HRRVA(i, m)
  BY <1>1, HRDomReply, HRMsgTypesDistinct, HRInvSameExMsg DEF HRRVA, Reply, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
<1>2. CASE HRRVB(i, m)
  <2>1. CASE m.mterm > currentTerm[i]
    <3>0. Max(currentTerm[i], m.mterm) = m.mterm
      BY <2>1 DEF Max
    <3>1. /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
          /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
          /\ state' = [state EXCEPT ![i] = Follower]
          /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
          /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
          /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
          /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
          /\ persistedVoteTerm' = persistedVoteTerm
          /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
          /\ DOMAIN messages' \subseteq DOMAIN messages \cup
               {[mtype |-> RequestVoteResponse, mterm |-> m.mterm, mvoteGranted |-> FALSE,
                 msource |-> i, mdest |-> m.msource]}
      BY <1>2, <2>1, <3>0, HRDomReply DEF HRRVB, Reply, serverVars, logVars, leaderVars,
         candidateVars, configVars, persistVars
    <3> USE <3>1
    <3>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY HRRecNoop, HRRolesDistinct DEF HRTypeOK
    <3>3. HRQuietStep(i, m.mterm)
      BY <2>1, <3>2, HRMsgTypesDistinct DEF HRQuietStep, HRTypeOK
    <3> QED BY <3>3, HRInvQuiet
  <2>2. CASE ~(m.mterm > currentTerm[i])
    BY <2>2, <1>2, HRDomReply, HRMsgTypesDistinct, HRInvSameExMsg DEF Max, HRRVB, Reply, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2

LEMMA HRInvRVResp ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HandleRequestVoteResponse(m.mdest, m), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1>0. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat /\ m.msource # i
      /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
      /\ m.mtype = RequestVoteResponse /\ m \in HRMsgRVResp
  BY HRMsgPeer, HRMsgKinds DEF HandleRequestVoteResponse
<1> USE <1>0
<1>1. CASE m.mterm > currentTerm[i]
  BY <1>1, HRDomDiscard, HRRecNoop, HRRolesDistinct, HRInvQuiet DEF HandleRequestVoteResponse, Discard, serverVars, logVars, leaderVars, configVars, persistVars, HRTypeOK, HRQuietStep
<1>2. CASE ~(m.mterm > currentTerm[i])
  <2>1. /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state /\ log' = log
        /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
        /\ latestConfig' = latestConfig
        /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
        /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
        /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
        /\ votesGranted' = IF m.mterm = currentTerm[i] /\ m.mvoteGranted
                           THEN [votesGranted EXCEPT ![i] = @ \cup {m.msource}]
                           ELSE votesGranted
        /\ DOMAIN messages' \subseteq DOMAIN messages
    BY <1>2, HRDomDiscard DEF HandleRequestVoteResponse, Discard, serverVars, logVars,
       leaderVars, configVars, persistVars
  <2> USE <2>1
  <2>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
    BY HRRecNoop DEF HRTypeOK
  <2>3. \A s \in Server : \A v \in votesGranted'[s] : v \in votesGranted[s] \/ HRVFSent(v, currentTerm[s], s)
    BY DEF HRVFSent, HRMsgRVResp, HRTypeOK
  <2>4. HRQuietStep(i, currentTerm[i])
    BY <2>2, <2>3 DEF HRQuietStep, HRTypeOK
  <2> QED BY <2>4, HRInvQuiet
<1> QED BY <1>1, <1>2

LEMMA HRInvAEReqAB ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HandleAppendEntriesRequest(m.mdest, m), RecordEvents,
         ~(m.mterm >= currentTerm[m.mdest] /\ HRLogOkAE(m.mdest, m))
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1>0. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat /\ m.msource # i
      /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
      /\ m.mtype = AppendEntriesRequest /\ m \in HRMsgAEReq
  BY HRMsgPeer, HRMsgKinds DEF HandleAppendEntriesRequest
<1> USE <1>0
<1>1. CASE m.mterm < currentTerm[i]
  BY <1>1, HRDomReply, HRMsgTypesDistinct, HRInvSameExMsg DEF HandleAppendEntriesRequest, Reply, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
<1>2. CASE m.mterm >= currentTerm[i]
  <2>1. ~HRLogOkAE(i, m)
    BY <1>2
  <2>2. /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
        /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
        /\ state' = [state EXCEPT ![i] = Follower]
        /\ votedFor' = IF m.mterm > currentTerm[i] THEN [votedFor EXCEPT ![i] = Nil] ELSE votedFor
        /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
        /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
        /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
        /\ persistedVoteTerm' = persistedVoteTerm
        /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
        /\ DOMAIN messages' \subseteq DOMAIN messages \cup
             {[mtype |-> AppendEntriesResponse, msubtype |-> m.msubtype, mterm |-> m.mterm,
               msuccess |-> FALSE, mmatchIndex |-> 0, msource |-> i, mdest |-> m.msource]}
    BY <1>2, <2>1, HRDomReply DEF HandleAppendEntriesRequest, HRLogOkAE, Reply, serverVars,
       logVars, leaderVars, candidateVars, configVars, persistVars, HRTypeOK
  <2> USE <2>2
  <2>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
    BY HRRecNoop, HRRolesDistinct DEF HRTypeOK
  <2>4. HRQuietStep(i, m.mterm)
    BY <1>2, <2>3, HRMsgTypesDistinct DEF HRQuietStep, HRTypeOK
  <2> QED BY <2>4, HRInvQuiet
<1> QED BY <1>1, <1>2

LEMMA HRInvRepRespAC ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW m \in DOMAIN messages,
         HandleReplicateResponse(m.mdest, m), RecordEvents, m.mterm # currentTerm[m.mdest]
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE i == m.mdest
<1>0. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat /\ m.msource # i
      /\ currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
  BY HRMsgPeer
<1> USE <1>0
<1>1. CASE m.mterm > currentTerm[i]
  <2>1. /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
        /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
        /\ state' = [state EXCEPT ![i] = Follower]
        /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
        /\ log' = log /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
        /\ votesGranted' = votesGranted /\ latestConfig' = latestConfig
        /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
        /\ persistedVoteTerm' = persistedVoteTerm
        /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
        /\ DOMAIN messages' \subseteq DOMAIN messages
    BY <1>1, HRDomDiscard DEF HandleReplicateResponse, Discard, serverVars, logVars,
       leaderVars, candidateVars, configVars, persistVars
  <2> USE <2>1
  <2>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
    BY HRRecNoop, HRRolesDistinct DEF HRTypeOK
  <2>3. HRQuietStep(i, m.mterm)
    BY <1>1, <2>2 DEF HRQuietStep, HRTypeOK
  <2> QED BY <2>3, HRInvQuiet
<1>2. CASE m.mterm < currentTerm[i]
  BY <1>2, HRDomDiscard, HRInvSameExMsg DEF HandleReplicateResponse, Discard, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
<1> QED BY <1>1, <1>2

LEMMA HRInvRepl ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, NEW i \in Server, NEW j \in Server, ReplicateEntries(i, j), RecordEvents
  PROVE  HRInv'
<1> USE SMTT("r30")
<1> DEFINE ni == nextIndex[i][j]
<1> DEFINE prevIdx == ni - 1
<1> DEFINE ents == IF ni > Len(log[i]) THEN << >> ELSE SubSeq(log[i], ni, Len(log[i]))
<1> DEFINE am == [mtype |-> AppendEntriesRequest, msubtype |-> "replicate", mterm |-> currentTerm[i],
                  mprevLogIndex |-> prevIdx, mprevLogTerm |-> LogTerm(i, prevIdx), mentries |-> ents,
                  mcommitIndex |-> commitIndex[i], msource |-> i, mdest |-> j]
<1>1. /\ state[i] = Leader /\ i # j /\ HRSameExMsg
      /\ DOMAIN messages' = DOMAIN messages \cup {am}
  BY HRDomSendAll DEF ReplicateEntries, Send, HRSameExMsg, LastLogIndex, serverVars, logVars,
     leaderVars, candidateVars, configVars, persistVars
<1>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
  BY <1>1, HRRecNoop DEF HRTypeOK, HRSameExMsg
<1>3. PICK e0 \in electionHistory :
            /\ e0.server = i /\ e0.term = currentTerm[i]
            /\ e0.entries \in Seq(HREntry) /\ HRPre(e0.entries, log[i])
            /\ \A r \in (Len(e0.entries)+1)..Len(log[i]) : log[i][r].term = e0.term
  BY <1>1, HRLeaderRec
<1>4. /\ log[i] \in Seq(HREntry) /\ Len(log[i]) \in Nat /\ currentTerm[i] \in Nat
      /\ ni \in Nat /\ 1 <= ni /\ ni <= Len(log[i]) + 1
      /\ commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
      /\ Len(e0.entries) \in Nat /\ Len(e0.entries) <= Len(log[i])
  <2>1. log[i] \in Seq(HREntry) /\ currentTerm[i] \in Nat /\ ni \in Nat \ {0}
    BY DEF HRTypeOK
  <2>2. HRLdrB(i)
    BY <1>1 DEF HRInv, HRInvLeader
  <2>3. commitIndex[i] \in Nat /\ commitIndex[i] <= Len(log[i])
    BY HRCommitLen
  <2> QED BY <2>1, <2>2, <2>3, <1>3, LenProperties DEF HRLdrB, HRPre
<1>5. /\ ents \in Seq(HREntry) /\ prevIdx \in Nat /\ prevIdx + Len(ents) = Len(log[i])
      /\ Len(ents) \in Nat
      /\ \A k \in 1..Len(ents) : ents[k] = log[i][prevIdx + k]
  <2>1. CASE ni > Len(log[i])
    BY <2>1, <1>4
  <2>2. CASE ~(ni > Len(log[i]))
    <3>1. ents = SubSeq(log[i], ni, Len(log[i]))
      BY <2>2
    <3>2. \A k \in ni..Len(log[i]) : log[i][k] \in HREntry
      BY <1>4, HRLogLast
    <3>3. ni \in Int /\ Len(log[i]) \in Int
      BY <1>4
    <3>4. /\ SubSeq(log[i], ni, Len(log[i])) \in Seq(HREntry)
          /\ Len(SubSeq(log[i], ni, Len(log[i]))) = IF ni <= Len(log[i]) THEN Len(log[i]) - ni + 1 ELSE 0
          /\ \A k \in 1..Len(log[i]) - ni + 1 : SubSeq(log[i], ni, Len(log[i]))[k] = log[i][ni + k - 1]
      BY <3>2, <3>3, SubSeqProperties, IsaT(120)
    <3> QED BY <3>1, <3>4, <2>2, <1>4
  <2> QED BY <2>1, <2>2
<1> USE <1>5
<1>6. HRMsgRec(am, e0)
  <2>1. \A k \in 1..Len(ents) :
           IF prevIdx + k <= Len(e0.entries) THEN ents[k] = e0.entries[prevIdx + k]
           ELSE ents[k].term = currentTerm[i]
    BY <1>3, <1>4 DEF HRPre
  <2>2. LogTerm(i, prevIdx) = IF prevIdx = 0 THEN 0 ELSE HRImplTerm(e0, currentTerm[i], prevIdx)
    BY <1>3, <1>4 DEF LogTerm, HRImplTerm, HRPre
  <2>3. commitIndex[i] <= prevIdx + Len(ents)
    BY <1>4
  <2>4. ASSUME commitIndex[i] > 0
        PROVE  \E a \in HRACH : /\ a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                                /\ a.entries[commitIndex[i]].term = HRImplTerm(e0, currentTerm[i], commitIndex[i])
    <3>1. PICK a \in HRACH : /\ a.term <= currentTerm[i] /\ Len(a.entries) = commitIndex[i]
                              /\ HRPre(a.entries, log[i])
      BY <2>4, HRCommitLen
    <3>2. log[i][commitIndex[i]].term = HRImplTerm(e0, currentTerm[i], commitIndex[i])
      BY <2>4, <1>3, <1>4 DEF HRImplTerm, HRPre
    <3> QED BY <3>1, <3>2, <2>4, <1>4 DEF HRPre
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>3 DEF HRMsgRec
<1> QED BY <1>1, <1>2, <1>3, <1>6, HRInvNewAE

LEMMA HRInvNext ==
  ASSUME HRTypeOK, HRTypeOK', HRInv, [Next]_vars
  PROVE  HRInv'
<1>1. CASE UNCHANGED vars
  <2> USE <1>1
  <2> USE SMTT("r30")
  <2>0. /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ state' = state /\ log' = log
        /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
        /\ votesGranted' = votesGranted /\ messages' = messages /\ latestConfig' = latestConfig
        /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
        /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
        /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
        /\ electionHistory' = electionHistory /\ commitHistory' = commitHistory
    BY DEF vars, protocolVars, serverVars, logVars, leaderVars, candidateVars,
                      leaseVars, diskVars, configVars, persistVars, historyVars
  <2>1. HRSameExMsg
    BY <2>0 DEF HRSameExMsg
  <2>2. RecordEvents
    <3>1. {k \in Server : state[k] # Leader /\ state'[k] = Leader} = {}
      BY <2>0
    <3>2. {k \in Server : commitIndex'[k] > commitIndex[k]} = {}
      BY <2>0 DEF HRTypeOK
    <3>3. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY <2>0
    <3> QED BY <3>1, <3>2, <3>3, IsaM("auto") DEF RecordEvents
  <2>3. \A r \in DOMAIN messages' : r \notin DOMAIN messages =>
           /\ r.mtype \in {RequestVoteResponse, AppendEntriesResponse}
           /\ r.mterm <= currentTerm'[r.msource] /\ r.msource # r.mdest
           /\ r.mtype = RequestVoteResponse => r.mvoteGranted = FALSE
           /\ r.mtype = AppendEntriesResponse => r.msuccess = FALSE
    BY <2>0
  <2>4. PICK i0 \in Server : TRUE
    BY ServerDomain
  <2> QED BY <2>1, <2>2, <2>3, <2>4, HRInvSameExMsg
<1>2. CASE Next
  <2>0. ProtocolNext /\ RecordEvents
    BY <1>2 DEF Next
  <2> USE <2>0
  <2>1. ASSUME NEW i \in Server, Timeout(i) PROVE HRInv'
    BY <2>1, HRInvTimeout
  <2>2. ASSUME NEW i \in Server, BecomeLeader(i) PROVE HRInv'
    BY <2>2, HRInvBecome
  <2>3. ASSUME NEW i \in Server, CompletePersistVote(i) PROVE HRInv'
    BY <2>3, HRInvCPV
  <2>4. ASSUME NEW i \in Server, CheckLeaderLease(i) PROVE HRInv'
    <3> USE <2>4
    <3> USE SMTT("r30")
    <3>0. currentTerm[i] \in Nat /\ persistedTerm[i] = currentTerm[i]
      BY DEF HRInv, HRInvTerm, HRTypeOK, HRTermOK
    <3> USE <3>0
    <3>1. /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ log' = log
          /\ commitIndex' = commitIndex /\ nextIndex' = nextIndex /\ matchIndex' = matchIndex
          /\ votesGranted' = votesGranted /\ messages' = messages /\ latestConfig' = latestConfig
          /\ latestConfigIndex' = latestConfigIndex /\ committedConfigIndex' = committedConfigIndex
          /\ persistedTerm' = persistedTerm /\ persistedVoteTerm' = persistedVoteTerm
          /\ persistedVotedFor' = persistedVotedFor /\ pendingVote' = pendingVote
          /\ \/ state' = state
             \/ state' = [state EXCEPT ![i] = Follower]
      BY DEF CheckLeaderLease, logVars, leaderVars, candidateVars, configVars, persistVars
    <3> USE <3>1
    <3>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY HRRecNoop, HRRolesDistinct DEF HRTypeOK
    <3>3. HRQuietStep(i, currentTerm[i])
      BY <3>2 DEF HRQuietStep, HRTypeOK
    <3> QED BY <3>3, HRInvQuiet
  <2>5. ASSUME NEW i \in Server, DiskBlock(i) \/ DiskUnblock(i) PROVE HRInv'
    BY SMTT("r30"), <2>5, HRInvSameExMsg DEF DiskBlock, DiskUnblock, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
  <2>6. ASSUME NEW i \in Server, Crash(i) PROVE HRInv'
    BY <2>6, HRInvCrash
  <2>7. ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE HRInv'
    BY <2>7, HRInvAdvance
  <2>8. ASSUME NEW i \in Server, NEW v \in Values, ClientRequest(i, v) PROVE HRInv'
    BY <2>8, HRInvClient
  <2>9. ASSUME NEW i \in Server, NEW j \in Server, ReplicateEntries(i, j) PROVE HRInv'
    BY <2>9, HRInvRepl
  <2>10. ASSUME NEW i \in Server, NEW j \in Server, SendHeartbeat(i, j) PROVE HRInv'
    <3> USE <2>10
    <3> USE SMTT("r30")
    <3> DEFINE am == [mtype |-> AppendEntriesRequest, msubtype |-> "heartbeat", mterm |-> currentTerm[i],
                      mprevLogIndex |-> 0, mprevLogTerm |-> 0, mentries |-> << >>,
                      mcommitIndex |-> 0, msource |-> i, mdest |-> j]
    <3>1. /\ state[i] = Leader /\ i # j /\ HRSameExMsg
          /\ DOMAIN messages' = DOMAIN messages \cup {am}
      BY HRDomSendAll DEF SendHeartbeat, Send, HRSameExMsg, serverVars, logVars,
         leaderVars, candidateVars, configVars, persistVars
    <3> USE <3>1
    <3>2. electionHistory' = electionHistory /\ commitHistory' = commitHistory
      BY HRRecNoop DEF HRTypeOK, HRSameExMsg
    <3>3. PICK e0 \in electionHistory : e0.server = i /\ e0.term = currentTerm[i]
      BY HRLeaderRec
    <3> USE <3>3
    <3>4. Len(log[i]) \in Nat
      BY LenProperties DEF HRTypeOK
    <3>5. HRMsgRec(am, e0)
      BY DEF HRMsgRec
    <3> QED BY <3>2, <3>4, <3>5, HRInvNewAE
  <2>11. ASSUME NEW i \in Server, NEW j \in Server, ProposeConfigChange(i, j) PROVE HRInv'
    BY <2>11, HRInvPropose
  <2>12. ASSUME NEW m \in DOMAIN messages, HandleRequestVoteRequest(m.mdest, m) PROVE HRInv'
    <3>1. /\ m.mtype = RequestVoteRequest /\ pendingVote[m.mdest] = Nil
          /\ \/ HRRVA(m.mdest, m) \/ HRRVB(m.mdest, m) \/ HRRVC(m.mdest, m) \/ HRRVD(m.mdest, m)
      BY <2>12 DEF HandleRequestVoteRequest, HRRVA, HRRVB, HRRVC, HRRVD, HRCanGrant
    <3> USE <3>1
    <3>2. CASE HRRVA(m.mdest, m) \/ HRRVB(m.mdest, m)
      BY <3>2, HRInvRVReqAB
    <3>3. CASE HRRVC(m.mdest, m)
      BY <3>3, HRInvRVReqC
    <3>4. CASE HRRVD(m.mdest, m)
      BY <3>4, HRInvRVReqD
    <3> QED BY <3>2, <3>3, <3>4
  <2>13. ASSUME NEW m \in DOMAIN messages, HandleRequestVoteResponse(m.mdest, m) PROVE HRInv'
    BY <2>13, HRInvRVResp
  <2>14. ASSUME NEW m \in DOMAIN messages, HandleAppendEntriesRequest(m.mdest, m) PROVE HRInv'
    <3>1. CASE m.mterm >= currentTerm[m.mdest] /\ HRLogOkAE(m.mdest, m)
      BY <3>1, <2>14, HRInvAEReqC
    <3>2. CASE ~(m.mterm >= currentTerm[m.mdest] /\ HRLogOkAE(m.mdest, m))
      BY <3>2, <2>14, HRInvAEReqAB
    <3> QED BY <3>1, <3>2
  <2>15. ASSUME NEW m \in DOMAIN messages, HandleReplicateResponse(m.mdest, m) PROVE HRInv'
    <3>1. CASE m.mterm = currentTerm[m.mdest]
      BY <3>1, <2>15, HRInvRepRespB
    <3>2. CASE m.mterm # currentTerm[m.mdest]
      BY <3>2, <2>15, HRInvRepRespAC
    <3> QED BY <3>1, <3>2
  <2>16. ASSUME NEW m \in DOMAIN messages,
                DropStaleMessage(m) \/ LoseMessage(m) \/ HandleHeartbeatResponse(m.mdest, m)
         PROVE  HRInv'
    BY SMTT("r30"), <2>16, HRMsgBasic, HRDomDiscard, HRInvSameExMsg DEF DropStaleMessage, LoseMessage, HandleHeartbeatResponse, Discard, HRSameExMsg, serverVars, logVars, leaderVars, candidateVars, configVars, persistVars
  <2> QED BY SMTT("r30"), <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11,
             <2>12, <2>13, <2>14, <2>15, <2>16 DEF ProtocolNext
<1> QED BY <1>1, <1>2

LEMMA HRMergeType ==
  ASSUME NEW T, NEW L \in Seq(T), NEW p \in Nat, NEW es \in Seq(T), p <= Len(L)
  PROVE  MergeEntries(L, p, es) \in Seq(T)
<1> USE SMTT("r30")
<1>1. CASE Len(es) = 0
  BY <1>1 DEF MergeEntries
<1>2. CASE Len(es) # 0
  <2> DEFINE Cond(k) == /\ \A j \in 1..(k-1) :
                              /\ p + j <= Len(L)
                              /\ L[p + j].term = es[j].term
                        /\ \/ k = Len(es) + 1
                           \/ p + k > Len(L)
                           \/ L[p + k].term /= es[k].term
  <2> DEFINE fN == CHOOSE k \in 1..(Len(es) + 1) : Cond(k)
  <2>1. \E k \in 1..(Len(es) + 1) : Cond(k)
    BY HRFirstNew
  <2>2. fN \in 1..(Len(es) + 1) /\ Cond(fN)
    BY <2>1
  <2>3. MergeEntries(L, p, es) = IF fN = Len(es) + 1 THEN L
                                 ELSE SubSeq(L, 1, p + fN - 1) \o SubSeq(es, fN, Len(es))
    BY <1>2, ZenonT(60) DEF MergeEntries
  <2> HIDE DEF fN
  <2>7. fN \in 1..(Len(es) + 1) /\ \A j \in 1..(fN-1) : p + j <= Len(L)
    BY <2>2
  <2> HIDE DEF Cond
  <2>6. p + fN - 1 <= Len(L)
    <4>1. CASE fN = 1
      BY <4>1
    <4>2. CASE fN > 1
      BY <4>2, <2>7
    <4> QED BY <4>1, <4>2, <2>7
  <2>4. CASE fN = Len(es) + 1
    BY <2>3, <2>4
  <2>5. CASE fN # Len(es) + 1
    <3>0. fN \in 1..Len(es)
      BY <2>2, <2>5
    <3>2. SubSeq(L, 1, p + fN - 1) \in Seq(T)
      <4>1. \A i \in 1..(p + fN - 1) : L[i] \in T
        <5> TAKE i \in 1..(p + fN - 1)
        <5>1. i \in 1..Len(L)
          BY <2>6, <3>0
        <5> QED BY <5>1, ElementOfSeq
      <4>2. p + fN - 1 \in Int
        BY <3>0
      <4> QED BY <4>1, <4>2, SubSeqProperties, IsaT(120)
    <3>3. SubSeq(es, fN, Len(es)) \in Seq(T)
      <4>1. \A i \in fN..Len(es) : es[i] \in T
        <5> TAKE i \in fN..Len(es)
        <5>1. i \in 1..Len(es)
          BY <3>0
        <5> QED BY <5>1, ElementOfSeq
      <4>2. fN \in Int /\ Len(es) \in Int
        BY <3>0
      <4> QED BY <4>1, <4>2, SubSeqProperties, IsaT(120)
    <3> QED BY <2>3, <2>5, <3>2, <3>3, ConcatProperties
  <2> QED BY <2>4, <2>5
<1> QED BY <1>1, <1>2

LEMMA HRTypeNext ==
  ASSUME HRTypeOK, [Next]_vars
  PROVE  HRTypeOK'
<1>1. CASE UNCHANGED vars
  BY SMTT("r30"), <1>1 DEF vars, protocolVars, serverVars, logVars, leaderVars, candidateVars,
              leaseVars, diskVars, configVars, persistVars, historyVars, HRTypeOK
<1>2. CASE Next
  <2>1. ProtocolNext
    BY SMTT("r30"), <1>2 DEF Next
  <2>2. ASSUME NEW i \in Server, Timeout(i) PROVE HRTypeOK'
    <3> USE <2>2
    <3> USE SMTT("r30")
    <3> DEFINE newTerm == currentTerm[i] + 1
    <3> DEFINE ms == {[mtype        |-> RequestVoteRequest,
                        mterm        |-> newTerm,
                        mlastLogTerm |-> LastLogTerm(i),
                        mlastLogIndex |-> LastLogIndex(i),
                        msource      |-> i,
                        mdest        |-> j] : j \in latestConfig[i] \ {i}}
    <3>1. messages' = messages (+) SetToBag(ms)
      BY DEF Timeout, SendAll
    <3>2. ms \subseteq HRMsg
      BY HRLogLast DEF HRTypeOK, HRMsg, HRMsgRVReq
    <3>3. DOMAIN messages' \subseteq HRMsg
      BY <3>1, <3>2, HRDomSendAll DEF HRTypeOK
    <3> QED BY <3>3 DEF HRTypeOK, Timeout, leaderVars, leaseVars, diskVars, configVars, HRPending
  <2>3. ASSUME NEW i \in Server, BecomeLeader(i) PROVE HRTypeOK'
    <3> USE <2>3
    <3> USE SMTT("r30")
    <3>1. LastLogIndex(i) + 1 \in Nat \ {0}
      BY HRLogLast
    <3> QED BY <3>1 DEF HRTypeOK, BecomeLeader, serverVars, logVars, leaderVars,
               candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>4. ASSUME NEW i \in Server, CompletePersistVote(i) PROVE HRTypeOK'
    BY SMTT("r30"), <2>4, HRDomSendAll DEF CompletePersistVote, HRTypeOK, HRMsg, HRMsgRVResp, HRPending, Send, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars
  <2>5. ASSUME NEW i \in Server, CheckLeaderLease(i) PROVE HRTypeOK'
    BY SMTT("r30"), <2>5 DEF HRTypeOK, CheckLeaderLease, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>6. ASSUME NEW i \in Server, DiskBlock(i) \/ DiskUnblock(i) PROVE HRTypeOK'
    BY SMTT("r30"), <2>6 DEF HRTypeOK, DiskBlock, DiskUnblock, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>7. ASSUME NEW i \in Server, Crash(i) PROVE HRTypeOK'
    <3> USE <2>7
    <3> USE SMTT("r30")
    <3>1. log[i] \in Seq(HREntry)
      BY DEF HRTypeOK
    <3>2. /\ LastConfigIndex(log[i]) \in 0..Len(log[i])
          /\ PreviousConfigIndex(log[i]) \in 0..Len(log[i])
          /\ LatestConfigIn(log[i], Len(log[i])) = ConfigAt(log[i], LastConfigIndex(log[i]))
      BY <3>1, HRConfigIdx
    <3>3. ConfigAt(log[i], LastConfigIndex(log[i])) \subseteq Server
      <4>1. CASE LastConfigIndex(log[i]) = 0
        BY <4>1 DEF ConfigAt
      <4>2. CASE LastConfigIndex(log[i]) # 0
        BY <4>2, <3>1, <3>2, ElementOfSeq DEF ConfigAt, HREntry
      <4> QED BY <4>1, <4>2
    <3>4. (IF persistedVoteTerm[i] = persistedTerm[i] THEN persistedVotedFor[i] ELSE Nil) \in Server \cup {Nil}
      BY DEF HRTypeOK
    <3>5. /\ state' = [state EXCEPT ![i] = Follower]
          /\ commitIndex'  = [commitIndex  EXCEPT ![i] = 0]
          /\ nextIndex'    = [nextIndex    EXCEPT ![i] = [j \in Server |-> 1]]
          /\ matchIndex'   = [matchIndex   EXCEPT ![i] = [j \in Server |-> 0]]
          /\ votesGranted' = [votesGranted EXCEPT ![i] = {}]
          /\ leaseContact' = [leaseContact EXCEPT ![i] = {}]
          /\ diskBlocked'  = [diskBlocked  EXCEPT ![i] = FALSE]
          /\ currentTerm' = [currentTerm EXCEPT ![i] = persistedTerm[i]]
          /\ votedFor'    = [votedFor    EXCEPT ![i] = IF persistedVoteTerm[i] = persistedTerm[i]
                                                THEN persistedVotedFor[i] ELSE Nil]
          /\ pendingVote' = [pendingVote EXCEPT ![i] = Nil]
          /\ latestConfig'    = [latestConfig    EXCEPT ![i] = LatestConfigIn(log[i], Len(log[i]))]
          /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = LastConfigIndex(log[i])]
          /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] = PreviousConfigIndex(log[i])]
          /\ UNCHANGED <<log, messages, persistedTerm, persistedVoteTerm, persistedVotedFor>>
      BY DEF Crash
    <3> USE <3>5
    <3>6a. /\ currentTerm \in [Server -> Nat] /\ persistedTerm \in [Server -> Nat]
           /\ votedFor \in [Server -> Server \cup {Nil}] /\ log \in [Server -> Seq(HREntry)]
           /\ state \in [Server -> {Follower, Candidate, Leader}] /\ commitIndex \in [Server -> Nat]
           /\ nextIndex \in [Server -> [Server -> Nat \ {0}]]
           /\ matchIndex \in [Server -> [Server -> Nat]]
      BY DEF HRTypeOK
    <3>6b. currentTerm' \in [Server -> Nat] /\ commitIndex' \in [Server -> Nat]
      BY <3>6a
    <3>6c. votedFor' \in [Server -> Server \cup {Nil}]
      BY <3>4, <3>6a
    <3>6d. log' \in [Server -> Seq(HREntry)] /\ state' \in [Server -> {Follower, Candidate, Leader}]
      BY <3>6a
    <3>6. /\ currentTerm' \in [Server -> Nat]
          /\ votedFor' \in [Server -> Server \cup {Nil}]
          /\ log' \in [Server -> Seq(HREntry)]
          /\ state' \in [Server -> {Follower, Candidate, Leader}]
          /\ commitIndex' \in [Server -> Nat]
      BY <3>6b, <3>6c, <3>6d
    <3>8. /\ nextIndex' \in [Server -> [Server -> Nat \ {0}]]
          /\ matchIndex' \in [Server -> [Server -> Nat]]
      BY <3>6a
    <3>9. /\ votesGranted' \in [Server -> SUBSET Server]
          /\ DOMAIN messages' \subseteq HRMsg
      BY DEF HRTypeOK
    <3>7a. /\ leaseContact \in [Server -> SUBSET Server] /\ diskBlocked \in [Server -> BOOLEAN]
           /\ latestConfig \in [Server -> SUBSET Server] /\ committedConfigIndex \in [Server -> Nat]
           /\ latestConfigIndex \in [Server -> Nat] /\ persistedTerm \in [Server -> Nat]
           /\ persistedVoteTerm \in [Server -> Nat] /\ persistedVotedFor \in [Server -> Server \cup {Nil}]
           /\ pendingVote \in [Server -> HRPending \cup {Nil}]
      BY DEF HRTypeOK
    <3>7b. /\ leaseContact' \in [Server -> SUBSET Server] /\ diskBlocked' \in [Server -> BOOLEAN]
           /\ pendingVote' \in [Server -> HRPending \cup {Nil}]
      BY <3>7a
    <3>7c. LatestConfigIn(log[i], Len(log[i])) \subseteq Server
      BY <3>2, <3>3
    <3>7d. latestConfig' \in [Server -> SUBSET Server]
      BY <3>7a, <3>7c
    <3>7e. LastConfigIndex(log[i]) \in Nat /\ PreviousConfigIndex(log[i]) \in Nat
      BY <3>1, <3>2, LenProperties
    <3>7f. committedConfigIndex' \in [Server -> Nat] /\ latestConfigIndex' \in [Server -> Nat]
      BY <3>7a, <3>7e
    <3>7. /\ leaseContact' \in [Server -> SUBSET Server]
          /\ diskBlocked' \in [Server -> BOOLEAN]
          /\ latestConfig' \in [Server -> SUBSET Server]
          /\ committedConfigIndex' \in [Server -> Nat]
          /\ latestConfigIndex' \in [Server -> Nat]
          /\ persistedTerm' \in [Server -> Nat]
          /\ persistedVoteTerm' \in [Server -> Nat]
          /\ persistedVotedFor' \in [Server -> Server \cup {Nil}]
          /\ pendingVote' \in [Server -> HRPending \cup {Nil}]
      BY <3>7a, <3>7b, <3>7d, <3>7f
    <3> QED BY <3>6, <3>7, <3>8, <3>9 DEF HRTypeOK
  <2>8. ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE HRTypeOK'
    <3> USE <2>8
    <3> USE SMTT("r30")
    <3> DEFINE Agree(idx) == {i} \cup {s \in Server : matchIndex[i][s] >= idx}
    <3> DEFINE agreeIdxs == {idx \in (commitIndex[i]+1)..LastLogIndex(i) :
                              /\ IsQuorum(Agree(idx) \cap latestConfig[i], latestConfig[i])
                              /\ log[i][idx].term = currentTerm[i]}
    <3> DEFINE newCommitIdx == SetMax(agreeIdxs)
    <3>1. agreeIdxs # {}
      BY DEF AdvanceCommitIndex
    <3>2. agreeIdxs \subseteq Nat /\ LastLogIndex(i) \in Nat /\ \A x \in agreeIdxs : x <= LastLogIndex(i)
      BY HRLogLast DEF HRTypeOK
    <3> USE <3>2
    <3>3. newCommitIdx \in agreeIdxs
      BY <3>1, HRSetMaxProp
    <3>4. newCommitIdx \in Nat
      BY <3>3
    <3>5. /\ commitIndex' = [commitIndex EXCEPT ![i] = newCommitIdx]
          /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                           IF latestConfigIndex[i] <= newCommitIdx
                           THEN latestConfigIndex[i] ELSE committedConfigIndex[i]]
          /\ state' \in {state, [state EXCEPT ![i] = Follower]}
          /\ UNCHANGED <<currentTerm, votedFor, log, leaderVars, candidateVars, messages,
                       leaseVars, diskVars, latestConfig, latestConfigIndex, persistVars>>
      BY DEF AdvanceCommitIndex
    <3> HIDE DEF newCommitIdx, agreeIdxs
    <3> QED BY <3>4, <3>5 DEF HRTypeOK, leaderVars, candidateVars, leaseVars, diskVars, persistVars
  <2>9. ASSUME NEW i \in Server, NEW v \in Values, ClientRequest(i, v) PROVE HRTypeOK'
    <3> USE <2>9
    <3> USE SMTT("r30")
    <3> DEFINE entry == [term |-> currentTerm[i], type |-> ValueEntry, config |-> {}, value |-> v]
    <3>1. entry \in HREntry
      BY DEF HRTypeOK, HREntry
    <3>2. Append(log[i], entry) \in Seq(HREntry)
      BY <3>1, AppendProperties DEF HRTypeOK
    <3>3. log' = [log EXCEPT ![i] = Append(log[i], entry)]
      BY DEF ClientRequest
    <3> QED BY <3>2, <3>3 DEF HRTypeOK, ClientRequest, serverVars, logVars, leaderVars,
               candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>10. ASSUME NEW i \in Server, NEW j \in Server, ReplicateEntries(i, j) PROVE HRTypeOK'
    <3> USE <2>10
    <3> USE SMTT("r30")
    <3> DEFINE prevIdx  == nextIndex[i][j] - 1
    <3> DEFINE prevTerm == LogTerm(i, prevIdx)
    <3> DEFINE lastIdx  == LastLogIndex(i)
    <3> DEFINE entries  == IF nextIndex[i][j] > lastIdx THEN <<>>
                           ELSE SubSeq(log[i], nextIndex[i][j], lastIdx)
    <3>0. nextIndex[i][j] \in Nat \ {0} /\ lastIdx = Len(log[i]) /\ lastIdx \in Nat
      BY DEF HRTypeOK, LastLogIndex
    <3> USE <3>0
    <3>1. entries \in Seq(HREntry)
      <4>1. CASE nextIndex[i][j] > lastIdx
        BY <4>1
      <4>2. CASE ~(nextIndex[i][j] > lastIdx)
        <5>1. \A k \in nextIndex[i][j]..lastIdx : log[i][k] \in HREntry
          BY HRLogLast
        <5> QED BY <4>2, <5>1, SubSeqProperties, IsaT(120)
      <4> QED BY <4>1, <4>2
    <3>2. prevIdx \in Nat /\ prevTerm \in Nat
      BY HRLogLast
    <3>3. [mtype        |-> AppendEntriesRequest,
           msubtype     |-> "replicate",
           mterm        |-> currentTerm[i],
           mprevLogIndex |-> prevIdx,
           mprevLogTerm |-> prevTerm,
           mentries     |-> entries,
           mcommitIndex |-> commitIndex[i],
           msource      |-> i,
           mdest        |-> j] \in HRMsg
      BY <3>1, <3>2 DEF HRTypeOK, HRMsg, HRMsgAEReq, HRSubtypes
    <3>4. DOMAIN messages' \subseteq HRMsg
      BY <3>3, HRDomSendAll DEF HRTypeOK, ReplicateEntries, Send
    <3> QED BY <3>4 DEF HRTypeOK, ReplicateEntries, serverVars, logVars, leaderVars,
               candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>11. ASSUME NEW i \in Server, NEW j \in Server, SendHeartbeat(i, j) PROVE HRTypeOK'
    BY SMTT("r30"), <2>11, EmptySeq, HRDomSendAll DEF HRTypeOK, HRMsg, HRMsgAEReq, HRSubtypes, SendHeartbeat, Send, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>12. ASSUME NEW i \in Server, NEW s \in Server, ProposeConfigChange(i, s) PROVE HRTypeOK'
    <3> USE <2>12
    <3> USE SMTT("r30")
    <3> DEFINE newConfig == IF s \in latestConfig[i]
                            THEN latestConfig[i] \ {s}
                            ELSE latestConfig[i] \cup {s}
    <3> DEFINE entry == [term |-> currentTerm[i], type |-> ConfigEntry,
                         config |-> newConfig, value |-> Nil]
    <3>0. newConfig \subseteq Server
      BY DEF HRTypeOK
    <3> USE <3>0
    <3>1. entry \in HREntry
      BY DEF HRTypeOK, HREntry
    <3>2. Append(log[i], entry) \in Seq(HREntry) /\ Len(Append(log[i], entry)) = Len(log[i]) + 1
      BY <3>1, AppendProperties DEF HRTypeOK
    <3> USE <3>2
    <3>3. /\ log' = [log EXCEPT ![i] = Append(log[i], entry)]
          /\ latestConfig' = [latestConfig EXCEPT ![i] = newConfig]
          /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = Len(log'[i])]
          /\ matchIndex' = [matchIndex EXCEPT ![i] =
                    [j \in Server |-> IF j \in newConfig \cap latestConfig[i]
                                      THEN matchIndex[i][j] ELSE 0]]
      BY DEF ProposeConfigChange
    <3> USE <3>3
    <3>4. Len(log'[i]) \in Nat
      BY DEF HRTypeOK
    <3> QED BY <3>4 DEF HRTypeOK, ProposeConfigChange, serverVars, logVars, leaderVars,
               candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>13. ASSUME NEW m \in DOMAIN messages, HandleRequestVoteRequest(m.mdest, m) PROVE HRTypeOK'
    <3> USE <2>13
    <3> USE SMTT("r30")
    <3> DEFINE i == m.mdest
    <3>1. m \in HRMsgRVReq
      BY HRMsgTypesDistinct DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleRequestVoteRequest
    <3>2. i \in Server /\ m.msource \in Server /\ m.mterm \in Nat
      BY <3>1 DEF HRMsgRVReq
    <3> USE <3>2
    <3>3. \A r : r \in HRMsgRVResp => r \in HRMsg
      BY DEF HRMsg
    <3>4. CASE /\ state[i] = Follower
               /\ Reply([mtype        |-> RequestVoteResponse,
                        mterm        |-> currentTerm[i],
                        mvoteGranted |-> FALSE,
                        msource      |-> i,
                        mdest        |-> m.msource], m)
               /\ UNCHANGED <<serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars>>
      <4>1. DOMAIN messages' \subseteq HRMsg
        BY <3>3, <3>4, HRDomReply DEF HRTypeOK, HRMsgRVResp, Reply
      <4> QED BY <4>1, <3>4 DEF HRTypeOK, serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars
    <3>5. CASE /\ \/ m.mterm < currentTerm[i]
                  \/ /\ m.mterm >= currentTerm[i]
                     /\ ~(/\ LogUpToDate(m.mlastLogTerm, m.mlastLogIndex,
                                       LastLogTerm(i), LastLogIndex(i))
                          /\ \/ m.mterm > currentTerm[i]
                             \/ /\ m.mterm = currentTerm[i]
                                /\ votedFor[i] \in {Nil, m.msource})
               /\ Reply([mtype        |-> RequestVoteResponse,
                        mterm        |-> Max(currentTerm[i], m.mterm),
                        mvoteGranted |-> FALSE,
                        msource      |-> i,
                        mdest        |-> m.msource], m)
               /\ IF m.mterm > currentTerm[i]
                  THEN /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
                       /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
                       /\ state' = [state EXCEPT ![i] = Follower]
                       /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
                       /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor, pendingVote>>
                  ELSE UNCHANGED <<serverVars, persistVars>>
               /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars>>
      <4>1. DOMAIN messages' \subseteq HRMsg
        BY <3>3, <3>5, HRDomReply DEF HRTypeOK, HRMsgRVResp, Max, Reply
      <4> QED BY <4>1, <3>5 DEF HRTypeOK, serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars
    <3>6. CASE /\ m.mterm = currentTerm[i]
               /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
               /\ persistedVoteTerm' = [persistedVoteTerm EXCEPT ![i] = m.mterm]
               /\ persistedVotedFor' = [persistedVotedFor EXCEPT ![i] = m.msource]
               /\ Reply([mtype        |-> RequestVoteResponse,
                        mterm        |-> currentTerm[i],
                        mvoteGranted |-> TRUE,
                        msource      |-> i,
                        mdest        |-> m.msource], m)
               /\ UNCHANGED <<currentTerm, state, persistedTerm, pendingVote>>
               /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars>>
      <4>1. DOMAIN messages' \subseteq HRMsg
        BY <3>3, <3>6, HRDomReply DEF HRTypeOK, HRMsgRVResp, Reply
      <4> QED BY <4>1, <3>6 DEF HRTypeOK, serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars
    <3>7. CASE /\ m.mterm > currentTerm[i]
               /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
               /\ votedFor' = [votedFor EXCEPT ![i] = m.msource]
               /\ state' = [state EXCEPT ![i] = Follower]
               /\ persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
               /\ pendingVote' = [pendingVote EXCEPT ![i] =
                     [candidate |-> m.msource, term |-> m.mterm]]
               /\ UNCHANGED <<persistedVoteTerm, persistedVotedFor>>
               /\ Discard(m)
               /\ UNCHANGED <<logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars>>
      BY <3>7, HRDomDiscard DEF Discard, HRTypeOK, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars, HRPending
    <3> QED BY <3>4, <3>5, <3>6, <3>7 DEF HandleRequestVoteRequest
  <2>14. ASSUME NEW m \in DOMAIN messages, HandleRequestVoteResponse(m.mdest, m) PROVE HRTypeOK'
    BY SMTT("r30"), <2>14, HRMsgTypesDistinct, HRDomDiscard DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleRequestVoteResponse, Discard, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>15. ASSUME NEW m \in DOMAIN messages, HandleAppendEntriesRequest(m.mdest, m) PROVE HRTypeOK'
    <3> USE <2>15
    <3> USE SMTT("r30")
    <3> DEFINE i == m.mdest
    <3> DEFINE logOk == \/ m.mprevLogIndex = 0
                        \/ /\ m.mprevLogIndex > 0
                           /\ m.mprevLogIndex <= LastLogIndex(i)
                           /\ LogTerm(i, m.mprevLogIndex) = m.mprevLogTerm
    <3> DEFINE newLog == MergeEntries(log[i], m.mprevLogIndex, m.mentries)
    <3> DEFINE newLastIdx == Len(newLog)
    <3> DEFINE newLatest == LastConfigIndex(newLog)
    <3> DEFINE priorConfig == PreviousConfigIndex(newLog)
    <3> DEFINE newCommitIdx == IF m.mcommitIndex > commitIndex[i]
                               THEN Min(m.mcommitIndex, newLastIdx)
                               ELSE commitIndex[i]
    <3>1. m \in HRMsgAEReq
      BY HRMsgTypesDistinct DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleAppendEntriesRequest
    <3>2. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat
          /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mcommitIndex \in Nat
          /\ m.msubtype \in HRSubtypes
      BY <3>1 DEF HRMsgAEReq
    <3> USE <3>2
    <3>3. \A ok \in BOOLEAN, mi \in Nat :
             [mtype        |-> AppendEntriesResponse,
              msubtype     |-> m.msubtype,
              mterm        |-> m.mterm,
              msuccess     |-> ok,
              mmatchIndex  |-> mi,
              msource      |-> i,
              mdest        |-> m.msource] \in HRMsg
      BY DEF HRMsg, HRMsgAEResp
    <3>4. [mtype        |-> AppendEntriesResponse,
           msubtype     |-> m.msubtype,
           mterm        |-> currentTerm[i],
           msuccess     |-> FALSE,
           mmatchIndex  |-> 0,
           msource      |-> i,
           mdest        |-> m.msource] \in HRMsg
      BY DEF HRTypeOK, HRMsg, HRMsgAEResp
    <3>5. CASE m.mterm < currentTerm[i]
      BY <3>5, <3>4, HRDomReply DEF HRTypeOK, HandleAppendEntriesRequest, Reply, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
    <3>6. CASE m.mterm >= currentTerm[i] /\ ~logOk
      BY <3>6, <3>3, HRDomReply DEF HRTypeOK, HandleAppendEntriesRequest, Reply, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
    <3>7. CASE m.mterm >= currentTerm[i] /\ logOk
      <4>1. /\ log' = [log EXCEPT ![i] = newLog]
            /\ commitIndex' = [commitIndex EXCEPT ![i] = newCommitIdx]
            /\ latestConfig' = [latestConfig EXCEPT ![i] = ConfigAt(newLog, newLatest)]
            /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = newLatest]
            /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                       IF newLatest <= newCommitIdx THEN newLatest
                       ELSE Max(priorConfig, Min(committedConfigIndex[i], newLatest))]
            /\ Reply([mtype        |-> AppendEntriesResponse,
                      msubtype     |-> m.msubtype,
                      mterm        |-> m.mterm,
                      msuccess     |-> TRUE,
                      mmatchIndex  |-> m.mprevLogIndex + Len(m.mentries),
                      msource      |-> i,
                      mdest        |-> m.msource], m)
            /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]
            /\ state' = [state EXCEPT ![i] = Follower]
            /\ votedFor' = IF m.mterm > currentTerm[i]
                           THEN [votedFor EXCEPT ![i] = Nil]
                           ELSE votedFor
            /\ IF m.mterm > currentTerm[i]
               THEN persistedTerm' = [persistedTerm EXCEPT ![i] = m.mterm]
               ELSE UNCHANGED persistedTerm
            /\ UNCHANGED <<leaderVars, candidateVars, leaseVars, diskVars,
                           persistedVoteTerm, persistedVotedFor, pendingVote>>
        BY <3>7 DEF HRTypeOK, HandleAppendEntriesRequest
      <4>2. m.mprevLogIndex <= Len(log[i])
        BY <3>7, HRLogLast DEF LastLogIndex
      <4>3. newLog \in Seq(HREntry)
        BY <4>2, HRMergeType DEF HRTypeOK
      <4> USE <4>3
      <4>4. /\ newLatest \in 0..Len(newLog)
            /\ priorConfig \in 0..Len(newLog)
        BY HRConfigIdx
      <4>5. ConfigAt(newLog, newLatest) \subseteq Server
        <5>1. CASE newLatest = 0
          BY <5>1 DEF ConfigAt
        <5>2. CASE newLatest # 0
          BY <5>2, <4>4, ElementOfSeq DEF ConfigAt, HREntry
        <5> QED BY <5>1, <5>2
      <4>6. newCommitIdx \in Nat
        BY DEF HRTypeOK, Min
      <4> USE <4>6
      <4>7. (IF newLatest <= newCommitIdx THEN newLatest
             ELSE Max(priorConfig, Min(committedConfigIndex[i], newLatest))) \in Nat
        BY <4>4 DEF HRTypeOK, Min, Max
      <4>8. DOMAIN messages' \subseteq HRMsg
        BY <4>1, <3>3, HRDomReply DEF Reply, HRTypeOK
      <4> HIDE DEF newLog, newLatest, priorConfig, newCommitIdx
      <4> QED BY <4>1, <4>5, <4>7, <4>8, <4>4 DEF HRTypeOK, serverVars, logVars, leaderVars, candidateVars,
                             leaseVars, diskVars, configVars, persistVars
    <3> QED BY <3>5, <3>6, <3>7 DEF HRTypeOK
  <2>16. ASSUME NEW m \in DOMAIN messages, HandleReplicateResponse(m.mdest, m) PROVE HRTypeOK'
    BY SMTT("r30"), <2>16, HRMsgTypesDistinct, HRDomDiscard DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleReplicateResponse, Discard, Max, leaderVars, serverVars, logVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>17. ASSUME NEW m \in DOMAIN messages, HandleHeartbeatResponse(m.mdest, m) PROVE HRTypeOK'
    BY SMTT("r30"), <2>17, HRMsgTypesDistinct, HRDomDiscard DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleHeartbeatResponse, Discard, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2>18. ASSUME NEW m \in DOMAIN messages, DropStaleMessage(m) \/ LoseMessage(m) PROVE HRTypeOK'
    BY SMTT("r30"), <2>18, HRDomDiscard DEF HRTypeOK, LoseMessage, DropStaleMessage, Discard, serverVars, logVars, leaderVars, candidateVars, leaseVars, diskVars, configVars, persistVars
  <2> QED BY SMTT("r30"), <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11,
             <2>12, <2>13, <2>14, <2>15, <2>16, <2>17, <2>18 DEF ProtocolNext
<1> QED BY SMTT("r30"), <1>1, <1>2

HRCfgInv ==
  \A i \in Server :
    /\ committedConfigIndex[i] <= latestConfigIndex[i]
    /\ latestConfigIndex[i] <= Len(log[i])
    /\ \A k \in 1..Len(log[i]) :
         (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
            => k = latestConfigIndex[i]

LEMMA HRCfgUnch ==
  ASSUME HRTypeOK, HRCfgInv,
         UNCHANGED <<log, commitIndex, committedConfigIndex, latestConfigIndex>>
  PROVE  HRCfgInv'
BY SMTT("r30") DEF HRCfgInv

LEMMA HRCfgNext ==
  ASSUME HRTypeOK, HRCfgInv, [Next]_vars
  PROVE  HRCfgInv'
<1> USE SMTT("r30")
<1>1. CASE UNCHANGED vars
  BY <1>1, HRCfgUnch DEF vars, protocolVars, serverVars, logVars, leaderVars, candidateVars,
              leaseVars, diskVars, configVars, persistVars, historyVars
<1>2. CASE Next
  <2>1. ProtocolNext
    BY <1>2 DEF Next
  <2>2. ASSUME NEW i \in Server,
               \/ Timeout(i) \/ BecomeLeader(i) \/ CompletePersistVote(i)
               \/ CheckLeaderLease(i) \/ DiskBlock(i) \/ DiskUnblock(i)
        PROVE HRCfgInv'
    BY <2>2, HRCfgUnch DEF Timeout, BecomeLeader, CompletePersistVote, CheckLeaderLease, DiskBlock, DiskUnblock, logVars, configVars
  <2>3. ASSUME NEW i \in Server, Crash(i) PROVE HRCfgInv'
    BY SMTT("r30"), <2>3, HRConfigIdx DEF HRTypeOK, Crash, HRCfgInv, Max
  <2>4. ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE HRCfgInv'
    <3> USE <2>4
    <3> USE SMTT("r30")
    <3> DEFINE Agree(idx) == {i} \cup {s \in Server : matchIndex[i][s] >= idx}
    <3> DEFINE agreeIdxs == {idx \in (commitIndex[i]+1)..LastLogIndex(i) :
                              /\ IsQuorum(Agree(idx) \cap latestConfig[i], latestConfig[i])
                              /\ log[i][idx].term = currentTerm[i]}
    <3> DEFINE newCommitIdx == SetMax(agreeIdxs)
    <3>1. agreeIdxs # {}
      BY DEF AdvanceCommitIndex
    <3>2. agreeIdxs \subseteq Nat /\ LastLogIndex(i) \in Nat /\ \A x \in agreeIdxs : x <= LastLogIndex(i)
      BY HRLogLast DEF HRTypeOK
    <3>3. newCommitIdx \in agreeIdxs
      BY <3>1, <3>2, HRSetMaxProp
    <3>4. newCommitIdx \in Nat /\ newCommitIdx > commitIndex[i]
      BY <3>3, <3>2 DEF HRTypeOK
    <3>5. /\ commitIndex' = [commitIndex EXCEPT ![i] = newCommitIdx]
          /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] =
                           IF latestConfigIndex[i] <= newCommitIdx
                           THEN latestConfigIndex[i] ELSE committedConfigIndex[i]]
          /\ UNCHANGED <<log, latestConfigIndex>>
      BY DEF AdvanceCommitIndex
    <3> HIDE DEF newCommitIdx, agreeIdxs
    <3>6. /\ commitIndex'[i] = newCommitIdx
          /\ committedConfigIndex'[i] = IF latestConfigIndex[i] <= newCommitIdx
                                        THEN latestConfigIndex[i] ELSE committedConfigIndex[i]
          /\ \A j \in Server : j # i => commitIndex'[j] = commitIndex[j]
                                        /\ committedConfigIndex'[j] = committedConfigIndex[j]
      BY <3>5 DEF HRTypeOK
    <3>7. /\ committedConfigIndex'[i] <= latestConfigIndex[i]
          /\ \A k \in 1..Len(log[i]) :
               (log[i][k].type = ConfigEntry /\ k > Max(commitIndex'[i], committedConfigIndex'[i]))
                  => k = latestConfigIndex[i]
      <4>0. /\ commitIndex[i] \in Nat /\ committedConfigIndex[i] \in Nat /\ latestConfigIndex[i] \in Nat
            /\ committedConfigIndex[i] <= latestConfigIndex[i]
            /\ \A k \in 1..Len(log[i]) :
                 (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                    => k = latestConfigIndex[i]
        BY DEF HRCfgInv, HRTypeOK
      <4> USE <4>0
      <4>1. CASE latestConfigIndex[i] <= newCommitIdx
        BY <4>1, <3>6, <3>4 DEF Max
      <4>2. CASE ~(latestConfigIndex[i] <= newCommitIdx)
        BY <4>2, <3>6, <3>4 DEF Max
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>5, <3>6, <3>7 DEF HRCfgInv
  <2>5. ASSUME NEW i \in Server, NEW v \in Values, ClientRequest(i, v) PROVE HRCfgInv'
    <3> USE <2>5
    <3> USE SMTT("r30")
    <3> DEFINE entry == [term |-> currentTerm[i], type |-> ValueEntry, config |-> {}, value |-> v]
    <3>1. entry \in HREntry
      BY DEF HRTypeOK, HREntry
    <3>2. /\ Len(Append(log[i], entry)) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : Append(log[i], entry)[k] = log[i][k]
          /\ Append(log[i], entry)[Len(log[i]) + 1] = entry
      BY <3>1, AppendProperties DEF HRTypeOK
    <3>3. /\ log' = [log EXCEPT ![i] = Append(log[i], entry)]
          /\ UNCHANGED <<commitIndex, committedConfigIndex, latestConfigIndex>>
      BY DEF ClientRequest, configVars
    <3>4. Len(log[i]) \in Nat
      BY DEF HRTypeOK
    <3>5. ValueEntry # ConfigEntry
      BY EntryDomain
    <3>6. /\ log'[i] = Append(log[i], entry)
          /\ \A j \in Server : j # i => log'[j] = log[j]
      BY <3>3 DEF HRTypeOK
    <3> USE <3>6
    <3>7. SUFFICES ASSUME NEW j \in Server
                   PROVE  /\ committedConfigIndex'[j] <= latestConfigIndex'[j]
                          /\ latestConfigIndex'[j] <= Len(log'[j])
                          /\ \A k \in 1..Len(log'[j]) :
                               (log'[j][k].type = ConfigEntry /\ k > Max(commitIndex'[j], committedConfigIndex'[j]))
                                  => k = latestConfigIndex'[j]
      BY DEF HRCfgInv
    <3>8. CASE j # i
      BY <3>8, <3>3 DEF HRCfgInv
    <3>9. CASE j = i
      <4>1. committedConfigIndex[i] <= latestConfigIndex[i] /\ latestConfigIndex[i] <= Len(log[i])
            /\ \A k \in 1..Len(log[i]) :
                  (log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                     => k = latestConfigIndex[i]
        BY DEF HRCfgInv
      <4>2. \A k \in 1..Len(log'[i]) :
               (log'[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                  => k = latestConfigIndex[i]
        <5> TAKE k \in 1..Len(log'[i])
        <5>1. CASE k <= Len(log[i])
          BY <5>1, <4>1, <3>2, <3>4
        <5>2. CASE k = Len(log[i]) + 1
          BY <5>2, <3>2, <3>5
        <5> QED BY <5>1, <5>2, <3>2, <3>4
      <4>3. /\ commitIndex' = commitIndex
            /\ committedConfigIndex' = committedConfigIndex
            /\ latestConfigIndex' = latestConfigIndex
        BY <3>3
      <4>4. Len(log'[i]) = Len(log[i]) + 1
        BY <3>2
      <4>5. latestConfigIndex[i] \in Nat /\ committedConfigIndex[i] \in Nat
        BY DEF HRTypeOK
      <4> QED BY <3>9, <4>1, <4>2, <4>3, <4>4, <4>5, <3>4
    <3> QED BY <3>8, <3>9
  <2>6. ASSUME NEW i \in Server, NEW j \in Server, ReplicateEntries(i, j) \/ SendHeartbeat(i, j)
        PROVE HRCfgInv'
    BY <2>6, HRCfgUnch DEF ReplicateEntries, SendHeartbeat, logVars, configVars
  <2>7. ASSUME NEW i \in Server, NEW s \in Server, ProposeConfigChange(i, s) PROVE HRCfgInv'
    <3> USE <2>7
    <3> USE SMTT("r30")
    <3> DEFINE newConfig == IF s \in latestConfig[i]
                            THEN latestConfig[i] \ {s}
                            ELSE latestConfig[i] \cup {s}
    <3> DEFINE entry == [term |-> currentTerm[i], type |-> ConfigEntry,
                         config |-> newConfig, value |-> Nil]
    <3>1. entry \in HREntry
      BY DEF HRTypeOK, HREntry
    <3>2. /\ Len(Append(log[i], entry)) = Len(log[i]) + 1
          /\ \A k \in 1..Len(log[i]) : Append(log[i], entry)[k] = log[i][k]
          /\ Append(log[i], entry)[Len(log[i]) + 1] = entry
      BY <3>1, AppendProperties DEF HRTypeOK
    <3>3. /\ log' = [log EXCEPT ![i] = Append(log[i], entry)]
          /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = Len(log'[i])]
          /\ UNCHANGED <<commitIndex, committedConfigIndex>>
          /\ committedConfigIndex[i] = latestConfigIndex[i]
      BY DEF ProposeConfigChange
    <3> USE <3>3
    <3>4. Len(log[i]) \in Nat
      BY DEF HRTypeOK
    <3>5. log'[i] = Append(log[i], entry) /\ latestConfigIndex'[i] = Len(log[i]) + 1
      BY <3>2 DEF HRTypeOK
    <3>6. \A k \in 1..Len(log[i]) :
             ~(log[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
      BY DEF HRCfgInv, HRTypeOK, Max
    <3>7. \A j \in Server : j # i => log'[j] = log[j] /\ latestConfigIndex'[j] = latestConfigIndex[j]
      BY DEF HRTypeOK
    <3>8. SUFFICES ASSUME NEW j \in Server
                   PROVE  /\ committedConfigIndex'[j] <= latestConfigIndex'[j]
                          /\ latestConfigIndex'[j] <= Len(log'[j])
                          /\ \A k \in 1..Len(log'[j]) :
                               (log'[j][k].type = ConfigEntry /\ k > Max(commitIndex'[j], committedConfigIndex'[j]))
                                  => k = latestConfigIndex'[j]
      BY DEF HRCfgInv
    <3>9. CASE j # i
      BY <3>9, <3>7 DEF HRCfgInv
    <3>10. CASE j = i
      <4>1. committedConfigIndex[i] <= latestConfigIndex[i] /\ latestConfigIndex[i] <= Len(log[i])
            /\ committedConfigIndex[i] \in Nat /\ latestConfigIndex[i] \in Nat
        BY DEF HRCfgInv, HRTypeOK
      <4>2. \A k \in 1..Len(log'[i]) :
               (log'[i][k].type = ConfigEntry /\ k > Max(commitIndex[i], committedConfigIndex[i]))
                  => k = Len(log[i]) + 1
        <5> TAKE k \in 1..Len(log'[i])
        <5>1. CASE k <= Len(log[i])
          BY <5>1, <3>6, <3>2, <3>5, <3>4
        <5>2. CASE k = Len(log[i]) + 1
          BY <5>2
        <5> QED BY <5>1, <5>2, <3>2, <3>5, <3>4
      <4> QED BY <3>10, <4>1, <4>2, <3>2, <3>5, <3>4
    <3> QED BY <3>9, <3>10
  <2>8. ASSUME NEW m \in DOMAIN messages, HandleAppendEntriesRequest(m.mdest, m) PROVE HRCfgInv'
    <3> USE <2>8
    <3> USE SMTT("r30")
    <3> DEFINE i == m.mdest
    <3> DEFINE logOk == \/ m.mprevLogIndex = 0
                        \/ /\ m.mprevLogIndex > 0
                           /\ m.mprevLogIndex <= LastLogIndex(i)
                           /\ LogTerm(i, m.mprevLogIndex) = m.mprevLogTerm
    <3> DEFINE newLog == MergeEntries(log[i], m.mprevLogIndex, m.mentries)
    <3> DEFINE newLastIdx == Len(newLog)
    <3> DEFINE newLatest == LastConfigIndex(newLog)
    <3> DEFINE priorConfig == PreviousConfigIndex(newLog)
    <3> DEFINE newCommitIdx == IF m.mcommitIndex > commitIndex[i]
                               THEN Min(m.mcommitIndex, newLastIdx)
                               ELSE commitIndex[i]
    <3> DEFINE newCCI == IF newLatest <= newCommitIdx THEN newLatest
                         ELSE Max(priorConfig, Min(committedConfigIndex[i], newLatest))
    <3>1. m \in HRMsgAEReq
      BY HRMsgTypesDistinct DEF HRTypeOK, HRMsg, HRMsgRVReq, HRMsgRVResp, HRMsgAEReq, HRMsgAEResp, HandleAppendEntriesRequest
    <3>2. /\ i \in Server /\ m.msource \in Server /\ m.mterm \in Nat
          /\ m.mprevLogIndex \in Nat /\ m.mentries \in Seq(HREntry) /\ m.mcommitIndex \in Nat
      BY <3>1 DEF HRMsgAEReq
    <3> USE <3>2
    <3>3. CASE ~(m.mterm >= currentTerm[i] /\ logOk)
      BY <3>3, HRCfgUnch DEF HandleAppendEntriesRequest, logVars, configVars, serverVars, persistVars
    <3>4. CASE m.mterm >= currentTerm[i] /\ logOk
      <4>1. /\ log' = [log EXCEPT ![i] = newLog]
            /\ commitIndex' = [commitIndex EXCEPT ![i] = newCommitIdx]
            /\ latestConfigIndex' = [latestConfigIndex EXCEPT ![i] = newLatest]
            /\ committedConfigIndex' = [committedConfigIndex EXCEPT ![i] = newCCI]
        BY <3>4 DEF HandleAppendEntriesRequest, HRTypeOK
      <4>2. m.mprevLogIndex <= Len(log[i])
        BY <3>4, HRLogLast DEF LastLogIndex
      <4>3. newLog \in Seq(HREntry)
        BY <4>2, HRMergeType DEF HRTypeOK
      <4>4. /\ newLatest \in 0..Len(newLog)
            /\ priorConfig \in 0..Len(newLog)
            /\ priorConfig <= newLatest
            /\ \A k \in 1..Len(newLog) : newLog[k].type = ConfigEntry => k <= newLatest
            /\ \A k \in 1..Len(newLog) : (newLog[k].type = ConfigEntry /\ k # newLatest)
                                           => k <= priorConfig
        BY <4>3, HRConfigIdx
      <4>5. newCommitIdx \in Nat
        BY <4>3 DEF HRTypeOK, Min
      <4> HIDE DEF newLog, newLatest, priorConfig, newCommitIdx
      <4>6. /\ newCCI \in Nat
            /\ newCCI <= newLatest
            /\ newLatest <= Len(newLog)
            /\ \A k \in 1..Len(newLog) :
                  (newLog[k].type = ConfigEntry /\ k > Max(newCommitIdx, newCCI)) => k = newLatest
        <5>1. CASE newLatest <= newCommitIdx
          BY <5>1, <4>4, <4>5 DEF Max
        <5>2. CASE ~(newLatest <= newCommitIdx)
          BY <5>2, <4>4, <4>5 DEF Max, Min, HRTypeOK
        <5> QED BY <5>1, <5>2
      <4>7. \A j \in Server : j # i =>
               /\ log'[j] = log[j]
               /\ commitIndex'[j] = commitIndex[j]
               /\ latestConfigIndex'[j] = latestConfigIndex[j]
               /\ committedConfigIndex'[j] = committedConfigIndex[j]
        BY <4>1 DEF HRTypeOK
      <4>8. /\ log'[i] = newLog
            /\ commitIndex'[i] = newCommitIdx
            /\ latestConfigIndex'[i] = newLatest
            /\ committedConfigIndex'[i] = newCCI
        BY <4>1 DEF HRTypeOK
      <4> HIDE DEF newCCI
      <4> QED BY <4>6, <4>7, <4>8 DEF HRCfgInv
    <3> QED BY <3>3, <3>4
  <2>9. ASSUME NEW m \in DOMAIN messages,
               \/ HandleRequestVoteRequest(m.mdest, m)
               \/ HandleRequestVoteResponse(m.mdest, m)
               \/ HandleReplicateResponse(m.mdest, m)
               \/ HandleHeartbeatResponse(m.mdest, m)
               \/ DropStaleMessage(m)
               \/ LoseMessage(m)
        PROVE HRCfgInv'
    BY <2>9, HRCfgUnch DEF HandleRequestVoteRequest, HandleRequestVoteResponse, HandleReplicateResponse, HandleHeartbeatResponse, DropStaleMessage, LoseMessage, logVars, configVars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF ProtocolNext
<1> QED BY <1>1, <1>2

LEMMA HRPreIsPrefix ==
  ASSUME NEW x \in Seq(HREntry), NEW y \in Seq(HREntry), HRPre(x, y)
  PROVE  IsPrefix(x, y)
<1>1. Len(x) \in Nat /\ Len(y) \in Nat /\ Len(x) <= Len(y)
  BY LenProperties DEF HRPre
<1> USE <1>1
<1>2. /\ SubSeq(y, 1, Len(x)) \in Seq(HREntry) /\ Len(SubSeq(y, 1, Len(x))) = Len(x)
      /\ \A j \in 1..Len(x) : SubSeq(y, 1, Len(x))[j] = y[j]
  BY HRSubPre
<1> USE <1>2
<1>3. \A j \in 1..Len(x) : x[j] = SubSeq(y, 1, Len(x))[j]
  BY DEF HRPre
<1>4. Len(x) = Len(SubSeq(y, 1, Len(x)))
  OBVIOUS
<1>5. x = SubSeq(y, 1, Len(x))
  BY <1>3, <1>4, SeqEqual
<1> QED BY <1>5 DEF IsPrefix

LEMMA HRSMSSafe ==
  ASSUME HRTypeOK, HRInv
  PROVE  StateMachineSafety
<1> SUFFICES ASSUME NEW a \in commitHistory, NEW b \in commitHistory
             PROVE  IsPrefix(a.entries, b.entries) \/ IsPrefix(b.entries, a.entries)
  BY DEF StateMachineSafety
<1>1. PICK a0 \in HRACH : a0.term <= a.term /\ a0.entries = a.entries
  BY DEF HRInv, HRInvCRec
<1> USE <1>1
<1>2. PICK b0 \in HRACH : b0.term <= b.term /\ b0.entries = b.entries
  BY DEF HRInv, HRInvCRec
<1> USE <1>2
<1>3. /\ a.entries \in Seq(HREntry) /\ b.entries \in Seq(HREntry)
      /\ Len(a.entries) \in Nat /\ Len(b.entries) \in Nat
  BY HRHistType, LenProperties DEF HRInv
<1>4. CASE Len(a.entries) <= Len(b.entries)
  BY <1>4, HRAnchChain, <1>3, HRPreIsPrefix DEF HRInv
<1>5. CASE ~(Len(a.entries) <= Len(b.entries))
  <2>0. Len(b0.entries) <= Len(a0.entries)
    BY SMTT("r30"), <1>5, <1>3
  <2>1. HRPre(b0.entries, a0.entries)
    BY <2>0, HRAnchChain DEF HRInv
  <2>2. HRPre(b.entries, a.entries)
    BY <2>1
  <2> QED BY <2>2, <1>3, HRPreIsPrefix
<1> QED BY <1>4, <1>5

LEMMA HRInvInit ==
  ASSUME Init
  PROVE  HRInv
<1> USE SMTT("r30")
<1>0. /\ DOMAIN messages = {}
      /\ electionHistory = {} /\ commitHistory = {}
      /\ \A s \in Server : /\ currentTerm[s] = 0 /\ votedFor[s] = Nil /\ log[s] = <<>>
                           /\ state[s] = Follower /\ commitIndex[s] = 0
                           /\ latestConfig[s] = Server /\ latestConfigIndex[s] = 0
                           /\ persistedTerm[s] = 0 /\ persistedVoteTerm[s] = 0
                           /\ persistedVotedFor[s] = Nil /\ pendingVote[s] = Nil
  BY DEF Init, ProtocolInit, EmptyBag, SetToBag
<1> USE <1>0
<1>1. HRAE = {} /\ HRACH = {} /\ \A n, x : ~HRInPE(n, x)
  BY DEF HRAE, HRACH, HRInPE, HRLogs
<1> USE <1>1
<1>2. \A v, c \in Server, T \in Nat : ~HRVF(v, T, c) /\ ~HRVFSent(v, T, c)
  BY HRRolesDistinct DEF HRVF, HRVFSent
<1>3. HRCfgOf(<<>>) = Server /\ LastConfigIndex(<<>>) = 0
  BY DEF LastConfigIndex, ConfigIndices, HRCfgOf, ConfigAt
<1>4. HRInvHist /\ HRInvTerm /\ HRInvMsgTerm /\ HRInvVote /\ HRInvElectQ /\ HRInvElectU
  BY <1>2, HRRolesDistinct DEF HRInvHist, HRInvTerm, HRTermOK, HRInvMsgTerm, HRInvVote, HRInvElectQ, HRInvElectU
<1>5. HRInvLeader /\ HRInvEP /\ HRInvMsgOK /\ HRInvTU /\ HRInvLRef /\ HRInvTermBnd
  BY HRRolesDistinct DEF HRInvLeader, HRInvEP, HRInvMsgOK, HRInvTU, HRInvLRef, HRInvTermBnd, HRLogs
<1>6. HRInvCI /\ HRInvCRec /\ HRInvLC /\ HRInvCEP /\ HRInvHolder /\ HRInvAck
  BY HRRolesDistinct DEF HRInvCI, HRInvCRec, HRInvLC, HRInvCEP, HRInvHolder, HRInvAck, HRTermEntry
<1>7. HRInvCfgS /\ HRInvCfgE /\ HRInvCfgL
  BY <1>3, HRRolesDistinct DEF HRInvCfgS, HRInvCfgE, HRInvCfgL
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF HRInv

LEMMA HRLMSafe ==
  ASSUME HRTypeOK, HRInv
  PROVE  LogMatching
<1> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW k \in 1..Min(Len(log[a]), Len(log[b])),
                    log[a][k].term = log[b][k].term
             PROVE  SubSeq(log[a], 1, k) = SubSeq(log[b], 1, k)
  BY DEF LogMatching
<1>1. log[a] \in Seq(HREntry) /\ log[b] \in Seq(HREntry) /\ log[a] \in HRLogs /\ log[b] \in HRLogs
  BY DEF HRTypeOK, HRLogs
<1> USE <1>1
<1>2. Len(log[a]) \in Nat /\ Len(log[b]) \in Nat
  BY LenProperties
<1>3. k \in Nat /\ 1 <= k /\ k <= Len(log[a]) /\ k <= Len(log[b])
  BY SMTT("r30"), <1>2 DEF Min
<1> USE <1>3
<1>4. \A j \in 1..k : log[a][j] = log[b][j]
  BY HRLM DEF HRInv
<1>5. /\ SubSeq(log[a], 1, k) \in Seq(HREntry) /\ Len(SubSeq(log[a], 1, k)) = k
      /\ \A j \in 1..k : SubSeq(log[a], 1, k)[j] = log[a][j]
  BY HRSubPre
<1> USE <1>5
<1>6. /\ SubSeq(log[b], 1, k) \in Seq(HREntry) /\ Len(SubSeq(log[b], 1, k)) = k
      /\ \A j \in 1..k : SubSeq(log[b], 1, k)[j] = log[b][j]
  BY HRSubPre
<1> USE <1>6
<1>7. /\ Len(SubSeq(log[a], 1, k)) = Len(SubSeq(log[b], 1, k))
      /\ \A j \in 1..Len(SubSeq(log[a], 1, k)) : SubSeq(log[a], 1, k)[j] = SubSeq(log[b], 1, k)[j]
  BY <1>4
<1> QED BY <1>7, SeqEqual

LEMMA HRLCSafe ==
  ASSUME HRTypeOK, HRInv
  PROVE  LeaderCompleteness
<1> USE SMTT("r30")
<1> SUFFICES ASSUME NEW c \in commitHistory, NEW e \in electionHistory, NEW k \in 1..Len(c.entries),
                    c.term < e.term
             PROVE  k <= Len(e.entries) /\ e.entries[k] = c.entries[k]
  BY DEF LeaderCompleteness
<1>1. PICK a \in HRACH : a.term <= c.term /\ a.entries = c.entries
  BY DEF HRInv, HRInvCRec
<1> USE <1>1
<1>2. /\ a.term \in Nat /\ c.term \in Nat /\ e.term \in Nat
      /\ c.entries \in Seq(HREntry) /\ e.entries \in Seq(HREntry)
  BY HRHistType DEF HRInv
<1> USE <1>2
<1>3. Len(e.entries) \in Nat /\ Len(c.entries) \in Nat
  BY LenProperties
<1>4. a.term < e.term
  OBVIOUS
<1>5. HRPre(a.entries, e.entries)
  BY <1>4 DEF HRInv, HRInvLC
<1>6. HRPre(c.entries, e.entries)
  BY <1>5
<1> QED BY <1>3, <1>6 DEF HRPre

LEMMA HRTypeInit ==
  ASSUME Init
  PROVE  HRTypeOK
<1> USE SMTT("r30")
<1>1. DOMAIN messages = {}
  BY DEF Init, ProtocolInit, EmptyBag, SetToBag
<1> QED BY <1>1, EmptySeq DEF Init, ProtocolInit, HRTypeOK

LEMMA HRInvInvariant == Spec => [](HRTypeOK /\ HRInv)
<1>1. Init => HRTypeOK /\ HRInv
  BY HRTypeInit, HRInvInit
<1>2. HRTypeOK /\ HRInv /\ [Next]_vars => HRTypeOK' /\ HRInv'
  <2> SUFFICES ASSUME HRTypeOK, HRInv, [Next]_vars PROVE HRTypeOK' /\ HRInv'
    OBVIOUS
  <2>1. HRTypeOK'
    BY HRTypeNext
  <2> USE <2>1
  <2>2. HRInv'
    BY HRInvNext
  <2> QED BY <2>2
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA HRCfgInit ==
  ASSUME Init
  PROVE  HRCfgInv
BY SMTT("r30") DEF Init, ProtocolInit, HRCfgInv

LEMMA HRCfgInvariant == Spec => [](HRTypeOK /\ HRCfgInv)
<1>1. Init => HRTypeOK /\ HRCfgInv
  BY SMTT("r30"), HRTypeInit, HRCfgInit
<1>2. HRTypeOK /\ HRCfgInv /\ [Next]_vars => HRTypeOK' /\ HRCfgInv'
  BY SMTT("r30"), HRTypeNext, HRCfgNext
<1> QED BY <1>1, <1>2, PTL DEF Spec

LEMMA HRCfgSafe ==
  ASSUME HRTypeOK, HRCfgInv
  PROVE  ConfigurationSafety
<1> USE SMTT("r30")
<1> SUFFICES ASSUME NEW s \in Server, state[s] = Leader
             PROVE  Cardinality({k \in (Max(commitIndex[s], committedConfigIndex[s])+1)..Len(log[s]) :
                                   log[s][k].type = ConfigEntry}) <= 1
  BY DEF ConfigurationSafety
<1> DEFINE S == {k \in (Max(commitIndex[s], committedConfigIndex[s])+1)..Len(log[s]) :
                   log[s][k].type = ConfigEntry}
<1>1. S \subseteq {latestConfigIndex[s]}
  BY DEF HRCfgInv, HRTypeOK, Max
<1>2. IsFiniteSet({latestConfigIndex[s]}) /\ Cardinality({latestConfigIndex[s]}) = 1
  BY FS_Singleton
<1> HIDE DEF S
<1>3. IsFiniteSet(S) /\ Cardinality(S) <= 1
  BY <1>1, <1>2, FS_Subset
<1> QED BY <1>3 DEF S

\* ================================================================
\* Main inductive invariant
\* ================================================================

LEMMA HRCEPSafe ==
  ASSUME HRTypeOK, HRInv
  PROVE  CommittedEntriesPreserved
<1> SUFFICES ASSUME NEW c \in commitHistory PROVE IsPrefix(c.entries, log[c.server])
  BY DEF CommittedEntriesPreserved
<1>1. c.entries \in Seq(HREntry) /\ c.server \in Server
  BY HRHistType DEF HRInv
<1> USE <1>1
<1>2. log[c.server] \in Seq(HREntry)
  BY DEF HRTypeOK
<1>3. HRPre(c.entries, log[c.server])
  BY DEF HRInv, HRInvCEP
<1> QED BY <1>2, <1>3, HRPreIsPrefix

LEMMA HRESSafe ==
  ASSUME HRTypeOK, HRInv
  PROVE  ElectionSafety
BY DEF HRInv, HRInvElectU, ElectionSafety

\* END AGENT HELPERS

THEOREM LeaderCompletenessCorrect == Spec => []LeaderCompleteness
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla
<1>1. HRTypeOK /\ HRInv => LeaderCompleteness
  BY HRLCSafe
<1> QED BY <1>1, HRInvInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LeaderCompletenessCorrect.tla

THEOREM StateMachineSafetyCorrect == Spec => []StateMachineSafety
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla
<1>1. HRTypeOK /\ HRInv => StateMachineSafety
  BY HRSMSSafe
<1> QED BY <1>1, HRInvInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_StateMachineSafetyCorrect.tla

THEOREM CommittedEntriesPreservedCorrect == Spec => []CommittedEntriesPreserved
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla
<1>1. HRTypeOK /\ HRInv => CommittedEntriesPreserved
  BY HRCEPSafe
<1> QED BY <1>1, HRInvInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_CommittedEntriesPreservedCorrect.tla

THEOREM LogMatchingCorrect == Spec => []LogMatching
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla
<1>1. HRTypeOK /\ HRInv => LogMatching
  BY HRLMSafe
<1> QED BY <1>1, HRInvInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_LogMatchingCorrect.tla

THEOREM ElectionSafetyCorrect == Spec => []ElectionSafety
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla
<1>1. HRTypeOK /\ HRInv => ElectionSafety
  BY HRESSafe
<1> QED BY <1>1, HRInvInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ElectionSafetyCorrect.tla

THEOREM ConfigurationSafetyCorrect == Spec => []ConfigurationSafety
\* BEGIN AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
<1>1. HRTypeOK /\ HRCfgInv => ConfigurationSafety
  BY SMTT("r30"), HRCfgSafe
<1> QED BY <1>1, HRCfgInvariant, PTL
\* END AGENT PROOF HashicorpRaft/HashicorpRaft_ConfigurationSafetyCorrect.tla
====
