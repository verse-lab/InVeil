---- MODULE Sailfish ----
EXTENDS SailfishDefs

\* BEGIN AGENT HELPERS
LOCAL SFTL == INSTANCE TLAPS
LOCAL SFFS == INSTANCE FiniteSetTheorems

LEMMA SfFinBridge == \A S : SFFS!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF SFFS!IsFiniteSet, IsFiniteSet

SfChildSet(D, t) == {c \in Vertices(D) : \E v \in t : <<v, c>> \in Edges(D)}
SfReach(D, s) == {x \in Vertices(D) : \A T \in SUBSET Vertices(D) :
                      (SfChildSet(D, s) \subseteq T /\ SfChildSet(D, T) \subseteq T) => x \in T}

LEMMA SfReachSub == \A D, s : SfReach(D, s) \subseteq Vertices(D)
  BY DEF SfReach

LEMMA SfChildSub == \A D, s : SfChildSet(D, s) \subseteq Vertices(D)
  BY DEF SfChildSet

LEMMA SfChildMono == \A D, s, t : s \subseteq t => SfChildSet(D, s) \subseteq SfChildSet(D, t)
  BY DEF SfChildSet

LEMMA SfChildInReach == \A D, s : SfChildSet(D, s) \subseteq SfReach(D, s)
  BY DEF SfReach, SfChildSet

LEMMA SfReachMin == ASSUME NEW D, NEW s, NEW T \in SUBSET Vertices(D),
                            SfChildSet(D, s) \subseteq T, SfChildSet(D, T) \subseteq T
                     PROVE SfReach(D, s) \subseteq T
  BY DEF SfReach

LEMMA SfReachClosed == \A D, s : SfChildSet(D, SfReach(D, s)) \subseteq SfReach(D, s)
<1> SUFFICES ASSUME NEW D, NEW s, NEW y \in SfChildSet(D, SfReach(D, s))
             PROVE y \in SfReach(D, s)
  OBVIOUS
<1>1. PICK u \in SfReach(D, s) : <<u, y>> \in Edges(D)
  BY DEF SfChildSet
<1>2. y \in Vertices(D)
  BY DEF SfChildSet
<1>3. ASSUME NEW T \in SUBSET Vertices(D), SfChildSet(D, s) \subseteq T, SfChildSet(D, T) \subseteq T
      PROVE y \in T
  <2>1. u \in T BY <1>1, <1>3 DEF SfReach
  <2>2. y \in SfChildSet(D, T) BY <2>1, <1>1, <1>2 DEF SfChildSet
  <2> QED BY <2>2, <1>3
<1> QED BY <1>2, <1>3 DEF SfReach

LEMMA SfReachTrans == ASSUME NEW D, NEW s, NEW c \in SfReach(D, s)
                       PROVE SfReach(D, {c}) \subseteq SfReach(D, s)
<1>1. SfChildSet(D, {c}) \subseteq SfChildSet(D, SfReach(D, s))
  BY SfChildMono
<1>2. SfChildSet(D, SfReach(D, s)) \subseteq SfReach(D, s)
  BY SfReachClosed
<1> QED BY <1>1, <1>2, SfReachMin, SfReachSub

LEMMA SfReachEmpty == \A D : SfReach(D, {}) = {}
<1> SUFFICES ASSUME NEW D PROVE SfReach(D, {}) = {}
  OBVIOUS
<1>1. SfChildSet(D, {}) = {} BY DEF SfChildSet
<1>2. SfReach(D, {}) \subseteq {} BY <1>1, SfReachMin
<1> QED BY <1>2

LEMMA SfReachUnfold == \A D, s : SfReach(D, s) = SfChildSet(D, s) \cup SfReach(D, SfChildSet(D, s))
<1> SUFFICES ASSUME NEW D, NEW s PROVE SfReach(D, s) = SfChildSet(D, s) \cup SfReach(D, SfChildSet(D, s))
  OBVIOUS
<1> DEFINE C == SfChildSet(D, s)
<1>1. C \subseteq SfReach(D, s) BY SfChildInReach
<1>2. SfReach(D, C) \subseteq SfReach(D, s)
  <2>1. SfChildSet(D, C) \subseteq SfChildSet(D, SfReach(D, s)) BY <1>1, SfChildMono
  <2>2. SfChildSet(D, C) \subseteq SfReach(D, s) BY <2>1, SfReachClosed
  <2> QED BY <2>2, SfReachClosed, SfReachMin, SfReachSub
<1>3. SfReach(D, s) \subseteq C \cup SfReach(D, C)
  <2> DEFINE T0 == C \cup SfReach(D, C)
  <2>1. T0 \subseteq Vertices(D) BY SfChildSub, SfReachSub
  <2>2. SfChildSet(D, T0) \subseteq T0
    <3> SUFFICES ASSUME NEW y \in SfChildSet(D, T0) PROVE y \in T0
      OBVIOUS
    <3>1. PICK u \in T0 : <<u, y>> \in Edges(D) /\ y \in Vertices(D) BY DEF SfChildSet
    <3>2. CASE u \in C
      <4>1. y \in SfChildSet(D, C) BY <3>1, <3>2 DEF SfChildSet
      <4> QED BY <4>1, SfChildInReach
    <3>3. CASE u \in SfReach(D, C)
      <4>1. y \in SfChildSet(D, SfReach(D, C)) BY <3>1, <3>3 DEF SfChildSet
      <4> QED BY <4>1, SfReachClosed
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2, SfReachMin
<1> QED BY <1>1, <1>2, <1>3

SfWF(D) ==
  /\ Genesis \in Vertices(D)
  /\ IsFiniteSet(Vertices(D))
  /\ \A v \in Vertices(D) : Round(v) \in Nat
  /\ \A e \in Edges(D) : /\ e = <<e[1], e[2]>>
                         /\ e[1] \in Vertices(D)
                         /\ e[2] \in Vertices(D)
                         /\ Round(e[2]) < Round(e[1])
  /\ \A v \in Vertices(D) \ {Genesis} : \E c \in Vertices(D) : <<v, c>> \in Edges(D)

SfExt(D, D2) ==
  /\ Vertices(D) \subseteq Vertices(D2)
  /\ Edges(D) \subseteq Edges(D2)
  /\ \A e \in Edges(D2) : e[1] \in Vertices(D) => e \in Edges(D)

LEMMA SfWFEdge == ASSUME NEW D, SfWF(D), NEW u, NEW c, <<u, c>> \in Edges(D)
                  PROVE u \in Vertices(D) /\ c \in Vertices(D) /\ Round(c) < Round(u)
  BY DEF SfWF

LEMMA SfRoundInd ==
  ASSUME NEW Vset, NEW Good, \A v \in Vset : Round(v) \in Nat,
         \A v \in Vset : (\A u \in Vset : Round(u) < Round(v) => u \in Good) => v \in Good
  PROVE Vset \subseteq Good
<1> DEFINE Q(k) == \A v \in Vset : Round(v) < k => v \in Good
<1>1. Q(0)
  BY SFTL!SMTT("r10")
<1>2. ASSUME NEW k \in Nat, Q(k) PROVE Q(k+1)
  <2> SUFFICES ASSUME NEW v \in Vset, Round(v) < k+1 PROVE v \in Good
    OBVIOUS
  <2>1. \A u \in Vset : Round(u) < Round(v) => Round(u) < k
    BY SFTL!SMTT("r10")
  <2> QED BY <2>1, <1>2
<1> HIDE DEF Q
<1>3. \A k \in Nat : Q(k) BY <1>1, <1>2, SFFS!NatInduction
<1>4. ASSUME NEW v \in Vset PROVE v \in Good
  <2>1. Round(v) + 1 \in Nat /\ Round(v) < Round(v) + 1 BY SFTL!SMTT("r10")
  <2> QED BY <2>1, <1>3 DEF Q
<1> QED BY <1>4

SfDescBody(D, f, t) == IF t = {} THEN {} ELSE SfChildSet(D, t) \cup f[SfChildSet(D, t)]
SfDescFcn(D, s) == CHOOSE f : f = [t \in SUBSET (Vertices(D) \cup s) |-> SfDescBody(D, f, t)]

LEMMA SfDescendantsDef == \A D, s : Descendants(D, s) = SfDescFcn(D, s)[s]
  BY DEF Descendants, SfDescFcn, SfDescBody, SfChildSet

LEMMA SfDescEq == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D)
                  PROVE Descendants(D, {v}) = SfReach(D, {v})
<1> DEFINE Dom == SUBSET (Vertices(D) \cup {v})
<1> DEFINE f == SfDescFcn(D, {v})
<1>0. Dom = SUBSET Vertices(D) OBVIOUS
<1>1. \E g : g = [t \in Dom |-> SfDescBody(D, g, t)]
  <2> DEFINE g == [t \in Dom |-> SfReach(D, t)]
  <2>1. ASSUME NEW t \in Dom PROVE g[t] = SfDescBody(D, g, t)
    <3>1. CASE t = {} BY <3>1, SfReachEmpty DEF SfDescBody
    <3>2. CASE t # {}
      <4>1. SfChildSet(D, t) \in Dom BY SfChildSub
      <4>2. g[SfChildSet(D, t)] = SfReach(D, SfChildSet(D, t)) BY <4>1
      <4>3. g[t] = SfReach(D, t) OBVIOUS
      <4> QED BY <4>2, <4>3, <3>2, SfReachUnfold DEF SfDescBody
    <3> QED BY <3>1, <3>2
  <2>2. g = [t \in Dom |-> SfDescBody(D, g, t)] BY <2>1
  <2> QED BY <2>2
<1>2. f = [t \in Dom |-> SfDescBody(D, f, t)]
  BY <1>1 DEF SfDescFcn
<1> DEFINE P(k) == \A t \in SUBSET Vertices(D) : (\A u \in t : Round(u) < k) => f[t] = SfReach(D, t)
<1>3. f[{}] = {}
  BY <1>2, <1>0 DEF SfDescBody
<1>4. P(0)
  <2> SUFFICES ASSUME NEW t \in SUBSET Vertices(D), \A u \in t : Round(u) < 0 PROVE f[t] = SfReach(D, t)
    OBVIOUS
  <2>1. t = {} BY DEF SfWF
  <2> QED BY <2>1, <1>3, SfReachEmpty
<1>5. ASSUME NEW k \in Nat, P(k) PROVE P(k+1)
  <2> SUFFICES ASSUME NEW t \in SUBSET Vertices(D), \A u \in t : Round(u) < k+1 PROVE f[t] = SfReach(D, t)
    OBVIOUS
  <2>1. CASE t = {} BY <2>1, <1>3, SfReachEmpty
  <2>2. CASE t # {}
    <3> DEFINE C == SfChildSet(D, t)
    <3>1. C \subseteq Vertices(D) BY SfChildSub
    <3>2. \A c \in C : Round(c) < k
      <4> SUFFICES ASSUME NEW c \in C PROVE Round(c) < k OBVIOUS
      <4>1. PICK u \in t : <<u, c>> \in Edges(D) BY DEF SfChildSet
      <4>2. Round(c) < Round(u) /\ Round(u) \in Nat /\ Round(c) \in Nat BY <4>1, SfWFEdge DEF SfWF
      <4>3. Round(u) < k+1 BY <4>1
      <4> QED BY <4>2, <4>3, SFTL!SMTT("r10")
    <3>3. f[C] = SfReach(D, C) BY <3>1, <3>2, <1>5
    <3>4. f[t] = C \cup f[C] BY <1>2, <2>2 DEF SfDescBody
    <3> QED BY <3>3, <3>4, SfReachUnfold
  <2> QED BY <2>1, <2>2
<1> HIDE DEF P, f
<1>6. \A k \in Nat : P(k) BY <1>4, <1>5, SFFS!NatInduction
<1>7. Round(v) + 1 \in Nat BY DEF SfWF
<1>8. P(Round(v) + 1) BY <1>6, <1>7
<1>9. \A u \in {v} : Round(u) < Round(v) + 1 BY DEF SfWF
<1> QED BY <1>8, <1>9, SfDescendantsDef DEF P, f

LEMMA SfReachRound == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D)
                      PROVE \A u \in SfReach(D, {v}) : Round(u) < Round(v)
<1> DEFINE T == {x \in Vertices(D) : Round(x) < Round(v)}
<1>1. SfChildSet(D, {v}) \subseteq T
  BY SfWFEdge DEF SfChildSet
<1>2. SfChildSet(D, T) \subseteq T
  <2> SUFFICES ASSUME NEW y \in SfChildSet(D, T) PROVE y \in T OBVIOUS
  <2>1. PICK u \in T : <<u, y>> \in Edges(D) BY DEF SfChildSet
  <2>2. Round(y) < Round(u) /\ y \in Vertices(D) BY <2>1, SfWFEdge
  <2>3. Round(y) \in Nat /\ Round(u) \in Nat /\ Round(v) \in Nat BY <2>1, <2>2 DEF SfWF
  <2> QED BY <2>1, <2>2, <2>3, SFTL!SMTT("r10")
<1> QED BY <1>1, <1>2, SfReachMin

LEMMA SfGenesisReach == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) \ {Genesis}
                        PROVE Genesis \in SfReach(D, {v})
<1> DEFINE Good == {w \in Vertices(D) : w # Genesis => Genesis \in SfReach(D, {w})}
<1>1. \A w \in Vertices(D) : (\A u \in Vertices(D) : Round(u) < Round(w) => u \in Good) => w \in Good
  <2> SUFFICES ASSUME NEW w \in Vertices(D), \A u \in Vertices(D) : Round(u) < Round(w) => u \in Good,
                      w # Genesis
               PROVE Genesis \in SfReach(D, {w})
    OBVIOUS
  <2>1. PICK c \in Vertices(D) : <<w, c>> \in Edges(D) BY DEF SfWF
  <2>2. c \in SfReach(D, {w}) BY <2>1, SfChildInReach DEF SfChildSet
  <2>3. CASE c = Genesis BY <2>2, <2>3
  <2>4. CASE c # Genesis
    <3>1. Round(c) < Round(w) BY <2>1, SfWFEdge
    <3>2. Genesis \in SfReach(D, {c}) BY <3>1, <2>4
    <3> QED BY <3>2, <2>2, SfReachTrans
  <2> QED BY <2>3, <2>4
<1>0. \A w \in Vertices(D) : Round(w) \in Nat BY DEF SfWF
<1>2. Vertices(D) \subseteq Good BY <1>0, <1>1, SfRoundInd
<1> QED BY <1>2

LEMMA SfChildExt == ASSUME NEW D, NEW D2, SfWF(D), SfWF(D2), SfExt(D, D2), NEW t \in SUBSET Vertices(D)
                    PROVE SfChildSet(D2, t) = SfChildSet(D, t)
<1>1. SfChildSet(D2, t) \subseteq SfChildSet(D, t)
  <2> SUFFICES ASSUME NEW c \in SfChildSet(D2, t) PROVE c \in SfChildSet(D, t) OBVIOUS
  <2>1. PICK u \in t : <<u, c>> \in Edges(D2) BY DEF SfChildSet
  <2>2. <<u, c>> \in Edges(D) BY <2>1 DEF SfExt
  <2>3. c \in Vertices(D) BY <2>2, SfWFEdge
  <2> QED BY <2>1, <2>2, <2>3 DEF SfChildSet
<1>2. SfChildSet(D, t) \subseteq SfChildSet(D2, t)
  BY DEF SfChildSet, SfExt
<1> QED BY <1>1, <1>2

LEMMA SfReachExt == ASSUME NEW D, NEW D2, SfWF(D), SfWF(D2), SfExt(D, D2), NEW s \in SUBSET Vertices(D)
                    PROVE SfReach(D2, s) = SfReach(D, s)
<1>1. SfReach(D2, s) \subseteq SfReach(D, s)
  <2>1. SfReach(D, s) \subseteq Vertices(D2) BY SfReachSub DEF SfExt
  <2>2. SfChildSet(D2, s) \subseteq SfReach(D, s) BY SfChildExt, SfChildInReach
  <2>3. SfChildSet(D2, SfReach(D, s)) \subseteq SfReach(D, s) BY SfChildExt, SfReachClosed, SfReachSub
  <2> QED BY <2>1, <2>2, <2>3, SfReachMin
<1>2. SfReach(D, s) \subseteq SfReach(D2, s)
  <2> DEFINE T == SfReach(D2, s) \cap Vertices(D)
  <2>1. SfChildSet(D, s) \subseteq T
    <3>1. SfChildSet(D, s) \subseteq SfReach(D2, s) BY SfChildExt, SfChildInReach
    <3> QED BY <3>1, SfChildSub
  <2>2. SfChildSet(D, T) \subseteq T
    <3>1. SfChildSet(D, T) = SfChildSet(D2, T) BY SfChildExt
    <3>2. SfChildSet(D2, T) \subseteq SfChildSet(D2, SfReach(D2, s)) BY SfChildMono
    <3>3. SfChildSet(D2, SfReach(D2, s)) \subseteq SfReach(D2, s) BY SfReachClosed
    <3> QED BY <3>1, <3>2, <3>3, SfChildSub
  <2> QED BY <2>1, <2>2, SfReachMin
<1> QED BY <1>1, <1>2

LEMMA SfCardBridge == \A S : SFFS!Cardinality(S) = Cardinality(S)
  BY DEF SFFS!Cardinality, Cardinality

LEMMA SfFinSubset == ASSUME NEW S, IsFiniteSet(S), NEW T \in SUBSET S PROVE IsFiniteSet(T)
  BY SFFS!FS_Subset, SfFinBridge

LEMMA SfFinAdd == ASSUME NEW S, IsFiniteSet(S), NEW x PROVE IsFiniteSet(S \cup {x})
  BY SFFS!FS_AddElement, SfFinBridge

LEMMA SfCardType == ASSUME NEW S, IsFiniteSet(S) PROVE Cardinality(S) \in Nat
  BY SFFS!FS_CardinalityType, SfFinBridge, SfCardBridge

LEMMA SfCardZero == ASSUME NEW S, IsFiniteSet(S) PROVE Cardinality(S) = 0 <=> S = {}
  BY SFFS!FS_EmptySet, SfFinBridge, SfCardBridge

LEMMA SfCardRemove == ASSUME NEW S, IsFiniteSet(S), NEW x \in S
                      PROVE IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = Cardinality(S) - 1
  BY SFFS!FS_RemoveElement, SfFinBridge, SfCardBridge

LEMMA SfMaxNat ==
  ASSUME NEW S \in SUBSET Nat, S # {}, NEW b \in Nat, \A x \in S : x <= b
  PROVE Max(S) \in S /\ \A y \in S : y <= Max(S)
<1>1. \E x \in S : \A y \in S : y <= x
  <2> DEFINE Q(k) == \A T \in SUBSET Nat : T # {} /\ (\A x \in T : x <= k) => \E x \in T : \A y \in T : y <= x
  <2>1. Q(0)
    <3> SUFFICES ASSUME NEW T \in SUBSET Nat, T # {}, \A x \in T : x <= 0 PROVE \E x \in T : \A y \in T : y <= x
      OBVIOUS
    <3>1. PICK x \in T : TRUE OBVIOUS
    <3> QED BY <3>1, SFTL!SMTT("r10")
  <2>2. ASSUME NEW k \in Nat, Q(k) PROVE Q(k+1)
    <3> SUFFICES ASSUME NEW T \in SUBSET Nat, T # {}, \A x \in T : x <= k+1 PROVE \E x \in T : \A y \in T : y <= x
      OBVIOUS
    <3>1. CASE k+1 \in T BY <3>1
    <3>2. CASE k+1 \notin T
      <4>1. \A x \in T : x <= k BY <3>2, SFTL!SMTT("r10")
      <4> QED BY <4>1, <2>2
    <3> QED BY <3>1, <3>2
  <2> HIDE DEF Q
  <2>3. \A k \in Nat : Q(k) BY <2>1, <2>2, SFFS!NatInduction
  <2> QED BY <2>3 DEF Q
<1> QED BY <1>1 DEF Max

LEMMA SfMinPair == ASSUME NEW a \in Nat, NEW b \in Nat PROVE Min({a, b}) = IF a <= b THEN a ELSE b
<1> DEFINE m == IF a <= b THEN a ELSE b
<1>1. m \in {a, b} /\ \A y \in {a, b} : m <= y BY SFTL!SMTT("r10")
<1>2. \A x \in {a, b} : (\A y \in {a, b} : x <= y) => x = m BY SFTL!SMTT("r10")
<1>3. \E x \in {a, b} : \A y \in {a, b} : x <= y BY <1>1
<1> HIDE DEF m
<1> QED BY <1>2, <1>3 DEF Min

SfHist(D, v) == SfReach(D, {v}) \cup {v}
SfPrevL(D, v) == PreviousLeader(SubDag(D, {v}), Round(v))

LEMMA SfSubDagEq == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D)
   PROVE SubDag(D, {v}) = <<SfHist(D, v), {e \in Edges(D) : e[1] \in SfHist(D, v)}>>
  BY SfDescEq DEF SubDag, SfHist

LEMMA SfSubDagV == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D)
   PROVE Vertices(SubDag(D, {v})) = SfHist(D, v)
  BY SfSubDagEq DEF Vertices

LEMMA SfHistSub == ASSUME NEW D, NEW v \in Vertices(D) PROVE SfHist(D, v) \subseteq Vertices(D)
  BY SfReachSub DEF SfHist

LEMMA SfSubDagExt == ASSUME NEW D, NEW D2, SfWF(D), SfWF(D2), SfExt(D, D2), NEW v \in Vertices(D)
   PROVE SubDag(D2, {v}) = SubDag(D, {v})
<1>1. v \in Vertices(D2) BY DEF SfExt
<1>2. SfHist(D2, v) = SfHist(D, v) BY SfReachExt DEF SfHist
<1>3. SfHist(D, v) \subseteq Vertices(D) BY SfHistSub
<1>4. {e \in Edges(D2) : e[1] \in SfHist(D, v)} = {e \in Edges(D) : e[1] \in SfHist(D, v)}
  BY <1>3 DEF SfExt
<1>5. SubDag(D2, {v}) = <<SfHist(D2, v), {e \in Edges(D2) : e[1] \in SfHist(D2, v)}>>
  BY <1>1, SfSubDagEq
<1> QED BY <1>2, <1>4, <1>5, SfSubDagEq

LEMMA SfLeaderGenesis == IsLeader(Genesis) /\ Round(Genesis) = 0
  BY DEF IsLeader, LeaderVertex, Round, Genesis

LEMMA SfLeaderUnique == \A l1, l2 : IsLeader(l1) /\ IsLeader(l2) /\ Round(l1) = Round(l2) => l1 = l2
  BY DEF IsLeader

LEMMA SfWFRoundPos == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) \ {Genesis}
   PROVE Round(v) \in Nat /\ Round(v) > 0
<1>1. PICK c \in Vertices(D) : <<v, c>> \in Edges(D) BY DEF SfWF
<1>2. Round(c) < Round(v) BY <1>1, SfWFEdge
<1>3. Round(c) \in Nat /\ Round(v) \in Nat BY <1>1 DEF SfWF
<1> QED BY <1>2, <1>3, SFTL!SMTT("r10")

LEMMA SfPrevLProps == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) \ {Genesis}
  PROVE /\ SfPrevL(D, v) \in SfReach(D, {v})
        /\ IsLeader(SfPrevL(D, v))
        /\ Round(SfPrevL(D, v)) < Round(v)
        /\ \A l \in SfReach(D, {v}) : IsLeader(l) => Round(l) <= Round(SfPrevL(D, v))
<1> DEFINE H == SfHist(D, v)
<1> DEFINE LS == {l2 \in H : IsLeader(l2) /\ Round(l2) < Round(v)}
<1> DEFINE LR == {Round(l2) : l2 \in LS}
<1>1. Vertices(SubDag(D, {v})) = H BY SfSubDagV
<1>2. Genesis \in H BY SfGenesisReach DEF SfHist
<1>3. Round(v) \in Nat /\ Round(v) > 0 BY SfWFRoundPos
<1>4. Genesis \in LS BY <1>2, <1>3, SfLeaderGenesis
<1>5. H \subseteq Vertices(D) BY SfHistSub
<1>6. LR \subseteq Nat /\ LR # {} /\ \A x \in LR : x <= Round(v)
  <2>1. \A l2 \in LS : Round(l2) \in Nat BY <1>5 DEF SfWF
  <2>2. \A l2 \in LS : Round(l2) <= Round(v) BY <2>1, <1>3, SFTL!SMTT("r10")
  <2> QED BY <2>1, <2>2, <1>4
<1>7. Max(LR) \in LR /\ \A y \in LR : y <= Max(LR) BY <1>6, <1>3, SfMaxNat
<1>8. SfPrevL(D, v) = CHOOSE l \in H : IsLeader(l) /\ Round(l) = Max(LR)
  BY <1>1 DEF SfPrevL, PreviousLeader
<1>9. \E l \in H : IsLeader(l) /\ Round(l) = Max(LR) BY <1>7
<1>10. SfPrevL(D, v) \in H /\ IsLeader(SfPrevL(D, v)) /\ Round(SfPrevL(D, v)) = Max(LR)
  BY <1>8, <1>9
<1>11. Round(SfPrevL(D, v)) < Round(v)
  <2>1. PICK l2 \in LS : Round(l2) = Max(LR) BY <1>7
  <2> QED BY <2>1, <1>10
<1>12. SfPrevL(D, v) \in SfReach(D, {v})
  <2>1. SfPrevL(D, v) # v BY <1>11, <1>3, SFTL!SMTT("r10")
  <2> QED BY <2>1, <1>10 DEF SfHist
<1>13. \A l \in SfReach(D, {v}) : IsLeader(l) => Round(l) <= Round(SfPrevL(D, v))
  <2> SUFFICES ASSUME NEW l \in SfReach(D, {v}), IsLeader(l) PROVE Round(l) <= Round(SfPrevL(D, v))
    OBVIOUS
  <2>1. Round(l) < Round(v) BY SfReachRound
  <2>2. l \in LS BY <2>1 DEF SfHist
  <2>3. Round(l) \in LR BY <2>2
  <2> QED BY <2>3, <1>7, <1>10
<1> QED BY <1>10, <1>11, <1>12, <1>13

SfOSBody(f, s) == IF s = {} THEN <<>> ELSE Append(f[s \ {CHOOSE e \in s : TRUE}], CHOOSE e \in s : TRUE)
SfOSFcn(S) == CHOOSE f : f = [s \in SUBSET S |-> SfOSBody(f, s)]

LEMMA SfOrderSetDef == \A S : OrderSet(S) = SfOSFcn(S)[S]
  BY DEF OrderSet, SfOSFcn, SfOSBody

LEMMA SfOSFix == ASSUME NEW S, IsFiniteSet(S) PROVE SfOSFcn(S) = [s \in SUBSET S |-> SfOSBody(SfOSFcn(S), s)]
<1>1. SFFS!IsWellFoundedOn(SFFS!StrictSubsetOrdering(S), SUBSET S)
  <2>1. SFFS!FiniteSubsetsOf(S) = SUBSET S BY SFFS!FS_FiniteSubsetsOfFinite, SfFinBridge
  <2>2. SFFS!IsWellFoundedOn(SFFS!StrictSubsetOrdering(S), SFFS!FiniteSubsetsOf(S)) BY SFFS!FS_StrictSubsetOrderingWellFounded
  <2> QED BY <2>1, <2>2
<1>2. SFFS!WFDefOn(SFFS!StrictSubsetOrdering(S), SUBSET S, SfOSBody)
  <2> SUFFICES ASSUME NEW g, NEW h, NEW s \in SUBSET S,
                      \A y \in SFFS!SetLessThan(s, SFFS!StrictSubsetOrdering(S), SUBSET S) : g[y] = h[y]
               PROVE SfOSBody(g, s) = SfOSBody(h, s)
    BY DEF SFFS!WFDefOn
  <2>1. CASE s = {} BY <2>1 DEF SfOSBody
  <2>2. CASE s # {}
    <3> DEFINE e == CHOOSE x \in s : TRUE
    <3>1. e \in s BY <2>2
    <3>2. s \ {e} \in SFFS!SetLessThan(s, SFFS!StrictSubsetOrdering(S), SUBSET S)
      BY <3>1 DEF SFFS!SetLessThan, SFFS!StrictSubsetOrdering
    <3>3. g[s \ {e}] = h[s \ {e}] BY <3>2
    <3> QED BY <3>3, <2>2 DEF SfOSBody
  <2> QED BY <2>1, <2>2
<1>3. SFFS!OpDefinesFcn(SfOSFcn(S), SUBSET S, SfOSBody) BY DEF SFFS!OpDefinesFcn, SfOSFcn
<1>4. SFFS!WFInductiveDefines(SfOSFcn(S), SUBSET S, SfOSBody) BY <1>1, <1>2, <1>3, SFFS!WFInductiveDef
<1> QED BY <1>4 DEF SFFS!WFInductiveDefines

LEMMA SfOrderSetProps == ASSUME NEW S, IsFiniteSet(S)
  PROVE /\ OrderSet(S) \in Seq(S)
        /\ \A x \in S : \E i \in 1..Len(OrderSet(S)) : OrderSet(S)[i] = x
<1> DEFINE f == SfOSFcn(S)
<1>1. f = [s \in SUBSET S |-> SfOSBody(f, s)] BY SfOSFix
<1> DEFINE Good(s) == f[s] \in Seq(s) /\ \A x \in s : \E i \in 1..Len(f[s]) : f[s][i] = x
<1> DEFINE Q(k) == \A s \in SUBSET S : Cardinality(s) = k => Good(s)
<1>2. Q(0)
  <2> SUFFICES ASSUME NEW s \in SUBSET S, Cardinality(s) = 0 PROVE Good(s)
    OBVIOUS
  <2>1. s = {} BY SfFinSubset, SfCardZero
  <2>2. f[s] = <<>> BY <2>1, <1>1 DEF SfOSBody
  <2> QED BY <2>1, <2>2
<1>3. ASSUME NEW k \in Nat, Q(k) PROVE Q(k+1)
  <2> SUFFICES ASSUME NEW s \in SUBSET S, Cardinality(s) = k+1 PROVE Good(s)
    OBVIOUS
  <2>1. IsFiniteSet(s) BY SfFinSubset
  <2>2. s # {} BY <2>1, SfCardZero, SFTL!SMTT("r10")
  <2> DEFINE e == CHOOSE x \in s : TRUE
  <2>3. e \in s BY <2>2
  <2>4. IsFiniteSet(s \ {e}) /\ Cardinality(s \ {e}) = k BY <2>1, <2>3, SfCardRemove, SFTL!SMTT("r10")
  <2>5. Good(s \ {e}) BY <2>4, <1>3
  <2>6. f[s] = Append(f[s \ {e}], e) BY <1>1, <2>2 DEF SfOSBody
  <2>7. f[s \ {e}] \in Seq(s) BY <2>5
  <2>8. f[s] \in Seq(s) BY <2>6, <2>7, <2>3
  <2>9. ASSUME NEW x \in s PROVE \E i \in 1..Len(f[s]) : f[s][i] = x
    <3>1. CASE x = e
      <4>1. Len(f[s]) = Len(f[s \ {e}]) + 1 /\ f[s][Len(f[s \ {e}]) + 1] = e BY <2>6, <2>7
      <4>2. Len(f[s \ {e}]) + 1 \in 1..Len(f[s]) BY <4>1, <2>7
      <4> QED BY <4>1, <4>2, <3>1
    <3>2. CASE x # e
      <4>1. PICK i \in 1..Len(f[s \ {e}]) : f[s \ {e}][i] = x BY <3>2, <2>5
      <4>2. i \in 1..Len(f[s]) /\ f[s][i] = f[s \ {e}][i] BY <2>6, <2>7, <4>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>8, <2>9
<1> HIDE DEF Q, Good, f
<1>4. \A k \in Nat : Q(k) BY <1>2, <1>3, SFFS!NatInduction
<1>5. Good(S) BY <1>4, SfCardType DEF Q
<1> QED BY <1>5, SfOrderSetDef DEF Good, f

SfRem(D, v) == Vertices(SubDag(D, {v})) \ Vertices(SubDag(D, {SfPrevL(D, v)}))
SfLinBody(D, f, v) == IF v = Genesis THEN <<>> ELSE f[SfPrevL(D, v)] \o OrderSet(SfRem(D, v) \ {v}) \o <<v>>
SfLinFcn(D) == CHOOSE f : f = [v \in Vertices(D) |-> SfLinBody(D, f, v)]
SfRRel(Vset) == SFFS!PreImage(Round, Vset, SFFS!OpToRel(<, Nat))
SfIsPrefix(s, t) == Len(s) <= Len(t) /\ \A i \in 1..Len(s) : s[i] = t[i]

LEMMA SfLinearizeDef == \A D, l : Linearize(D, l) = SfLinFcn(D)[l]
  BY DEF Linearize, SfLinFcn, SfLinBody, SfPrevL, SfRem

LEMMA SfRRelWF == ASSUME NEW Vset, \A v \in Vset : Round(v) \in Nat
                  PROVE SFFS!IsWellFoundedOn(SfRRel(Vset), Vset)
<1>1. SFFS!IsWellFoundedOn(SFFS!OpToRel(<, Nat), Nat) BY SFFS!NatLessThanWellFounded
<1> SUFFICES ASSUME NEW f \in [Nat -> Vset], \A n \in Nat : <<f[n+1], f[n]>> \in SfRRel(Vset)
             PROVE FALSE
  BY DEF SFFS!IsWellFoundedOn
<1> DEFINE g == [n \in Nat |-> Round(f[n])]
<1>2. g \in [Nat -> Nat] OBVIOUS
<1>3. \A n \in Nat : <<g[n+1], g[n]>> \in SFFS!OpToRel(<, Nat)
  <2> SUFFICES ASSUME NEW n \in Nat PROVE <<g[n+1], g[n]>> \in SFFS!OpToRel(<, Nat)
    OBVIOUS
  <2>1. <<f[n+1], f[n]>> \in SfRRel(Vset) OBVIOUS
  <2>2. Round(f[n+1]) < Round(f[n]) BY <2>1 DEF SfRRel, SFFS!PreImage, SFFS!OpToRel
  <2>3. n+1 \in Nat OBVIOUS
  <2> QED BY <2>2, <2>3, <1>2 DEF SFFS!OpToRel
<1> QED BY <1>1, <1>2, <1>3 DEF SFFS!IsWellFoundedOn

LEMMA SfRRelMem == ASSUME NEW Vset, NEW x \in Vset, NEW y \in Vset, Round(x) \in Nat, Round(y) \in Nat
                   PROVE <<y, x>> \in SfRRel(Vset) <=> Round(y) < Round(x)
  BY DEF SfRRel, SFFS!PreImage, SFFS!OpToRel

LEMMA SfRemProps == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) \ {Genesis}
   PROVE /\ SfRem(D, v) = SfHist(D, v) \ SfHist(D, SfPrevL(D, v))
         /\ SfRem(D, v) \subseteq Vertices(D)
         /\ IsFiniteSet(SfRem(D, v) \ {v})
         /\ SfRem(D, v) \ {v} \subseteq Vertices(D)
<1>1. SfPrevL(D, v) \in Vertices(D) BY SfPrevLProps, SfReachSub
<1>2. SfRem(D, v) = SfHist(D, v) \ SfHist(D, SfPrevL(D, v)) BY <1>1, SfSubDagV DEF SfRem
<1>3. SfRem(D, v) \subseteq Vertices(D) BY <1>2, SfHistSub
<1>4. IsFiniteSet(Vertices(D)) BY DEF SfWF
<1> QED BY <1>2, <1>3, <1>4, SfFinSubset

LEMMA SfSeqMono == ASSUME NEW X, NEW Y, X \subseteq Y, NEW s \in Seq(X) PROVE s \in Seq(Y)
  BY SFTL!SMTT("r10")

LEMMA SfConcat3 == ASSUME NEW X, NEW A \in Seq(X), NEW B \in Seq(X), NEW w \in X
  PROVE /\ A \o B \o <<w>> \in Seq(X)
        /\ Len(A \o B \o <<w>>) = Len(A) + Len(B) + 1
        /\ \A i \in 1..Len(A) : (A \o B \o <<w>>)[i] = A[i]
        /\ \A j \in 1..Len(B) : (A \o B \o <<w>>)[Len(A) + j] = B[j]
        /\ (A \o B \o <<w>>)[Len(A) + Len(B) + 1] = w
  BY SFTL!SMTT("r20")

LEMMA SfPrefixRefl == ASSUME NEW X, NEW a \in Seq(X) PROVE SfIsPrefix(a, a)
  BY DEF SfIsPrefix

LEMMA SfPrefixTrans == ASSUME NEW X, NEW a \in Seq(X), NEW b \in Seq(X), NEW c \in Seq(X),
                              SfIsPrefix(a, b), SfIsPrefix(b, c)
                       PROVE SfIsPrefix(a, c)
  BY SFTL!SMTT("r10") DEF SfIsPrefix

LEMMA SfPrefixConcat == ASSUME NEW X, NEW A \in Seq(X), NEW B \in Seq(X), NEW w \in X
                        PROVE SfIsPrefix(A, A \o B \o <<w>>)
<1>1. Len(A) <= Len(A \o B \o <<w>>) BY SfConcat3, SFTL!SMTT("r10")
<1> QED BY <1>1, SfConcat3 DEF SfIsPrefix

LEMMA SfLinFix == ASSUME NEW D, SfWF(D)
  PROVE /\ SfLinFcn(D) = [v \in Vertices(D) |-> SfLinBody(D, SfLinFcn(D), v)]
        /\ SfLinFcn(D) \in [Vertices(D) -> Seq(Vertices(D))]
<1> DEFINE Def(g, x) == SfLinBody(D, g, x)
<1> DEFINE Rl == SfRRel(Vertices(D))
<1>0. \A v \in Vertices(D) : Round(v) \in Nat BY DEF SfWF
<1>1. SFFS!IsWellFoundedOn(Rl, Vertices(D)) BY <1>0, SfRRelWF
<1>2. SFFS!WFDefOn(Rl, Vertices(D), Def)
  <2> SUFFICES ASSUME NEW g, NEW h, NEW x \in Vertices(D),
                      \A y \in SFFS!SetLessThan(x, Rl, Vertices(D)) : g[y] = h[y]
               PROVE Def(g, x) = Def(h, x)
    BY DEF SFFS!WFDefOn
  <2>1. CASE x = Genesis BY <2>1 DEF SfLinBody
  <2>2. CASE x # Genesis
    <3> DEFINE p == SfPrevL(D, x)
    <3>1. p \in Vertices(D) /\ Round(p) < Round(x) BY <2>2, SfPrevLProps, SfReachSub
    <3>2. <<p, x>> \in Rl BY <3>1, <1>0, SfRRelMem
    <3>3. p \in SFFS!SetLessThan(x, Rl, Vertices(D)) BY <3>1, <3>2 DEF SFFS!SetLessThan
    <3>4. g[p] = h[p] BY <3>3
    <3> QED BY <3>4, <2>2 DEF SfLinBody
  <2> QED BY <2>1, <2>2
<1>3. SFFS!OpDefinesFcn(SfLinFcn(D), Vertices(D), Def) BY DEF SFFS!OpDefinesFcn, SfLinFcn
<1>4. \A g \in [Vertices(D) -> Seq(Vertices(D))], s \in Vertices(D) : Def(g, s) \in Seq(Vertices(D))
  <2> SUFFICES ASSUME NEW g \in [Vertices(D) -> Seq(Vertices(D))], NEW s \in Vertices(D)
               PROVE SfLinBody(D, g, s) \in Seq(Vertices(D))
    OBVIOUS
  <2>1. CASE s = Genesis BY <2>1 DEF SfLinBody
  <2>2. CASE s # Genesis
    <3>1. SfPrevL(D, s) \in Vertices(D) BY <2>2, SfPrevLProps, SfReachSub
    <3>2. g[SfPrevL(D, s)] \in Seq(Vertices(D)) BY <3>1
    <3>3. IsFiniteSet(SfRem(D, s) \ {s}) /\ SfRem(D, s) \ {s} \subseteq Vertices(D) BY <2>2, SfRemProps
    <3>4. OrderSet(SfRem(D, s) \ {s}) \in Seq(SfRem(D, s) \ {s}) BY <3>3, SfOrderSetProps
    <3>5. OrderSet(SfRem(D, s) \ {s}) \in Seq(Vertices(D)) BY <3>3, <3>4, SfSeqMono
    <3>6. g[SfPrevL(D, s)] \o OrderSet(SfRem(D, s) \ {s}) \o <<s>> \in Seq(Vertices(D))
      BY <3>2, <3>5, SfConcat3
    <3> QED BY <3>6, <2>2 DEF SfLinBody
  <2> QED BY <2>1, <2>2
<1> HIDE DEF Def, Rl
<1>6. SFFS!WFInductiveDefines(SfLinFcn(D), Vertices(D), Def) BY <1>1, <1>2, <1>3, SFFS!WFInductiveDef
<1>7. SfLinFcn(D) = [v \in Vertices(D) |-> SfLinBody(D, SfLinFcn(D), v)]
  BY <1>6 DEF SFFS!WFInductiveDefines, Def
<1>8. SfLinFcn(D) \in [Vertices(D) -> Seq(Vertices(D))]
  <2> DEFINE f == SfLinFcn(D)
  <2> DEFINE Good == {v \in Vertices(D) : f[v] \in Seq(Vertices(D))}
  <2>1. \A w \in Vertices(D) : (\A x \in Vertices(D) : Round(x) < Round(w) => x \in Good) => w \in Good
    <3> SUFFICES ASSUME NEW w \in Vertices(D), \A x \in Vertices(D) : Round(x) < Round(w) => x \in Good
                 PROVE f[w] \in Seq(Vertices(D))
      OBVIOUS
    <3>1. f[w] = SfLinBody(D, f, w) BY <1>7
    <3>2. CASE w = Genesis BY <3>1, <3>2 DEF SfLinBody
    <3>3. CASE w # Genesis
      <4>1. SfPrevL(D, w) \in Vertices(D) /\ Round(SfPrevL(D, w)) < Round(w) BY <3>3, SfPrevLProps, SfReachSub
      <4>2. f[SfPrevL(D, w)] \in Seq(Vertices(D)) BY <4>1
      <4>3. IsFiniteSet(SfRem(D, w) \ {w}) /\ SfRem(D, w) \ {w} \subseteq Vertices(D) BY <3>3, SfRemProps
      <4>4. OrderSet(SfRem(D, w) \ {w}) \in Seq(SfRem(D, w) \ {w}) BY <4>3, SfOrderSetProps
      <4>5. OrderSet(SfRem(D, w) \ {w}) \in Seq(Vertices(D)) BY <4>3, <4>4, SfSeqMono
      <4>6. f[SfPrevL(D, w)] \o OrderSet(SfRem(D, w) \ {w}) \o <<w>> \in Seq(Vertices(D))
        BY <4>2, <4>5, SfConcat3
      <4> QED BY <4>6, <3>1, <3>3 DEF SfLinBody
    <3> QED BY <3>2, <3>3
  <2>2. Vertices(D) \subseteq Good BY <1>0, <2>1, SfRoundInd
  <2>3. f = [v \in Vertices(D) |-> f[v]] BY <1>7
  <2> QED BY <2>2, <2>3
<1> QED BY <1>7, <1>8

LEMMA SfLinUnfold == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) \ {Genesis}
  PROVE Linearize(D, v) = Linearize(D, SfPrevL(D, v)) \o OrderSet(SfRem(D, v) \ {v}) \o <<v>>
<1>1. SfLinFcn(D)[v] = SfLinBody(D, SfLinFcn(D), v) BY SfLinFix
<1> QED BY <1>1, SfLinearizeDef DEF SfLinBody

LEMMA SfLinGen == ASSUME NEW D, SfWF(D) PROVE Linearize(D, Genesis) = <<>>
<1>1. Genesis \in Vertices(D) BY DEF SfWF
<1>2. SfLinFcn(D)[Genesis] = SfLinBody(D, SfLinFcn(D), Genesis) BY <1>1, SfLinFix
<1> QED BY <1>2, SfLinearizeDef DEF SfLinBody

LEMMA SfLinType == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D) PROVE Linearize(D, v) \in Seq(Vertices(D))
  BY SfLinFix, SfLinearizeDef

LEMMA SfReachGenesisEmpty == ASSUME NEW D, SfWF(D) PROVE SfReach(D, {Genesis}) = {}
<1>1. Genesis \in Vertices(D) BY DEF SfWF
<1>2. \A u \in SfReach(D, {Genesis}) : Round(u) < Round(Genesis) BY <1>1, SfReachRound
<1>3. \A u \in SfReach(D, {Genesis}) : Round(u) \in Nat BY SfReachSub DEF SfWF
<1> QED BY <1>2, <1>3, SfLeaderGenesis, SFTL!SMTT("r10")

LEMMA SfLinRange == ASSUME NEW D, SfWF(D), NEW v \in Vertices(D)
  PROVE \A u \in SfHist(D, v) \ {Genesis} : \E i \in 1..Len(Linearize(D, v)) : Linearize(D, v)[i] = u
<1> DEFINE Good == {w \in Vertices(D) : \A u \in SfHist(D, w) \ {Genesis} :
                       \E i \in 1..Len(Linearize(D, w)) : Linearize(D, w)[i] = u}
<1>0. \A w \in Vertices(D) : Round(w) \in Nat BY DEF SfWF
<1>1. \A w \in Vertices(D) : (\A x \in Vertices(D) : Round(x) < Round(w) => x \in Good) => w \in Good
  <2> SUFFICES ASSUME NEW w \in Vertices(D), \A x \in Vertices(D) : Round(x) < Round(w) => x \in Good,
                      NEW u \in SfHist(D, w) \ {Genesis}
               PROVE \E i \in 1..Len(Linearize(D, w)) : Linearize(D, w)[i] = u
    BY DEF Good
  <2>1. CASE w = Genesis
    <3>1. SfReach(D, {Genesis}) = {} BY SfReachGenesisEmpty
    <3> QED BY <3>1, <2>1 DEF SfHist
  <2>2. CASE w # Genesis
    <3> DEFINE p == SfPrevL(D, w)
    <3> DEFINE A == Linearize(D, p)
    <3> DEFINE B == OrderSet(SfRem(D, w) \ {w})
    <3>1. Linearize(D, w) = A \o B \o <<w>> BY <2>2, SfLinUnfold
    <3>2. p \in Vertices(D) /\ Round(p) < Round(w) BY <2>2, SfPrevLProps, SfReachSub
    <3>3. p \in Good BY <3>2
    <3>4. A \in Seq(Vertices(D)) BY <3>2, SfLinType
    <3>5. IsFiniteSet(SfRem(D, w) \ {w}) /\ SfRem(D, w) \ {w} \subseteq Vertices(D) BY <2>2, SfRemProps
    <3>6. B \in Seq(Vertices(D)) /\ \A x \in SfRem(D, w) \ {w} : \E j \in 1..Len(B) : B[j] = x
      BY <3>5, SfOrderSetProps, SfSeqMono
    <3>7. /\ Len(A \o B \o <<w>>) = Len(A) + Len(B) + 1
          /\ \A i \in 1..Len(A) : (A \o B \o <<w>>)[i] = A[i]
          /\ \A j \in 1..Len(B) : (A \o B \o <<w>>)[Len(A) + j] = B[j]
          /\ (A \o B \o <<w>>)[Len(A) + Len(B) + 1] = w
      BY <3>4, <3>6, SfConcat3
    <3>8. Len(A) \in Nat /\ Len(B) \in Nat BY <3>4, <3>6
    <3>9. CASE u = w
      <4>1. Len(A) + Len(B) + 1 \in 1..Len(A \o B \o <<w>>) BY <3>7, <3>8, SFTL!SMTT("r10")
      <4> QED BY <4>1, <3>7, <3>1, <3>9
    <3>10. CASE u # w /\ u \in SfHist(D, p)
      <4>1. PICK i \in 1..Len(A) : A[i] = u BY <3>3, <3>10 DEF Good
      <4>2. i \in 1..Len(A \o B \o <<w>>) BY <3>7, <3>8, SFTL!SMTT("r10")
      <4> QED BY <4>1, <4>2, <3>7, <3>1
    <3>11. CASE u # w /\ u \notin SfHist(D, p)
      <4>1. u \in SfRem(D, w) \ {w} BY <3>11, <2>2, SfRemProps
      <4>2. PICK j \in 1..Len(B) : B[j] = u BY <4>1, <3>6
      <4>3. Len(A) + j \in 1..Len(A \o B \o <<w>>) BY <3>7, <3>8, SFTL!SMTT("r10")
      <4> QED BY <4>2, <4>3, <3>7, <3>1
    <3> QED BY <3>9, <3>10, <3>11
  <2> QED BY <2>1, <2>2
<1>2. Vertices(D) \subseteq Good BY <1>0, <1>1, SfRoundInd
<1> QED BY <1>2 DEF Good

LEMMA SfLinPrefix == ASSUME NEW D, SfWF(D), NEW l \in Vertices(D), IsLeader(l),
        \A w \in Vertices(D) : IsLeader(w) /\ Round(w) > Round(l) => l \in SfReach(D, {w})
  PROVE \A w \in Vertices(D) : IsLeader(w) /\ Round(w) >= Round(l) => SfIsPrefix(Linearize(D, l), Linearize(D, w))
<1> DEFINE Good == {w \in Vertices(D) : IsLeader(w) /\ Round(w) >= Round(l) => SfIsPrefix(Linearize(D, l), Linearize(D, w))}
<1>0. \A w \in Vertices(D) : Round(w) \in Nat BY DEF SfWF
<1>1. \A w \in Vertices(D) : (\A x \in Vertices(D) : Round(x) < Round(w) => x \in Good) => w \in Good
  <2> SUFFICES ASSUME NEW w \in Vertices(D), \A x \in Vertices(D) : Round(x) < Round(w) => x \in Good,
                      IsLeader(w), Round(w) >= Round(l)
               PROVE SfIsPrefix(Linearize(D, l), Linearize(D, w))
    BY DEF Good
  <2>1. CASE Round(w) = Round(l)
    <3>1. w = l BY <2>1, SfLeaderUnique
    <3> QED BY <3>1, SfLinType, SfPrefixRefl
  <2>2. CASE Round(w) # Round(l)
    <3>1. Round(w) > Round(l) /\ Round(l) >= 0 BY <2>2, <1>0, SFTL!SMTT("r10")
    <3>2. w # Genesis
      <4>1. Round(w) \in Nat /\ Round(l) \in Nat BY <1>0
      <4>2. Round(w) # 0 BY <4>1, <3>1, SFTL!SMTT("r10")
      <4> QED BY <4>2, SfLeaderGenesis
    <3>3. l \in SfReach(D, {w}) BY <3>1
    <3> DEFINE p == SfPrevL(D, w)
    <3>4. p \in Vertices(D) /\ IsLeader(p) /\ Round(p) < Round(w) /\ Round(l) <= Round(p)
      BY <3>2, <3>3, SfPrevLProps, SfReachSub
    <3>5. p \in Good BY <3>4
    <3>6. SfIsPrefix(Linearize(D, l), Linearize(D, p)) BY <3>4, <3>5 DEF Good
    <3>7. SfIsPrefix(Linearize(D, p), Linearize(D, w))
      <4>1. Linearize(D, w) = Linearize(D, p) \o OrderSet(SfRem(D, w) \ {w}) \o <<w>> BY <3>2, SfLinUnfold
      <4>2. Linearize(D, p) \in Seq(Vertices(D)) BY <3>4, SfLinType
      <4>3. IsFiniteSet(SfRem(D, w) \ {w}) /\ SfRem(D, w) \ {w} \subseteq Vertices(D) BY <3>2, SfRemProps
      <4>4. OrderSet(SfRem(D, w) \ {w}) \in Seq(Vertices(D)) BY <4>3, SfOrderSetProps, SfSeqMono
      <4> QED BY <4>1, <4>2, <4>4, SfPrefixConcat
    <3> QED BY <3>4, <3>6, <3>7, SfPrefixTrans, SfLinType
  <2> QED BY <2>1, <2>2
<1>2. Vertices(D) \subseteq Good BY <1>0, <1>1, SfRoundInd
<1> QED BY <1>2 DEF Good

LEMMA SfLinExt == ASSUME NEW D, NEW D2, SfWF(D), SfWF(D2), SfExt(D, D2)
  PROVE \A v \in Vertices(D) : Linearize(D2, v) = Linearize(D, v)
<1> DEFINE Good == {w \in Vertices(D) : Linearize(D2, w) = Linearize(D, w)}
<1>0. \A w \in Vertices(D) : Round(w) \in Nat BY DEF SfWF
<1>1. \A w \in Vertices(D) : (\A x \in Vertices(D) : Round(x) < Round(w) => x \in Good) => w \in Good
  <2> SUFFICES ASSUME NEW w \in Vertices(D), \A x \in Vertices(D) : Round(x) < Round(w) => x \in Good
               PROVE Linearize(D2, w) = Linearize(D, w)
    BY DEF Good
  <2>0. w \in Vertices(D2) BY DEF SfExt
  <2>1. CASE w = Genesis BY <2>1, SfLinGen
  <2>2. CASE w # Genesis
    <3>1. SubDag(D2, {w}) = SubDag(D, {w}) BY SfSubDagExt
    <3>2. SfPrevL(D2, w) = SfPrevL(D, w) BY <3>1 DEF SfPrevL
    <3> DEFINE p == SfPrevL(D, w)
    <3>3. p \in Vertices(D) /\ Round(p) < Round(w) BY <2>2, SfPrevLProps, SfReachSub
    <3>4. SubDag(D2, {p}) = SubDag(D, {p}) BY <3>3, SfSubDagExt
    <3>5. SfRem(D2, w) = SfRem(D, w) BY <3>1, <3>2, <3>4 DEF SfRem
    <3>6. Linearize(D2, p) = Linearize(D, p) BY <3>3 DEF Good
    <3>7. Linearize(D2, w) = Linearize(D2, SfPrevL(D2, w)) \o OrderSet(SfRem(D2, w) \ {w}) \o <<w>>
      BY <2>0, <2>2, SfLinUnfold
    <3>8. Linearize(D, w) = Linearize(D, p) \o OrderSet(SfRem(D, w) \ {w}) \o <<w>> BY <2>2, SfLinUnfold
    <3> QED BY <3>2, <3>5, <3>6, <3>7, <3>8
  <2> QED BY <2>1, <2>2
<1>2. Vertices(D) \subseteq Good BY <1>0, <1>1, SfRoundInd
<1> QED BY <1>2 DEF Good

(***************************************************************************)
(* Protocol-level definitions                                              *)
(***************************************************************************)
SfNodes(S) == {Node(w) : w \in S}

SfGraphOK(V, E) ==
  /\ Genesis \in V
  /\ IsFiniteSet(V)
  /\ \A v \in V \ {Genesis} : /\ v = <<Node(v), Round(v)>>
                              /\ Node(v) \in N
                              /\ Round(v) \in Nat \ {0}
  /\ \A e \in E : /\ e = <<e[1], e[2]>>
                  /\ e[1] \in V \ {Genesis}
                  /\ e[2] \in V
                  /\ Round(e[2]) = Round(e[1]) - 1
  /\ \A v \in V : Round(v) = 1 => <<v, Genesis>> \in E
  /\ \A v \in V : Round(v) >= 2 => IsQuorum(SfNodes(Children(<<V, E>>, v)))

LEMMA SfQuorumCorrect == ASSUME NEW Q \in SUBSET N, IsQuorum(Q) PROVE \E m \in Q : m \in N \ F
<1>1. IsBlocking(Q \ F) BY QuorumMinusByzantineIsBlocking
<1>2. (Q \ F) \cap (N \ F) # {} BY <1>1, CorrectNodesFormQuorum, BlockingSetsIntersectQuorums
<1> QED BY <1>2

LEMMA SfQuorumIntersect == ASSUME NEW Q1 \in SUBSET N, NEW Q2 \in SUBSET N, IsQuorum(Q1), IsQuorum(Q2)
                           PROVE \E m \in N \ F : m \in Q1 /\ m \in Q2
<1>1. IsBlocking(Q1 \ F) BY QuorumMinusByzantineIsBlocking
<1>2. (Q1 \ F) \cap Q2 # {} BY <1>1, BlockingSetsIntersectQuorums
<1> QED BY <1>2

LEMMA SfQuorumMono == ASSUME NEW Q \in SUBSET N, NEW S \in SUBSET N, Q \subseteq S, IsQuorum(Q) PROVE IsQuorum(S)
  BY QuorumsAreMonotone

LEMMA SfRNat == R \subseteq Nat \ {0}
  BY RoundsStartAtOne, SFTL!SMTT("r10")

LEMMA SfVertexBasics == ASSUME NEW n, NEW k
  PROVE /\ <<n, k>> # Genesis
        /\ Node(<<n, k>>) = n
        /\ Round(<<n, k>>) = k
  BY DEF Node, Round, Genesis

LEMMA SfLeaderVertexBasics == ASSUME NEW k \in Nat
  PROVE /\ k > 0 => LeaderVertex(k) = <<Leader(k), k>>
        /\ k = 0 => LeaderVertex(k) = Genesis
        /\ Round(LeaderVertex(k)) = k
        /\ IsLeader(LeaderVertex(k))
  BY SFTL!SMTT("r10") DEF LeaderVertex, Round, Genesis, IsLeader

LEMMA SfChildrenEq == \A V, E, v : Children(<<V, E>>, v) = {c \in V : <<v, c>> \in E}
  BY DEF Children, Vertices, Edges

LEMMA SfGraphWF == ASSUME NEW V, NEW E, SfGraphOK(V, E) PROVE SfWF(<<V, E>>)
<1>1. Vertices(<<V, E>>) = V /\ Edges(<<V, E>>) = E BY DEF Vertices, Edges
<1>2. \A v \in V : Round(v) \in Nat
  BY SfLeaderGenesis DEF SfGraphOK
<1>3. \A e \in E : /\ e = <<e[1], e[2]>>
                   /\ e[1] \in V
                   /\ e[2] \in V
                   /\ Round(e[2]) < Round(e[1])
  <2> SUFFICES ASSUME NEW e \in E PROVE Round(e[2]) < Round(e[1])
    BY DEF SfGraphOK
  <2>1. Round(e[1]) \in Nat /\ Round(e[2]) \in Nat /\ Round(e[2]) = Round(e[1]) - 1
    BY <1>2 DEF SfGraphOK
  <2> QED BY <2>1, SFTL!SMTT("r10")
<1>4. \A v \in V \ {Genesis} : \E c \in V : <<v, c>> \in E
  <2> SUFFICES ASSUME NEW v \in V \ {Genesis} PROVE \E c \in V : <<v, c>> \in E
    OBVIOUS
  <2>1. Round(v) \in Nat \ {0} BY DEF SfGraphOK
  <2>2. CASE Round(v) = 1 BY <2>2 DEF SfGraphOK
  <2>3. CASE Round(v) # 1
    <3>1. Round(v) >= 2 BY <2>1, <2>3, SFTL!SMTT("r10")
    <3> DEFINE C == Children(<<V, E>>, v)
    <3>2. IsQuorum(SfNodes(C)) BY <3>1 DEF SfGraphOK
    <3>3. C = {c \in V : <<v, c>> \in E} BY SfChildrenEq
    <3>4. \A c \in C : c # Genesis /\ Node(c) \in N
      <4> SUFFICES ASSUME NEW c \in C PROVE c # Genesis /\ Node(c) \in N
        OBVIOUS
      <4>1. <<v, c>> \in E /\ c \in V BY <3>3
      <4>2. Round(c) = Round(v) - 1 BY <4>1 DEF SfGraphOK
      <4>3. Round(c) # 0 BY <4>2, <3>1, <2>1, SFTL!SMTT("r10")
      <4>4. c # Genesis BY <4>3, SfLeaderGenesis
      <4> QED BY <4>4, <4>1 DEF SfGraphOK
    <3>5. SfNodes(C) \in SUBSET N BY <3>4 DEF SfNodes
    <3>6. PICK m \in SfNodes(C) : m \in N \ F BY <3>2, <3>5, SfQuorumCorrect
    <3>7. C # {} BY <3>6 DEF SfNodes
    <3> QED BY <3>7, <3>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF SfWF, SfGraphOK

LEMMA SfGraphStepC ==
  ASSUME NEW V, NEW E, SfGraphOK(V, E), NEW self \in N, NEW r \in Nat \ {0}, NEW Dl \in SUBSET V,
         <<self, r>> \notin V, \A pv \in Dl : Round(pv) = r - 1,
         r = 1 => Dl = {Genesis}, r >= 2 => IsQuorum(SfNodes(Dl))
  PROVE /\ SfGraphOK(V \cup {<<self, r>>}, E \cup {<<<<self, r>>, pv>> : pv \in Dl})
        /\ \A w \in V : Children(<<V \cup {<<self, r>>}, E \cup {<<<<self, r>>, pv>> : pv \in Dl}>>, w)
                          = Children(<<V, E>>, w)
        /\ Children(<<V \cup {<<self, r>>}, E \cup {<<<<self, r>>, pv>> : pv \in Dl}>>, <<self, r>>) = Dl
        /\ SfExt(<<V, E>>, <<V \cup {<<self, r>>}, E \cup {<<<<self, r>>, pv>> : pv \in Dl}>>)
<1> DEFINE nv == <<self, r>>
<1> DEFINE V2 == V \cup {nv}
<1> DEFINE E2 == E \cup {<<nv, pv>> : pv \in Dl}
<1>0. nv # Genesis /\ Node(nv) = self /\ Round(nv) = r BY SfVertexBasics
<1>1. \A w \in V : Children(<<V2, E2>>, w) = Children(<<V, E>>, w)
  <2> SUFFICES ASSUME NEW w \in V PROVE {c \in V2 : <<w, c>> \in E2} = {c \in V : <<w, c>> \in E}
    BY SfChildrenEq
  <2>1. \A c : <<w, c>> \in E => c \in V BY DEF SfGraphOK
  <2>3. w # nv OBVIOUS
  <2> QED BY <2>1, <2>3
<1>2. Children(<<V2, E2>>, nv) = Dl
  <2>1. \A c : <<nv, c>> \notin E BY DEF SfGraphOK
  <2>2. {c \in V2 : <<nv, c>> \in E2} = Dl BY <2>1
  <2> QED BY <2>2, SfChildrenEq
<1>3. SfGraphOK(V2, E2)
  <2>1. Genesis \in V2 BY DEF SfGraphOK
  <2>2. IsFiniteSet(V2) BY SfFinAdd DEF SfGraphOK
  <2>3. \A v \in V2 \ {Genesis} : /\ v = <<Node(v), Round(v)>>
                                  /\ Node(v) \in N
                                  /\ Round(v) \in Nat \ {0}
    BY <1>0 DEF SfGraphOK
  <2>4. \A e \in E2 : /\ e = <<e[1], e[2]>>
                      /\ e[1] \in V2 \ {Genesis}
                      /\ e[2] \in V2
                      /\ Round(e[2]) = Round(e[1]) - 1
    <3> SUFFICES ASSUME NEW e \in E2
                 PROVE /\ e = <<e[1], e[2]>>
                       /\ e[1] \in V2 \ {Genesis}
                       /\ e[2] \in V2
                       /\ Round(e[2]) = Round(e[1]) - 1
      OBVIOUS
    <3>1. CASE e \in E BY <3>1 DEF SfGraphOK
    <3>2. CASE e \notin E
      <4>1. PICK pv \in Dl : e = <<nv, pv>> BY <3>2
      <4> QED BY <4>1, <1>0
    <3> QED BY <3>1, <3>2
  <2>5. \A v \in V2 : Round(v) = 1 => <<v, Genesis>> \in E2
    BY <1>0 DEF SfGraphOK
  <2>6. \A v \in V2 : Round(v) >= 2 => IsQuorum(SfNodes(Children(<<V2, E2>>, v)))
    <3> SUFFICES ASSUME NEW v \in V2, Round(v) >= 2 PROVE IsQuorum(SfNodes(Children(<<V2, E2>>, v)))
      OBVIOUS
    <3>1. CASE v \in V BY <3>1, <1>1 DEF SfGraphOK
    <3>2. CASE v = nv BY <3>2, <1>2, <1>0
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF SfGraphOK
<1>4. SfExt(<<V, E>>, <<V2, E2>>)
  <2>1. \A e \in E2 : e[1] \in V => e \in E BY <1>0
  <2> QED BY <2>1 DEF SfExt, Vertices, Edges
<1> QED BY <1>1, <1>2, <1>3, <1>4

SfNoVote(V, E, k) == {w \in V : Round(w) = k /\ LeaderVertex(k-1) \notin Children(<<V, E>>, w)}

SfStructOK(V, E, rnd) ==
  /\ SfGraphOK(V, E)
  /\ rnd \in [N \ F -> Nat]
  /\ \A v \in V \ {Genesis} : Node(v) \in N \ F => Round(v) <= rnd[Node(v)]
  /\ \A v \in V \ {Genesis} : (Node(v) \in N \ F /\ Round(v) >= GST /\ Round(v) >= 2) =>
         \A m \in N \ F : <<m, Round(v) - 1>> \in Children(<<V, E>>, v)
  /\ \A v \in V \ {Genesis} : (Round(v) >= 2 /\ v = LeaderVertex(Round(v))) =>
         \/ LeaderVertex(Round(v) - 1) \in Children(<<V, E>>, v)
         \/ IsQuorum(SfNodes(SfNoVote(V, E, Round(v))) \cup {Node(v)})

SfStructInv == SfStructOK(vs, es, round)

SfCorrBody(self, r, Dl) ==
  /\ IsQuorum({Node(v) : v \in Dl})
  /\ r >= GST => (N \ F) \subseteq {Node(v) : v \in Dl}
  /\ round' = [round EXCEPT ![self] = r]
  /\ LeaderVertex(r-1) \in Dl =>
       \/ LeaderVertex(r-2) \in Children(dag, LeaderVertex(r-1))
       \/ NoLeaderVoteQuorum(r-1, Dl, {})
  /\ IF Leader(r) = self
        THEN /\ \/ LeaderVertex(r-1) \in Dl
                \/ NoLeaderVoteQuorum(r, {v \in vs : Round(v) = r}, {self})
        ELSE /\ TRUE
  /\ LET newV == <<self, r>> IN
       /\ vs' = (vs \cup {newV})
       /\ es' = (es \cup {<<newV, pv>> : pv \in Dl})
  /\ IF r > 2
        THEN /\ LET votesForLeader == {pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'} IN
                  IF IsQuorum({Node(pv) : pv \in votesForLeader})
                     THEN /\ log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))]
                     ELSE /\ TRUE
                          /\ log' = log
        ELSE /\ TRUE
             /\ log' = log

SfByzElse(self, r, Dl) ==
  /\ IsQuorum({Node(v) : v \in Dl})
  /\ IF Leader(r) = self
        THEN /\ \/ LeaderVertex(r-1) \in Dl
                \/ NoLeaderVoteQuorum(r, {v \in vs : Round(v) = r}, {self})
        ELSE /\ TRUE
  /\ vs' = (vs \cup {<<self, r>>})
  /\ es' = (es \cup {<<<<self, r>>, pv>> : pv \in Dl})

LEMMA SfCorrZero == ASSUME NEW self, correctNode(self), round[self] = 0
  PROVE /\ round' = [round EXCEPT ![self] = 1]
        /\ vs' = vs \cup {<<self, 1>>}
        /\ es' = es \cup {<<<<self, 1>>, Genesis>>}
        /\ log' = log
  BY DEF correctNode

LEMMA SfCorrElse == ASSUME NEW self, correctNode(self), round[self] # 0
  PROVE \E r \in {r \in R : r > round[self]} : \E Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfCorrBody(self, r, Dl)
  BY DEF correctNode, SfCorrBody

LEMMA SfByzCases == ASSUME NEW self, byzantineNode(self)
  PROVE /\ round' = round
        /\ log' = log
        /\ \E r \in R : /\ <<self, r>> \notin vs
                        /\ r = 1 => /\ vs' = vs \cup {<<self, r>>}
                                    /\ es' = es \cup {<<<<self, r>>, Genesis>>}
                        /\ r # 1 => \E Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfByzElse(self, r, Dl)
  BY DEF byzantineNode, SfByzElse

LEMMA SfNLVQ == ASSUME NEW k, NEW self
  PROVE NoLeaderVoteQuorum(k, {v \in vs : Round(v) = k}, {self}) <=> IsQuorum(SfNodes(SfNoVote(vs, es, k)) \cup {self})
  BY DEF NoLeaderVoteQuorum, SfNoVote, SfNodes, dag

SfShape(self, r, Dl) ==
  /\ <<self, r>> \notin vs
  /\ \A pv \in Dl : Round(pv) = r - 1
  /\ r = 1 => Dl = {Genesis}
  /\ r >= 2 => IsQuorum(SfNodes(Dl))
  /\ (r >= 2 /\ Leader(r) = self) =>
        \/ LeaderVertex(r-1) \in Dl
        \/ IsQuorum(SfNodes(SfNoVote(vs, es, r)) \cup {self})
  /\ (self \in N \ F /\ r >= GST /\ r >= 2) => (N \ F) \subseteq SfNodes(Dl)
  /\ vs' = vs \cup {<<self, r>>}
  /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
  /\ round' = IF self \in N \ F THEN [round EXCEPT ![self] = r] ELSE round
  /\ self \in N \ F => round[self] <= r

SfLogPart(self, r, Dl) ==
  IF self \in N \ F /\ r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}))
    THEN log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))]
    ELSE log' = log

LEMMA SfCorrLog == ASSUME NEW self \in N \ F, NEW r, NEW Dl, SfCorrBody(self, r, Dl)
                   PROVE SfLogPart(self, r, Dl)
<1>1. CASE r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}))
  <2>1. log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))] BY <1>1 DEF SfCorrBody, SfNodes
  <2> QED BY <2>1, <1>1 DEF SfLogPart
<1>2. CASE ~(r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'})))
  <2>1. log' = log BY <1>2 DEF SfCorrBody, SfNodes
  <2> QED BY <2>1, <1>2 DEF SfLogPart
<1> QED BY <1>1, <1>2

LEMMA SfOneInR == 1 \in R
  BY RoundsStartAtOne, SFTL!SMTT("r10")

LEMMA SfStepShape == ASSUME SfStructInv, Next
  PROVE \E self \in N, r \in R, Dl \in SUBSET vs : SfShape(self, r, Dl) /\ SfLogPart(self, r, Dl)
<1>0. /\ SfGraphOK(vs, es)
      /\ round \in [N \ F -> Nat]
      /\ \A v \in vs \ {Genesis} : Node(v) \in N \ F => Round(v) <= round[Node(v)]
  BY DEF SfStructInv, SfStructOK
<1>g. Genesis \in vs /\ Round(Genesis) = 0 BY <1>0, SfLeaderGenesis DEF SfGraphOK
<1>1. CASE \E self \in N \ F : correctNode(self)
  <2>1. PICK self \in N \ F : correctNode(self) BY <1>1
  <2>a. self \in N /\ self \notin F OBVIOUS
  <2>2. CASE round[self] = 0
    <3>1. /\ round' = [round EXCEPT ![self] = 1]
          /\ vs' = vs \cup {<<self, 1>>}
          /\ es' = es \cup {<<<<self, 1>>, Genesis>>}
          /\ log' = log
      BY <2>1, <2>2, SfCorrZero
    <3>2. <<self, 1>> \notin vs
      <4> SUFFICES ASSUME <<self, 1>> \in vs PROVE FALSE OBVIOUS
      <4>1. <<self, 1>> # Genesis /\ Node(<<self, 1>>) = self /\ Round(<<self, 1>>) = 1 BY SfVertexBasics
      <4>2. 1 <= round[self] BY <4>1, <1>0, <2>a
      <4> QED BY <4>2, <2>2, SFTL!SMTT("r10")
    <3>3. es \cup {<<<<self, 1>>, Genesis>>} = es \cup {<<<<self, 1>>, pv>> : pv \in {Genesis}} OBVIOUS
    <3>4. SfShape(self, 1, {Genesis})
      BY <3>1, <3>2, <3>3, <1>g, <2>a, <2>2, SFTL!SMTT("r10") DEF SfShape
    <3>5. SfLogPart(self, 1, {Genesis}) BY <3>1, SFTL!SMTT("r10") DEF SfLogPart
    <3> QED BY <3>4, <3>5, SfOneInR, <1>g, <2>a
  <2>3. CASE round[self] # 0
    <3>1. PICK r \in {r \in R : r > round[self]} : \E Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfCorrBody(self, r, Dl)
      BY <2>1, <2>3, SfCorrElse
    <3>2. PICK Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfCorrBody(self, r, Dl)
      BY <3>1
    <3>3. r \in Nat /\ round[self] \in Nat /\ r > round[self] /\ round[self] >= 1 /\ r >= 2
      BY <3>1, <2>3, <1>0, SfRNat, SFTL!SMTT("r10")
    <3>4. <<self, r>> \notin vs
      <4> SUFFICES ASSUME <<self, r>> \in vs PROVE FALSE OBVIOUS
      <4>1. <<self, r>> # Genesis /\ Node(<<self, r>>) = self /\ Round(<<self, r>>) = r BY SfVertexBasics
      <4>2. r <= round[self] BY <4>1, <1>0, <2>a
      <4> QED BY <4>2, <3>3, SFTL!SMTT("r10")
    <3>5. IsQuorum(SfNodes(Dl)) BY <3>2 DEF SfCorrBody, SfNodes
    <3>6. (r >= GST) => (N \ F) \subseteq SfNodes(Dl) BY <3>2 DEF SfCorrBody, SfNodes
    <3>7. Leader(r) = self => \/ LeaderVertex(r-1) \in Dl
                              \/ IsQuorum(SfNodes(SfNoVote(vs, es, r)) \cup {self})
      BY <3>2, SfNLVQ DEF SfCorrBody
    <3>8. /\ vs' = vs \cup {<<self, r>>}
          /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
          /\ round' = [round EXCEPT ![self] = r]
      BY <3>2 DEF SfCorrBody
    <3>9. Dl \subseteq vs /\ \A pv \in Dl : Round(pv) = r - 1 BY <3>2
    <3>10. SfShape(self, r, Dl)
      BY <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <2>a, SFTL!SMTT("r10") DEF SfShape
    <3>11. SfLogPart(self, r, Dl) BY <3>2, <2>1, SfCorrLog
    <3> QED BY <3>10, <3>11, <3>9, <2>a
  <2> QED BY <2>2, <2>3
<1>2. CASE \E self \in F : byzantineNode(self)
  <2>1. PICK self \in F : byzantineNode(self) BY <1>2
  <2>a. self \in N /\ ~(self \in N \ F) BY ByzantineNodesAreNodes
  <2>2. /\ round' = round
        /\ log' = log
        /\ \E r \in R : /\ <<self, r>> \notin vs
                        /\ r = 1 => /\ vs' = vs \cup {<<self, r>>}
                                    /\ es' = es \cup {<<<<self, r>>, Genesis>>}
                        /\ r # 1 => \E Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfByzElse(self, r, Dl)
    BY <2>1, SfByzCases
  <2>3. PICK r \in R : /\ <<self, r>> \notin vs
                       /\ r = 1 => /\ vs' = vs \cup {<<self, r>>}
                                   /\ es' = es \cup {<<<<self, r>>, Genesis>>}
                       /\ r # 1 => \E Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfByzElse(self, r, Dl)
    BY <2>2
  <2>b. round' = IF self \in N \ F THEN [round EXCEPT ![self] = r] ELSE round BY <2>2, <2>a
  <2>c. \A Dl0 : SfLogPart(self, r, Dl0) BY <2>2, <2>a DEF SfLogPart
  <2>4. CASE r = 1
    <3>1. es \cup {<<<<self, 1>>, Genesis>>} = es \cup {<<<<self, 1>>, pv>> : pv \in {Genesis}} OBVIOUS
    <3>2. SfShape(self, 1, {Genesis})
      BY <2>3, <2>4, <3>1, <1>g, <2>a, <2>b, SFTL!SMTT("r10") DEF SfShape
    <3> QED BY <3>2, <2>c, <2>4, <1>g, <2>a
  <2>5. CASE r # 1
    <3>1. PICK Dl \in SUBSET {v \in vs : Round(v) = r-1} : SfByzElse(self, r, Dl) BY <2>3, <2>5
    <3>2. r >= 2 BY <2>5, SfRNat, SFTL!SMTT("r10")
    <3>3. IsQuorum(SfNodes(Dl)) BY <3>1 DEF SfByzElse, SfNodes
    <3>4. Leader(r) = self => \/ LeaderVertex(r-1) \in Dl
                              \/ IsQuorum(SfNodes(SfNoVote(vs, es, r)) \cup {self})
      BY <3>1, SfNLVQ DEF SfByzElse
    <3>5. /\ vs' = vs \cup {<<self, r>>}
          /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
      BY <3>1 DEF SfByzElse
    <3>6. Dl \subseteq vs /\ \A pv \in Dl : Round(pv) = r - 1 BY <3>1
    <3>7. SfShape(self, r, Dl)
      BY <2>3, <2>b, <3>2, <3>3, <3>4, <3>5, <3>6, <2>a DEF SfShape
    <3> QED BY <3>7, <2>c, <3>6, <2>a
  <2> QED BY <2>4, <2>5
<1> QED BY <1>1, <1>2 DEF Next

LEMMA SfNoVoteMono == ASSUME NEW V, NEW E, NEW V2, NEW E2, V \subseteq V2,
                             \A w \in V : Children(<<V2, E2>>, w) = Children(<<V, E>>, w), NEW k
                      PROVE SfNoVote(V, E, k) \subseteq SfNoVote(V2, E2, k)
  BY DEF SfNoVote

LEMMA SfNoVoteN == ASSUME NEW V, NEW E, SfGraphOK(V, E), NEW k \in Nat \ {0}
                   PROVE SfNodes(SfNoVote(V, E, k)) \subseteq N
<1>1. \A w \in SfNoVote(V, E, k) : w \in V /\ w # Genesis
  BY SfLeaderGenesis DEF SfNoVote
<1> QED BY <1>1 DEF SfGraphOK, SfNodes

LEMMA SfInitStruct == Init => SfStructInv
<1> SUFFICES ASSUME Init PROVE SfStructOK(vs, es, round) BY DEF SfStructInv
<1>1. vs = {Genesis} /\ es = {} /\ round = [n \in N \ F |-> 0] BY DEF Init
<1>2. IsFiniteSet({Genesis}) BY SFFS!FS_Singleton, SfFinBridge
<1>3. Round(Genesis) = 0 BY SfLeaderGenesis
<1>4. SfGraphOK(vs, es) BY <1>1, <1>2, <1>3 DEF SfGraphOK
<1>5. round \in [N \ F -> Nat] BY <1>1
<1> QED BY <1>1, <1>4, <1>5 DEF SfStructOK

LEMMA SfStructStep == ASSUME SfStructInv, [Next]_vars PROVE SfStructInv'
<1> SUFFICES SfStructOK(vs', es', round') BY DEF SfStructInv
<1>0. SfStructOK(vs, es, round) BY DEF SfStructInv
<1>1. CASE UNCHANGED vars
  BY <1>0, <1>1 DEF vars
<1>2. CASE Next
  <2>1. PICK self \in N, r \in R, Dl \in SUBSET vs : SfShape(self, r, Dl) BY <1>2, SfStepShape
  <2> DEFINE nv == <<self, r>>
  <2>2. r \in Nat \ {0} BY SfRNat
  <2>3. SfGraphOK(vs, es) /\ round \in [N \ F -> Nat] BY <1>0 DEF SfStructOK
  <2>4. /\ SfGraphOK(vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl})
        /\ \A w \in vs : Children(<<vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl}>>, w) = Children(<<vs, es>>, w)
        /\ Children(<<vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl}>>, nv) = Dl
    <3>1. /\ nv \notin vs
          /\ \A pv \in Dl : Round(pv) = r - 1
          /\ r = 1 => Dl = {Genesis}
          /\ r >= 2 => IsQuorum(SfNodes(Dl))
      BY <2>1 DEF SfShape
    <3> QED BY <3>1, <2>2, <2>3, SfGraphStepC
  <2>5. vs' = vs \cup {nv} /\ es' = es \cup {<<nv, pv>> : pv \in Dl} BY <2>1 DEF SfShape
  <2>6. SfGraphOK(vs', es') BY <2>4, <2>5
  <2>7. \A w \in vs : Children(<<vs', es'>>, w) = Children(<<vs, es>>, w) BY <2>4, <2>5
  <2>8. Children(<<vs', es'>>, nv) = Dl BY <2>4, <2>5
  <2>9. nv # Genesis /\ Node(nv) = self /\ Round(nv) = r BY SfVertexBasics
  <2>r. round' = IF self \in N \ F THEN [round EXCEPT ![self] = r] ELSE round
    BY <2>1 DEF SfShape
  <2>10. round' \in [N \ F -> Nat] BY <2>r, <2>2, <2>3
  <2>11. \A n \in N \ F : round[n] <= round'[n]
    <3> SUFFICES ASSUME NEW n \in N \ F PROVE round[n] <= round'[n] OBVIOUS
    <3>1. self \in N \ F => round[self] <= r BY <2>1 DEF SfShape
    <3>2. round[n] \in Nat BY <2>3
    <3> QED BY <3>1, <3>2, <2>r, <2>3, SFTL!SMTT("r10")
  <2>12. \A v \in vs' \ {Genesis} : Node(v) \in N \ F => Round(v) <= round'[Node(v)]
    <3> SUFFICES ASSUME NEW v \in vs' \ {Genesis}, Node(v) \in N \ F PROVE Round(v) <= round'[Node(v)]
      OBVIOUS
    <3>1. CASE v \in vs
      <4>1. Round(v) <= round[Node(v)] BY <3>1, <1>0 DEF SfStructOK
      <4>2. round[Node(v)] <= round'[Node(v)] BY <2>11
      <4>3. Round(v) \in Nat /\ round[Node(v)] \in Nat /\ round'[Node(v)] \in Nat
        BY <3>1, <2>3, <2>10 DEF SfGraphOK
      <4> QED BY <4>1, <4>2, <4>3, SFTL!SMTT("r10")
    <3>2. CASE v = nv
      <4>1. self \in N \ F BY <3>2, <2>9
      <4>2. round'[self] = r BY <4>1, <2>r, <2>3
      <4> QED BY <4>2, <3>2, <2>9, <2>2, SFTL!SMTT("r10")
    <3> QED BY <3>1, <3>2, <2>5
  <2>13. \A v \in vs' \ {Genesis} : (Node(v) \in N \ F /\ Round(v) >= GST /\ Round(v) >= 2) =>
             \A m \in N \ F : <<m, Round(v) - 1>> \in Children(<<vs', es'>>, v)
    <3> SUFFICES ASSUME NEW v \in vs' \ {Genesis}, Node(v) \in N \ F, Round(v) >= GST, Round(v) >= 2,
                        NEW m \in N \ F
                 PROVE <<m, Round(v) - 1>> \in Children(<<vs', es'>>, v)
      OBVIOUS
    <3>1. CASE v \in vs
      <4>1. <<m, Round(v) - 1>> \in Children(<<vs, es>>, v) BY <3>1, <1>0 DEF SfStructOK
      <4> QED BY <4>1, <3>1, <2>7
    <3>2. CASE v = nv
      <4>1. self \in N \ F /\ r >= GST /\ r >= 2 BY <3>2, <2>9
      <4>2. (N \ F) \subseteq SfNodes(Dl) BY <4>1, <2>1 DEF SfShape
      <4>3. PICK pv \in Dl : Node(pv) = m BY <4>2 DEF SfNodes
      <4>4. Round(pv) = r - 1 BY <2>1 DEF SfShape
      <4>5. pv # Genesis BY <4>4, <4>1, <2>2, SfLeaderGenesis, SFTL!SMTT("r10")
      <4>6. pv = <<Node(pv), Round(pv)>> BY <4>5, <2>3 DEF SfGraphOK
      <4>7. pv = <<m, r - 1>> BY <4>6, <4>3, <4>4
      <4> QED BY <4>7, <2>8, <3>2, <2>9
    <3> QED BY <3>1, <3>2, <2>5
  <2>14. \A v \in vs' \ {Genesis} : (Round(v) >= 2 /\ v = LeaderVertex(Round(v))) =>
             \/ LeaderVertex(Round(v) - 1) \in Children(<<vs', es'>>, v)
             \/ IsQuorum(SfNodes(SfNoVote(vs', es', Round(v))) \cup {Node(v)})
    <3> SUFFICES ASSUME NEW v \in vs' \ {Genesis}, Round(v) >= 2, v = LeaderVertex(Round(v))
                 PROVE \/ LeaderVertex(Round(v) - 1) \in Children(<<vs', es'>>, v)
                       \/ IsQuorum(SfNodes(SfNoVote(vs', es', Round(v))) \cup {Node(v)})
      OBVIOUS
    <3>0. Round(v) \in Nat \ {0} /\ Node(v) \in N BY <2>6 DEF SfGraphOK
    <3>a. SfNoVote(vs, es, Round(v)) \subseteq SfNoVote(vs', es', Round(v)) BY <2>5, <2>7, SfNoVoteMono
    <3>b. SfNodes(SfNoVote(vs', es', Round(v))) \cup {Node(v)} \subseteq N BY <3>0, <2>6, SfNoVoteN
    <3>c. SfNodes(SfNoVote(vs, es, Round(v))) \cup {Node(v)} \subseteq SfNodes(SfNoVote(vs', es', Round(v))) \cup {Node(v)}
      BY <3>a DEF SfNodes
    <3>1. CASE v \in vs
      <4>1. \/ LeaderVertex(Round(v) - 1) \in Children(<<vs, es>>, v)
            \/ IsQuorum(SfNodes(SfNoVote(vs, es, Round(v))) \cup {Node(v)})
        BY <3>1, <1>0 DEF SfStructOK
      <4> QED BY <4>1, <3>1, <2>7, <3>b, <3>c, SfQuorumMono
    <3>2. CASE v = nv
      <4>1. Round(v) = r BY <3>2, <2>9
      <4>2. LeaderVertex(r) = <<Leader(r), r>> BY <2>2, SfLeaderVertexBasics, SFTL!SMTT("r10")
      <4>3. Leader(r) = self BY <4>1, <4>2, <3>2
      <4>4. \/ LeaderVertex(r-1) \in Dl
            \/ IsQuorum(SfNodes(SfNoVote(vs, es, r)) \cup {self})
        BY <4>1, <4>3, <2>1 DEF SfShape
      <4> QED BY <4>4, <4>1, <2>8, <3>2, <2>9, <3>b, <3>c, SfQuorumMono
    <3> QED BY <3>1, <3>2, <2>5
  <2> QED BY <2>6, <2>10, <2>12, <2>13, <2>14 DEF SfStructOK
<1> QED BY <1>1, <1>2 DEF Next

LEMMA SfStructSpec == Spec => []SfStructInv
<1>1. Init => SfStructInv BY SfInitStruct
<1>2. SfStructInv /\ [Next]_vars => SfStructInv' BY SfStructStep
<1> QED BY <1>1, <1>2, SFTL!PTL DEF Spec

LEMMA SfStructTypeOK == SfStructInv => TypeOK
<1> SUFFICES ASSUME SfStructInv PROVE TypeOK OBVIOUS
<1>1. SfGraphOK(vs, es) /\ round \in [N \ F -> Nat] BY DEF SfStructInv, SfStructOK
<1>2. \A v \in vs \ {<<>>} : /\ Node(v) \in N /\ Round(v) \in Nat \ {0}
                             /\ \A c \in Children(dag, v) : Round(c) = Round(v) - 1
  <2> SUFFICES ASSUME NEW v \in vs \ {<<>>}
               PROVE /\ Node(v) \in N /\ Round(v) \in Nat \ {0}
                     /\ \A c \in Children(dag, v) : Round(c) = Round(v) - 1
    OBVIOUS
  <2>1. v \in vs \ {Genesis} BY DEF Genesis
  <2>2. \A c \in Children(dag, v) : <<v, c>> \in es BY SfChildrenEq DEF dag
  <2> QED BY <2>1, <2>2, <1>1 DEF SfGraphOK
<1>3. \A e \in es : e = <<e[1], e[2]>> /\ {e[1], e[2]} \subseteq vs BY <1>1 DEF SfGraphOK
<1> QED BY <1>1, <1>2, <1>3 DEF TypeOK

SfCert(V, E, x) == \E S \in SUBSET V :
                     /\ \A w \in S : Round(w) = x + 1 /\ LeaderVertex(x) \in Children(<<V, E>>, w)
                     /\ IsQuorum(SfNodes(S))

SfLogOK(V, E, lg) ==
  /\ DOMAIN lg = N \ F
  /\ \A n \in N \ F : \/ lg[n] = <<>>
                      \/ \E x \in Nat \ {0} : /\ LeaderVertex(x) \in V
                                              /\ SfCert(V, E, x)
                                              /\ lg[n] = Linearize(<<V, E>>, LeaderVertex(x))

SfLogInv == SfLogOK(vs, es, log)

LEMMA SfChildrenChildSet == \A D, w : Children(D, w) = SfChildSet(D, {w})
  BY DEF Children, SfChildSet

LEMMA SfStepGraph == ASSUME SfStructInv, NEW self \in N, NEW r \in R, NEW Dl \in SUBSET vs, SfShape(self, r, Dl)
  PROVE /\ \A w \in vs : Children(<<vs', es'>>, w) = Children(<<vs, es>>, w)
        /\ Children(<<vs', es'>>, <<self, r>>) = Dl
        /\ SfExt(<<vs, es>>, <<vs', es'>>)
        /\ SfGraphOK(vs, es)
        /\ SfGraphOK(vs', es')
        /\ SfWF(<<vs, es>>)
        /\ SfWF(<<vs', es'>>)
        /\ vs' = vs \cup {<<self, r>>}
        /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
        /\ <<self, r>> \notin vs
<1> DEFINE nv == <<self, r>>
<1>1. r \in Nat \ {0} BY SfRNat
<1>2. SfGraphOK(vs, es) BY DEF SfStructInv, SfStructOK
<1>3. /\ nv \notin vs
      /\ \A pv \in Dl : Round(pv) = r - 1
      /\ r = 1 => Dl = {Genesis}
      /\ r >= 2 => IsQuorum(SfNodes(Dl))
      /\ vs' = vs \cup {nv}
      /\ es' = es \cup {<<nv, pv>> : pv \in Dl}
  BY DEF SfShape
<1>4. /\ SfGraphOK(vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl})
      /\ \A w \in vs : Children(<<vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl}>>, w) = Children(<<vs, es>>, w)
      /\ Children(<<vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl}>>, nv) = Dl
      /\ SfExt(<<vs, es>>, <<vs \cup {nv}, es \cup {<<nv, pv>> : pv \in Dl}>>)
  BY <1>1, <1>2, <1>3, SfGraphStepC
<1>5. SfGraphOK(vs', es') BY <1>3, <1>4
<1> QED BY <1>2, <1>3, <1>4, <1>5, SfGraphWF

LEMMA SfCertMono == ASSUME NEW V, NEW E, NEW V2, NEW E2, V \subseteq V2,
                           \A w \in V : Children(<<V2, E2>>, w) = Children(<<V, E>>, w),
                           NEW x, SfCert(V, E, x)
                    PROVE SfCert(V2, E2, x)
<1>1. PICK S \in SUBSET V : /\ \A w \in S : Round(w) = x + 1 /\ LeaderVertex(x) \in Children(<<V, E>>, w)
                            /\ IsQuorum(SfNodes(S))
  BY DEF SfCert
<1> QED BY <1>1 DEF SfCert

LEMMA SfInitLog == Init => SfLogInv
  BY DEF Init, SfLogInv, SfLogOK

LEMMA SfRoundXNotGenesis == ASSUME SfGraphOK(vs, es), NEW u \in vs, NEW x \in Nat \ {0}, Round(u) = x + 1
  PROVE u # Genesis /\ u = <<Node(u), x + 1>> /\ Node(u) \in N
<1>1. u # Genesis BY SfLeaderGenesis, SFTL!SMTT("r10")
<1> QED BY <1>1 DEF SfGraphOK

LEMMA SfLogStep == ASSUME SfStructInv, SfStructInv', SfLogInv, [Next]_vars PROVE SfLogInv'
<1> SUFFICES SfLogOK(vs', es', log') BY DEF SfLogInv
<1>0. SfLogOK(vs, es, log) BY DEF SfLogInv
<1>1. CASE UNCHANGED vars BY <1>0, <1>1 DEF vars
<1>2. CASE Next
  <2>1. PICK self \in N, r \in R, Dl \in SUBSET vs : SfShape(self, r, Dl) /\ SfLogPart(self, r, Dl)
    BY <1>2, SfStepShape
  <2>2. /\ \A w \in vs : Children(<<vs', es'>>, w) = Children(<<vs, es>>, w)
        /\ SfExt(<<vs, es>>, <<vs', es'>>)
        /\ SfGraphOK(vs, es)
        /\ SfGraphOK(vs', es')
        /\ SfWF(<<vs, es>>)
        /\ SfWF(<<vs', es'>>)
        /\ vs' = vs \cup {<<self, r>>}
        /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
        /\ <<self, r>> \notin vs
    BY <2>1, SfStepGraph
  <2>a. Vertices(<<vs, es>>) = vs /\ Vertices(<<vs', es'>>) = vs' /\ Edges(<<vs, es>>) = es /\ Edges(<<vs', es'>>) = es'
    BY DEF Vertices, Edges
  <2>3. \A v \in vs : Linearize(<<vs', es'>>, v) = Linearize(<<vs, es>>, v) BY <2>2, <2>a, SfLinExt
  <2>4. \A x : SfCert(vs, es, x) => SfCert(vs', es', x) BY <2>2, SfCertMono
  <2>5. \A n \in N \ F : \/ log[n] = <<>>
                         \/ \E x \in Nat \ {0} : /\ LeaderVertex(x) \in vs'
                                                 /\ SfCert(vs', es', x)
                                                 /\ log[n] = Linearize(<<vs', es'>>, LeaderVertex(x))
    <3> SUFFICES ASSUME NEW n \in N \ F, log[n] # <<>>
                 PROVE \E x \in Nat \ {0} : /\ LeaderVertex(x) \in vs'
                                            /\ SfCert(vs', es', x)
                                            /\ log[n] = Linearize(<<vs', es'>>, LeaderVertex(x))
      OBVIOUS
    <3>1. PICK x \in Nat \ {0} : /\ LeaderVertex(x) \in vs
                                 /\ SfCert(vs, es, x)
                                 /\ log[n] = Linearize(<<vs, es>>, LeaderVertex(x))
      BY <1>0 DEF SfLogOK
    <3> QED BY <3>1, <2>2, <2>3, <2>4
  <2>6. CASE self \in N \ F /\ r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}))
    <3> DEFINE x == r - 2
    <3> DEFINE S == {pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}
    <3>1. log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))] BY <2>1, <2>6 DEF SfLogPart
    <3>2. x \in Nat \ {0} /\ r - 1 = x + 1 BY <2>6, SfRNat, SFTL!SMTT("r10")
    <3>3. \A pv \in S : pv \in vs /\ Round(pv) = x + 1 BY <2>1, <3>2 DEF SfShape
    <3>4. SfNodes(S) \subseteq N BY <3>3, <3>2, <2>2, SfRoundXNotGenesis DEF SfNodes
    <3>5. PICK m \in SfNodes(S) : m \in N \ F BY <2>6, <3>4, SfQuorumCorrect
    <3>6. PICK pv \in S : Node(pv) = m BY <3>5 DEF SfNodes
    <3>7. <<pv, LeaderVertex(x)>> \in es BY <3>6, <3>3, <2>2 DEF SfExt, Edges, Vertices
    <3>8. LeaderVertex(x) \in vs BY <3>7, <2>2 DEF SfGraphOK
    <3>9. SfCert(vs', es', x)
      <4>1. S \in SUBSET vs' BY <3>3, <2>2
      <4>2. \A w \in S : Round(w) = x + 1 /\ LeaderVertex(x) \in Children(<<vs', es'>>, w)
        BY <3>3, <3>8, <2>2, SfChildrenEq
      <4> QED BY <4>1, <4>2, <2>6 DEF SfCert
    <3>10. Linearize(dag, LeaderVertex(x)) = Linearize(<<vs', es'>>, LeaderVertex(x)) BY <3>8, <2>3 DEF dag
    <3>11. DOMAIN log' = N \ F BY <3>1, <1>0 DEF SfLogOK
    <3>12. \A n \in N \ F : log'[n] = IF n = self THEN Linearize(<<vs', es'>>, LeaderVertex(x)) ELSE log[n]
      BY <3>1, <3>10, <1>0, <2>6 DEF SfLogOK
    <3> QED BY <3>11, <3>12, <3>2, <3>8, <3>9, <2>2, <2>5 DEF SfLogOK
  <2>7. CASE ~(self \in N \ F /\ r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'})))
    <3>1. log' = log BY <2>1, <2>7 DEF SfLogPart
    <3> QED BY <3>1, <2>5, <1>0 DEF SfLogOK
  <2> QED BY <2>6, <2>7
<1> QED BY <1>1, <1>2

LEMMA SfLogSpec == Spec => []SfLogInv
<1>1. Init => SfLogInv BY SfInitLog
<1>2. SfStructInv /\ SfStructInv' /\ SfLogInv /\ [Next]_vars => SfLogInv' BY SfLogStep
<1>3. Spec => []SfStructInv BY SfStructSpec
<1> QED BY <1>1, <1>2, <1>3, SFTL!PTL DEF Spec

LEMMA SfCommitChain == ASSUME SfStructInv, NEW x \in Nat \ {0}, SfCert(vs, es, x)
  PROVE \A w \in vs : IsLeader(w) /\ Round(w) > x => LeaderVertex(x) \in SfReach(<<vs, es>>, {w})
<1> DEFINE D == <<vs, es>>
<1> DEFINE l == LeaderVertex(x)
<1>0. SfGraphOK(vs, es) /\ SfWF(D) BY SfGraphWF DEF SfStructInv, SfStructOK
<1>a. Vertices(D) = vs /\ Edges(D) = es BY DEF Vertices, Edges
<1>b. (x + 1) - 1 = x /\ x + 1 >= 2 BY SFTL!SMTT("r10")
<1>1. PICK S \in SUBSET vs : /\ \A w \in S : Round(w) = x + 1 /\ l \in Children(D, w)
                            /\ IsQuorum(SfNodes(S))
  BY DEF SfCert
<1>2. \A u \in vs : Round(u) = x + 1 => u # Genesis /\ u = <<Node(u), x + 1>> /\ Node(u) \in N
  BY <1>0, SfRoundXNotGenesis
<1>3. SfNodes(S) \subseteq N BY <1>1, <1>2 DEF SfNodes
<1>4. \A w \in vs : Round(w) = x + 2 => l \in SfReach(D, {w})
  <2> SUFFICES ASSUME NEW w \in vs, Round(w) = x + 2 PROVE l \in SfReach(D, {w})
    OBVIOUS
  <2>1. Round(w) >= 2 BY SFTL!SMTT("r10")
  <2>2. IsQuorum(SfNodes(Children(D, w))) BY <2>1, <1>0 DEF SfGraphOK
  <2>3. \A c \in Children(D, w) : c \in vs /\ Round(c) = x + 1
    <3> SUFFICES ASSUME NEW c \in Children(D, w) PROVE c \in vs /\ Round(c) = x + 1
      OBVIOUS
    <3>1. c \in vs /\ <<w, c>> \in es BY SfChildrenEq
    <3>2. Round(c) = Round(w) - 1 BY <3>1, <1>0 DEF SfGraphOK
    <3> QED BY <3>1, <3>2, SFTL!SMTT("r10")
  <2>4. SfNodes(Children(D, w)) \subseteq N BY <2>3, <1>2 DEF SfNodes
  <2>5. PICK m \in N \ F : m \in SfNodes(Children(D, w)) /\ m \in SfNodes(S)
    BY <2>2, <1>1, <2>4, <1>3, SfQuorumIntersect
  <2>6. PICK c \in Children(D, w) : Node(c) = m BY <2>5 DEF SfNodes
  <2>7. PICK u \in S : Node(u) = m BY <2>5 DEF SfNodes
  <2>8. c = u BY <2>3, <1>2, <1>1, <2>6, <2>7
  <2>9. l \in Children(D, u) BY <1>1
  <2>10. u \in SfReach(D, {w}) BY <2>8, <2>6, SfChildInReach, SfChildrenChildSet
  <2>11. l \in SfReach(D, {u}) BY <2>9, SfChildInReach, SfChildrenChildSet
  <2> QED BY <2>10, <2>11, SfReachTrans
<1>5. \A w \in vs : Round(w) >= x + 2 => l \in SfReach(D, {w})
  <2> DEFINE Good == {w \in vs : Round(w) >= x + 2 => l \in SfReach(D, {w})}
  <2>0. \A w \in vs : Round(w) \in Nat BY <1>0, <1>a DEF SfWF
  <2>1. \A w \in vs : (\A u \in vs : Round(u) < Round(w) => u \in Good) => w \in Good
    <3> SUFFICES ASSUME NEW w \in vs, \A u \in vs : Round(u) < Round(w) => u \in Good, Round(w) >= x + 2
                 PROVE l \in SfReach(D, {w})
      BY DEF Good
    <3>1. CASE Round(w) = x + 2 BY <3>1, <1>4
    <3>2. CASE Round(w) # x + 2
      <4>1. Round(w) > x + 2 BY <3>2, <2>0, SFTL!SMTT("r10")
      <4>2. w # Genesis BY <4>1, SfLeaderGenesis, SFTL!SMTT("r10")
      <4>3. PICK c \in vs : <<w, c>> \in es BY <4>2, <1>0, <1>a DEF SfWF
      <4>4. Round(c) = Round(w) - 1 BY <4>3, <1>0 DEF SfGraphOK
      <4>5. Round(c) < Round(w) /\ Round(c) >= x + 2 BY <4>1, <4>4, <2>0, SFTL!SMTT("r10")
      <4>6. c \in Good BY <4>5
      <4>7. l \in SfReach(D, {c}) BY <4>6, <4>5 DEF Good
      <4>8. c \in SfReach(D, {w}) BY <4>3, <1>a, SfChildInReach DEF SfChildSet
      <4> QED BY <4>7, <4>8, SfReachTrans
    <3> QED BY <3>1, <3>2
  <2>2. vs \subseteq Good BY <2>0, <2>1, SfRoundInd
  <2> QED BY <2>2 DEF Good
<1>6. \A w \in vs : IsLeader(w) /\ Round(w) = x + 1 => l \in SfReach(D, {w})
  <2> SUFFICES ASSUME NEW w \in vs, IsLeader(w), Round(w) = x + 1 PROVE l \in SfReach(D, {w})
    OBVIOUS
  <2>1. w # Genesis /\ w = <<Node(w), x + 1>> /\ Node(w) \in N BY <1>2
  <2>2. w = LeaderVertex(Round(w)) BY DEF IsLeader
  <2>3. LeaderVertex(Round(w) - 1) = l BY <1>b
  <2>4. \/ l \in Children(D, w)
        \/ IsQuorum(SfNodes(SfNoVote(vs, es, x + 1)) \cup {Node(w)})
    BY <2>1, <2>2, <2>3, <1>b DEF SfStructInv, SfStructOK
  <2>5. l \in Children(D, w)
    <3>1. CASE l \in Children(D, w) BY <3>1
    <3>2. CASE IsQuorum(SfNodes(SfNoVote(vs, es, x + 1)) \cup {Node(w)})
      <4>1. SfNodes(SfNoVote(vs, es, x + 1)) \cup {Node(w)} \subseteq N BY <1>0, <2>1, SfNoVoteN
      <4>2. PICK m \in N \ F : m \in SfNodes(SfNoVote(vs, es, x + 1)) \cup {Node(w)} /\ m \in SfNodes(S)
        BY <3>2, <4>1, <1>1, <1>3, SfQuorumIntersect
      <4>3. PICK u \in S : Node(u) = m BY <4>2 DEF SfNodes
      <4>4. u = <<m, x + 1>> /\ l \in Children(D, u) BY <4>3, <1>1, <1>2
      <4>5. CASE m = Node(w)
        <5>1. u = w BY <4>4, <4>5, <2>1
        <5> QED BY <5>1, <4>4
      <4>6. CASE m # Node(w)
        <5>1. PICK w2 \in SfNoVote(vs, es, x + 1) : Node(w2) = m BY <4>2, <4>6 DEF SfNodes
        <5>2. w2 \in vs /\ Round(w2) = x + 1 /\ l \notin Children(D, w2) BY <5>1, <1>b DEF SfNoVote
        <5>3. w2 = <<m, x + 1>> BY <5>2, <5>1, <1>2
        <5> QED BY <5>3, <5>2, <4>4
      <4> QED BY <4>5, <4>6
    <3> QED BY <3>1, <3>2, <2>4
  <2> QED BY <2>5, SfChildInReach, SfChildrenChildSet
<1> SUFFICES ASSUME NEW w \in vs, IsLeader(w), Round(w) > x PROVE l \in SfReach(D, {w})
  OBVIOUS
<1>7. Round(w) \in Nat BY <1>0, <1>a DEF SfWF
<1>8. Round(w) = x + 1 \/ Round(w) >= x + 2 BY <1>7, SFTL!SMTT("r10")
<1> QED BY <1>8, <1>5, <1>6

LEMMA SfPrefixCompatible == ASSUME NEW X, NEW s1 \in Seq(X), NEW s2 \in Seq(X), SfIsPrefix(s1, s2)
  PROVE Compatible(s1, s2) /\ Compatible(s2, s1)
<1>1. Len(s1) \in Nat /\ Len(s2) \in Nat /\ Len(s1) <= Len(s2) BY DEF SfIsPrefix
<1>2. Min({Len(s1), Len(s2)}) = Len(s1) BY <1>1, SfMinPair
<1>3. Min({Len(s2), Len(s1)}) = Len(s1)
  <2>1. Min({Len(s2), Len(s1)}) = IF Len(s2) <= Len(s1) THEN Len(s2) ELSE Len(s1) BY <1>1, SfMinPair
  <2> QED BY <2>1, <1>1, SFTL!SMTT("r10")
<1>4. \A i \in 1..Len(s1) : s1[i] = s2[i] BY DEF SfIsPrefix
<1> QED BY <1>2, <1>3, <1>4 DEF Compatible

LEMMA SfEmptyCompatible == ASSUME NEW X, NEW s \in Seq(X) PROVE Compatible(<<>>, s) /\ Compatible(s, <<>>)
<1>1. Len(<<>>) = 0 /\ Len(s) \in Nat OBVIOUS
<1>2. Min({0, Len(s)}) = 0 /\ Min({Len(s), 0}) = 0
  <2>1. Min({0, Len(s)}) = IF 0 <= Len(s) THEN 0 ELSE Len(s) BY <1>1, SfMinPair
  <2>2. Min({Len(s), 0}) = IF Len(s) <= 0 THEN Len(s) ELSE 0 BY <1>1, SfMinPair
  <2> QED BY <2>1, <2>2, <1>1, SFTL!SMTT("r10")
<1> QED BY <1>1, <1>2 DEF Compatible

LEMMA SfAgreeFromInv == ASSUME SfStructInv, SfLogInv PROVE Agreement
<1> SUFFICES ASSUME NEW n1 \in N \ F, NEW n2 \in N \ F PROVE Compatible(log[n1], log[n2])
  BY DEF Agreement
<1> DEFINE D == <<vs, es>>
<1>0. SfGraphOK(vs, es) /\ SfWF(D) BY SfGraphWF DEF SfStructInv, SfStructOK
<1>a. Vertices(D) = vs BY DEF Vertices
<1>1. \A n \in N \ F : /\ log[n] \in Seq(vs)
                       /\ \/ log[n] = <<>>
                          \/ \E x \in Nat \ {0} : /\ LeaderVertex(x) \in vs
                                                  /\ SfCert(vs, es, x)
                                                  /\ log[n] = Linearize(D, LeaderVertex(x))
  <2> SUFFICES ASSUME NEW n \in N \ F
               PROVE /\ log[n] \in Seq(vs)
                     /\ \/ log[n] = <<>>
                        \/ \E x \in Nat \ {0} : /\ LeaderVertex(x) \in vs
                                                /\ SfCert(vs, es, x)
                                                /\ log[n] = Linearize(D, LeaderVertex(x))
    OBVIOUS
  <2>1. \/ log[n] = <<>>
        \/ \E x \in Nat \ {0} : /\ LeaderVertex(x) \in vs
                                /\ SfCert(vs, es, x)
                                /\ log[n] = Linearize(D, LeaderVertex(x))
    BY DEF SfLogInv, SfLogOK
  <2>2. log[n] \in Seq(vs)
    <3>1. CASE log[n] = <<>> BY <3>1
    <3>2. CASE log[n] # <<>>
      <4>1. PICK x \in Nat \ {0} : LeaderVertex(x) \in vs /\ log[n] = Linearize(D, LeaderVertex(x))
        BY <2>1, <3>2
      <4> QED BY <4>1, <1>0, <1>a, SfLinType
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>2. ASSUME NEW y1 \in Nat \ {0}, NEW y2 \in Nat \ {0}, y1 <= y2,
             LeaderVertex(y1) \in vs, SfCert(vs, es, y1), LeaderVertex(y2) \in vs
      PROVE SfIsPrefix(Linearize(D, LeaderVertex(y1)), Linearize(D, LeaderVertex(y2)))
  <2>1. \A w \in vs : IsLeader(w) /\ Round(w) > y1 => LeaderVertex(y1) \in SfReach(D, {w})
    BY <1>2, SfCommitChain
  <2>2. IsLeader(LeaderVertex(y1)) /\ Round(LeaderVertex(y1)) = y1 BY SfLeaderVertexBasics
  <2>3. IsLeader(LeaderVertex(y2)) /\ Round(LeaderVertex(y2)) = y2 BY SfLeaderVertexBasics
  <2>4. \A w \in vs : IsLeader(w) /\ Round(w) > Round(LeaderVertex(y1)) => LeaderVertex(y1) \in SfReach(D, {w})
    BY <2>1, <2>2
  <2>5. \A w \in Vertices(D) : IsLeader(w) /\ Round(w) >= Round(LeaderVertex(y1))
           => SfIsPrefix(Linearize(D, LeaderVertex(y1)), Linearize(D, w))
    BY <1>0, <1>a, <1>2, <2>2, <2>4, SfLinPrefix
  <2> QED BY <2>5, <2>2, <2>3, <1>2, <1>a
<1>3. CASE log[n1] = <<>> BY <1>3, <1>1, SfEmptyCompatible
<1>4. CASE log[n2] = <<>> BY <1>4, <1>1, SfEmptyCompatible
<1>5. CASE log[n1] # <<>> /\ log[n2] # <<>>
  <2>1. PICK x1 \in Nat \ {0} : /\ LeaderVertex(x1) \in vs
                                /\ SfCert(vs, es, x1)
                                /\ log[n1] = Linearize(D, LeaderVertex(x1))
    BY <1>5, <1>1
  <2>2. PICK x2 \in Nat \ {0} : /\ LeaderVertex(x2) \in vs
                                /\ SfCert(vs, es, x2)
                                /\ log[n2] = Linearize(D, LeaderVertex(x2))
    BY <1>5, <1>1
  <2>3. CASE x1 <= x2
    <3>1. SfIsPrefix(log[n1], log[n2]) BY <2>1, <2>2, <2>3, <1>2
    <3> QED BY <3>1, <1>1, SfPrefixCompatible
  <2>4. CASE ~(x1 <= x2)
    <3>0. x2 <= x1 BY <2>4, SFTL!SMTT("r10")
    <3>1. SfIsPrefix(log[n2], log[n1]) BY <2>1, <2>2, <3>0, <1>2
    <3> QED BY <3>1, <1>1, SfPrefixCompatible
  <2> QED BY <2>3, <2>4
<1> QED BY <1>3, <1>4, <1>5

LEMMA SfGSTFacts == ASSUME SfStructInv, NEW k \in R, k >= GST, Leader(k) \notin F
  PROVE /\ k \in Nat \ {0}
        /\ Leader(k) \in N \ F
        /\ LeaderVertex(k) = <<Leader(k), k>>
        /\ \A c \in vs : (Node(c) \in N \ F /\ Round(c) = k + 1) => LeaderVertex(k) \in Children(<<vs, es>>, c)
<1>1. k \in Nat \ {0} BY SfRNat
<1>2. Leader(k) \in N \ F BY RoundLeadersAreNodes
<1>3. LeaderVertex(k) = <<Leader(k), k>> BY <1>1, SfLeaderVertexBasics, SFTL!SMTT("r10")
<1>4. \A c \in vs : (Node(c) \in N \ F /\ Round(c) = k + 1) => LeaderVertex(k) \in Children(<<vs, es>>, c)
  <2> SUFFICES ASSUME NEW c \in vs, Node(c) \in N \ F, Round(c) = k + 1
               PROVE LeaderVertex(k) \in Children(<<vs, es>>, c)
    OBVIOUS
  <2>0. SfGraphOK(vs, es) BY DEF SfStructInv, SfStructOK
  <2>1. c # Genesis BY <1>1, <2>0, SfRoundXNotGenesis
  <2>2. Round(c) >= GST /\ Round(c) >= 2 /\ Round(c) - 1 = k
    BY <1>1, GSTIsARoundNumber, SFTL!SMTT("r10")
  <2>3. \A m \in N \ F : <<m, Round(c) - 1>> \in Children(<<vs, es>>, c)
    BY <2>1, <2>2 DEF SfStructInv, SfStructOK
  <2> QED BY <2>3, <2>2, <1>2, <1>3
<1> QED BY <1>1, <1>2, <1>3, <1>4

LEMMA SfGSTReach == ASSUME SfStructInv, NEW k \in R, k >= GST, Leader(k) \notin F
  PROVE \A w \in vs : Round(w) >= k + 2 => LeaderVertex(k) \in SfReach(<<vs, es>>, {w})
<1> DEFINE D == <<vs, es>>
<1> DEFINE l == LeaderVertex(k)
<1>0. SfGraphOK(vs, es) /\ SfWF(D) BY SfGraphWF DEF SfStructInv, SfStructOK
<1>a. Vertices(D) = vs /\ Edges(D) = es BY DEF Vertices, Edges
<1>f. /\ k \in Nat \ {0}
      /\ \A c \in vs : (Node(c) \in N \ F /\ Round(c) = k + 1) => l \in Children(D, c)
  BY SfGSTFacts
<1>1. \A w \in vs : Round(w) = k + 2 => l \in SfReach(D, {w})
  <2> SUFFICES ASSUME NEW w \in vs, Round(w) = k + 2 PROVE l \in SfReach(D, {w})
    OBVIOUS
  <2>1. Round(w) >= 2 BY <1>f, SFTL!SMTT("r10")
  <2>2. IsQuorum(SfNodes(Children(D, w))) BY <2>1, <1>0 DEF SfGraphOK
  <2>3. \A c \in Children(D, w) : c \in vs /\ Round(c) = k + 1
    <3> SUFFICES ASSUME NEW c \in Children(D, w) PROVE c \in vs /\ Round(c) = k + 1
      OBVIOUS
    <3>1. c \in vs /\ <<w, c>> \in es BY SfChildrenEq
    <3>2. Round(c) = Round(w) - 1 BY <3>1, <1>0 DEF SfGraphOK
    <3> QED BY <3>1, <3>2, <1>f, SFTL!SMTT("r10")
  <2>4. SfNodes(Children(D, w)) \subseteq N BY <2>3, <1>f, <1>0, SfRoundXNotGenesis DEF SfNodes
  <2>5. PICK m \in SfNodes(Children(D, w)) : m \in N \ F BY <2>2, <2>4, SfQuorumCorrect
  <2>6. PICK c \in Children(D, w) : Node(c) = m BY <2>5 DEF SfNodes
  <2>7. l \in Children(D, c) BY <2>6, <2>5, <2>3, <1>f
  <2>8. c \in SfReach(D, {w}) BY <2>6, SfChildInReach, SfChildrenChildSet
  <2>9. l \in SfReach(D, {c}) BY <2>7, SfChildInReach, SfChildrenChildSet
  <2> QED BY <2>8, <2>9, SfReachTrans
<1>2. \A w \in vs : Round(w) >= k + 2 => l \in SfReach(D, {w})
  <2> DEFINE Good == {w \in vs : Round(w) >= k + 2 => l \in SfReach(D, {w})}
  <2>0. \A w \in vs : Round(w) \in Nat BY <1>0, <1>a DEF SfWF
  <2>1. \A w \in vs : (\A u \in vs : Round(u) < Round(w) => u \in Good) => w \in Good
    <3> SUFFICES ASSUME NEW w \in vs, \A u \in vs : Round(u) < Round(w) => u \in Good, Round(w) >= k + 2
                 PROVE l \in SfReach(D, {w})
      BY DEF Good
    <3>1. CASE Round(w) = k + 2 BY <3>1, <1>1
    <3>2. CASE Round(w) # k + 2
      <4>1. Round(w) > k + 2 BY <3>2, <2>0, <1>f, SFTL!SMTT("r10")
      <4>2. w # Genesis BY <4>1, <1>f, SfLeaderGenesis, SFTL!SMTT("r10")
      <4>3. PICK c \in vs : <<w, c>> \in es BY <4>2, <1>0, <1>a DEF SfWF
      <4>4. Round(c) = Round(w) - 1 BY <4>3, <1>0 DEF SfGraphOK
      <4>5. Round(c) < Round(w) /\ Round(c) >= k + 2 BY <4>1, <4>4, <2>0, <1>f, SFTL!SMTT("r10")
      <4>6. c \in Good BY <4>5
      <4>7. l \in SfReach(D, {c}) BY <4>6, <4>5 DEF Good
      <4>8. c \in SfReach(D, {w}) BY <4>3, <1>a, SfChildInReach DEF SfChildSet
      <4> QED BY <4>7, <4>8, SfReachTrans
    <3> QED BY <3>1, <3>2
  <2>2. vs \subseteq Good BY <2>0, <2>1, SfRoundInd
  <2> QED BY <2>2 DEF Good
<1> QED BY <1>2

LEMMA SfGSTNextLeader == ASSUME SfStructInv, NEW k \in R, k >= GST, Leader(k) \notin F,
                                LeaderVertex(k+1) \in vs
  PROVE LeaderVertex(k) \in Children(<<vs, es>>, LeaderVertex(k+1))
<1> DEFINE D == <<vs, es>>
<1> DEFINE w == LeaderVertex(k+1)
<1>0. SfGraphOK(vs, es) BY DEF SfStructInv, SfStructOK
<1>f. /\ k \in Nat \ {0}
      /\ \A c \in vs : (Node(c) \in N \ F /\ Round(c) = k + 1) => LeaderVertex(k) \in Children(D, c)
  BY SfGSTFacts
<1>1. k + 1 \in Nat /\ (k + 1) - 1 = k /\ k + 1 >= 2 BY <1>f, SFTL!SMTT("r10")
<1>2. Round(w) = k + 1 /\ IsLeader(w) BY <1>1, SfLeaderVertexBasics
<1>3. w # Genesis /\ w = <<Node(w), k + 1>> /\ Node(w) \in N BY <1>2, <1>f, <1>0, SfRoundXNotGenesis
<1>4. w = LeaderVertex(Round(w)) BY <1>2 DEF IsLeader
<1>5. \/ LeaderVertex(k) \in Children(D, w)
      \/ IsQuorum(SfNodes(SfNoVote(vs, es, k + 1)) \cup {Node(w)})
  BY <1>1, <1>2, <1>3, <1>4 DEF SfStructInv, SfStructOK
<1>6. CASE IsQuorum(SfNodes(SfNoVote(vs, es, k + 1)) \cup {Node(w)})
  <2>1. SfNodes(SfNoVote(vs, es, k + 1)) \cup {Node(w)} \subseteq N BY <1>0, <1>1, <1>3, SfNoVoteN
  <2>2. PICK m \in SfNodes(SfNoVote(vs, es, k + 1)) \cup {Node(w)} : m \in N \ F
    BY <1>6, <2>1, SfQuorumCorrect
  <2>3. CASE m = Node(w) BY <2>2, <2>3, <1>2, <1>f
  <2>4. CASE m # Node(w)
    <3>1. PICK w2 \in SfNoVote(vs, es, k + 1) : Node(w2) = m BY <2>2, <2>4 DEF SfNodes
    <3>2. w2 \in vs /\ Round(w2) = k + 1 /\ LeaderVertex(k) \notin Children(D, w2) BY <3>1, <1>1 DEF SfNoVote
    <3> QED BY <3>1, <3>2, <2>2, <1>f
  <2> QED BY <2>3, <2>4
<1> QED BY <1>5, <1>6

LEMMA SfLiveChain == ASSUME SfStructInv, NEW k \in R, k >= GST, Leader(k) \notin F,
                            NEW y \in Nat, y >= k, LeaderVertex(y) \in vs
  PROVE LeaderVertex(k) \in SfHist(<<vs, es>>, LeaderVertex(y))
<1>f. k \in Nat \ {0} BY SfRNat
<1>1. CASE y = k BY <1>1 DEF SfHist
<1>2. CASE y = k + 1
  <2>1. LeaderVertex(k) \in Children(<<vs, es>>, LeaderVertex(y)) BY <1>2, SfGSTNextLeader
  <2> QED BY <2>1, SfChildInReach, SfChildrenChildSet DEF SfHist
<1>3. CASE y >= k + 2
  <2>1. Round(LeaderVertex(y)) = y BY SfLeaderVertexBasics
  <2> QED BY <2>1, <1>3, SfGSTReach DEF SfHist
<1> QED BY <1>1, <1>2, <1>3, <1>f, SFTL!SMTT("r10")

SfLogDom == DOMAIN log = N \ F

LEMMA SfLogDomStep == ASSUME SfStructInv, SfLogDom, [Next]_vars PROVE SfLogDom'
<1>1. CASE UNCHANGED vars BY <1>1 DEF vars, SfLogDom
<1>2. CASE Next
  <2>1. PICK self \in N, r \in R, Dl \in SUBSET vs : SfShape(self, r, Dl) /\ SfLogPart(self, r, Dl)
    BY <1>2, SfStepShape
  <2> QED BY <2>1 DEF SfLogPart, SfLogDom
<1> QED BY <1>1, <1>2

LEMMA SfLogDomSpec == Spec => []SfLogDom
<1>1. Init => SfLogDom BY DEF Init, SfLogDom
<1>2. SfStructInv /\ SfLogDom /\ [Next]_vars => SfLogDom' BY SfLogDomStep
<1>3. Spec => []SfStructInv BY SfStructSpec
<1> QED BY <1>1, <1>2, <1>3, SFTL!PTL DEF Spec

LEMMA SfInitLive == Init => Liveness
<1> SUFFICES ASSUME Init, NEW k \in R, k >= GST, Leader(k) \notin F, NEW n \in N \ F, round[n] >= k + 2
             PROVE FALSE
  BY DEF Liveness
<1>1. round[n] = 0 BY DEF Init
<1>2. k \in Nat \ {0} BY SfRNat
<1> QED BY <1>1, <1>2, SFTL!SMTT("r10")

LEMMA SfLiveStep == ASSUME SfStructInv, SfStructInv', SfLogDom, Liveness, [Next]_vars PROVE Liveness'
<1>1. CASE UNCHANGED vars BY <1>1 DEF vars, Liveness
<1>2. CASE Next
  <2>1. PICK self \in N, r \in R, Dl \in SUBSET vs : SfShape(self, r, Dl) /\ SfLogPart(self, r, Dl)
    BY <1>2, SfStepShape
  <2>2. /\ \A w \in vs : Children(<<vs', es'>>, w) = Children(<<vs, es>>, w)
        /\ SfExt(<<vs, es>>, <<vs', es'>>)
        /\ SfGraphOK(vs, es)
        /\ SfWF(<<vs, es>>)
        /\ vs' = vs \cup {<<self, r>>}
        /\ es' = es \cup {<<<<self, r>>, pv>> : pv \in Dl}
        /\ <<self, r>> \notin vs
    BY <2>1, SfStepGraph
  <2>a. Vertices(<<vs, es>>) = vs /\ Edges(<<vs, es>>) = es BY DEF Vertices, Edges
  <2>r. round' = IF self \in N \ F THEN [round EXCEPT ![self] = r] ELSE round BY <2>1 DEF SfShape
  <2>s. /\ round \in [N \ F -> Nat]
        /\ \A v \in vs \ {Genesis} : Node(v) \in N \ F => Round(v) <= round[Node(v)]
    BY DEF SfStructInv, SfStructOK
  <2>3. CASE self \notin N \ F
    <3>1. round' = round /\ log' = log BY <2>r, <2>3, <2>1 DEF SfLogPart
    <3> QED BY <3>1 DEF Liveness
  <2>4. CASE self \in N \ F
    <3> SUFFICES ASSUME NEW k \in R, k >= GST, Leader(k) \notin F, NEW n \in N \ F, round'[n] >= k + 2
                 PROVE \E i \in DOMAIN log'[n] : log'[n][i] = LeaderVertex(k)
      BY DEF Liveness
    <3>0. k \in Nat \ {0} /\ r \in Nat \ {0} BY SfRNat
    <3>c. DOMAIN log = N \ F BY DEF SfLogDom
    <3>1. CASE n # self
      <4>1. round'[n] = round[n] BY <3>1, <2>r, <2>4, <2>s
      <4>2. log'[n] = log[n] BY <3>1, <2>1, <3>c DEF SfLogPart
      <4> QED BY <4>1, <4>2 DEF Liveness
    <3>2. CASE n = self
      <4>1. round'[self] = r BY <2>r, <2>4, <2>s
      <4>2. r >= k + 2 BY <4>1, <3>2
      <4>3. CASE r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}))
        <5> DEFINE S == {pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}
        <5> DEFINE y == r - 2
        <5>1. log' = [log EXCEPT ![self] = Linearize(dag, LeaderVertex(r-2))] BY <2>1, <2>4, <4>3 DEF SfLogPart
        <5>2. y \in Nat \ {0} /\ y >= k /\ r - 1 = y + 1 BY <4>2, <3>0, SFTL!SMTT("r10")
        <5>3. \A pv \in S : pv \in vs /\ Round(pv) = y + 1 BY <2>1, <5>2 DEF SfShape
        <5>4. SfNodes(S) \subseteq N BY <5>3, <5>2, <2>2, SfRoundXNotGenesis DEF SfNodes
        <5>5. PICK m \in SfNodes(S) : m \in N \ F BY <4>3, <5>4, SfQuorumCorrect
        <5>6. PICK pv \in S : Node(pv) = m BY <5>5 DEF SfNodes
        <5>7. <<pv, LeaderVertex(y)>> \in es BY <5>6, <5>3, <2>2 DEF SfExt, Edges, Vertices
        <5>8. LeaderVertex(y) \in vs BY <5>7, <2>2 DEF SfGraphOK
        <5>9. LeaderVertex(k) \in SfHist(<<vs, es>>, LeaderVertex(y)) BY <5>2, <5>8, SfLiveChain
        <5>10. LeaderVertex(k) # Genesis
          <6>1. LeaderVertex(k) = <<Leader(k), k>> BY <3>0, SfLeaderVertexBasics, SFTL!SMTT("r10")
          <6>2. <<Leader(k), k>> # Genesis BY SfVertexBasics
          <6> QED BY <6>1, <6>2
        <5>11. \E i \in 1..Len(Linearize(<<vs, es>>, LeaderVertex(y))) : Linearize(<<vs, es>>, LeaderVertex(y))[i] = LeaderVertex(k)
          BY <5>8, <5>9, <5>10, <2>2, <2>a, SfLinRange
        <5>12. Linearize(<<vs, es>>, LeaderVertex(y)) \in Seq(vs) BY <5>8, <2>2, <2>a, SfLinType
        <5>13. log'[self] = Linearize(<<vs, es>>, LeaderVertex(y)) BY <5>1, <3>c, <2>4 DEF dag
        <5> QED BY <5>11, <5>12, <5>13, <3>2
      <4>4. CASE ~(r > 2 /\ IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'})))
        <5>1. log' = log BY <2>1, <4>4 DEF SfLogPart
        <5>2. CASE round[self] >= k + 2 BY <5>1, <5>2, <3>2 DEF Liveness
        <5>3. CASE ~(round[self] >= k + 2)
          <6>1. r >= GST /\ r >= 2 BY <4>2, <3>0, GSTIsARoundNumber, SFTL!SMTT("r10")
          <6>2. (N \ F) \subseteq SfNodes(Dl) BY <6>1, <2>4, <2>1 DEF SfShape
          <6>3. PICK pv0 \in Dl : Node(pv0) = self BY <6>2, <2>4 DEF SfNodes
          <6>4. pv0 \in vs /\ Round(pv0) = r - 1 BY <2>1 DEF SfShape
          <6>5. pv0 # Genesis BY <6>4, <6>1, <3>0, SfLeaderGenesis, SFTL!SMTT("r10")
          <6>6. Round(pv0) <= round[self] BY <6>3, <6>4, <6>5, <2>4, <2>s
          <6>7. round[self] \in Nat BY <2>4, <2>s
          <6>8. r = k + 2 /\ r > 2 /\ r - 2 = k /\ r - 1 = k + 1 BY <6>6, <6>4, <6>7, <5>3, <4>2, <3>0, SFTL!SMTT("r10")
          <6>9. (N \ F) \subseteq SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'})
            <7> SUFFICES ASSUME NEW m \in N \ F PROVE m \in SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'})
              OBVIOUS
            <7>1. PICK pv \in Dl : Node(pv) = m BY <6>2 DEF SfNodes
            <7>2. pv \in vs /\ Round(pv) = k + 1 BY <2>1, <6>8 DEF SfShape
            <7>3. LeaderVertex(k) \in Children(<<vs, es>>, pv) BY <7>1, <7>2, SfGSTFacts
            <7>4. <<pv, LeaderVertex(k)>> \in es BY <7>3, SfChildrenEq
            <7>5. <<pv, LeaderVertex(r-2)>> \in es' BY <7>4, <6>8, <2>2
            <7> QED BY <7>1, <7>5 DEF SfNodes
          <6>10. SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}) \subseteq N
            <7>1. \A pv \in Dl : pv \in vs /\ Round(pv) = k + 1 BY <2>1, <6>8 DEF SfShape
            <7> QED BY <7>1, <3>0, <2>2, SfRoundXNotGenesis DEF SfNodes
          <6>11. IsQuorum(SfNodes({pv \in Dl : <<pv, LeaderVertex(r-2)>> \in es'}))
            BY <6>9, <6>10, CorrectNodesFormQuorum, SfQuorumMono
          <6> QED BY <6>11, <6>8, <4>4
        <5> QED BY <5>2, <5>3
      <4> QED BY <4>3, <4>4
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>3, <2>4
<1> QED BY <1>1, <1>2

LEMMA SfLiveSpec == Spec => []Liveness
<1>1. Init => Liveness BY SfInitLive
<1>2. SfStructInv /\ SfStructInv' /\ SfLogDom /\ Liveness /\ [Next]_vars => Liveness' BY SfLiveStep
<1>3. Spec => []SfStructInv BY SfStructSpec
<1>4. Spec => []SfLogDom BY SfLogDomSpec
<1> QED BY <1>1, <1>2, <1>3, <1>4, SFTL!PTL DEF Spec

LEMMA SfAgreeSpec == Spec => []Agreement
<1>1. Spec => []SfStructInv BY SfStructSpec
<1>2. Spec => []SfLogInv BY SfLogSpec
<1>3. SfStructInv /\ SfLogInv => Agreement BY SfAgreeFromInv
<1> QED BY <1>1, <1>2, <1>3, SFTL!PTL

LEMMA SfTypeSpec == Spec => []TypeOK
<1>1. Spec => []SfStructInv BY SfStructSpec
<1>2. SfStructInv => TypeOK BY SfStructTypeOK
<1> QED BY <1>1, <1>2, SFTL!PTL
\* END AGENT HELPERS

THEOREM TypeOKCorrect == Spec => []TypeOK
\* BEGIN AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_TypeOKCorrect.tla
BY SfTypeSpec
\* END AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_TypeOKCorrect.tla

THEOREM AgreementCorrect == Spec => []Agreement
\* BEGIN AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_AgreementCorrect.tla
BY SfAgreeSpec
\* END AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_AgreementCorrect.tla

THEOREM LivenessCorrect == Spec => []Liveness
\* BEGIN AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_LivenessCorrect.tla
BY SfLiveSpec
\* END AGENT PROOF tlaplus_examples_dag-consensus/Sailfish_LivenessCorrect.tla
====
