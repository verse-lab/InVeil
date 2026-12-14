---- MODULE btree ----
EXTENDS btreeDefs

\* BEGIN AGENT HELPERS
LOCAL FST == INSTANCE FiniteSetTheorems
LOCAL NI == INSTANCE NaturalsInduction
LOCAL WFI == INSTANCE WellFoundedInduction
LOCAL TLP == INSTANCE TLAPS

LEMMA BridgeFin == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF FST!IsFiniteSet, IsFiniteSet
LEMMA BridgeCard == \A S : FST!Cardinality(S) = Cardinality(S)
  BY DEF FST!Cardinality, Cardinality

LEMMA KeyIrrefl == \A x \in Keys : ~(x < x)
  BY KeysAreOrdered DEF IsStrictlyTotallyOrderedUnder, IsStrictlyTotallyOrdered,
     IsStrictlyPartiallyOrdered, IsIrreflexive
LEMMA KeyTrans == \A x, y, z \in Keys : x < y /\ y < z => x < z
  BY KeysAreOrdered DEF IsStrictlyTotallyOrderedUnder, IsStrictlyTotallyOrdered,
     IsStrictlyPartiallyOrdered, IsTransitive
LEMMA KeyTotal == \A x, y \in Keys : x # y => x < y \/ y < x
  BY KeysAreOrdered DEF IsStrictlyTotallyOrderedUnder, IsStrictlyTotallyOrdered
LEMMA KeyAsym == \A x, y \in Keys : x < y => ~(y < x)
  BY KeyIrrefl, KeyTrans

LEMMA FinFacts ==
  /\ \A S : IsFiniteSet(S) => Cardinality(S) \in Nat
  /\ \A S : IsFiniteSet(S) => \A T \in SUBSET S : IsFiniteSet(T)
  /\ \A S : IsFiniteSet(S) => \A x : IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1
  /\ \A S : IsFiniteSet(S) => \A x : IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S)
  /\ \A S : IsFiniteSet(S) => (Cardinality(S) = 0 <=> S = {})
  /\ \A S, T : IsFiniteSet(S) => IsFiniteSet(S \ T) /\ Cardinality(S \ T) = Cardinality(S) - Cardinality(S \cap T)
  /\ IsFiniteSet({}) /\ Cardinality({}) = 0
  /\ \A x : IsFiniteSet({x}) /\ Cardinality({x}) = 1
  <1>1. \A S : IsFiniteSet(S) => Cardinality(S) \in Nat
    BY FST!FS_CardinalityType, BridgeFin, BridgeCard
  <1>2. \A S : IsFiniteSet(S) => \A T \in SUBSET S : IsFiniteSet(T)
    BY FST!FS_Subset, BridgeFin
  <1>3. \A S : IsFiniteSet(S) => \A x : IsFiniteSet(S \cup {x}) /\ Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1
    BY FST!FS_AddElement, BridgeFin, BridgeCard
  <1>4. \A S : IsFiniteSet(S) => \A x : IsFiniteSet(S \ {x}) /\ Cardinality(S \ {x}) = IF x \in S THEN Cardinality(S) - 1 ELSE Cardinality(S)
    BY FST!FS_RemoveElement, BridgeFin, BridgeCard
  <1>5. \A S : IsFiniteSet(S) => (Cardinality(S) = 0 <=> S = {})
    BY FST!FS_EmptySet, BridgeFin, BridgeCard
  <1>6. \A S, T : IsFiniteSet(S) => IsFiniteSet(S \ T) /\ Cardinality(S \ T) = Cardinality(S) - Cardinality(S \cap T)
    BY FST!FS_Difference, BridgeFin, BridgeCard
  <1>7. IsFiniteSet({}) /\ Cardinality({}) = 0
    BY FST!FS_EmptySet, BridgeFin, BridgeCard
  <1>8. \A x : IsFiniteSet({x}) /\ Cardinality({x}) = 1
    BY FST!FS_Singleton, BridgeFin, BridgeCard
  <1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8

LEMMA FinInduct == ASSUME NEW S, IsFiniteSet(S), NEW P(_), P({}),
         ASSUME NEW T \in SUBSET S, IsFiniteSet(T), P(T), NEW x \in S \ T PROVE P(T \cup {x})
       PROVE P(S)
  <1>1. FST!IsFiniteSet(S) BY BridgeFin
  <1>2. ASSUME NEW T \in SUBSET S, FST!IsFiniteSet(T), P(T), NEW x \in S \ T PROVE P(T \cup {x})
     BY BridgeFin, <1>2
  <1>3. QED BY <1>1, <1>2, FST!FS_Induction, TLP!IsaM("iprover")

LEMMA FinMax == ASSUME NEW S \in SUBSET Keys, IsFiniteSet(S), S # {}
                PROVE \E m \in S : \A y \in S : ~(m < y)
  <1> DEFINE P(T) == T # {} => \E m \in T : \A y \in T : ~(m < y)
  <1>1. P({}) OBVIOUS
  <1>2. ASSUME NEW T \in SUBSET S, IsFiniteSet(T), P(T), NEW x \in S \ T
        PROVE P(T \cup {x})
    <2>1. CASE T = {}
      BY <2>1, KeyIrrefl
    <2>2. CASE T # {}
      <3>1. PICK m \in T : \A y \in T : ~(m < y) BY <2>2, <1>2
      <3>2. CASE m < x
        BY <3>1, <3>2, KeyIrrefl, KeyTrans
      <3>3. CASE ~(m < x)
        BY <3>1, <3>3
      <3>4. QED BY <3>2, <3>3
    <2>3. QED BY <2>1, <2>2
  <1>3. P(S)
    <2> HIDE DEF P
    <2> QED BY <1>1, <1>2, FinInduct, TLP!IsaM("iprover")
  <1>4. QED BY <1>3

LEMMA FinMin == ASSUME NEW S \in SUBSET Keys, IsFiniteSet(S), S # {}
                PROVE \E m \in S : \A y \in S : ~(y < m)
  <1> DEFINE P(T) == T # {} => \E m \in T : \A y \in T : ~(y < m)
  <1>1. P({}) OBVIOUS
  <1>2. ASSUME NEW T \in SUBSET S, IsFiniteSet(T), P(T), NEW x \in S \ T
        PROVE P(T \cup {x})
    <2>1. CASE T = {}
      BY <2>1, KeyIrrefl
    <2>2. CASE T # {}
      <3>1. PICK m \in T : \A y \in T : ~(y < m) BY <2>2, <1>2
      <3>2. CASE x < m
        BY <3>1, <3>2, KeyIrrefl, KeyTrans
      <3>3. CASE ~(x < m)
        BY <3>1, <3>3
      <3>4. QED BY <3>2, <3>3
    <2>3. QED BY <2>1, <2>2
  <1>3. P(S)
    <2> HIDE DEF P
    <2> QED BY <1>1, <1>2, FinInduct, TLP!IsaM("iprover")
  <1>4. QED BY <1>3

LEMMA RankExists ==
  \A n \in Nat : \A S \in SUBSET Keys :
     IsFiniteSet(S) /\ Cardinality(S) = n =>
        \A i \in 0..(n-1) : \E k \in S : Cardinality({x \in S : x < k}) = i
  <1> DEFINE P(n) == \A S \in SUBSET Keys :
     IsFiniteSet(S) /\ Cardinality(S) = n =>
        \A i \in 0..(n-1) : \E k \in S : Cardinality({x \in S : x < k}) = i
  <1>1. P(0) OBVIOUS
  <1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
    <2> SUFFICES ASSUME NEW S \in SUBSET Keys, IsFiniteSet(S), Cardinality(S) = n+1,
                        NEW i \in 0..n
                 PROVE \E k \in S : Cardinality({x \in S : x < k}) = i
      OBVIOUS
    <2>1. S # {} BY FinFacts
    <2>2. PICK m \in S : \A y \in S : ~(m < y) BY <2>1, FinMax
    <2>3. IsFiniteSet(S \ {m}) /\ Cardinality(S \ {m}) = n BY FinFacts
    <2>4. CASE i = n
      <3>1. {x \in S : x < m} = S \ {m} BY <2>2, KeyTotal, KeyIrrefl
      <3>2. QED BY <3>1, <2>3, <2>4
    <2>5. CASE i # n
      <3>1. i \in 0..(n-1) BY <2>5
      <3>2. PICK k \in S \ {m} : Cardinality({x \in S \ {m} : x < k}) = i
        BY <3>1, <2>3, <1>2
      <3>3. {x \in S : x < k} = {x \in S \ {m} : x < k} BY <2>2
      <3>4. QED BY <3>2, <3>3
    <2>6. QED BY <2>4, <2>5
  <1>3. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, <1>2, NI!NatInduction, TLP!IsaM("iprover")
  <1>4. QED BY <1>3

LEMMA SplitCard ==
  ASSUME NEW S \in SUBSET Keys, IsFiniteSet(S), NEW k \in S
  PROVE /\ IsFiniteSet({x \in S : x < k})
        /\ IsFiniteSet({x \in S : x > k})
        /\ Cardinality({x \in S : x > k}) = Cardinality(S) - 1 - Cardinality({x \in S : x < k})
        /\ Cardinality({x \in S : x < k}) \in Nat
        /\ Cardinality({x \in S : x > k}) \in Nat
  <1> DEFINE Sm == {x \in S : x < k}
             Lg == {x \in S : x > k}
  <1>1. IsFiniteSet(Sm) /\ IsFiniteSet(Lg) BY FinFacts
  <1>2. k \notin Sm BY KeyIrrefl
  <1>3. IsFiniteSet(Sm \cup {k}) /\ Cardinality(Sm \cup {k}) = Cardinality(Sm) + 1
    BY <1>1, <1>2, FinFacts
  <1>4. Lg = S \ (Sm \cup {k}) BY KeyTotal, KeyIrrefl, KeyAsym
  <1>5. S \cap (Sm \cup {k}) = Sm \cup {k} OBVIOUS
  <1>6. Cardinality(Lg) = Cardinality(S) - Cardinality(Sm \cup {k})
    BY <1>4, <1>5, FinFacts
  <1>7. Cardinality(Sm) \in Nat /\ Cardinality(Lg) \in Nat /\ Cardinality(S) \in Nat BY <1>1, FinFacts
  <1> QED BY <1>1, <1>3, <1>6, <1>7

LEMMA PivotLemma ==
  ASSUME NEW S \in SUBSET Keys, IsFiniteSet(S), Cardinality(S) >= 2
  PROVE /\ PivotOf(S) \in S
        /\ \E x \in S : x < PivotOf(S)
  <1>1. Cardinality(S) \in Nat BY FinFacts
  <1> DEFINE n == Cardinality(S)
  <1>2. PICK i \in 0..(n-1) : 2*i = n \/ 2*i + 1 = n
    <2>1. n \div 2 \in 0..(n-1) /\ (2*(n \div 2) = n \/ 2*(n \div 2) + 1 = n) BY <1>1
    <2> QED BY <2>1
  <1>3. PICK k \in S : Cardinality({x \in S : x < k}) = i BY <1>1, <1>2, RankExists
  <1> DEFINE Prop(c) == LET smaller == {x \in S : x < c}
                            larger == {x \in S : x > c} IN
                        \/ Cardinality(smaller) = Cardinality(larger)
                        \/ Cardinality(smaller) = Cardinality(larger)+1
  <1>4. Prop(k)
    <2>1. Cardinality({x \in S : x > k}) = n - 1 - Cardinality({x \in S : x < k})
          /\ Cardinality({x \in S : x > k}) \in Nat
      BY SplitCard
    <2>2. Cardinality({x \in S : x > k}) = n - 1 - i
      BY <2>1, <1>3
    <2>3. i = n - 1 - i \/ i = (n - 1 - i) + 1
      BY <1>1, <1>2
    <2> QED BY <2>2, <2>3, <1>3
  <1>5. PivotOf(S) \in S /\ Prop(PivotOf(S))
    BY <1>4 DEF PivotOf
  <1>6. \E x \in S : x < PivotOf(S)
    <2> DEFINE pv == PivotOf(S)
    <2>1. Cardinality({x \in S : x > pv}) = n - 1 - Cardinality({x \in S : x < pv})
          /\ Cardinality({x \in S : x < pv}) \in Nat /\ Cardinality({x \in S : x > pv}) \in Nat
          /\ IsFiniteSet({x \in S : x < pv})
      BY <1>5, SplitCard
    <2>2. Cardinality({x \in S : x < pv}) # 0
      BY <2>1, <1>5, <1>1
    <2>3. {x \in S : x < pv} # {} BY <2>1, <2>2, FinFacts
    <2> QED BY <2>3
  <1> QED BY <1>5, <1>6

ChildRel(p, n) == ~isLeaf[p] /\ (n = lastOf[p] \/ \E k \in keysOf[p] : n = childOf[p, k])
RngChild(rng, p, k) == {x \in rng[p] : x < k /\ \A j \in keysOf[p] : j < k => ~(x < j)}
RngLast(rng, p) == {x \in rng[p] : \A j \in keysOf[p] : ~(x < j)}

LEMMA CNFChar ==
  ASSUME NEW n, NEW key \in Keys, keysOf[n] \in SUBSET Keys, IsFiniteSet(keysOf[n])
  PROVE /\ (\A j \in keysOf[n] : ~(key < j)) => ChildNodeFor(n, key) = lastOf[n]
        /\ (\E j \in keysOf[n] : key < j) =>
             \E ck \in keysOf[n] : /\ key < ck
                                   /\ \A j \in keysOf[n] : key < j => ~(j < ck)
                                   /\ ChildNodeFor(n, key) = childOf[n, ck]
  <1> DEFINE K == keysOf[n]
  <1>1. CASE K = {}
    BY <1>1 DEF ChildNodeFor
  <1>2. CASE K # {}
    <2>1. PICK m \in K : \A y \in K : ~(m < y) BY <1>2, FinMax
    <2>2. \A y \in K \ {m} : m > y BY <2>1, KeyTotal
    <2>3. Max(K) \in K /\ \A y \in K \ {Max(K)} : Max(K) > y BY <2>2 DEF Max
    <2>4. KeyAtLeast(key, Max(K)) <=> ~(key < Max(K)) BY <2>3 DEF KeyAtLeast
    <2>5. (\A j \in K : ~(key < j)) => ChildNodeFor(n, key) = lastOf[n]
      BY <2>3, <2>4 DEF ChildNodeFor
    <2>6. ASSUME \E j \in K : key < j
          PROVE \E ck \in K : /\ key < ck
                              /\ \A j \in K : key < j => ~(j < ck)
                              /\ ChildNodeFor(n, key) = childOf[n, ck]
      <3>1. key < Max(K)
        <4>1. PICK j \in K : key < j BY <2>6
        <4>2. CASE j = Max(K) BY <4>1, <4>2
        <4>3. CASE j # Max(K) BY <4>1, <4>3, <2>3, KeyTrans
        <4> QED BY <4>2, <4>3
      <3>2. ~KeyAtLeast(key, Max(K)) BY <3>1, <2>4
      <3>3. PICK ck \in {j \in K : key < j} : \A y \in {j \in K : key < j} : ~(y < ck)
        <4>1. IsFiniteSet({j \in K : key < j}) BY FinFacts
        <4>2. {j \in K : key < j} # {} BY <2>6
        <4> QED BY <4>1, <4>2, FinMin
      <3> DEFINE Pc(c) == c > key /\ ~(\E j \in K \ {c} : j > key /\ j < c)
      <3>4. Pc(ck) BY <3>3
      <3>5. \A c \in K : Pc(c) => c = ck
        BY <3>3, KeyTotal
      <3>6. (CHOOSE c \in K : Pc(c)) = ck BY <3>4, <3>5
      <3>7. ChildNodeFor(n, key) = childOf[n, ck]
        BY <3>2, <3>6, <1>2 DEF ChildNodeFor
      <3> QED BY <3>3, <3>7
    <2> QED BY <2>5, <2>6
  <1> QED BY <1>1, <1>2

LEMMA FindLeafLemma ==
  ASSUME TypeOk,
         \A n \in Nodes : IsFiniteSet(keysOf[n]),
         \A p \in Nodes : ~isLeaf[p] => lastOf[p] \in Nodes /\ \A k \in keysOf[p] : childOf[p, k] \in Nodes,
         NEW rng \in [Nodes -> SUBSET Keys], NEW lvl \in [Nodes -> Nat],
         \A p, n \in Nodes : ChildRel(p, n) => lvl[n] < lvl[p],
         rng[root] = Keys,
         \A p \in Nodes : ~isLeaf[p] => \A k \in keysOf[p] : rng[childOf[p, k]] = RngChild(rng, p, k),
         \A p \in Nodes : ~isLeaf[p] => rng[lastOf[p]] = RngLast(rng, p),
         NEW key \in Keys
  PROVE /\ FindLeafNode(root, key) \in Nodes
        /\ isLeaf[FindLeafNode(root, key)]
        /\ key \in rng[FindLeafNode(root, key)]
  <1> DEFINE CN(n) == ChildNodeFor(n, key)
  <1>1. ASSUME NEW n \in Nodes, ~isLeaf[n]
        PROVE /\ CN(n) \in Nodes
              /\ lvl[CN(n)] < lvl[n]
              /\ key \in rng[n] => key \in rng[CN(n)]
    <2>1. keysOf[n] \in SUBSET Keys /\ IsFiniteSet(keysOf[n]) BY DEF TypeOk
    <2>2. CASE \A j \in keysOf[n] : ~(key < j)
      <3>1. CN(n) = lastOf[n] BY <2>1, <2>2, CNFChar
      <3>2. lastOf[n] \in Nodes BY <1>1
      <3>3. ChildRel(n, lastOf[n]) BY <1>1 DEF ChildRel
      <3>4. rng[lastOf[n]] = RngLast(rng, n) BY <1>1
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <2>2 DEF RngLast
    <2>3. CASE \E j \in keysOf[n] : key < j
      <3>1. PICK ck \in keysOf[n] : /\ key < ck
                                    /\ \A j \in keysOf[n] : key < j => ~(j < ck)
                                    /\ CN(n) = childOf[n, ck]
        BY <2>1, <2>3, CNFChar
      <3>2. childOf[n, ck] \in Nodes BY <1>1
      <3>3. ChildRel(n, childOf[n, ck]) BY <1>1 DEF ChildRel
      <3>4. rng[childOf[n, ck]] = RngChild(rng, n, ck) BY <1>1
      <3>5. key \in rng[n] => key \in RngChild(rng, n, ck)
        BY <3>1, <2>1 DEF RngChild
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5
    <2> QED BY <2>2, <2>3
  <1> DEFINE Def(g, n) == IF isLeaf[n] THEN n ELSE g[CN(n)]
  <1> DEFINE F == CHOOSE g : g = [n \in Nodes |-> Def(g, n)]
  <1>2. FindLeafNode(root, key) = F[root] BY DEF FindLeafNode
  <1> DEFINE LvOp(n) == lvl[n]
  <1> DEFINE R == WFI!PreImage(LvOp, Nodes, WFI!OpToRel(<, Nat))
  <1>3. WFI!IsWellFoundedOn(R, Nodes)
    <2>1. \A s \in Nodes : LvOp(s) \in Nat OBVIOUS
    <2>2. WFI!IsWellFoundedOn(WFI!OpToRel(<, Nat), Nat) BY WFI!NatLessThanWellFounded
    <2> HIDE DEF LvOp
    <2>3. WFI!IsWellFoundedOn(WFI!PreImage(LvOp, Nodes, WFI!OpToRel(<, Nat)), Nodes)
      BY <2>1, <2>2, WFI!PreImageWellFounded, TLP!IsaM("iprover")
    <2> QED BY <2>3
  <1>4. \A x, y \in Nodes : y \in WFI!SetLessThan(x, R, Nodes) <=> lvl[y] < lvl[x]
    BY DEF WFI!SetLessThan, WFI!PreImage, WFI!OpToRel
  <1>5. WFI!WFDefOn(R, Nodes, Def)
    <2> SUFFICES ASSUME NEW g, NEW h, NEW x \in Nodes,
                        \A y \in WFI!SetLessThan(x, R, Nodes) : g[y] = h[y]
                 PROVE Def(g, x) = Def(h, x)
      BY DEF WFI!WFDefOn
    <2>1. CASE isLeaf[x] BY <2>1
    <2>2. CASE ~isLeaf[x]
      <3>1. CN(x) \in WFI!SetLessThan(x, R, Nodes) BY <2>2, <1>1, <1>4
      <3> QED BY <3>1, <2>2
    <2> QED BY <2>1, <2>2
  <1>6. WFI!OpDefinesFcn(F, Nodes, Def) BY DEF WFI!OpDefinesFcn
  <1>7. WFI!WFInductiveDefines(F, Nodes, Def)
    <2> HIDE DEF Def, F, R
    <2> QED BY <1>3, <1>5, <1>6, WFI!WFInductiveDef
  <1>8. \A n \in Nodes : F[n] = Def(F, n)
    BY <1>7 DEF WFI!WFInductiveDefines
  <1> DEFINE Q(n) == key \in rng[n] => (F[n] \in Nodes /\ isLeaf[F[n]] /\ key \in rng[F[n]])
  <1> DEFINE P(m) == \A n \in Nodes : lvl[n] = m => Q(n)
  <1>9. \A m \in Nat : P(m)
    <2>1. ASSUME NEW m \in Nat, \A i \in 0..(m-1) : P(i) PROVE P(m)
      <3> SUFFICES ASSUME NEW n \in Nodes, lvl[n] = m PROVE Q(n)
        OBVIOUS
      <3>1. CASE isLeaf[n]
        <4>1. F[n] = n BY <3>1, <1>8
        <4> QED BY <4>1, <3>1
      <3>2. CASE ~isLeaf[n]
        <4>1. F[n] = F[CN(n)] BY <3>2, <1>8
        <4>2. CN(n) \in Nodes /\ lvl[CN(n)] < lvl[n] /\ (key \in rng[n] => key \in rng[CN(n)])
          BY <3>2, <1>1
        <4>3. lvl[CN(n)] \in 0..(m-1) BY <4>2
        <4>4. Q(CN(n)) BY <4>2, <4>3, <2>1
        <4> QED BY <4>1, <4>2, <4>4
      <3> QED BY <3>1, <3>2
    <2> HIDE DEF P
    <2> QED BY <2>1, NI!GeneralNatInduction, TLP!IsaM("iprover")
  <1>10. Q(root)
    <2>1. root \in Nodes BY DEF TypeOk
    <2> QED BY <2>1, <1>9
  <1> QED BY <1>2, <1>10
StTuple == <<READY, GET_VALUE, FIND_LEAF_TO_ADD, WHICH_TO_SPLIT, ADD_TO_LEAF,
             SPLIT_LEAF, SPLIT_INNER, SPLIT_ROOT_LEAF, SPLIT_ROOT_INNER, UPDATE_LEAF>>

LEMMA StTupleInj == \A i, j \in 1..10 : StTuple[i] = StTuple[j] => i = j
  <1>1. StTuple \in [1..10 -> States] BY DEF StTuple, States
  <1>2. StTuple \in FST!Surjection(1..10, States) BY <1>1 DEF FST!Surjection, StTuple, States
  <1>3. FST!IsFiniteSet(1..10) /\ FST!Cardinality(1..10) = 10 BY FST!FS_Interval
  <1>4. FST!Cardinality(1..10) = FST!Cardinality(States) BY StatesAreDistinct, BridgeCard, <1>3
  <1>5. StTuple \in FST!Injection(1..10, States) BY FST!FS_SurjSameCardinalityImpliesInj, <1>2, <1>3, <1>4
  <1> QED BY <1>5 DEF FST!Injection, FST!IsInjective

LEMMA StatesDistinct ==
  /\ READY # GET_VALUE /\ READY # FIND_LEAF_TO_ADD /\ READY # WHICH_TO_SPLIT /\ READY # ADD_TO_LEAF
  /\ READY # SPLIT_LEAF /\ READY # SPLIT_INNER /\ READY # SPLIT_ROOT_LEAF /\ READY # SPLIT_ROOT_INNER /\ READY # UPDATE_LEAF
  /\ GET_VALUE # FIND_LEAF_TO_ADD /\ GET_VALUE # WHICH_TO_SPLIT /\ GET_VALUE # ADD_TO_LEAF
  /\ GET_VALUE # SPLIT_LEAF /\ GET_VALUE # SPLIT_INNER /\ GET_VALUE # SPLIT_ROOT_LEAF /\ GET_VALUE # SPLIT_ROOT_INNER /\ GET_VALUE # UPDATE_LEAF
  /\ FIND_LEAF_TO_ADD # WHICH_TO_SPLIT /\ FIND_LEAF_TO_ADD # ADD_TO_LEAF
  /\ FIND_LEAF_TO_ADD # SPLIT_LEAF /\ FIND_LEAF_TO_ADD # SPLIT_INNER /\ FIND_LEAF_TO_ADD # SPLIT_ROOT_LEAF /\ FIND_LEAF_TO_ADD # SPLIT_ROOT_INNER /\ FIND_LEAF_TO_ADD # UPDATE_LEAF
  /\ WHICH_TO_SPLIT # ADD_TO_LEAF
  /\ WHICH_TO_SPLIT # SPLIT_LEAF /\ WHICH_TO_SPLIT # SPLIT_INNER /\ WHICH_TO_SPLIT # SPLIT_ROOT_LEAF /\ WHICH_TO_SPLIT # SPLIT_ROOT_INNER /\ WHICH_TO_SPLIT # UPDATE_LEAF
  /\ ADD_TO_LEAF # SPLIT_LEAF /\ ADD_TO_LEAF # SPLIT_INNER /\ ADD_TO_LEAF # SPLIT_ROOT_LEAF /\ ADD_TO_LEAF # SPLIT_ROOT_INNER /\ ADD_TO_LEAF # UPDATE_LEAF
  /\ SPLIT_LEAF # SPLIT_INNER /\ SPLIT_LEAF # SPLIT_ROOT_LEAF /\ SPLIT_LEAF # SPLIT_ROOT_INNER /\ SPLIT_LEAF # UPDATE_LEAF
  /\ SPLIT_INNER # SPLIT_ROOT_LEAF /\ SPLIT_INNER # SPLIT_ROOT_INNER /\ SPLIT_INNER # UPDATE_LEAF
  /\ SPLIT_ROOT_LEAF # SPLIT_ROOT_INNER /\ SPLIT_ROOT_LEAF # UPDATE_LEAF
  /\ SPLIT_ROOT_INNER # UPDATE_LEAF
  BY StTupleInj DEF StTuple

PtrRel(p, n) == (\E k \in Keys : n = childOf[p, k]) \/ lastOf[p] = n
SplitSt == {WHICH_TO_SPLIT, SPLIT_LEAF, SPLIT_ROOT_LEAF, SPLIT_ROOT_INNER}

InvArgs == /\ state = GET_VALUE => args[1] \in Keys
           /\ state \in {UPDATE_LEAF, FIND_LEAF_TO_ADD, ADD_TO_LEAF} \cup SplitSt =>
                 args[1] \in Keys /\ args[2] \in Vals
InvFin == \A n \in Nodes : IsFiniteSet(keysOf[n])
InvS1 == \A p, n \in Nodes : PtrRel(p, n) => ChildRel(p, n)
InvS2 == \A p1, p2, n \in Nodes : ChildRel(p1, n) /\ ChildRel(p2, n) => p1 = p2
InvS3 == \A p \in Nodes : ~ChildRel(p, root)
InvS4 == \A p, n \in Nodes : ChildRel(p, n) => ~IsFree(n)
InvS5 == \A n \in Nodes : ~IsFree(n) /\ n # root => \E p \in Nodes : ChildRel(p, n)
InvS6 == \A p \in Nodes : ~isLeaf[p] => lastOf[p] \in Nodes /\ \A k \in keysOf[p] : childOf[p, k] \in Nodes
InvInj == \A p \in Nodes : ~isLeaf[p] =>
             /\ \A k1, k2 \in keysOf[p] : childOf[p, k1] = childOf[p, k2] => k1 = k2
             /\ \A k \in keysOf[p] : childOf[p, k] # lastOf[p]
InvRNS == \A k \in Keys : k \notin keysOf[root] => childOf[root, k] = NIL
InvCS == /\ state \in SplitSt =>
              /\ toSplit # <<>>
              /\ AtMaxOccupancy(Head(toSplit))
              /\ focus \in Nodes /\ isLeaf[focus]
              /\ Head(toSplit) = focus \/ ~isLeaf[Head(toSplit)]
         /\ state = SPLIT_LEAF => isLeaf[Head(toSplit)] /\ Head(toSplit) # root
         /\ state = SPLIT_ROOT_LEAF => isLeaf[Head(toSplit)] /\ Head(toSplit) = root
         /\ state = SPLIT_ROOT_INNER => ~isLeaf[Head(toSplit)] /\ Head(toSplit) = root
         /\ state = ADD_TO_LEAF => focus \in Nodes /\ isLeaf[focus]
AuxW(lvl) == \A p, n \in Nodes : ChildRel(p, n) => lvl[n] < lvl[p]
AuxR1(rng) == rng[root] = Keys
AuxR2(rng) == \A p \in Nodes : ~isLeaf[p] => \A k \in keysOf[p] : rng[childOf[p, k]] = RngChild(rng, p, k)
AuxR3(rng) == \A p \in Nodes : ~isLeaf[p] => rng[lastOf[p]] = RngLast(rng, p)
AuxR4(rng) == \A n \in Nodes : keysOf[n] \subseteq rng[n]
AuxR5(rng) == \A n \in Nodes : IsFree(n) /\ n # root => rng[n] = {}
AuxR6(rng) == \A m1, m2 \in Nodes : isLeaf[m1] /\ isLeaf[m2] /\ m1 # m2 => rng[m1] \cap rng[m2] = {}
AuxRC(rng) == state \in SplitSt \cup {ADD_TO_LEAF} => args[1] \in rng[focus]
AuxS(rng, lvl) == /\ rng \in [Nodes -> SUBSET Keys]
                  /\ lvl \in [Nodes -> Nat]
                  /\ AuxW(lvl) /\ AuxR1(rng) /\ AuxR2(rng) /\ AuxR3(rng)
                  /\ AuxR4(rng) /\ AuxR5(rng) /\ AuxR6(rng)
Aux(rng, lvl) == AuxS(rng, lvl) /\ AuxRC(rng)
InvStruct == /\ InvFin /\ InvS1 /\ InvS2 /\ InvS3 /\ InvS4 /\ InvS5 /\ InvS6
             /\ InvInj /\ InvRNS
Inv == /\ TypeOk /\ InvArgs /\ InvStruct /\ InvCS
       /\ \E rng, lvl : Aux(rng, lvl)

LEMMA NilNotNode == NIL \notin Nodes
  <1>1. \E x : x \notin Nodes
    <2>1. {y \in Nodes : y \notin y} \notin Nodes
      OBVIOUS
    <2>2. QED BY <2>1
  <1>2. QED BY <1>1 DEF NIL

LEMMA InitInv == Init => Inv
  <1> SUFFICES ASSUME Init PROVE Inv OBVIOUS
  <1>1. \A n \in Nodes : IsFree(n) BY DEF Init, IsFree
  <1>2. root \in Nodes BY <1>1, NodePoolIsNonEmpty DEF Init, ChooseFreeNode
  <1>3. TypeOk
    BY <1>2, NilNotNode DEF Init, TypeOk, States
  <1>4. InvArgs BY StatesDistinct DEF Init, InvArgs, SplitSt
  <1>5. \A p, n \in Nodes : ~ChildRel(p, n) BY DEF Init, ChildRel
  <1>6. \A p, n \in Nodes : ~PtrRel(p, n) BY NilNotNode DEF Init, PtrRel
  <1>7. InvStruct
    <2>1. InvFin BY FinFacts DEF Init, InvFin
    <2>2. InvS1 BY <1>6 DEF InvS1
    <2>3. InvS2 /\ InvS3 /\ InvS4 BY <1>5, <1>2 DEF InvS2, InvS3, InvS4
    <2>4. InvS5 BY <1>1 DEF InvS5
    <2>5. InvS6 /\ InvInj BY DEF Init, InvS6, InvInj
    <2>6. InvRNS BY <1>2 DEF Init, InvRNS
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF InvStruct
  <1>8. InvCS BY StatesDistinct DEF Init, InvCS, SplitSt
  <1>9. Aux([n \in Nodes |-> IF n = root THEN Keys ELSE {}], [n \in Nodes |-> 0])
    <2> DEFINE rng == [n \in Nodes |-> IF n = root THEN Keys ELSE {}]
               lvl == [n \in Nodes |-> 0]
    <2>1. AuxW(lvl) BY <1>5 DEF AuxW
    <2>2. AuxR2(rng) /\ AuxR3(rng) BY DEF Init, AuxR2, AuxR3
    <2>3. AuxR4(rng) /\ AuxR5(rng) /\ AuxR6(rng) BY <1>2 DEF Init, AuxR4, AuxR5, AuxR6
    <2>4. AuxRC(rng) BY StatesDistinct DEF Init, AuxRC, SplitSt
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>2 DEF Aux, AuxS, AuxR1
  <1> QED BY <1>3, <1>4, <1>7, <1>8, <1>9 DEF Inv

LEMMA FindLeafInv ==
  ASSUME TypeOk, InvFin, InvS6, NEW rng, NEW lvl, AuxS(rng, lvl), NEW key \in Keys
  PROVE /\ FindLeafNode(root, key) \in Nodes
        /\ isLeaf[FindLeafNode(root, key)]
        /\ key \in rng[FindLeafNode(root, key)]
  <1>1. rng \in [Nodes -> SUBSET Keys] /\ lvl \in [Nodes -> Nat] BY DEF AuxS
  <1>2. \A n \in Nodes : IsFiniteSet(keysOf[n]) BY DEF InvFin
  <1>3. \A p \in Nodes : ~isLeaf[p] => lastOf[p] \in Nodes /\ \A k \in keysOf[p] : childOf[p, k] \in Nodes
    BY DEF InvS6
  <1>4. \A p, n \in Nodes : ChildRel(p, n) => lvl[n] < lvl[p] BY DEF AuxS, AuxW
  <1>5. rng[root] = Keys BY DEF AuxS, AuxR1
  <1>6. \A p \in Nodes : ~isLeaf[p] => \A k \in keysOf[p] : rng[childOf[p, k]] = RngChild(rng, p, k)
    BY DEF AuxS, AuxR2
  <1>7. \A p \in Nodes : ~isLeaf[p] => rng[lastOf[p]] = RngLast(rng, p)
    BY DEF AuxS, AuxR3
  <1> HIDE DEF RngChild, RngLast, ChildRel
  <1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, FindLeafLemma

LEMMA FrameStruct ==
  ASSUME InvStruct, root' = root, isLeaf' = isLeaf, keysOf' = keysOf, childOf' = childOf, lastOf' = lastOf
  PROVE /\ InvStruct'
        /\ \A rng, lvl : AuxS(rng, lvl) => AuxS(rng, lvl)'
  <1>1. \A p, n : ChildRel(p, n)' <=> ChildRel(p, n) BY DEF ChildRel
  <1>2. \A p, n : PtrRel(p, n)' <=> PtrRel(p, n) BY DEF PtrRel
  <1>3. \A n : IsFree(n)' <=> IsFree(n) BY DEF IsFree
  <1>4. InvFin' BY DEF InvStruct, InvFin
  <1>5. InvS1' BY <1>1, <1>2 DEF InvStruct, InvS1
  <1>6. InvS2' /\ InvS3' /\ InvS4' /\ InvS5' BY <1>1, <1>3 DEF InvStruct, InvS2, InvS3, InvS4, InvS5
  <1>7. InvS6' /\ InvInj' /\ InvRNS' BY DEF InvStruct, InvS6, InvInj, InvRNS
  <1>8. ASSUME NEW rng, NEW lvl, AuxS(rng, lvl) PROVE AuxS(rng, lvl)'
    <2>1. AuxW(lvl)' BY <1>1, <1>8 DEF AuxS, AuxW
    <2>2. \A p, k : RngChild(rng, p, k)' = RngChild(rng, p, k) BY DEF RngChild
    <2>3. \A p : RngLast(rng, p)' = RngLast(rng, p) BY DEF RngLast
    <2>4. AuxR1(rng)' /\ AuxR2(rng)' /\ AuxR3(rng)' BY <1>8, <2>2, <2>3 DEF AuxS, AuxR1, AuxR2, AuxR3
    <2>5. AuxR4(rng)' /\ AuxR5(rng)' /\ AuxR6(rng)' BY <1>8, <1>3 DEF AuxS, AuxR4, AuxR5, AuxR6
    <2> QED BY <1>8, <2>1, <2>4, <2>5 DEF AuxS
  <1> QED BY <1>4, <1>5, <1>6, <1>7, <1>8 DEF InvStruct

LEMMA ChildIsPtr == ASSUME TypeOk, NEW p \in Nodes, NEW n, ChildRel(p, n) PROVE PtrRel(p, n)
  BY DEF TypeOk, ChildRel, PtrRel

LEMMA GetReqInv == ASSUME Inv, NEW key \in Keys, GetReq(key) PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, GetReq, Aux
  <1>3. TypeOk' BY DEF Inv, TypeOk, GetReq, States
  <1>4. InvArgs' BY StatesDistinct DEF GetReq, InvArgs, SplitSt
  <1>5. InvCS' BY StatesDistinct DEF GetReq, InvCS, SplitSt
  <1>6. AuxRC(rng)' BY StatesDistinct DEF GetReq, AuxRC, SplitSt
  <1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6 DEF Inv, Aux

LEMMA InsertReqInv == ASSUME Inv, NEW key \in Keys, NEW val \in Vals, InsertReq(key, val) PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, InsertReq, Aux
  <1>3. TypeOk' BY DEF Inv, TypeOk, InsertReq, States
  <1>4. InvArgs' BY StatesDistinct DEF InsertReq, InvArgs, SplitSt
  <1>5. InvCS' BY StatesDistinct DEF InsertReq, InvCS, SplitSt
  <1>6. AuxRC(rng)' BY StatesDistinct DEF InsertReq, AuxRC, SplitSt
  <1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6 DEF Inv, Aux

LEMMA UpdateReqInv == ASSUME Inv, NEW key \in Keys, NEW val \in Vals, UpdateReq(key, val) PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, UpdateReq, Aux
  <1>3. FindLeafNode(root, key) \in Nodes BY <1>1, FindLeafInv DEF Inv, InvStruct, Aux
  <1>4. TypeOk' BY <1>3 DEF Inv, TypeOk, UpdateReq, States
  <1>5. InvArgs' BY StatesDistinct DEF UpdateReq, InvArgs, SplitSt
  <1>6. InvCS' BY StatesDistinct DEF UpdateReq, InvCS, SplitSt
  <1>7. AuxRC(rng)' BY StatesDistinct DEF UpdateReq, AuxRC, SplitSt
  <1> QED BY <1>2, <1>4, <1>5, <1>6, <1>7 DEF Inv, Aux

LEMMA GetValueInv == ASSUME Inv, GetValue PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, GetValue, Aux
  <1>3. args[1] \in Keys BY StatesDistinct DEF Inv, InvArgs, GetValue
  <1>4. FindLeafNode(root, args[1]) \in Nodes BY <1>1, <1>3, FindLeafInv DEF Inv, InvStruct, Aux
  <1>5. TypeOk' BY <1>3, <1>4 DEF Inv, TypeOk, GetValue, States
  <1>6. InvArgs' BY StatesDistinct DEF GetValue, InvArgs, SplitSt
  <1>7. InvCS' BY StatesDistinct DEF GetValue, InvCS, SplitSt
  <1>8. AuxRC(rng)' BY StatesDistinct DEF GetValue, AuxRC, SplitSt
  <1> QED BY <1>2, <1>5, <1>6, <1>7, <1>8 DEF Inv, Aux

LEMMA UpdateLeafInv == ASSUME Inv, UpdateLeaf PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, UpdateLeaf, Aux
  <1>3. args[1] \in Keys /\ args[2] \in Vals BY StatesDistinct DEF Inv, InvArgs, UpdateLeaf
  <1>4. TypeOk' BY <1>3, NilNotNode DEF Inv, TypeOk, UpdateLeaf, States
  <1>5. InvArgs' BY StatesDistinct DEF UpdateLeaf, InvArgs, SplitSt
  <1>6. InvCS' BY StatesDistinct DEF UpdateLeaf, InvCS, SplitSt
  <1>7. AuxRC(rng)' BY StatesDistinct DEF UpdateLeaf, AuxRC, SplitSt
  <1> QED BY <1>2, <1>4, <1>5, <1>6, <1>7 DEF Inv, Aux

LEMMA StutterInv == ASSUME Inv, UNCHANGED vars PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, vars, Aux
  <1>3. TypeOk' /\ InvArgs' /\ InvCS' /\ AuxRC(rng)' BY <1>1 DEF Inv, vars, TypeOk, InvArgs, InvCS, Aux, AuxRC, AtMaxOccupancy
  <1> QED BY <1>2, <1>3 DEF Inv, Aux

LEMMA FindLeafToAddInv == ASSUME Inv, FindLeafToAdd PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, FindLeafToAdd, Aux
  <1> DEFINE key == args[1]
  <1> DEFINE leaf == FindLeafNode(root, key)
  <1>3. key \in Keys /\ args[2] \in Vals BY StatesDistinct DEF Inv, InvArgs, FindLeafToAdd, SplitSt
  <1>4. leaf \in Nodes /\ isLeaf[leaf] /\ key \in rng[leaf]
    BY <1>1, <1>3, FindLeafInv DEF Inv, InvStruct, Aux
  <1>5. focus' = leaf /\ args' = args /\ isLeaf' = isLeaf /\ keysOf' = keysOf BY DEF FindLeafToAdd
  <1>6. CASE AtMaxOccupancy(leaf)
    <2>1. toSplit' = <<leaf>> /\ state' = WHICH_TO_SPLIT BY <1>6 DEF FindLeafToAdd
    <2>2. TypeOk' BY <1>4, <1>5, <2>1 DEF Inv, TypeOk, FindLeafToAdd, States
    <2>3. InvArgs' BY <1>3, <1>5, <2>1, StatesDistinct DEF InvArgs, SplitSt
    <2>4. InvCS' BY <1>4, <1>5, <1>6, <2>1, StatesDistinct DEF InvCS, SplitSt, AtMaxOccupancy
    <2>5. AuxRC(rng)' BY <1>4, <1>5, <2>1 DEF AuxRC
    <2> QED BY <1>2, <2>2, <2>3, <2>4, <2>5 DEF Inv, Aux
  <1>7. CASE ~AtMaxOccupancy(leaf)
    <2>1. toSplit' = <<>> /\ state' = ADD_TO_LEAF BY <1>7 DEF FindLeafToAdd
    <2>2. TypeOk' BY <1>4, <1>5, <2>1 DEF Inv, TypeOk, FindLeafToAdd, States
    <2>3. InvArgs' BY <1>3, <1>5, <2>1, StatesDistinct DEF InvArgs, SplitSt
    <2>4. InvCS' BY <1>4, <1>5, <2>1, StatesDistinct DEF InvCS, SplitSt
    <2>5. AuxRC(rng)' BY <1>4, <1>5, <2>1 DEF AuxRC
    <2> QED BY <1>2, <2>2, <2>3, <2>4, <2>5 DEF Inv, Aux
  <1> QED BY <1>6, <1>7

LEMMA WhichToSplitInv == ASSUME Inv, WhichToSplit PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. InvStruct' /\ AuxS(rng, lvl)' BY <1>1, FrameStruct DEF Inv, WhichToSplit, Aux
  <1> DEFINE node == Head(toSplit)
  <1> DEFINE parent == ParentOf(node)
  <1>3. state = WHICH_TO_SPLIT BY DEF WhichToSplit
  <1>4. /\ toSplit # <<>>
        /\ AtMaxOccupancy(node)
        /\ focus \in Nodes /\ isLeaf[focus]
        /\ node = focus \/ ~isLeaf[node]
    BY <1>3 DEF Inv, InvCS, SplitSt
  <1>5. node \in Nodes /\ toSplit \in Seq(Nodes) BY <1>4 DEF Inv, TypeOk
  <1>6. args[1] \in Keys /\ args[2] \in Vals /\ args[1] \in rng[focus]
    BY <1>1, <1>3 DEF Inv, InvArgs, SplitSt, Aux, AuxRC
  <1>7. /\ focus' = focus /\ args' = args /\ isLeaf' = isLeaf /\ keysOf' = keysOf /\ root' = root
        /\ op' = op /\ ret' = ret
    BY DEF WhichToSplit
  <1>8. CASE node = root
    <2>1. toSplit' = toSplit BY <1>8 DEF WhichToSplit
    <2>2. state' = IF isLeaf[node] THEN SPLIT_ROOT_LEAF ELSE SPLIT_ROOT_INNER BY <1>8 DEF WhichToSplit
    <2>3. TypeOk' BY <1>7, <2>1, <2>2 DEF Inv, TypeOk, WhichToSplit, States
    <2>4. InvArgs' BY <1>6, <1>7, <2>2, StatesDistinct DEF InvArgs, SplitSt
    <2>5. InvCS' BY <1>4, <1>7, <1>8, <2>1, <2>2, StatesDistinct DEF InvCS, SplitSt, AtMaxOccupancy
    <2>6. AuxRC(rng)' BY <1>6, <1>7, <2>2 DEF AuxRC, SplitSt
    <2> QED BY <1>2, <2>3, <2>4, <2>5, <2>6 DEF Inv, Aux
  <1>9. CASE node # root
    <2>1. keysOf[node] # {}
      <3>1. Cardinality(keysOf[node]) = MaxOccupancy BY <1>4 DEF AtMaxOccupancy
      <3> QED BY <3>1, MaxOccupancyPermitsSplitting, FinFacts
    <2>2. ~IsFree(node) BY <2>1 DEF IsFree
    <2>3. \E q \in Nodes : ChildRel(q, node) BY <2>2, <1>9, <1>5 DEF Inv, InvStruct, InvS5
    <2>4. parent \in Nodes /\ PtrRel(parent, node)
      <3>1. \E q \in Nodes : PtrRel(q, node) BY <2>3, ChildIsPtr DEF Inv
      <3> QED BY <3>1 DEF ParentOf, PtrRel
    <2>5. ChildRel(parent, node) BY <2>4, <1>5 DEF Inv, InvStruct, InvS1
    <2>6. ~isLeaf[parent] BY <2>5 DEF ChildRel
    <2>7. CASE AtMaxOccupancy(parent)
      <3>1. toSplit' = <<parent>> \o toSplit BY <1>9, <2>7 DEF WhichToSplit
      <3>2. state' = WHICH_TO_SPLIT BY <1>9, <2>7 DEF WhichToSplit
      <3>3. toSplit' \in Seq(Nodes) /\ toSplit' # <<>> /\ Head(toSplit') = parent
        BY <3>1, <2>4, <1>5
      <3>4. TypeOk' BY <1>7, <3>2, <3>3 DEF Inv, TypeOk, WhichToSplit, States
      <3>5. InvArgs' BY <1>6, <1>7, <3>2, StatesDistinct DEF InvArgs, SplitSt
      <3>6. InvCS' BY <1>4, <1>7, <2>6, <2>7, <3>2, <3>3, StatesDistinct DEF InvCS, SplitSt, AtMaxOccupancy
      <3>7. AuxRC(rng)' BY <1>6, <1>7, <3>2 DEF AuxRC, SplitSt
      <3> QED BY <1>2, <3>4, <3>5, <3>6, <3>7 DEF Inv, Aux
    <2>8. CASE ~AtMaxOccupancy(parent)
      <3>1. toSplit' = toSplit BY <1>9, <2>8 DEF WhichToSplit
      <3>2. state' = IF isLeaf[node] THEN SPLIT_LEAF ELSE SPLIT_INNER BY <1>9, <2>8 DEF WhichToSplit
      <3>3. TypeOk' BY <1>7, <3>1, <3>2 DEF Inv, TypeOk, WhichToSplit, States
      <3>4. InvArgs' BY <1>6, <1>7, <3>2, StatesDistinct DEF InvArgs, SplitSt
      <3>5. InvCS' BY <1>4, <1>7, <1>9, <3>1, <3>2, StatesDistinct DEF InvCS, SplitSt, AtMaxOccupancy
      <3>6. AuxRC(rng)' BY <1>6, <1>7, <3>2, StatesDistinct DEF AuxRC, SplitSt
      <3> QED BY <1>2, <3>3, <3>4, <3>5, <3>6 DEF Inv, Aux
    <2> QED BY <2>7, <2>8
  <1> QED BY <1>8, <1>9

LEMMA AddToLeafInv == ASSUME Inv, AddToLeaf PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1> DEFINE key == args[1]
  <1> DEFINE val == args[2]
  <1>2. state = ADD_TO_LEAF BY DEF AddToLeaf
  <1>3. key \in Keys /\ val \in Vals BY <1>2 DEF Inv, InvArgs
  <1>4. focus \in Nodes /\ isLeaf[focus] BY <1>2 DEF Inv, InvCS
  <1>5. key \in rng[focus] BY <1>1, <1>2 DEF Aux, AuxRC
  <1>6. keysOf' = [keysOf EXCEPT ![focus] = keysOf[focus] \cup {key}]
    BY <1>4 DEF AddToLeaf, Inv, TypeOk
  <1>7. /\ root' = root /\ isLeaf' = isLeaf /\ childOf' = childOf /\ lastOf' = lastOf
        /\ focus' = focus /\ args' = args /\ toSplit' = toSplit /\ op' = op
        /\ state' = READY
    BY DEF AddToLeaf
  <1>0. keysOf \in [Nodes -> SUBSET Keys] /\ root \in Nodes BY DEF Inv, TypeOk
  <1>8. /\ \A n \in Nodes : n # focus => keysOf'[n] = keysOf[n]
        /\ keysOf'[focus] = keysOf[focus] \cup {key}
        /\ \A n \in Nodes : keysOf[n] \subseteq keysOf'[n]
    BY <1>6, <1>0, <1>4
  <1>9. \A p, n : p \in Nodes => (ChildRel(p, n)' <=> ChildRel(p, n))
    BY <1>4, <1>7, <1>8 DEF ChildRel
  <1>10. \A p, n : PtrRel(p, n)' <=> PtrRel(p, n) BY <1>7 DEF PtrRel
  <1>11. \A n \in Nodes : IsFree(n)' => IsFree(n) BY <1>8, <1>7 DEF IsFree
  <1>12. TypeOk' BY <1>3, <1>4, <1>6, <1>7 DEF Inv, TypeOk, AddToLeaf, States
  <1>13. IsFree(focus) => focus = root
    BY <1>1, <1>4, <1>5 DEF Aux, AuxS, AuxR5
  <1>14. InvStruct'
    <2>1. InvFin'
      <3> SUFFICES ASSUME NEW n \in Nodes PROVE IsFiniteSet(keysOf'[n]) BY DEF InvFin
      <3>1. IsFiniteSet(keysOf[n]) BY DEF Inv, InvStruct, InvFin
      <3>2. CASE n = focus BY <3>1, <3>2, <1>8, FinFacts
      <3>3. CASE n # focus BY <3>1, <3>3, <1>8
      <3> QED BY <3>2, <3>3
    <2>2. InvS1' BY <1>9, <1>10 DEF Inv, InvStruct, InvS1
    <2>3. InvS2' /\ InvS3' BY <1>9, <1>7 DEF Inv, InvStruct, InvS2, InvS3
    <2>4. InvS4' BY <1>9, <1>11 DEF Inv, InvStruct, InvS4
    <2>5. InvS5'
      <3> SUFFICES ASSUME NEW n \in Nodes, ~IsFree(n)', n # root' PROVE \E p \in Nodes : ChildRel(p, n)'
        BY DEF InvS5
      <3>1. ~IsFree(n)
        <4>1. CASE n = focus BY <4>1, <1>13, <1>7
        <4>2. CASE n # focus BY <4>2, <1>8, <1>7 DEF IsFree
        <4> QED BY <4>1, <4>2
      <3>2. \E p \in Nodes : ChildRel(p, n) BY <3>1, <1>7 DEF Inv, InvStruct, InvS5
      <3> QED BY <3>2, <1>9
    <2>6. InvS6' /\ InvInj'
      BY <1>4, <1>7, <1>8 DEF Inv, InvStruct, InvS6, InvInj
    <2>7. InvRNS'
      BY <1>0, <1>8, <1>7 DEF Inv, InvStruct, InvRNS
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF InvStruct
  <1>15. AuxS(rng, lvl)'
    <2>1. AuxW(lvl)' BY <1>1, <1>9 DEF Aux, AuxS, AuxW
    <2>2. \A p \in Nodes : ~isLeaf[p] => \A k : RngChild(rng, p, k)' = RngChild(rng, p, k)
      BY <1>4, <1>8 DEF RngChild
    <2>3. \A p \in Nodes : ~isLeaf[p] => RngLast(rng, p)' = RngLast(rng, p)
      BY <1>4, <1>8 DEF RngLast
    <2>4. AuxR1(rng)' /\ AuxR2(rng)' /\ AuxR3(rng)'
      BY <1>1, <1>7, <1>8, <2>2, <2>3, <1>4 DEF Aux, AuxS, AuxR1, AuxR2, AuxR3
    <2>5. AuxR4(rng)' BY <1>1, <1>5, <1>8, <1>4 DEF Aux, AuxS, AuxR4
    <2>6. AuxR5(rng)' /\ AuxR6(rng)' BY <1>1, <1>7, <1>11 DEF Aux, AuxS, AuxR5, AuxR6
    <2> QED BY <1>1, <2>1, <2>4, <2>5, <2>6 DEF Aux, AuxS
  <1>16. InvArgs' /\ InvCS' /\ AuxRC(rng)' BY <1>7, StatesDistinct DEF InvArgs, InvCS, AuxRC, SplitSt
  <1> QED BY <1>12, <1>14, <1>15, <1>16 DEF Inv, Aux

LEMMA LeafNoPtr == ASSUME TypeOk, InvS1, NEW p \in Nodes, isLeaf[p]
                   PROVE /\ \A k \in Keys : childOf[p, k] = NIL
                         /\ lastOf[p] = NIL
  <1>1. \A n \in Nodes : ~PtrRel(p, n) BY DEF InvS1, ChildRel
  <1>2. \A k \in Keys : childOf[p, k] \notin Nodes BY <1>1 DEF PtrRel
  <1>3. lastOf[p] \notin Nodes BY <1>1 DEF PtrRel
  <1> QED BY <1>2, <1>3 DEF TypeOk

LEMMA SplitRootLeafInv == ASSUME Inv, SplitRootLeaf PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>a. PICK n1 : n1 = Head(toSplit) OBVIOUS
  <1>b. PICK n2 : n2 = ChooseFreeNode OBVIOUS
  <1>c. PICK nr : nr = CHOOSE n \in Nodes : IsFree(n) /\ (n # n2) OBVIOUS
  <1>d. PICK K : K = keysOf[n1] OBVIOUS
  <1>e. PICK pv : pv = PivotOf(K) OBVIOUS
  <1>f. PICK key : key = args[1] OBVIOUS
  <1> DEFINE K1 == {x \in K : x < pv}
             K2 == {x \in K : KeyAtLeast(x, pv)}
  <1>2. state = SPLIT_ROOT_LEAF /\ HasTwoFreeNodes BY DEF SplitRootLeaf
  <1>3. /\ toSplit # <<>>
        /\ AtMaxOccupancy(n1)
        /\ focus \in Nodes /\ isLeaf[focus]
        /\ n1 = focus \/ ~isLeaf[n1]
        /\ isLeaf[n1] /\ n1 = root
    BY <1>2, <1>a DEF Inv, InvCS, SplitSt
  <1>4. n1 \in Nodes /\ n1 = focus /\ n1 = root BY <1>3, <1>a DEF Inv, TypeOk
  <1>5. key \in Keys /\ args[2] \in Vals /\ key \in rng[focus]
    BY <1>1, <1>2, <1>f DEF Inv, InvArgs, SplitSt, Aux, AuxRC
  <1>6. /\ n2 \in Nodes /\ IsFree(n2)
        /\ nr \in Nodes /\ IsFree(nr) /\ nr # n2
    <2>1. PICK a, b \in Nodes : a # b /\ IsFree(a) /\ IsFree(b) BY <1>2 DEF HasTwoFreeNodes
    <2>2. n2 \in Nodes /\ IsFree(n2) BY <2>1, <1>b DEF ChooseFreeNode
    <2>3. \E n \in Nodes : IsFree(n) /\ n # n2 BY <2>1
    <2> QED BY <2>2, <2>3, <1>c
  <1>7. /\ K \in SUBSET Keys /\ IsFiniteSet(K)
        /\ Cardinality(K) = MaxOccupancy /\ Cardinality(K) >= 2
    BY <1>3, <1>4, <1>d, MaxOccupancyPermitsSplitting DEF Inv, TypeOk, InvStruct, InvFin, AtMaxOccupancy
  <1>8. pv \in K /\ pv \in Keys /\ K1 # {} /\ pv \in K2
        /\ K2 = {x \in K : ~(x < pv)}
    <2>1. pv \in K /\ \E x \in K : x < pv BY <1>7, <1>e, PivotLemma
    <2>2. K2 = {x \in K : ~(x < pv)} BY <2>1, <1>7 DEF KeyAtLeast
    <2> QED BY <2>1, <2>2, <1>7, KeyIrrefl
  <1>9. K # {} /\ ~IsFree(n1) /\ n1 # n2 /\ n1 # nr BY <1>8, <1>6, <1>d DEF IsFree
  <1>10. /\ isLeaf \in [Nodes -> BOOLEAN] /\ keysOf \in [Nodes -> SUBSET Keys]
         /\ childOf \in [Nodes \X Keys -> Nodes \cup {NIL}] /\ lastOf \in [Nodes -> Nodes \cup {NIL}]
         /\ valOf \in [Nodes \X Keys -> Vals \cup {NIL}] /\ root \in Nodes
         /\ toSplit \in Seq(Nodes) /\ op \in {"get", "insert", "update", NIL}
         /\ ret \in Vals \cup {"ok", "error", MISSING, NIL}
    BY DEF Inv, TypeOk
  <1>11. /\ isLeaf[nr] /\ isLeaf[n2] /\ keysOf[nr] = {} /\ keysOf[n2] = {}
         /\ \A k \in Keys : childOf[nr, k] = NIL
         /\ lastOf[nr] = NIL
    BY <1>6, LeafNoPtr DEF Inv, InvStruct, IsFree
  \* Effects of the action
  <1>12. /\ root' = nr
         /\ isLeaf' = [isLeaf EXCEPT ![nr] = FALSE, ![n2] = TRUE]
         /\ keysOf' = [keysOf EXCEPT ![nr] = {pv}, ![n1] = K1, ![n2] = K2]
         /\ childOf' = [childOf EXCEPT ![nr, pv] = n1]
         /\ lastOf' = [lastOf EXCEPT ![nr] = n2]
         /\ state' = ADD_TO_LEAF
         /\ focus' = IF key < pv THEN n1 ELSE n2
         /\ op' = op /\ args' = args /\ ret' = ret /\ toSplit' = toSplit
    BY <1>a, <1>b, <1>c, <1>d, <1>e, <1>f DEF SplitRootLeaf
  <1>13. /\ isLeaf'[nr] = FALSE
         /\ \A n \in Nodes : n # nr => isLeaf'[n] = isLeaf[n]
         /\ isLeaf' \in [Nodes -> BOOLEAN]
    BY <1>12, <1>10, <1>11, <1>6
  <1>14. /\ keysOf'[nr] = {pv} /\ keysOf'[n1] = K1 /\ keysOf'[n2] = K2
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => keysOf'[n] = keysOf[n]
         /\ keysOf' \in [Nodes -> SUBSET Keys]
    BY <1>12, <1>10, <1>6, <1>9, <1>8, <1>7, <1>4
  <1>15. /\ childOf'[nr, pv] = n1
         /\ \A n \in Nodes, k \in Keys : n # nr => childOf'[n, k] = childOf[n, k]
         /\ \A k \in Keys : k # pv => childOf'[nr, k] = NIL
         /\ childOf' \in [Nodes \X Keys -> Nodes \cup {NIL}]
    BY <1>12, <1>10, <1>11, <1>6, <1>8, <1>4
  <1>16. /\ lastOf'[nr] = n2
         /\ \A n \in Nodes : n # nr => lastOf'[n] = lastOf[n]
         /\ lastOf' \in [Nodes -> Nodes \cup {NIL}]
    BY <1>12, <1>10, <1>6
  \* Structure: children relation in the new state
  <1>17. \A n : ChildRel(nr, n)' <=> n \in {n1, n2}
    BY <1>13, <1>14, <1>15, <1>16 DEF ChildRel
  <1>18. \A p \in Nodes : \A n : p # nr => (ChildRel(p, n)' <=> ChildRel(p, n))
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW n, p # nr PROVE ChildRel(p, n)' <=> ChildRel(p, n)
      OBVIOUS
    <2>1. CASE isLeaf[p] BY <2>1, <1>13 DEF ChildRel
    <2>2. CASE ~isLeaf[p]
      <3>1. p \notin {nr, n1, n2} BY <2>2, <1>3, <1>4, <1>11
      <3>2. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p] /\ isLeaf'[p] = isLeaf[p]
            /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
        BY <3>1, <1>13, <1>14, <1>15, <1>16
      <3>3. keysOf[p] \subseteq Keys BY <1>10
      <3> QED BY <3>2, <3>3 DEF ChildRel
    <2> QED BY <2>1, <2>2
  <1>19. \A p, n \in Nodes : ChildRel(p, n) => p \notin {nr, n1, n2} /\ n \notin {nr, n1, n2}
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW n \in Nodes, ChildRel(p, n) PROVE p \notin {nr, n1, n2} /\ n \notin {nr, n1, n2}
      OBVIOUS
    <2>1. ~isLeaf[p] BY DEF ChildRel
    <2>2. ~IsFree(n) BY DEF Inv, InvStruct, InvS4
    <2>3. n # root BY DEF Inv, InvStruct, InvS3
    <2> QED BY <2>1, <2>2, <2>3, <1>3, <1>4, <1>11, <1>6
  <1>20. \A n \in Nodes : PtrRel(nr, n)' <=> n \in {n1, n2}
    BY <1>15, <1>16, <1>4, <1>6, <1>8, NilNotNode DEF PtrRel
  <1>21. \A p \in Nodes : \A n : p # nr => (PtrRel(p, n)' <=> PtrRel(p, n))
    BY <1>15, <1>16 DEF PtrRel
  <1>22. \A n \in Nodes : n \notin {nr, n1, n2} => (IsFree(n)' <=> IsFree(n))
    BY <1>13, <1>14 DEF IsFree
  <1>23. ~IsFree(n1)' /\ ~IsFree(n2)' /\ ~IsFree(nr)'
    BY <1>13, <1>14, <1>8 DEF IsFree
  <1>24. TypeOk'
    <2>1. valOf' \in [Nodes \X Keys -> Vals \cup {NIL}]
      BY <1>10, <1>4, <1>a DEF SplitRootLeaf
    <2>2. focus' \in Nodes \cup {NIL} BY <1>12, <1>4, <1>6
    <2> QED BY <2>1, <2>2, <1>12, <1>13, <1>14, <1>15, <1>16, <1>10, <1>6 DEF TypeOk, States
  <1>25. InvArgs' BY <1>12, <1>5, <1>f, StatesDistinct DEF InvArgs, SplitSt
  <1>26. InvStruct'
    <2>1. InvFin'
      <3> SUFFICES ASSUME NEW n \in Nodes PROVE IsFiniteSet(keysOf'[n]) BY DEF InvFin
      <3>1. IsFiniteSet(K1) /\ IsFiniteSet(K2) /\ IsFiniteSet({pv}) BY <1>7, FinFacts
      <3>2. CASE n \in {nr, n1, n2} BY <3>1, <3>2, <1>14
      <3>3. CASE n \notin {nr, n1, n2} BY <3>3, <1>14 DEF Inv, InvStruct, InvFin
      <3> QED BY <3>2, <3>3
    <2>2. InvS1'
      <3> SUFFICES ASSUME NEW p \in Nodes, NEW n \in Nodes, PtrRel(p, n)' PROVE ChildRel(p, n)'
        BY DEF InvS1
      <3>1. CASE p = nr BY <3>1, <1>20, <1>17
      <3>2. CASE p # nr
        <4>1. PtrRel(p, n) BY <3>2, <1>21
        <4>2. ChildRel(p, n) BY <4>1 DEF Inv, InvStruct, InvS1
        <4> QED BY <4>2, <3>2, <1>18
      <3> QED BY <3>1, <3>2
    <2>3. InvS2'
      <3> SUFFICES ASSUME NEW p1 \in Nodes, NEW p2 \in Nodes, NEW n \in Nodes,
                          ChildRel(p1, n)', ChildRel(p2, n)'
                   PROVE p1 = p2
        BY DEF InvS2
      <3>1. CASE p1 = nr /\ p2 = nr BY <3>1
      <3>2. CASE p1 = nr /\ p2 # nr
        <4>1. n \in {n1, n2} BY <3>2, <1>17
        <4>2. ChildRel(p2, n) BY <3>2, <1>18
        <4> QED BY <4>1, <4>2, <1>19
      <3>3. CASE p1 # nr /\ p2 = nr
        <4>1. n \in {n1, n2} BY <3>3, <1>17
        <4>2. ChildRel(p1, n) BY <3>3, <1>18
        <4> QED BY <4>1, <4>2, <1>19
      <3>4. CASE p1 # nr /\ p2 # nr
        <4>1. ChildRel(p1, n) /\ ChildRel(p2, n) BY <3>4, <1>18
        <4> QED BY <4>1 DEF Inv, InvStruct, InvS2
      <3> QED BY <3>1, <3>2, <3>3, <3>4
    <2>4. InvS3'
      <3> SUFFICES ASSUME NEW p \in Nodes, ChildRel(p, nr)' PROVE FALSE
        BY <1>12 DEF InvS3
      <3>1. CASE p = nr BY <3>1, <1>17, <1>9, <1>6
      <3>2. CASE p # nr
        <4>1. ChildRel(p, nr) BY <3>2, <1>18
        <4> QED BY <4>1, <1>19, <1>6
      <3> QED BY <3>1, <3>2
    <2>5. InvS4'
      <3> SUFFICES ASSUME NEW p \in Nodes, NEW n \in Nodes, ChildRel(p, n)' PROVE ~IsFree(n)'
        BY DEF InvS4
      <3>1. CASE p = nr BY <3>1, <1>17, <1>23
      <3>2. CASE p # nr
        <4>1. ChildRel(p, n) BY <3>2, <1>18
        <4>2. ~IsFree(n) /\ n \notin {nr, n1, n2} BY <4>1, <1>19 DEF Inv, InvStruct, InvS4
        <4> QED BY <4>2, <1>22
      <3> QED BY <3>1, <3>2
    <2>6. InvS5'
      <3> SUFFICES ASSUME NEW n \in Nodes, ~IsFree(n)', n # nr PROVE \E p \in Nodes : ChildRel(p, n)'
        BY <1>12 DEF InvS5
      <3>1. CASE n \in {n1, n2} BY <3>1, <1>17, <1>6
      <3>2. CASE n \notin {n1, n2}
        <4>1. ~IsFree(n) /\ n # root BY <3>2, <1>22, <1>4
        <4>2. PICK p \in Nodes : ChildRel(p, n) BY <4>1 DEF Inv, InvStruct, InvS5
        <4>3. p # nr BY <4>2, <1>19
        <4> QED BY <4>2, <4>3, <1>18
      <3> QED BY <3>1, <3>2
    <2>7. InvS6'
      <3> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                   PROVE lastOf'[p] \in Nodes /\ \A k \in keysOf'[p] : childOf'[p, k] \in Nodes
        BY DEF InvS6
      <3>1. CASE p = nr BY <3>1, <1>14, <1>15, <1>16, <1>6, <1>4
      <3>2. CASE p # nr
        <4>1. ~isLeaf[p] BY <3>2, <1>13
        <4>2. p \notin {nr, n1, n2} BY <4>1, <1>3, <1>4, <1>11
        <4>3. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p] /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
          BY <4>2, <1>14, <1>15, <1>16
        <4> QED BY <4>1, <4>3, <1>10 DEF Inv, InvStruct, InvS6
      <3> QED BY <3>1, <3>2
    <2>8. InvInj'
      <3> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                   PROVE /\ \A k1, k2 \in keysOf'[p] : childOf'[p, k1] = childOf'[p, k2] => k1 = k2
                         /\ \A k \in keysOf'[p] : childOf'[p, k] # lastOf'[p]
        BY DEF InvInj
      <3>1. CASE p = nr BY <3>1, <1>14, <1>15, <1>16, <1>9
      <3>2. CASE p # nr
        <4>1. ~isLeaf[p] BY <3>2, <1>13
        <4>2. p \notin {nr, n1, n2} BY <4>1, <1>3, <1>4, <1>11
        <4>3. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p] /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
          BY <4>2, <1>14, <1>15, <1>16
        <4> QED BY <4>1, <4>3, <1>10 DEF Inv, InvStruct, InvInj
      <3> QED BY <3>1, <3>2
    <2>9. InvRNS'
      BY <1>12, <1>14, <1>15 DEF InvRNS
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF InvStruct
  <1>27. InvCS'
    <2>1. focus' \in Nodes /\ isLeaf'[focus']
      <3>1. isLeaf'[n1] /\ isLeaf'[n2] BY <1>13, <1>3, <1>4, <1>6, <1>9, <1>11
      <3> QED BY <3>1, <1>12, <1>4, <1>6
    <2> QED BY <2>1, <1>12, StatesDistinct DEF InvCS, SplitSt
  \* Witnesses
  <1>28. PICK rng2 : rng2 = [rng EXCEPT ![nr] = Keys, ![n1] = {x \in Keys : x < pv},
                                        ![n2] = {x \in Keys : ~(x < pv)}]
    OBVIOUS
  <1>29. PICK lvl2 : lvl2 = [lvl EXCEPT ![nr] = lvl[n1] + lvl[n2] + 1]
    OBVIOUS
  <1>30. rng \in [Nodes -> SUBSET Keys] /\ lvl \in [Nodes -> Nat] BY <1>1 DEF Aux, AuxS
  <1>31. /\ rng2[nr] = Keys /\ rng2[n1] = {x \in Keys : x < pv} /\ rng2[n2] = {x \in Keys : ~(x < pv)}
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => rng2[n] = rng[n]
         /\ rng2 \in [Nodes -> SUBSET Keys]
    BY <1>28, <1>30, <1>6, <1>9, <1>4
  <1>32. /\ lvl2[nr] = lvl[n1] + lvl[n2] + 1
         /\ \A n \in Nodes : n # nr => lvl2[n] = lvl[n]
         /\ lvl2 \in [Nodes -> Nat]
    BY <1>29, <1>30, <1>6, <1>4
  <1>33. rng[n1] = Keys BY <1>1, <1>4 DEF Aux, AuxS, AuxR1
  <1>34. AuxW(lvl2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW n \in Nodes, ChildRel(p, n)' PROVE lvl2[n] < lvl2[p]
      BY DEF AuxW
    <2>1. CASE p = nr
      <3>1. n \in {n1, n2} BY <2>1, <1>17
      <3> QED BY <3>1, <2>1, <1>32, <1>30, <1>9, <1>6, <1>4
    <2>2. CASE p # nr
      <3>1. ChildRel(p, n) BY <2>2, <1>18
      <3>2. lvl[n] < lvl[p] BY <3>1, <1>1 DEF Aux, AuxS, AuxW
      <3>3. n # nr BY <3>1, <1>19
      <3> QED BY <3>2, <3>3, <2>2, <1>32
    <2> QED BY <2>1, <2>2
  <1>35. AuxR1(rng2)' BY <1>12, <1>31 DEF AuxR1
  <1>36. AuxR2(rng2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p], NEW k \in keysOf'[p]
                 PROVE rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
      BY DEF AuxR2
    <2>1. CASE p = nr
      <3>1. k = pv BY <2>1, <1>14
      <3>2. childOf'[p, k] = n1 BY <3>1, <2>1, <1>15
      <3>3. RngChild(rng2, p, k)' = {x \in Keys : x < pv /\ \A j \in {pv} : j < pv => ~(x < j)}
        BY <3>1, <2>1, <1>14, <1>31 DEF RngChild
      <3> QED BY <3>2, <3>3, <1>31, <1>8, KeyIrrefl
    <2>2. CASE p # nr
      <3>1. ~isLeaf[p] BY <2>2, <1>13
      <3>2. p \notin {nr, n1, n2} BY <3>1, <1>3, <1>4, <1>11
      <3>3. keysOf'[p] = keysOf[p] /\ \A kk \in Keys : childOf'[p, kk] = childOf[p, kk]
        BY <3>2, <1>14, <1>15
      <3>4. k \in keysOf[p] /\ k \in Keys BY <3>3, <1>10
      <3>5. ChildRel(p, childOf[p, k]) /\ childOf[p, k] \in Nodes
        BY <3>1, <3>4 DEF ChildRel, Inv, InvStruct, InvS6
      <3>6. childOf[p, k] \notin {nr, n1, n2} BY <3>5, <1>19
      <3>7. rng2[childOf'[p, k]] = rng[childOf[p, k]] BY <3>3, <3>4, <3>5, <3>6, <1>31
      <3>8. rng[childOf[p, k]] = RngChild(rng, p, k) BY <3>1, <3>4, <1>1 DEF Aux, AuxS, AuxR2
      <3>9. RngChild(rng2, p, k)' = RngChild(rng, p, k) BY <3>2, <3>3, <1>31 DEF RngChild
      <3> QED BY <3>7, <3>8, <3>9
    <2> QED BY <2>1, <2>2
  <1>37. AuxR3(rng2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                 PROVE rng2[lastOf'[p]] = RngLast(rng2, p)'
      BY DEF AuxR3
    <2>1. CASE p = nr
      <3>1. lastOf'[p] = n2 BY <2>1, <1>16
      <3>2. RngLast(rng2, p)' = {x \in Keys : \A j \in {pv} : ~(x < j)}
        BY <2>1, <1>14, <1>31 DEF RngLast
      <3> QED BY <3>1, <3>2, <1>31
    <2>2. CASE p # nr
      <3>1. ~isLeaf[p] BY <2>2, <1>13
      <3>2. p \notin {nr, n1, n2} BY <3>1, <1>3, <1>4, <1>11
      <3>3. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p]
        BY <3>2, <1>14, <1>16
      <3>5. ChildRel(p, lastOf[p]) /\ lastOf[p] \in Nodes
        BY <3>1 DEF ChildRel, Inv, InvStruct, InvS6
      <3>6. lastOf[p] \notin {nr, n1, n2} BY <3>5, <1>19
      <3>7. rng2[lastOf'[p]] = rng[lastOf[p]] BY <3>3, <3>5, <3>6, <1>31
      <3>8. rng[lastOf[p]] = RngLast(rng, p) BY <3>1, <1>1 DEF Aux, AuxS, AuxR3
      <3>9. RngLast(rng2, p)' = RngLast(rng, p) BY <3>2, <3>3, <1>31 DEF RngLast
      <3> QED BY <3>7, <3>8, <3>9
    <2> QED BY <2>1, <2>2
  <1>38. AuxR4(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes PROVE keysOf'[n] \subseteq rng2[n]
      BY DEF AuxR4
    <2>1. CASE n = nr BY <2>1, <1>14, <1>31, <1>8
    <2>2. CASE n = n1 BY <2>2, <1>14, <1>31, <1>7
    <2>3. CASE n = n2 BY <2>3, <1>14, <1>31, <1>7, <1>8, <1>9, <1>6
    <2>4. CASE n \notin {nr, n1, n2} BY <2>4, <1>14, <1>31, <1>1 DEF Aux, AuxS, AuxR4
    <2> QED BY <2>1, <2>2, <2>3, <2>4
  <1>39. AuxR5(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes, IsFree(n)', n # root' PROVE rng2[n] = {}
      BY DEF AuxR5
    <2>1. n \notin {nr, n1, n2} BY <1>23
    <2>2. IsFree(n) /\ n # root BY <2>1, <1>22, <1>4
    <2> QED BY <2>1, <2>2, <1>31, <1>1 DEF Aux, AuxS, AuxR5
  <1>40. AuxR6(rng2)'
    <2> SUFFICES ASSUME NEW m1 \in Nodes, NEW m2 \in Nodes, isLeaf'[m1], isLeaf'[m2], m1 # m2
                 PROVE rng2[m1] \cap rng2[m2] = {}
      BY DEF AuxR6
    <2>1. m1 # nr /\ m2 # nr BY <1>13
    <2>2. isLeaf[m1] /\ isLeaf[m2] BY <2>1, <1>13
    <2>3. \A m \in Nodes : isLeaf[m] /\ m # n1 => rng[m] = {}
      BY <1>33, <1>1, <1>30, <1>3, <1>4 DEF Aux, AuxS, AuxR6
    <2>4. CASE {m1, m2} = {n1, n2} BY <2>4, <1>31, <1>9
    <2>5. CASE m1 \in {n1, n2} /\ m2 \notin {n1, n2}
      BY <2>5, <2>1, <2>2, <2>3, <1>31
    <2>6. CASE m2 \in {n1, n2} /\ m1 \notin {n1, n2}
      BY <2>6, <2>1, <2>2, <2>3, <1>31
    <2>7. CASE m1 \notin {n1, n2} /\ m2 \notin {n1, n2}
      BY <2>7, <2>1, <2>2, <2>3, <1>31
    <2> QED BY <2>4, <2>5, <2>6, <2>7
  <1>41. AuxRC(rng2)'
    <2>1. args'[1] \in rng2[focus']
      <3>1. CASE key < pv BY <3>1, <1>12, <1>31, <1>5, <1>f
      <3>2. CASE ~(key < pv) BY <3>2, <1>12, <1>31, <1>5, <1>f
      <3> QED BY <3>1, <3>2
    <2> QED BY <2>1 DEF AuxRC
  <1>42. Aux(rng2, lvl2)'
    BY <1>31, <1>32, <1>34, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40, <1>41 DEF Aux, AuxS
  <1> QED BY <1>24, <1>25, <1>26, <1>27, <1>42 DEF Inv

LEMMA SplitRootInnerInv == ASSUME Inv, SplitRootInner PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>a. PICK n1 : n1 = Head(toSplit) OBVIOUS
  <1>b. PICK n2 : n2 = ChooseFreeNode OBVIOUS
  <1>c. PICK nr : nr = CHOOSE n \in Nodes : IsFree(n) /\ (n # n2) OBVIOUS
  <1>d. PICK K : K = keysOf[n1] OBVIOUS
  <1>e. PICK pv : pv = PivotOf(K) OBVIOUS
  <1>f. PICK key : key = args[1] OBVIOUS
  <1> DEFINE K1 == {x \in K : x < pv}
             K2 == {x \in K : x > pv}
  <1>2. state = SPLIT_ROOT_INNER /\ HasTwoFreeNodes BY DEF SplitRootInner
  <1>3. /\ toSplit # <<>>
        /\ AtMaxOccupancy(n1)
        /\ focus \in Nodes /\ isLeaf[focus]
        /\ ~isLeaf[n1] /\ n1 = root
    BY <1>2, <1>a DEF Inv, InvCS, SplitSt
  <1>4. n1 \in Nodes BY <1>3, <1>a DEF Inv, TypeOk
  <1>5. key \in Keys /\ args[2] \in Vals /\ key \in rng[focus]
    BY <1>1, <1>2, <1>f DEF Inv, InvArgs, SplitSt, Aux, AuxRC
  <1>6. /\ n2 \in Nodes /\ IsFree(n2)
        /\ nr \in Nodes /\ IsFree(nr) /\ nr # n2
    <2>1. PICK a, b \in Nodes : a # b /\ IsFree(a) /\ IsFree(b) BY <1>2 DEF HasTwoFreeNodes
    <2>2. n2 \in Nodes /\ IsFree(n2) BY <2>1, <1>b DEF ChooseFreeNode
    <2>3. \E n \in Nodes : IsFree(n) /\ n # n2 BY <2>1
    <2> QED BY <2>2, <2>3, <1>c
  <1>7. /\ K \in SUBSET Keys /\ IsFiniteSet(K)
        /\ Cardinality(K) = MaxOccupancy /\ Cardinality(K) >= 2
    BY <1>3, <1>4, <1>d, MaxOccupancyPermitsSplitting DEF Inv, TypeOk, InvStruct, InvFin, AtMaxOccupancy
  <1>8. /\ pv \in K /\ pv \in Keys
        /\ K2 = {x \in K : pv < x}
        /\ pv \notin K1 /\ pv \notin K2 /\ K1 \cap K2 = {}
        /\ \A j \in K : j \in K1 \/ j = pv \/ j \in K2
    <2>1. pv \in K BY <1>7, <1>e, PivotLemma
    <2> QED BY <2>1, <1>7, KeyIrrefl, KeyAsym, KeyTotal
  <1>9. ~IsFree(n1) /\ n1 # n2 /\ n1 # nr BY <1>3, <1>6 DEF IsFree
  <1>10. /\ isLeaf \in [Nodes -> BOOLEAN] /\ keysOf \in [Nodes -> SUBSET Keys]
         /\ childOf \in [Nodes \X Keys -> Nodes \cup {NIL}] /\ lastOf \in [Nodes -> Nodes \cup {NIL}]
         /\ valOf \in [Nodes \X Keys -> Vals \cup {NIL}] /\ root \in Nodes
         /\ toSplit \in Seq(Nodes) /\ op \in {"get", "insert", "update", NIL}
         /\ ret \in Vals \cup {"ok", "error", MISSING, NIL}
         /\ focus \in Nodes \cup {NIL}
    BY DEF Inv, TypeOk
  <1>11. /\ isLeaf[nr] /\ isLeaf[n2] /\ keysOf[nr] = {} /\ keysOf[n2] = {}
         /\ \A k \in Keys : childOf[nr, k] = NIL /\ childOf[n2, k] = NIL
         /\ lastOf[nr] = NIL /\ lastOf[n2] = NIL
    BY <1>6, LeafNoPtr DEF Inv, InvStruct, IsFree
  <1>12. /\ lastOf[n1] \in Nodes /\ \A k \in K : childOf[n1, k] \in Nodes
         /\ ChildRel(n1, lastOf[n1]) /\ \A k \in K : ChildRel(n1, childOf[n1, k])
    BY <1>3, <1>4, <1>d DEF Inv, InvStruct, InvS6, ChildRel
  <1>13. \A p, n \in Nodes : ChildRel(p, n) => p \notin {nr, n2} /\ n \notin {nr, n1, n2}
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW n \in Nodes, ChildRel(p, n) PROVE p \notin {nr, n2} /\ n \notin {nr, n1, n2}
      OBVIOUS
    <2>1. ~isLeaf[p] BY DEF ChildRel
    <2>2. ~IsFree(n) BY DEF Inv, InvStruct, InvS4
    <2>3. n # root BY DEF Inv, InvStruct, InvS3
    <2> QED BY <2>1, <2>2, <2>3, <1>3, <1>11, <1>6
  <1>14. focus \notin {nr, n1, n2}
    <2>1. focus # n1 BY <1>3
    <2>2. rng[focus] # {} BY <1>5
    <2>3. ~(IsFree(focus) /\ focus # root) BY <2>2, <1>1, <1>3 DEF Aux, AuxS, AuxR5
    <2> QED BY <2>1, <2>3, <1>3, <1>6
  \* Effects
  <1>15. /\ root' = nr
         /\ isLeaf' = [isLeaf EXCEPT ![nr] = FALSE, ![n2] = FALSE]
         /\ keysOf' = [keysOf EXCEPT ![nr] = {pv}, ![n1] = K1, ![n2] = K2]
         /\ childOf' = [nk \in Nodes \X Keys |->
                          LET n == nk[1]
                              k == nk[2]
                          IN CASE n=nr /\ k=pv -> n1
                            [] n=n1 /\ k \in K2 -> NIL
                            [] n=n1 /\ k \in K1 -> childOf[n1, k]
                            [] n=n2 /\ k \in K2 -> childOf[n1, k]
                            [] OTHER                -> childOf[n, k]]
         /\ lastOf' = [lastOf EXCEPT ![nr]=n2, ![n1]=childOf[n1, pv], ![n2]=lastOf[n1]]
         /\ toSplit' = <<>> /\ state' = ADD_TO_LEAF
         /\ op' = op /\ args' = args /\ ret' = ret /\ focus' = focus /\ valOf' = valOf
    BY <1>a, <1>b, <1>c, <1>d, <1>e DEF SplitRootInner
  <1>16. /\ isLeaf'[nr] = FALSE /\ isLeaf'[n2] = FALSE
         /\ \A n \in Nodes : n \notin {nr, n2} => isLeaf'[n] = isLeaf[n]
         /\ isLeaf' \in [Nodes -> BOOLEAN]
    BY <1>15, <1>10, <1>6
  <1>17. /\ keysOf'[nr] = {pv} /\ keysOf'[n1] = K1 /\ keysOf'[n2] = K2
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => keysOf'[n] = keysOf[n]
         /\ keysOf' \in [Nodes -> SUBSET Keys]
    BY <1>15, <1>10, <1>6, <1>9, <1>8, <1>7, <1>4
  <1>18. /\ \A k \in Keys : childOf'[nr, k] = IF k = pv THEN n1 ELSE NIL
         /\ \A k \in Keys : childOf'[n1, k] = IF k \in K2 THEN NIL ELSE childOf[n1, k]
         /\ \A k \in Keys : childOf'[n2, k] = IF k \in K2 THEN childOf[n1, k] ELSE NIL
         /\ \A n \in Nodes : \A k \in Keys : n \notin {nr, n1, n2} => childOf'[n, k] = childOf[n, k]
         /\ childOf' \in [Nodes \X Keys -> Nodes \cup {NIL}]
    <2>1. \A n \in Nodes : \A k \in Keys :
             childOf'[n, k] = IF n = nr /\ k = pv THEN n1
                              ELSE IF n = n1 /\ k \in K2 THEN NIL
                              ELSE IF n = n1 /\ k \in K1 THEN childOf[n1, k]
                              ELSE IF n = n2 /\ k \in K2 THEN childOf[n1, k]
                              ELSE childOf[n, k]
      BY <1>15, <1>6, <1>9, <1>8
    <2>2. \A k \in Keys : childOf'[nr, k] = IF k = pv THEN n1 ELSE NIL
      BY <2>1, <1>6, <1>9, <1>11
    <2>3. \A k \in Keys : childOf'[n1, k] = IF k \in K2 THEN NIL ELSE childOf[n1, k]
      BY <2>1, <1>6, <1>9, <1>4
    <2>4. \A k \in Keys : childOf'[n2, k] = IF k \in K2 THEN childOf[n1, k] ELSE NIL
      BY <2>1, <1>6, <1>9, <1>11
    <2>5. childOf' \in [Nodes \X Keys -> Nodes \cup {NIL}]
      <3>1. \A k \in Keys : childOf[n1, k] \in Nodes \cup {NIL} BY <1>10, <1>4
      <3> QED BY <3>1, <1>15, <1>10, <1>4
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5
  <1>19. /\ lastOf'[nr] = n2 /\ lastOf'[n1] = childOf[n1, pv] /\ lastOf'[n2] = lastOf[n1]
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => lastOf'[n] = lastOf[n]
         /\ lastOf' \in [Nodes -> Nodes \cup {NIL}]
    BY <1>15, <1>10, <1>6, <1>9, <1>4, <1>8
  \* Children in the new state
  <1>20. \A c : ChildRel(nr, c)' <=> c \in {n1, n2}
    BY <1>16, <1>17, <1>18, <1>19, <1>8 DEF ChildRel
  <1>21. \A c : ChildRel(n1, c)' <=> (c = childOf[n1, pv] \/ \E k \in K1 : c = childOf[n1, k])
    <2>1. ~isLeaf'[n1] BY <1>16, <1>3, <1>9, <1>4
    <2>2. \A k \in K1 : childOf'[n1, k] = childOf[n1, k] BY <1>18, <1>8, <1>7
    <2> QED BY <2>1, <2>2, <1>17, <1>19 DEF ChildRel
  <1>22. \A c : ChildRel(n2, c)' <=> (c = lastOf[n1] \/ \E k \in K2 : c = childOf[n1, k])
    <2>1. ~isLeaf'[n2] BY <1>16
    <2>2. \A k \in K2 : childOf'[n2, k] = childOf[n1, k] BY <1>18, <1>7
    <2> QED BY <2>1, <2>2, <1>17, <1>19 DEF ChildRel
  <1>23. \A p \in Nodes : \A c : p \notin {nr, n1, n2} => (ChildRel(p, c)' <=> ChildRel(p, c))
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW c, p \notin {nr, n1, n2} PROVE ChildRel(p, c)' <=> ChildRel(p, c)
      OBVIOUS
    <2>1. isLeaf'[p] = isLeaf[p] /\ keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p]
          /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
      BY <1>16, <1>17, <1>18, <1>19
    <2>2. keysOf[p] \subseteq Keys BY <1>10
    <2> QED BY <2>1, <2>2 DEF ChildRel
  <1>24. \A c : ChildRel(n1, c) <=> (ChildRel(n1, c)' \/ ChildRel(n2, c)')
    <2>1. \A c : ChildRel(n1, c) <=> (c = lastOf[n1] \/ \E k \in K : c = childOf[n1, k])
      BY <1>3, <1>d DEF ChildRel
    <2> QED BY <2>1, <1>21, <1>22, <1>8
  <1>25. \A c : ~(ChildRel(n1, c)' /\ ChildRel(n2, c)')
    <2>1. /\ \A k1, k2 \in K : childOf[n1, k1] = childOf[n1, k2] => k1 = k2
          /\ \A k \in K : childOf[n1, k] # lastOf[n1]
      BY <1>3, <1>4, <1>d DEF Inv, InvStruct, InvInj
    <2> QED BY <2>1, <1>21, <1>22, <1>8
  <1>26. \A c \in Nodes : PtrRel(nr, c)' <=> c \in {n1, n2}
    BY <1>18, <1>19, <1>4, <1>6, <1>8, NilNotNode DEF PtrRel
  <1>27. \A c \in Nodes : PtrRel(n1, c)' => ChildRel(n1, c)'
    <2> SUFFICES ASSUME NEW c \in Nodes, PtrRel(n1, c)' PROVE ChildRel(n1, c)'
      OBVIOUS
    <2>1. \A k \in Keys : k \notin K => childOf[n1, k] = NIL
      BY <1>3, <1>d DEF Inv, InvStruct, InvRNS
    <2>2. CASE lastOf'[n1] = c BY <2>2, <1>19, <1>21
    <2>3. CASE \E k \in Keys : c = childOf'[n1, k]
      <3>1. PICK k \in Keys : c = childOf'[n1, k] BY <2>3
      <3>2. k \notin K2 BY <3>1, <1>18, NilNotNode
      <3>3. k \in K BY <3>1, <3>2, <2>1, <1>18, NilNotNode
      <3>4. k \in K1 \/ k = pv BY <3>2, <3>3, <1>8
      <3> QED BY <3>1, <3>2, <3>4, <1>18, <1>21
    <2> QED BY <2>2, <2>3 DEF PtrRel
  <1>28. \A c \in Nodes : PtrRel(n2, c)' => ChildRel(n2, c)'
    <2> SUFFICES ASSUME NEW c \in Nodes, PtrRel(n2, c)' PROVE ChildRel(n2, c)'
      OBVIOUS
    <2>1. CASE lastOf'[n2] = c BY <2>1, <1>19, <1>22
    <2>2. CASE \E k \in Keys : c = childOf'[n2, k]
      <3>1. PICK k \in Keys : c = childOf'[n2, k] BY <2>2
      <3>2. k \in K2 BY <3>1, <1>18, NilNotNode
      <3> QED BY <3>1, <3>2, <1>18, <1>22
    <2> QED BY <2>1, <2>2 DEF PtrRel
  <1>29. \A p \in Nodes : \A c : p \notin {nr, n1, n2} => (PtrRel(p, c)' <=> PtrRel(p, c))
    BY <1>18, <1>19 DEF PtrRel
  <1>30. /\ ~IsFree(nr)' /\ ~IsFree(n1)' /\ ~IsFree(n2)'
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => (IsFree(n)' <=> IsFree(n))
    BY <1>16, <1>17, <1>3, <1>9, <1>4 DEF IsFree
  <1>31. TypeOk'
    BY <1>15, <1>16, <1>17, <1>18, <1>19, <1>10, <1>6 DEF TypeOk, States
  <1>32. InvArgs' BY <1>15, <1>5, <1>f, StatesDistinct DEF InvArgs, SplitSt
  <1>33. InvStruct'
    <2>1. InvFin'
      <3> SUFFICES ASSUME NEW n \in Nodes PROVE IsFiniteSet(keysOf'[n]) BY DEF InvFin
      <3>1. IsFiniteSet(K1) /\ IsFiniteSet(K2) /\ IsFiniteSet({pv}) BY <1>7, FinFacts
      <3>2. CASE n \in {nr, n1, n2} BY <3>1, <3>2, <1>17
      <3>3. CASE n \notin {nr, n1, n2} BY <3>3, <1>17 DEF Inv, InvStruct, InvFin
      <3> QED BY <3>2, <3>3
    <2>2. InvS1'
      <3> SUFFICES ASSUME NEW p \in Nodes, NEW c \in Nodes, PtrRel(p, c)' PROVE ChildRel(p, c)'
        BY DEF InvS1
      <3>1. CASE p = nr BY <3>1, <1>26, <1>20
      <3>2. CASE p = n1 BY <3>2, <1>27
      <3>3. CASE p = n2 BY <3>3, <1>28
      <3>4. CASE p \notin {nr, n1, n2}
        <4>1. PtrRel(p, c) BY <3>4, <1>29
        <4>2. ChildRel(p, c) BY <4>1 DEF Inv, InvStruct, InvS1
        <4> QED BY <4>2, <3>4, <1>23
      <3> QED BY <3>1, <3>2, <3>3, <3>4
    <2>3. InvS2'
      <3> SUFFICES ASSUME NEW p1 \in Nodes, NEW p2 \in Nodes, NEW c \in Nodes,
                          ChildRel(p1, c)', ChildRel(p2, c)'
                   PROVE p1 = p2
        BY DEF InvS2
      <3> DEFINE Old(p) == IF p \in {n1, n2} THEN n1 ELSE p
      <3>1. \A p \in Nodes : p # nr /\ ChildRel(p, c)' => ChildRel(Old(p), c)
        BY <1>23, <1>24
      <3>2. CASE p1 = nr /\ p2 = nr BY <3>2
      <3>3. CASE p1 = nr /\ p2 # nr
        <4>1. c \in {n1, n2} BY <3>3, <1>20
        <4>2. ChildRel(Old(p2), c) BY <3>3, <3>1
        <4> QED BY <4>1, <4>2, <1>13, <1>4
      <3>4. CASE p1 # nr /\ p2 = nr
        <4>1. c \in {n1, n2} BY <3>4, <1>20
        <4>2. ChildRel(Old(p1), c) BY <3>4, <3>1
        <4> QED BY <4>1, <4>2, <1>13, <1>4
      <3>5. CASE p1 # nr /\ p2 # nr
        <4>1. ChildRel(Old(p1), c) /\ ChildRel(Old(p2), c) BY <3>5, <3>1
        <4>2. Old(p1) = Old(p2) BY <4>1, <1>4 DEF Inv, InvStruct, InvS2
        <4>3. CASE p1 \in {n1, n2} /\ p2 \in {n1, n2} BY <4>3, <1>25
        <4>4. CASE ~(p1 \in {n1, n2} /\ p2 \in {n1, n2})
          <5>1. CASE p1 \in {n1, n2}
            <6>1. Old(p2) = n1 BY <4>2, <5>1
            <6>2. p2 \notin {n1, n2} BY <4>4, <5>1
            <6> QED BY <6>1, <6>2
          <5>2. CASE p2 \in {n1, n2}
            <6>1. Old(p1) = n1 BY <4>2, <5>2
            <6>2. p1 \notin {n1, n2} BY <4>4, <5>2
            <6> QED BY <6>1, <6>2
          <5>3. CASE p1 \notin {n1, n2} /\ p2 \notin {n1, n2} BY <5>3, <4>2
          <5> QED BY <5>1, <5>2, <5>3
        <4> QED BY <4>3, <4>4
      <3> QED BY <3>2, <3>3, <3>4, <3>5
    <2>4. InvS3'
      <3> SUFFICES ASSUME NEW p \in Nodes, ChildRel(p, nr)' PROVE FALSE
        BY <1>15 DEF InvS3
      <3>1. CASE p = nr BY <3>1, <1>20, <1>9, <1>6
      <3>2. CASE p \in {n1, n2}
        <4>1. ChildRel(n1, nr) BY <3>2, <1>24
        <4> QED BY <4>1, <1>13, <1>4, <1>6
      <3>3. CASE p \notin {nr, n1, n2}
        <4>1. ChildRel(p, nr) BY <3>3, <1>23
        <4> QED BY <4>1, <1>13, <1>6
      <3> QED BY <3>1, <3>2, <3>3
    <2>5. InvS4'
      <3> SUFFICES ASSUME NEW p \in Nodes, NEW c \in Nodes, ChildRel(p, c)' PROVE ~IsFree(c)'
        BY DEF InvS4
      <3>1. CASE p = nr BY <3>1, <1>20, <1>30
      <3>2. CASE p \in {n1, n2}
        <4>1. ChildRel(n1, c) BY <3>2, <1>24
        <4>2. ~IsFree(c) /\ c \notin {nr, n1, n2} BY <4>1, <1>13, <1>4 DEF Inv, InvStruct, InvS4
        <4> QED BY <4>2, <1>30
      <3>3. CASE p \notin {nr, n1, n2}
        <4>1. ChildRel(p, c) BY <3>3, <1>23
        <4>2. ~IsFree(c) /\ c \notin {nr, n1, n2} BY <4>1, <1>13 DEF Inv, InvStruct, InvS4
        <4> QED BY <4>2, <1>30
      <3> QED BY <3>1, <3>2, <3>3
    <2>6. InvS5'
      <3> SUFFICES ASSUME NEW c \in Nodes, ~IsFree(c)', c # nr PROVE \E p \in Nodes : ChildRel(p, c)'
        BY <1>15 DEF InvS5
      <3>1. CASE c \in {n1, n2} BY <3>1, <1>20, <1>6
      <3>2. CASE c \notin {n1, n2}
        <4>1. ~IsFree(c) /\ c # root BY <3>2, <1>30, <1>3
        <4>2. PICK p \in Nodes : ChildRel(p, c) BY <4>1 DEF Inv, InvStruct, InvS5
        <4>3. p \notin {nr, n2} BY <4>2, <1>13
        <4>4. CASE p = n1 BY <4>2, <4>4, <1>24, <1>4, <1>6
        <4>5. CASE p # n1 BY <4>2, <4>3, <4>5, <1>23
        <4> QED BY <4>4, <4>5
      <3> QED BY <3>1, <3>2
    <2>7. InvS6'
      <3> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                   PROVE lastOf'[p] \in Nodes /\ \A k \in keysOf'[p] : childOf'[p, k] \in Nodes
        BY DEF InvS6
      <3>1. CASE p = nr BY <3>1, <1>17, <1>18, <1>19, <1>6, <1>4, <1>8
      <3>2. CASE p = n1
        <4>1. \A k \in K1 : childOf'[n1, k] = childOf[n1, k] BY <1>18, <1>8, <1>7
        <4> QED BY <3>2, <4>1, <1>17, <1>19, <1>12, <1>8
      <3>3. CASE p = n2 BY <3>3, <1>17, <1>18, <1>19, <1>12, <1>7
      <3>4. CASE p \notin {nr, n1, n2}
        <4>1. ~isLeaf[p] BY <3>4, <1>16
        <4>2. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p] /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
          BY <3>4, <1>17, <1>18, <1>19
        <4> QED BY <4>1, <4>2, <1>10 DEF Inv, InvStruct, InvS6
      <3> QED BY <3>1, <3>2, <3>3, <3>4
    <2>8. InvInj'
      <3> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                   PROVE /\ \A k1, k2 \in keysOf'[p] : childOf'[p, k1] = childOf'[p, k2] => k1 = k2
                         /\ \A k \in keysOf'[p] : childOf'[p, k] # lastOf'[p]
        BY DEF InvInj
      <3>0. /\ \A k1, k2 \in K : childOf[n1, k1] = childOf[n1, k2] => k1 = k2
            /\ \A k \in K : childOf[n1, k] # lastOf[n1]
        BY <1>3, <1>4, <1>d DEF Inv, InvStruct, InvInj
      <3>1. CASE p = nr BY <3>1, <1>17, <1>18, <1>19, <1>9, <1>8
      <3>2. CASE p = n1
        <4>1. \A k \in K1 : childOf'[n1, k] = childOf[n1, k] BY <1>18, <1>8, <1>7
        <4> QED BY <3>2, <4>1, <3>0, <1>17, <1>19, <1>8
      <3>3. CASE p = n2 BY <3>3, <3>0, <1>17, <1>18, <1>19, <1>7
      <3>4. CASE p \notin {nr, n1, n2}
        <4>1. ~isLeaf[p] BY <3>4, <1>16
        <4>2. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p] /\ \A k \in Keys : childOf'[p, k] = childOf[p, k]
          BY <3>4, <1>17, <1>18, <1>19
        <4> QED BY <4>1, <4>2, <1>10 DEF Inv, InvStruct, InvInj
      <3> QED BY <3>1, <3>2, <3>3, <3>4
    <2>9. InvRNS'
      BY <1>15, <1>17, <1>18 DEF InvRNS
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF InvStruct
  <1>34. InvCS' BY <1>15, <1>16, <1>14, <1>3, StatesDistinct DEF InvCS, SplitSt
  \* Witnesses
  <1>35. rng \in [Nodes -> SUBSET Keys] /\ lvl \in [Nodes -> Nat] BY <1>1 DEF Aux, AuxS
  <1>36. PICK rng2 : rng2 = [rng EXCEPT ![nr] = Keys, ![n1] = {x \in Keys : x < pv},
                                        ![n2] = {x \in Keys : ~(x < pv)}]
    OBVIOUS
  <1>37. PICK lvl2 : lvl2 = [lvl EXCEPT ![nr] = lvl[n1] + 1, ![n2] = lvl[n1]]
    OBVIOUS
  <1>38. /\ rng2[nr] = Keys /\ rng2[n1] = {x \in Keys : x < pv} /\ rng2[n2] = {x \in Keys : ~(x < pv)}
         /\ \A n \in Nodes : n \notin {nr, n1, n2} => rng2[n] = rng[n]
         /\ rng2 \in [Nodes -> SUBSET Keys]
    BY <1>36, <1>35, <1>6, <1>9, <1>4
  <1>39. /\ lvl2[nr] = lvl[n1] + 1 /\ lvl2[n2] = lvl[n1]
         /\ \A n \in Nodes : n \notin {nr, n2} => lvl2[n] = lvl[n]
         /\ lvl2 \in [Nodes -> Nat]
    BY <1>37, <1>35, <1>6, <1>4
  <1>40. rng[n1] = Keys BY <1>1, <1>3 DEF Aux, AuxS, AuxR1
  <1>41. AuxW(lvl2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, NEW c \in Nodes, ChildRel(p, c)' PROVE lvl2[c] < lvl2[p]
      BY DEF AuxW
    <2>0. \A q, m \in Nodes : ChildRel(q, m) => lvl[m] < lvl[q] BY <1>1 DEF Aux, AuxS, AuxW
    <2>1. CASE p = nr
      <3>1. c \in {n1, n2} BY <2>1, <1>20
      <3> QED BY <3>1, <2>1, <1>39, <1>35, <1>9, <1>6, <1>4
    <2>2. CASE p \in {n1, n2}
      <3>1. ChildRel(n1, c) BY <2>2, <1>24
      <3>2. lvl[c] < lvl[n1] /\ c \notin {nr, n1, n2} BY <3>1, <2>0, <1>13, <1>4
      <3> QED BY <3>2, <2>2, <1>39, <1>9, <1>6
    <2>3. CASE p \notin {nr, n1, n2}
      <3>1. ChildRel(p, c) BY <2>3, <1>23
      <3>2. lvl[c] < lvl[p] /\ c \notin {nr, n1, n2} BY <3>1, <2>0, <1>13
      <3> QED BY <3>2, <2>3, <1>39
    <2> QED BY <2>1, <2>2, <2>3
  <1>42. AuxR1(rng2)' BY <1>15, <1>38 DEF AuxR1
  <1>43. \A k \in K : childOf[n1, k] \notin {nr, n1, n2} /\ rng2[childOf[n1, k]] = rng[childOf[n1, k]]
    BY <1>12, <1>13, <1>4, <1>38
  <1>44. lastOf[n1] \notin {nr, n1, n2} /\ rng2[lastOf[n1]] = rng[lastOf[n1]]
    BY <1>12, <1>13, <1>4, <1>38
  <1>45. \A k \in K : rng[childOf[n1, k]] = {x \in Keys : x < k /\ \A j \in K : j < k => ~(x < j)}
    BY <1>1, <1>3, <1>4, <1>d, <1>40 DEF Aux, AuxS, AuxR2, RngChild
  <1>46. rng[lastOf[n1]] = {x \in Keys : \A j \in K : ~(x < j)}
    BY <1>1, <1>3, <1>4, <1>d, <1>40 DEF Aux, AuxS, AuxR3, RngLast
  <1>47. AuxR2(rng2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p], NEW k \in keysOf'[p]
                 PROVE rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
      BY DEF AuxR2
    <2>1. CASE p = nr
      <3>1. k = pv BY <2>1, <1>17
      <3>2. childOf'[p, k] = n1 BY <3>1, <2>1, <1>18, <1>8
      <3>3. RngChild(rng2, p, k)' = {x \in Keys : x < pv /\ \A j \in {pv} : j < pv => ~(x < j)}
        BY <3>1, <2>1, <1>17, <1>38 DEF RngChild
      <3> QED BY <3>2, <3>3, <1>38, <1>8, KeyIrrefl
    <2>2. CASE p = n1
      <3>1. k \in K1 /\ k \in K /\ k \in Keys /\ k < pv BY <2>2, <1>17, <1>7
      <3>2. childOf'[p, k] = childOf[n1, k] BY <3>1, <2>2, <1>18, <1>8
      <3>3. RngChild(rng2, p, k)' = {x \in {y \in Keys : y < pv} : x < k /\ \A j \in K1 : j < k => ~(x < j)}
        BY <2>2, <1>17, <1>38 DEF RngChild
      <3>4. {x \in {y \in Keys : y < pv} : x < k /\ \A j \in K1 : j < k => ~(x < j)}
            = {x \in Keys : x < k /\ \A j \in K : j < k => ~(x < j)}
        BY <3>1, <1>7, <1>8, KeyTrans
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>43, <1>45
    <2>3. CASE p = n2
      <3>1. k \in K2 /\ k \in K /\ k \in Keys /\ pv < k BY <2>3, <1>17, <1>7, <1>8
      <3>2. childOf'[p, k] = childOf[n1, k] BY <3>1, <2>3, <1>18
      <3>3. RngChild(rng2, p, k)' = {x \in {y \in Keys : ~(y < pv)} : x < k /\ \A j \in K2 : j < k => ~(x < j)}
        BY <2>3, <1>17, <1>38 DEF RngChild
      <3>4. {x \in {y \in Keys : ~(y < pv)} : x < k /\ \A j \in K2 : j < k => ~(x < j)}
            = {x \in Keys : x < k /\ \A j \in K : j < k => ~(x < j)}
        BY <3>1, <1>7, <1>8, KeyTrans
      <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>43, <1>45
    <2>4. CASE p \notin {nr, n1, n2}
      <3>1. ~isLeaf[p] BY <2>4, <1>16
      <3>2. keysOf'[p] = keysOf[p] /\ \A kk \in Keys : childOf'[p, kk] = childOf[p, kk]
        BY <2>4, <1>17, <1>18
      <3>3. k \in keysOf[p] /\ k \in Keys BY <3>2, <1>10
      <3>4. ChildRel(p, childOf[p, k]) /\ childOf[p, k] \in Nodes
        BY <3>1, <3>3 DEF ChildRel, Inv, InvStruct, InvS6
      <3>5. childOf[p, k] \notin {nr, n1, n2} BY <3>4, <1>13
      <3>6. rng2[childOf'[p, k]] = rng[childOf[p, k]] BY <3>2, <3>3, <3>4, <3>5, <1>38
      <3>7. rng[childOf[p, k]] = RngChild(rng, p, k) BY <3>1, <3>3, <1>1 DEF Aux, AuxS, AuxR2
      <3>8. RngChild(rng2, p, k)' = RngChild(rng, p, k) BY <2>4, <3>2, <1>38 DEF RngChild
      <3> QED BY <3>6, <3>7, <3>8
    <2> QED BY <2>1, <2>2, <2>3, <2>4
  <1>48. AuxR3(rng2)'
    <2> SUFFICES ASSUME NEW p \in Nodes, ~isLeaf'[p]
                 PROVE rng2[lastOf'[p]] = RngLast(rng2, p)'
      BY DEF AuxR3
    <2>1. CASE p = nr
      <3>1. lastOf'[p] = n2 BY <2>1, <1>19
      <3>2. RngLast(rng2, p)' = {x \in Keys : \A j \in {pv} : ~(x < j)}
        BY <2>1, <1>17, <1>38 DEF RngLast
      <3> QED BY <3>1, <3>2, <1>38
    <2>2. CASE p = n1
      <3>1. lastOf'[p] = childOf[n1, pv] BY <2>2, <1>19
      <3>2. RngLast(rng2, p)' = {x \in {y \in Keys : y < pv} : \A j \in K1 : ~(x < j)}
        BY <2>2, <1>17, <1>38 DEF RngLast
      <3>3. {x \in {y \in Keys : y < pv} : \A j \in K1 : ~(x < j)}
            = {x \in Keys : x < pv /\ \A j \in K : j < pv => ~(x < j)}
        BY <1>7, <1>8
      <3> QED BY <3>1, <3>2, <3>3, <1>43, <1>45, <1>8
    <2>3. CASE p = n2
      <3>1. lastOf'[p] = lastOf[n1] BY <2>3, <1>19
      <3>2. RngLast(rng2, p)' = {x \in {y \in Keys : ~(y < pv)} : \A j \in K2 : ~(x < j)}
        BY <2>3, <1>17, <1>38 DEF RngLast
      <3>3. {x \in {y \in Keys : ~(y < pv)} : \A j \in K2 : ~(x < j)}
            = {x \in Keys : \A j \in K : ~(x < j)}
        BY <1>7, <1>8, KeyTrans
      <3> QED BY <3>1, <3>2, <3>3, <1>44, <1>46
    <2>4. CASE p \notin {nr, n1, n2}
      <3>1. ~isLeaf[p] BY <2>4, <1>16
      <3>2. keysOf'[p] = keysOf[p] /\ lastOf'[p] = lastOf[p]
        BY <2>4, <1>17, <1>19
      <3>3. ChildRel(p, lastOf[p]) /\ lastOf[p] \in Nodes
        BY <3>1 DEF ChildRel, Inv, InvStruct, InvS6
      <3>4. lastOf[p] \notin {nr, n1, n2} BY <3>3, <1>13
      <3>5. rng2[lastOf'[p]] = rng[lastOf[p]] BY <3>2, <3>3, <3>4, <1>38
      <3>6. rng[lastOf[p]] = RngLast(rng, p) BY <3>1, <1>1 DEF Aux, AuxS, AuxR3
      <3>7. RngLast(rng2, p)' = RngLast(rng, p) BY <2>4, <3>2, <1>38 DEF RngLast
      <3> QED BY <3>5, <3>6, <3>7
    <2> QED BY <2>1, <2>2, <2>3, <2>4
  <1>49. AuxR4(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes PROVE keysOf'[n] \subseteq rng2[n]
      BY DEF AuxR4
    <2>1. CASE n = nr BY <2>1, <1>17, <1>38, <1>8
    <2>2. CASE n = n1 BY <2>2, <1>17, <1>38, <1>7
    <2>3. CASE n = n2 BY <2>3, <1>17, <1>38, <1>7, <1>8, KeyAsym
    <2>4. CASE n \notin {nr, n1, n2} BY <2>4, <1>17, <1>38, <1>1 DEF Aux, AuxS, AuxR4
    <2> QED BY <2>1, <2>2, <2>3, <2>4
  <1>50. AuxR5(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes, IsFree(n)', n # root' PROVE rng2[n] = {}
      BY DEF AuxR5
    <2>1. n \notin {nr, n1, n2} BY <1>30
    <2>2. IsFree(n) /\ n # root BY <2>1, <1>30, <1>3
    <2> QED BY <2>1, <2>2, <1>38, <1>1 DEF Aux, AuxS, AuxR5
  <1>51. AuxR6(rng2)'
    <2> SUFFICES ASSUME NEW m1 \in Nodes, NEW m2 \in Nodes, isLeaf'[m1], isLeaf'[m2], m1 # m2
                 PROVE rng2[m1] \cap rng2[m2] = {}
      BY DEF AuxR6
    <2>1. m1 \notin {nr, n1, n2} /\ m2 \notin {nr, n1, n2} BY <1>16, <1>3, <1>9, <1>4
    <2>2. isLeaf[m1] /\ isLeaf[m2] BY <2>1, <1>16
    <2> QED BY <2>1, <2>2, <1>38, <1>1 DEF Aux, AuxS, AuxR6
  <1>52. AuxRC(rng2)'
    <2>1. args'[1] \in rng2[focus'] BY <1>15, <1>14, <1>38, <1>5, <1>f, <1>3
    <2> QED BY <2>1 DEF AuxRC
  <1>53. Aux(rng2, lvl2)'
    BY <1>38, <1>39, <1>41, <1>42, <1>47, <1>48, <1>49, <1>50, <1>51, <1>52 DEF Aux, AuxS
  <1> QED BY <1>31, <1>32, <1>33, <1>34, <1>53 DEF Inv


LEMMA SplitLeafInv == ASSUME Inv, SplitLeaf PROVE Inv'
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>a. PICK n1 : n1 = Head(toSplit) OBVIOUS
  <1>b. PICK n2 : n2 = ChooseFreeNode OBVIOUS
  <1>c. PICK K : K = keysOf[n1] OBVIOUS
  <1>d. PICK pv : pv = PivotOf(K) OBVIOUS
  <1>e. PICK p : p = ParentOf(n1) OBVIOUS
  <1>f. PICK key : key = args[1] OBVIOUS
  <1>g. PICK KP : KP = keysOf[p] OBVIOUS
  <1>h. PICK pk : pk = ParentKeyOf(n1) OBVIOUS
  <1> DEFINE K1 == {x \in K : x < pv}
             K2 == {x \in K : KeyAtLeast(x, pv)}
  <1>2. state = SPLIT_LEAF /\ HasFreeNode BY DEF SplitLeaf
  <1>3. /\ toSplit # <<>>
        /\ AtMaxOccupancy(n1)
        /\ focus \in Nodes /\ isLeaf[focus]
        /\ n1 = focus \/ ~isLeaf[n1]
        /\ isLeaf[n1] /\ n1 # root
    BY <1>2, <1>a DEF Inv, InvCS, SplitSt
  <1>4. n1 \in Nodes /\ n1 = focus BY <1>3, <1>a DEF Inv, TypeOk
  <1>5. key \in Keys /\ args[2] \in Vals /\ key \in rng[n1]
    BY <1>1, <1>2, <1>4, <1>f DEF Inv, InvArgs, SplitSt, Aux, AuxRC
  <1>6. n2 \in Nodes /\ IsFree(n2) BY <1>2, <1>b DEF HasFreeNode, ChooseFreeNode
  <1>7. /\ K \in SUBSET Keys /\ IsFiniteSet(K)
        /\ Cardinality(K) = MaxOccupancy /\ Cardinality(K) >= 2
    BY <1>3, <1>4, <1>c, MaxOccupancyPermitsSplitting DEF Inv, TypeOk, InvStruct, InvFin, AtMaxOccupancy
  <1>8. /\ pv \in K /\ pv \in Keys /\ K1 # {} /\ pv \in K2
        /\ K2 = {x \in K : ~(x < pv)}
    <2>1. pv \in K /\ \E x \in K : x < pv BY <1>7, <1>d, PivotLemma
    <2>2. K2 = {x \in K : ~(x < pv)} BY <2>1, <1>7 DEF KeyAtLeast
    <2> QED BY <2>1, <2>2, <1>7, KeyIrrefl
  <1>9. K # {} /\ ~IsFree(n1) /\ n1 # n2 BY <1>8, <1>6, <1>c DEF IsFree
  <1>10. /\ isLeaf \in [Nodes -> BOOLEAN] /\ keysOf \in [Nodes -> SUBSET Keys]
         /\ childOf \in [Nodes \X Keys -> Nodes \cup {NIL}] /\ lastOf \in [Nodes -> Nodes \cup {NIL}]
         /\ valOf \in [Nodes \X Keys -> Vals \cup {NIL}] /\ root \in Nodes
         /\ toSplit \in Seq(Nodes) /\ op \in {"get", "insert", "update", NIL}
         /\ ret \in Vals \cup {"ok", "error", MISSING, NIL}
    BY DEF Inv, TypeOk
  <1>11. /\ isLeaf[n2] /\ keysOf[n2] = {}
         /\ \A k \in Keys : childOf[n2, k] = NIL
         /\ lastOf[n2] = NIL
    BY <1>6, LeafNoPtr DEF Inv, InvStruct, IsFree
  <1>12. /\ p \in Nodes /\ ChildRel(p, n1) /\ ~isLeaf[p] /\ p # n1 /\ p # n2
    <2>1. PICK q \in Nodes : ChildRel(q, n1) BY <1>9, <1>3, <1>4 DEF Inv, InvStruct, InvS5
    <2>2. PtrRel(q, n1) BY <2>1, ChildIsPtr DEF Inv
    <2>3. p \in Nodes /\ PtrRel(p, n1) BY <2>1, <2>2, <1>e DEF ParentOf, PtrRel
    <2>4. ChildRel(p, n1) BY <2>3, <1>4 DEF Inv, InvStruct, InvS1
    <2> QED BY <2>3, <2>4, <1>3, <1>11 DEF ChildRel
  <1>13. KP \in SUBSET Keys /\ IsFiniteSet(KP) BY <1>12, <1>g DEF Inv, TypeOk, InvStruct, InvFin
  <1>14. lastOf[p] # n1 => pk \in KP /\ childOf[p, pk] = n1
    <2> SUFFICES ASSUME lastOf[p] # n1 PROVE pk \in KP /\ childOf[p, pk] = n1
      OBVIOUS
    <2>1. \E k \in KP : childOf[p, k] = n1 BY <1>12, <1>g DEF ChildRel
    <2> QED BY <2>1, <1>e, <1>g, <1>h DEF ParentKeyOf
  <1>15. /\ ~isLeaf[root] /\ root # n1 /\ root # n2
    <2>1. rng[root] = Keys BY <1>1 DEF Aux, AuxS, AuxR1
    <2>2. ~isLeaf[root]
      <3> SUFFICES ASSUME isLeaf[root] PROVE FALSE OBVIOUS
      <3>1. rng[n1] \cap rng[root] = {} BY <1>1, <1>3, <1>4, <1>10 DEF Aux, AuxS, AuxR6
      <3> QED BY <3>1, <2>1, <1>5
    <2> QED BY <2>2, <1>3, <1>11
  <1>16. \A q, c \in Nodes : ChildRel(q, c) => q \notin {n1, n2} /\ c # n2 /\ (c = n1 => q = p)
    <2> SUFFICES ASSUME NEW q \in Nodes, NEW c \in Nodes, ChildRel(q, c)
                 PROVE q \notin {n1, n2} /\ c # n2 /\ (c = n1 => q = p)
      OBVIOUS
    <2>1. ~isLeaf[q] BY DEF ChildRel
    <2>2. ~IsFree(c) BY DEF Inv, InvStruct, InvS4
    <2>3. c = n1 => q = p BY <1>12 DEF Inv, InvStruct, InvS2
    <2> QED BY <2>1, <2>2, <2>3, <1>3, <1>11, <1>6
  <1>17. /\ K \subseteq rng[n1] /\ rng[n1] \subseteq rng[p]
         /\ pv \in rng[n1]
         /\ \E x0 \in K1 : x0 \in rng[n1]
         /\ rng[p] \subseteq Keys
    <2>1. K \subseteq rng[n1] BY <1>1, <1>4, <1>c DEF Aux, AuxS, AuxR4
    <2>2. rng[n1] \subseteq rng[p]
      <3>1. CASE lastOf[p] = n1
        <4>1. rng[lastOf[p]] = RngLast(rng, p) BY <1>12, <1>1 DEF Aux, AuxS, AuxR3
        <4> QED BY <4>1, <3>1 DEF RngLast
      <3>2. CASE lastOf[p] # n1
        <4>1. pk \in KP /\ childOf[p, pk] = n1 BY <3>2, <1>14
        <4>2. rng[childOf[p, pk]] = RngChild(rng, p, pk) BY <4>1, <1>12, <1>1, <1>g DEF Aux, AuxS, AuxR2
        <4> QED BY <4>1, <4>2 DEF RngChild
      <3> QED BY <3>1, <3>2
    <2>3. rng[p] \subseteq Keys BY <1>1, <1>12 DEF Aux, AuxS
    <2> QED BY <2>1, <2>2, <2>3, <1>8
  \* ---------------- Effects ----------------
  <1>18. /\ isLeaf' = [isLeaf EXCEPT ![n2] = TRUE]
         /\ keysOf' = [keysOf EXCEPT ![p] = KP \cup {pv}, ![n1] = K1, ![n2] = K2]
         /\ childOf' = IF lastOf[p] = n1
                       THEN [childOf EXCEPT ![p, pv] = n1]
                       ELSE [childOf EXCEPT ![p, pv] = n1, ![p, pk] = n2]
         /\ lastOf' = IF lastOf[p] = n1 THEN [lastOf EXCEPT ![p] = n2] ELSE lastOf
         /\ state' = ADD_TO_LEAF
         /\ focus' = IF key < pv THEN n1 ELSE n2
         /\ root' = root /\ toSplit' = toSplit /\ op' = op /\ args' = args /\ ret' = ret
    BY <1>a, <1>b, <1>c, <1>d, <1>e, <1>f, <1>g, <1>h DEF SplitLeaf, IsLastOfParent
  <1>19. /\ \A n \in Nodes : isLeaf'[n] = isLeaf[n]
         /\ isLeaf' \in [Nodes -> BOOLEAN]
    BY <1>18, <1>10, <1>11, <1>6
  <1>20. /\ keysOf'[p] = KP \cup {pv} /\ keysOf'[n1] = K1 /\ keysOf'[n2] = K2
         /\ \A n \in Nodes : n \notin {p, n1, n2} => keysOf'[n] = keysOf[n]
         /\ keysOf' \in [Nodes -> SUBSET Keys]
    BY <1>18, <1>10, <1>6, <1>9, <1>12, <1>8, <1>7, <1>4, <1>13
  <1>21. /\ \A k \in Keys : k \notin KP \cup {pv} => childOf'[p, k] = childOf[p, k]
         /\ \A n \in Nodes : \A k \in Keys : n # p => childOf'[n, k] = childOf[n, k]
         /\ \A n \in Nodes : n # p => lastOf'[n] = lastOf[n]
         /\ childOf' \in [Nodes \X Keys -> Nodes \cup {NIL}]
         /\ lastOf' \in [Nodes -> Nodes \cup {NIL}]
    <2>1. CASE lastOf[p] = n1 BY <2>1, <1>18, <1>10, <1>12, <1>8, <1>4, <1>6
    <2>2. CASE lastOf[p] # n1
      <3>1. pk \in KP /\ pk \in Keys BY <2>2, <1>14, <1>13
      <3> QED BY <2>2, <3>1, <1>18, <1>10, <1>12, <1>8, <1>4, <1>6
    <2> QED BY <2>1, <2>2
  <1>22. \A q \in Nodes : \A c : q # p => (ChildRel(q, c)' <=> ChildRel(q, c))
    <2> SUFFICES ASSUME NEW q \in Nodes, NEW c, q # p PROVE ChildRel(q, c)' <=> ChildRel(q, c)
      OBVIOUS
    <2>1. CASE isLeaf[q] BY <2>1, <1>19 DEF ChildRel
    <2>2. CASE ~isLeaf[q]
      <3>1. q \notin {p, n1, n2} BY <2>2, <1>3, <1>11
      <3>2. keysOf'[q] = keysOf[q] /\ lastOf'[q] = lastOf[q] /\ isLeaf'[q] = isLeaf[q]
            /\ \A k \in Keys : childOf'[q, k] = childOf[q, k]
        BY <3>1, <1>19, <1>20, <1>21
      <3>3. keysOf[q] \subseteq Keys BY <1>10
      <3> QED BY <3>2, <3>3 DEF ChildRel
    <2> QED BY <2>1, <2>2
  <1>23. PICK rng2 : rng2 = [rng EXCEPT ![n1] = {x \in rng[n1] : x < pv},
                                        ![n2] = {x \in rng[n1] : ~(x < pv)}]
    OBVIOUS
  <1>24. rng \in [Nodes -> SUBSET Keys] /\ lvl \in [Nodes -> Nat] BY <1>1 DEF Aux, AuxS
  <1>25. /\ rng2[n1] = {x \in rng[n1] : x < pv} /\ rng2[n2] = {x \in rng[n1] : ~(x < pv)}
         /\ \A n \in Nodes : n \notin {n1, n2} => rng2[n] = rng[n]
         /\ rng2 \in [Nodes -> SUBSET Keys]
    BY <1>23, <1>24, <1>4, <1>6, <1>9
  \* ---------------- Parent-specific facts (two cases) ----------------
  <1>26. /\ \A c : ChildRel(p, c)' <=> (ChildRel(p, c) \/ c = n2)
         /\ \A c \in Nodes : PtrRel(p, c)' => ChildRel(p, c)'
         /\ lastOf'[p] \in Nodes /\ \A k \in keysOf'[p] : childOf'[p, k] \in Nodes
         /\ \A k1, k2 \in keysOf'[p] : childOf'[p, k1] = childOf'[p, k2] => k1 = k2
         /\ \A k \in keysOf'[p] : childOf'[p, k] # lastOf'[p]
         /\ rng2[lastOf'[p]] = RngLast(rng2, p)'
         /\ \A k \in keysOf'[p] : rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
    <2>1. /\ \A k1, k2 \in KP : childOf[p, k1] = childOf[p, k2] => k1 = k2
          /\ \A k \in KP : childOf[p, k] # lastOf[p]
      BY <1>12, <1>g DEF Inv, InvStruct, InvInj
    <2>2. /\ \A k \in KP : childOf[p, k] \in Nodes /\ ChildRel(p, childOf[p, k])
          /\ lastOf[p] \in Nodes /\ ChildRel(p, lastOf[p])
      BY <1>12, <1>g DEF Inv, InvStruct, InvS6, ChildRel
    <2>3. /\ \A k \in KP : childOf[p, k] # n2
          /\ lastOf[p] # n2
      BY <2>2, <1>16, <1>12
    <2>4. rng2[p] = rng[p] BY <1>25, <1>12
    <2>5. /\ \A k \in KP : rng[childOf[p, k]] = {x \in rng[p] : x < k /\ \A j \in KP : j < k => ~(x < j)}
          /\ rng[lastOf[p]] = {x \in rng[p] : \A j \in KP : ~(x < j)}
      BY <1>1, <1>12, <1>g DEF Aux, AuxS, AuxR2, AuxR3, RngChild, RngLast
    <2>6. /\ RngLast(rng2, p)' = {x \in rng[p] : \A j \in KP \cup {pv} : ~(x < j)}
          /\ \A k \in Keys : RngChild(rng2, p, k)' = {x \in rng[p] : x < k /\ \A j \in KP \cup {pv} : j < k => ~(x < j)}
      BY <2>4, <1>20 DEF RngLast, RngChild
    <2>7. ~isLeaf'[p] BY <1>19, <1>12
    <2>8. \A c : ChildRel(p, c) <=> (c = lastOf[p] \/ \E k \in KP : c = childOf[p, k])
      BY <1>12, <1>g DEF ChildRel
    <2>9. \A c : ChildRel(p, c)' <=> (c = lastOf'[p] \/ \E k \in KP \cup {pv} : c = childOf'[p, k])
      BY <2>7, <1>20 DEF ChildRel
    <2>10. CASE lastOf[p] = n1
      <3>1. pv \notin KP /\ \A j \in KP : j < pv
        <4>1. PICK x0 \in K1 : x0 \in rng[n1] BY <1>17
        <4>2. rng[n1] = {x \in rng[p] : \A j \in KP : ~(x < j)} BY <2>5, <2>10
        <4>3. \A j \in KP : ~(x0 < j) /\ ~(pv < j) BY <4>1, <4>2, <1>17
        <4>4. pv \notin KP BY <4>1, <4>3
        <4> QED BY <4>3, <4>4, <1>13, <1>8, KeyTotal
      <3>2. /\ childOf'[p, pv] = n1
            /\ \A k \in Keys : k # pv => childOf'[p, k] = childOf[p, k]
            /\ lastOf'[p] = n2
        BY <2>10, <1>18, <1>10, <1>12, <1>8, <1>13
      <3>3. \A k \in KP : childOf'[p, k] = childOf[p, k] /\ childOf[p, k] # n1
        BY <3>1, <3>2, <2>1, <2>10, <1>13
      <3>4. \A c : ChildRel(p, c)' <=> (ChildRel(p, c) \/ c = n2)
        BY <3>2, <3>3, <2>8, <2>9, <2>10
      <3>5. \A c \in Nodes : PtrRel(p, c)' => ChildRel(p, c)'
        <4> SUFFICES ASSUME NEW c \in Nodes, PtrRel(p, c)' PROVE ChildRel(p, c)'
          OBVIOUS
        <4>1. CASE lastOf'[p] = c BY <4>1, <3>2, <3>4
        <4>2. CASE \E k \in Keys : c = childOf'[p, k]
          <5>1. PICK k \in Keys : c = childOf'[p, k] BY <4>2
          <5>2. CASE k = pv BY <5>1, <5>2, <3>2, <3>4, <1>12
          <5>3. CASE k # pv
            <6>1. PtrRel(p, c) BY <5>1, <5>3, <3>2 DEF PtrRel
            <6>2. ChildRel(p, c) BY <6>1, <1>12 DEF Inv, InvStruct, InvS1
            <6> QED BY <6>2, <3>4
          <5> QED BY <5>2, <5>3
        <4> QED BY <4>1, <4>2 DEF PtrRel
      <3>6. /\ lastOf'[p] \in Nodes /\ \A k \in keysOf'[p] : childOf'[p, k] \in Nodes
            /\ \A k1, k2 \in keysOf'[p] : childOf'[p, k1] = childOf'[p, k2] => k1 = k2
            /\ \A k \in keysOf'[p] : childOf'[p, k] # lastOf'[p]
        BY <3>2, <3>3, <2>1, <2>2, <2>3, <1>20, <1>4, <1>6, <1>9
      <3>7. rng2[lastOf'[p]] = RngLast(rng2, p)'
        <4>1. rng2[lastOf'[p]] = {x \in rng[n1] : ~(x < pv)} BY <3>2, <1>25
        <4>2. rng[n1] = {x \in rng[p] : \A j \in KP : ~(x < j)} BY <2>5, <2>10
        <4> QED BY <4>1, <4>2, <2>6
      <3>8. \A k \in keysOf'[p] : rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
        <4> SUFFICES ASSUME NEW k \in keysOf'[p] PROVE rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
          OBVIOUS
        <4>1. CASE k = pv
          <5>1. rng2[childOf'[p, k]] = {x \in rng[n1] : x < pv} BY <4>1, <3>2, <1>25
          <5>2. rng[n1] = {x \in rng[p] : \A j \in KP : ~(x < j)} BY <2>5, <2>10
          <5>3. RngChild(rng2, p, k)' = {x \in rng[p] : x < pv /\ \A j \in KP \cup {pv} : j < pv => ~(x < j)}
            BY <4>1, <2>6, <1>8
          <5>4. {x \in rng[p] : x < pv /\ \A j \in KP \cup {pv} : j < pv => ~(x < j)}
                = {x \in rng[n1] : x < pv}
            BY <5>2, <3>1, <1>17, <1>8, KeyIrrefl
          <5> QED BY <5>1, <5>3, <5>4
        <4>2. CASE k # pv
          <5>1. k \in KP /\ k \in Keys /\ k < pv BY <4>2, <1>20, <3>1, <1>13
          <5>2. childOf'[p, k] = childOf[p, k] BY <5>1, <3>3
          <5>3. childOf[p, k] \notin {n1, n2} /\ childOf[p, k] \in Nodes BY <5>1, <3>3, <2>3, <2>2
          <5>4. rng2[childOf'[p, k]] = {x \in rng[p] : x < k /\ \A j \in KP : j < k => ~(x < j)}
            BY <5>1, <5>2, <5>3, <1>25, <2>5
          <5>5. RngChild(rng2, p, k)' = {x \in rng[p] : x < k /\ \A j \in KP \cup {pv} : j < k => ~(x < j)}
            BY <5>1, <2>6
          <5>6. ~(pv < k) BY <5>1, <1>8, KeyAsym
          <5> QED BY <5>4, <5>5, <5>6
        <4> QED BY <4>1, <4>2
      <3> QED BY <3>4, <3>5, <3>6, <3>7, <3>8
    <2>11. CASE lastOf[p] # n1
      <3>0. pk \in KP /\ childOf[p, pk] = n1 /\ pk \in Keys BY <2>11, <1>14, <1>13
      <3>1. rng[n1] = {x \in rng[p] : x < pk /\ \A j \in KP : j < pk => ~(x < j)}
        BY <3>0, <2>5
      <3>2. /\ pv < pk
            /\ pv \notin KP
            /\ \A j \in KP : j < pk => j < pv
        <4>1. PICK x0 \in K1 : x0 \in rng[n1] BY <1>17
        <4>2. pv < pk /\ \A j \in KP : j < pk => ~(pv < j) BY <3>1, <1>17
        <4>3. x0 < pk /\ \A j \in KP : j < pk => ~(x0 < j) BY <3>1, <4>1
        <4>4. x0 < pv /\ x0 \in Keys BY <4>1, <1>7
        <4>5. pv \notin KP BY <4>2, <4>3, <4>4
        <4>6. \A j \in KP : j < pk => j < pv BY <4>2, <4>5, <1>13, <1>8, KeyTotal
        <4> QED BY <4>2, <4>5, <4>6
      <3>3. pv # pk BY <3>0, <3>2
      <3>4. /\ childOf'[p, pv] = n1
            /\ childOf'[p, pk] = n2
            /\ \A k \in Keys : k # pv /\ k # pk => childOf'[p, k] = childOf[p, k]
            /\ lastOf'[p] = lastOf[p]
        BY <2>11, <3>0, <3>3, <1>18, <1>10, <1>12, <1>8, <1>13
      <3>5. \A k \in KP : k # pk => childOf'[p, k] = childOf[p, k] /\ childOf[p, k] # n1
        BY <2>1, <3>0, <3>2, <3>4, <1>13
      <3>6. \A c : ChildRel(p, c)' <=> (ChildRel(p, c) \/ c = n2)
        BY <3>0, <3>4, <3>5, <2>8, <2>9
      <3>7. \A c \in Nodes : PtrRel(p, c)' => ChildRel(p, c)'
        <4> SUFFICES ASSUME NEW c \in Nodes, PtrRel(p, c)' PROVE ChildRel(p, c)'
          OBVIOUS
        <4>1. CASE lastOf'[p] = c
          <5>1. ChildRel(p, c) BY <4>1, <3>4, <2>2
          <5> QED BY <5>1, <3>6
        <4>2. CASE \E k \in Keys : c = childOf'[p, k]
          <5>1. PICK k \in Keys : c = childOf'[p, k] BY <4>2
          <5>2. CASE k = pv BY <5>1, <5>2, <3>4, <3>6, <1>12
          <5>3. CASE k = pk BY <5>1, <5>3, <3>4, <3>6
          <5>4. CASE k # pv /\ k # pk
            <6>1. PtrRel(p, c) BY <5>1, <5>4, <3>4 DEF PtrRel
            <6>2. ChildRel(p, c) BY <6>1, <1>12 DEF Inv, InvStruct, InvS1
            <6> QED BY <6>2, <3>6
          <5> QED BY <5>2, <5>3, <5>4
        <4> QED BY <4>1, <4>2 DEF PtrRel
      <3>8. /\ lastOf'[p] \in Nodes /\ \A k \in keysOf'[p] : childOf'[p, k] \in Nodes
            /\ \A k1, k2 \in keysOf'[p] : childOf'[p, k1] = childOf'[p, k2] => k1 = k2
            /\ \A k \in keysOf'[p] : childOf'[p, k] # lastOf'[p]
        BY <3>0, <3>3, <3>4, <3>5, <2>1, <2>2, <2>3, <2>11, <1>20, <1>4, <1>6, <1>9
      <3>9. rng2[lastOf'[p]] = RngLast(rng2, p)'
        <4>1. lastOf[p] \notin {n1, n2} BY <2>11, <2>3
        <4>2. rng2[lastOf'[p]] = {x \in rng[p] : \A j \in KP : ~(x < j)} BY <4>1, <3>4, <2>2, <2>5, <1>25
        <4>3. \A x \in rng[p] : (\A j \in KP : ~(x < j)) => ~(x < pv)
          BY <3>0, <3>2, <1>17, <1>8, KeyTrans
        <4> QED BY <4>2, <4>3, <2>6
      <3>10. \A k \in keysOf'[p] : rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
        <4> SUFFICES ASSUME NEW k \in keysOf'[p] PROVE rng2[childOf'[p, k]] = RngChild(rng2, p, k)'
          OBVIOUS
        <4>0. k \in Keys BY <1>20, <1>12, <1>13, <1>8
        <4>1. CASE k = pv
          <5>1. rng2[childOf'[p, k]] = {x \in rng[n1] : x < pv} BY <4>1, <3>4, <1>25
          <5>2. RngChild(rng2, p, k)' = {x \in rng[p] : x < pv /\ \A j \in KP \cup {pv} : j < pv => ~(x < j)}
            BY <4>1, <2>6, <1>8
          <5>3. {x \in rng[p] : x < pv /\ \A j \in KP \cup {pv} : j < pv => ~(x < j)}
                = {x \in rng[n1] : x < pv}
            BY <3>1, <3>2, <3>0, <1>17, <1>8, <1>13, KeyTrans, KeyIrrefl
          <5> QED BY <5>1, <5>2, <5>3
        <4>2. CASE k = pk
          <5>1. rng2[childOf'[p, k]] = {x \in rng[n1] : ~(x < pv)} BY <4>2, <3>4, <1>25
          <5>2. RngChild(rng2, p, k)' = {x \in rng[p] : x < pk /\ \A j \in KP \cup {pv} : j < pk => ~(x < j)}
            BY <4>2, <2>6, <3>0
          <5>3. {x \in rng[p] : x < pk /\ \A j \in KP \cup {pv} : j < pk => ~(x < j)}
                = {x \in rng[n1] : ~(x < pv)}
            BY <3>1, <3>2
          <5> QED BY <5>1, <5>2, <5>3
        <4>3. CASE k # pv /\ k # pk
          <5>1. k \in KP BY <4>3, <1>20
          <5>2. childOf'[p, k] = childOf[p, k] BY <5>1, <4>3, <3>5
          <5>3. childOf[p, k] \notin {n1, n2} /\ childOf[p, k] \in Nodes BY <5>1, <4>3, <3>5, <2>3, <2>2
          <5>4. rng2[childOf'[p, k]] = {x \in rng[p] : x < k /\ \A j \in KP : j < k => ~(x < j)}
            BY <5>1, <5>2, <5>3, <1>25, <2>5
          <5>5. RngChild(rng2, p, k)' = {x \in rng[p] : x < k /\ \A j \in KP \cup {pv} : j < k => ~(x < j)}
            BY <4>0, <2>6
          <5>6. pv < k => pk < k
            BY <5>1, <4>0, <4>3, <3>2, <3>0, <1>13, <1>8, KeyTotal, KeyAsym
          <5>7. \A x \in rng[p] : pk < k /\ (\A j \in KP : j < k => ~(x < j)) => ~(x < pv)
            BY <3>0, <3>2, <1>17, <1>8, <1>13, KeyTrans
          <5> QED BY <5>4, <5>5, <5>6, <5>7
        <4> QED BY <4>1, <4>2, <4>3
      <3> QED BY <3>6, <3>7, <3>8, <3>9, <3>10
    <2> QED BY <2>10, <2>11
  \* ---------------- Common consequences ----------------
  <1>27. \A q \in Nodes : \A c : ChildRel(q, c)' <=> (ChildRel(q, c) \/ (q = p /\ c = n2))
    BY <1>22, <1>26
  <1>28. /\ ~IsFree(n1)' /\ ~IsFree(n2)' /\ ~IsFree(p)'
         /\ \A n \in Nodes : n \notin {p, n1, n2} => (IsFree(n)' <=> IsFree(n))
    BY <1>19, <1>20, <1>8 DEF IsFree
  <1>29. ~ChildRel(p, n2) /\ \A q \in Nodes : ~ChildRel(q, n2)
    BY <1>16, <1>12, <1>6
  <1>30. TypeOk'
    <2>1. valOf' \in [Nodes \X Keys -> Vals \cup {NIL}]
      BY <1>10, <1>4, <1>a DEF SplitLeaf
    <2>2. focus' \in Nodes \cup {NIL} BY <1>18, <1>4, <1>6
    <2> QED BY <2>1, <2>2, <1>18, <1>19, <1>20, <1>21, <1>10, <1>6 DEF TypeOk, States
  <1>31. InvArgs' BY <1>18, <1>5, <1>f, StatesDistinct DEF InvArgs, SplitSt
  <1>32. InvStruct'
    <2>1. InvFin'
      <3> SUFFICES ASSUME NEW n \in Nodes PROVE IsFiniteSet(keysOf'[n]) BY DEF InvFin
      <3>1. IsFiniteSet(K1) /\ IsFiniteSet(K2) /\ IsFiniteSet(KP \cup {pv}) BY <1>7, <1>13, FinFacts
      <3>2. CASE n \in {p, n1, n2} BY <3>1, <3>2, <1>20
      <3>3. CASE n \notin {p, n1, n2} BY <3>3, <1>20 DEF Inv, InvStruct, InvFin
      <3> QED BY <3>2, <3>3
    <2>2. InvS1'
      <3> SUFFICES ASSUME NEW q \in Nodes, NEW c \in Nodes, PtrRel(q, c)' PROVE ChildRel(q, c)'
        BY DEF InvS1
      <3>1. CASE q = p BY <3>1, <1>26
      <3>2. CASE q # p
        <4>1. PtrRel(q, c) BY <3>2, <1>21 DEF PtrRel
        <4>2. ChildRel(q, c) BY <4>1 DEF Inv, InvStruct, InvS1
        <4> QED BY <4>2, <3>2, <1>22
      <3> QED BY <3>1, <3>2
    <2>3. InvS2'
      <3> SUFFICES ASSUME NEW p1 \in Nodes, NEW p2 \in Nodes, NEW c \in Nodes,
                          ChildRel(p1, c)', ChildRel(p2, c)'
                   PROVE p1 = p2
        BY DEF InvS2
      <3>1. CASE c = n2 BY <3>1, <1>27, <1>29
      <3>2. CASE c # n2
        <4>1. ChildRel(p1, c) /\ ChildRel(p2, c) BY <3>2, <1>27
        <4> QED BY <4>1 DEF Inv, InvStruct, InvS2
      <3> QED BY <3>1, <3>2
    <2>4. InvS3'
      <3> SUFFICES ASSUME NEW q \in Nodes, ChildRel(q, root)' PROVE FALSE
        BY <1>18 DEF InvS3
      <3>1. ChildRel(q, root) BY <1>27, <1>15, <1>18
      <3> QED BY <3>1 DEF Inv, InvStruct, InvS3
    <2>5. InvS4'
      <3> SUFFICES ASSUME NEW q \in Nodes, NEW c \in Nodes, ChildRel(q, c)' PROVE ~IsFree(c)'
        BY DEF InvS4
      <3>1. CASE c \in {p, n1, n2} BY <3>1, <1>28
      <3>2. CASE c \notin {p, n1, n2}
        <4>1. ChildRel(q, c) BY <3>2, <1>27
        <4>2. ~IsFree(c) BY <4>1 DEF Inv, InvStruct, InvS4
        <4> QED BY <4>2, <3>2, <1>28
      <3> QED BY <3>1, <3>2
    <2>6. InvS5'
      <3> SUFFICES ASSUME NEW c \in Nodes, ~IsFree(c)', c # root' PROVE \E q \in Nodes : ChildRel(q, c)'
        BY DEF InvS5
      <3>1. CASE c = n2 BY <3>1, <1>27, <1>12
      <3>2. CASE c # n2
        <4>1. ~IsFree(c)
          <5>1. CASE c = n1 BY <5>1, <1>9
          <5>2. CASE c = p BY <5>2, <1>12 DEF IsFree
          <5>3. CASE c \notin {p, n1, n2} BY <5>3, <1>28
          <5> QED BY <5>1, <5>2, <5>3, <3>2
        <4>2. c # root BY <1>18
        <4>3. PICK q \in Nodes : ChildRel(q, c) BY <4>1, <4>2 DEF Inv, InvStruct, InvS5
        <4> QED BY <4>3, <1>27
      <3> QED BY <3>1, <3>2
    <2>7. InvS6' /\ InvInj'
      <3> SUFFICES ASSUME NEW q \in Nodes, ~isLeaf'[q]
                   PROVE /\ lastOf'[q] \in Nodes /\ \A k \in keysOf'[q] : childOf'[q, k] \in Nodes
                         /\ \A k1, k2 \in keysOf'[q] : childOf'[q, k1] = childOf'[q, k2] => k1 = k2
                         /\ \A k \in keysOf'[q] : childOf'[q, k] # lastOf'[q]
        BY DEF InvS6, InvInj
      <3>1. CASE q = p BY <3>1, <1>26
      <3>2. CASE q # p
        <4>1. ~isLeaf[q] BY <1>19
        <4>2. q \notin {p, n1, n2} BY <4>1, <3>2, <1>3, <1>11
        <4>3. keysOf'[q] = keysOf[q] /\ lastOf'[q] = lastOf[q] /\ \A k \in Keys : childOf'[q, k] = childOf[q, k]
          BY <4>2, <1>20, <1>21
        <4> QED BY <4>1, <4>3, <1>10 DEF Inv, InvStruct, InvS6, InvInj
      <3> QED BY <3>1, <3>2
    <2>8. InvRNS'
      <3> SUFFICES ASSUME NEW k \in Keys, k \notin keysOf'[root'] PROVE childOf'[root', k] = NIL
        BY DEF InvRNS
      <3>1. CASE p = root
        <4>1. k \notin KP \cup {pv} BY <3>1, <1>18, <1>20
        <4>2. childOf'[p, k] = childOf[p, k] BY <4>1, <1>21
        <4>3. k \notin keysOf[root] BY <4>1, <3>1, <1>g
        <4> QED BY <4>2, <4>3, <3>1, <1>18 DEF Inv, InvStruct, InvRNS
      <3>2. CASE p # root
        <4>1. keysOf'[root] = keysOf[root] /\ childOf'[root, k] = childOf[root, k]
          BY <3>2, <1>15, <1>20, <1>21, <1>10
        <4> QED BY <4>1, <1>18 DEF Inv, InvStruct, InvRNS
      <3> QED BY <3>1, <3>2
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF InvStruct
  <1>33. InvCS'
    <2>1. focus' \in Nodes /\ isLeaf'[focus']
      <3>1. isLeaf'[n1] /\ isLeaf'[n2] BY <1>19, <1>3, <1>4, <1>6, <1>11
      <3> QED BY <3>1, <1>18, <1>4, <1>6
    <2> QED BY <2>1, <1>18, StatesDistinct DEF InvCS, SplitSt
  \* ---------------- Witness ----------------
  <1>34. PICK lvl2 : lvl2 = [lvl EXCEPT ![n2] = lvl[n1]] OBVIOUS
  <1>35. /\ lvl2[n2] = lvl[n1]
         /\ \A n \in Nodes : n # n2 => lvl2[n] = lvl[n]
         /\ lvl2 \in [Nodes -> Nat]
    BY <1>34, <1>24, <1>6, <1>4
  <1>36. AuxW(lvl2)'
    <2> SUFFICES ASSUME NEW q \in Nodes, NEW c \in Nodes, ChildRel(q, c)' PROVE lvl2[c] < lvl2[q]
      BY DEF AuxW
    <2>0. \A a, b \in Nodes : ChildRel(a, b) => lvl[b] < lvl[a] BY <1>1 DEF Aux, AuxS, AuxW
    <2>1. CASE q = p /\ c = n2
      <3>1. lvl[n1] < lvl[p] BY <2>0, <1>12, <1>4
      <3> QED BY <3>1, <2>1, <1>35, <1>12
    <2>2. CASE ~(q = p /\ c = n2)
      <3>1. ChildRel(q, c) BY <2>2, <1>27
      <3>2. q # n2 /\ c # n2 BY <3>1, <1>16
      <3>3. lvl[c] < lvl[q] BY <3>1, <2>0
      <3> QED BY <3>2, <3>3, <1>35
    <2> QED BY <2>1, <2>2
  <1>37. AuxR1(rng2)' BY <1>18, <1>25, <1>15, <1>10, <1>1 DEF Aux, AuxS, AuxR1
  <1>38. AuxR2(rng2)'
    <2> SUFFICES ASSUME NEW q \in Nodes, ~isLeaf'[q], NEW k \in keysOf'[q]
                 PROVE rng2[childOf'[q, k]] = RngChild(rng2, q, k)'
      BY DEF AuxR2
    <2>1. CASE q = p BY <2>1, <1>26
    <2>2. CASE q # p
      <3>1. ~isLeaf[q] BY <1>19
      <3>2. q \notin {p, n1, n2} BY <3>1, <2>2, <1>3, <1>11
      <3>3. keysOf'[q] = keysOf[q] /\ \A kk \in Keys : childOf'[q, kk] = childOf[q, kk]
        BY <3>2, <1>20, <1>21
      <3>4. k \in keysOf[q] /\ k \in Keys BY <3>3, <1>10
      <3>5. ChildRel(q, childOf[q, k]) /\ childOf[q, k] \in Nodes
        BY <3>1, <3>4 DEF ChildRel, Inv, InvStruct, InvS6
      <3>6. childOf[q, k] \notin {n1, n2} BY <3>5, <3>2, <1>16
      <3>7. rng2[childOf'[q, k]] = rng[childOf[q, k]] BY <3>3, <3>4, <3>5, <3>6, <1>25
      <3>8. rng[childOf[q, k]] = RngChild(rng, q, k) BY <3>1, <3>4, <1>1 DEF Aux, AuxS, AuxR2
      <3>9. RngChild(rng2, q, k)' = RngChild(rng, q, k) BY <3>2, <3>3, <1>25 DEF RngChild
      <3> QED BY <3>7, <3>8, <3>9
    <2> QED BY <2>1, <2>2
  <1>39. AuxR3(rng2)'
    <2> SUFFICES ASSUME NEW q \in Nodes, ~isLeaf'[q]
                 PROVE rng2[lastOf'[q]] = RngLast(rng2, q)'
      BY DEF AuxR3
    <2>1. CASE q = p BY <2>1, <1>26
    <2>2. CASE q # p
      <3>1. ~isLeaf[q] BY <1>19
      <3>2. q \notin {p, n1, n2} BY <3>1, <2>2, <1>3, <1>11
      <3>3. keysOf'[q] = keysOf[q] /\ lastOf'[q] = lastOf[q]
        BY <3>2, <1>20, <1>21
      <3>5. ChildRel(q, lastOf[q]) /\ lastOf[q] \in Nodes
        BY <3>1 DEF ChildRel, Inv, InvStruct, InvS6
      <3>6. lastOf[q] \notin {n1, n2} BY <3>5, <3>2, <1>16
      <3>7. rng2[lastOf'[q]] = rng[lastOf[q]] BY <3>3, <3>5, <3>6, <1>25
      <3>8. rng[lastOf[q]] = RngLast(rng, q) BY <3>1, <1>1 DEF Aux, AuxS, AuxR3
      <3>9. RngLast(rng2, q)' = RngLast(rng, q) BY <3>2, <3>3, <1>25 DEF RngLast
      <3> QED BY <3>7, <3>8, <3>9
    <2> QED BY <2>1, <2>2
  <1>40. AuxR4(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes PROVE keysOf'[n] \subseteq rng2[n]
      BY DEF AuxR4
    <2>0. KP \subseteq rng[p] BY <1>1, <1>12, <1>g DEF Aux, AuxS, AuxR4
    <2>1. CASE n = p BY <2>1, <2>0, <1>20, <1>25, <1>17, <1>12
    <2>2. CASE n = n1 BY <2>2, <1>20, <1>25, <1>17
    <2>3. CASE n = n2 BY <2>3, <1>20, <1>25, <1>17, <1>8
    <2>4. CASE n \notin {p, n1, n2} BY <2>4, <1>20, <1>25, <1>1 DEF Aux, AuxS, AuxR4
    <2> QED BY <2>1, <2>2, <2>3, <2>4
  <1>41. AuxR5(rng2)'
    <2> SUFFICES ASSUME NEW n \in Nodes, IsFree(n)', n # root' PROVE rng2[n] = {}
      BY DEF AuxR5
    <2>1. n \notin {p, n1, n2} BY <1>28
    <2>2. IsFree(n) /\ n # root BY <2>1, <1>28, <1>18
    <2> QED BY <2>1, <2>2, <1>25, <1>1 DEF Aux, AuxS, AuxR5
  <1>42. AuxR6(rng2)'
    <2> SUFFICES ASSUME NEW m1 \in Nodes, NEW m2 \in Nodes, isLeaf'[m1], isLeaf'[m2], m1 # m2
                 PROVE rng2[m1] \cap rng2[m2] = {}
      BY DEF AuxR6
    <2>1. isLeaf[m1] /\ isLeaf[m2] BY <1>19
    <2>2. \A m \in Nodes : isLeaf[m] /\ m # n1 => rng[n1] \cap rng[m] = {}
      BY <1>1, <1>3, <1>4 DEF Aux, AuxS, AuxR6
    <2>3. rng2[n1] \subseteq rng[n1] /\ rng2[n2] \subseteq rng[n1] /\ rng2[n1] \cap rng2[n2] = {}
      BY <1>25
    <2>4. CASE m1 \in {n1, n2} /\ m2 \in {n1, n2} BY <2>4, <2>3
    <2>5. CASE m1 \in {n1, n2} /\ m2 \notin {n1, n2}
      BY <2>5, <2>1, <2>2, <2>3, <1>25
    <2>6. CASE m2 \in {n1, n2} /\ m1 \notin {n1, n2}
      BY <2>6, <2>1, <2>2, <2>3, <1>25
    <2>7. CASE m1 \notin {n1, n2} /\ m2 \notin {n1, n2}
      BY <2>7, <2>1, <1>25, <1>1 DEF Aux, AuxS, AuxR6
    <2> QED BY <2>4, <2>5, <2>6, <2>7
  <1>43. AuxRC(rng2)'
    <2>1. args'[1] \in rng2[focus']
      <3>1. CASE key < pv BY <3>1, <1>18, <1>25, <1>5, <1>f
      <3>2. CASE ~(key < pv) BY <3>2, <1>18, <1>25, <1>5, <1>f
      <3> QED BY <3>1, <3>2
    <2> QED BY <2>1 DEF AuxRC
  <1>44. Aux(rng2, lvl2)'
    BY <1>25, <1>35, <1>36, <1>37, <1>38, <1>39, <1>40, <1>41, <1>42, <1>43 DEF Aux, AuxS
  <1> QED BY <1>30, <1>31, <1>32, <1>33, <1>44 DEF Inv


LEMMA NextInv == Inv /\ [Next]_vars => Inv'
  <1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <1>1. CASE \E key \in Keys, val \in Vals : InsertReq(key, val) \/ UpdateReq(key, val)
    <2>1. PICK key \in Keys, val \in Vals : InsertReq(key, val) \/ UpdateReq(key, val) BY <1>1
    <2>2. CASE InsertReq(key, val) BY <2>1, <2>2, InsertReqInv
    <2>3. CASE UpdateReq(key, val) BY <2>1, <2>3, UpdateReqInv
    <2> QED BY <2>1, <2>2, <2>3
  <1>2. CASE \E key \in Keys : GetReq(key)
    <2>1. PICK key \in Keys : GetReq(key) BY <1>2
    <2> QED BY <2>1, GetReqInv
  <1>3. CASE GetValue BY <1>3, GetValueInv
  <1>4. CASE FindLeafToAdd BY <1>4, FindLeafToAddInv
  <1>5. CASE WhichToSplit BY <1>5, WhichToSplitInv
  <1>6. CASE AddToLeaf BY <1>6, AddToLeafInv
  <1>7. CASE SplitLeaf BY <1>7, SplitLeafInv
  <1>8. CASE SplitRootLeaf BY <1>8, SplitRootLeafInv
  <1>9. CASE SplitRootInner BY <1>9, SplitRootInnerInv
  <1>10. CASE UpdateLeaf BY <1>10, UpdateLeafInv
  <1>11. CASE UNCHANGED vars BY <1>11, StutterInv
  <1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF Next

LEMMA InvSpec == Spec => []Inv
  BY InitInv, NextInv, TLP!PTL DEF Spec

LEMMA InvImpTypeOk == Inv => TypeOk
  BY DEF Inv

LEMMA InvImpInnersLast == Inv => InnersMustHaveLast
  <1> SUFFICES ASSUME Inv, NEW n \in Inners PROVE lastOf[n] # NIL
    BY DEF InnersMustHaveLast
  <1>1. n \in Nodes /\ ~isLeaf[n] BY DEF Inners
  <1>2. lastOf[n] \in Nodes BY <1>1 DEF Inv, InvStruct, InvS6
  <1> QED BY <1>2, NilNotNode

LEMMA InvImpLeavesNoLast == Inv => LeavesCantHaveLast
  <1> SUFFICES ASSUME Inv, NEW n \in Leaves PROVE lastOf[n] = NIL
    BY DEF LeavesCantHaveLast
  <1>1. n \in Nodes /\ isLeaf[n] BY DEF Leaves
  <1> QED BY <1>1, LeafNoPtr DEF Inv, InvStruct

LEMMA InvImpKeyOrder == Inv => KeyOrderPreserved
  <1> SUFFICES ASSUME Inv, NEW n \in Inners, NEW k \in keysOf[n], NEW kc \in keysOf[childOf[n, k]]
               PROVE kc < k
    BY DEF KeyOrderPreserved
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. n \in Nodes /\ ~isLeaf[n] BY DEF Inners
  <1>3. childOf[n, k] \in Nodes BY <1>2 DEF Inv, InvStruct, InvS6
  <1>4. kc \in rng[childOf[n, k]] BY <1>1, <1>3 DEF Aux, AuxS, AuxR4
  <1>5. rng[childOf[n, k]] = RngChild(rng, n, k) BY <1>1, <1>2 DEF Aux, AuxS, AuxR2
  <1> QED BY <1>4, <1>5 DEF RngChild

LEMMA InvImpLeafKeysUnique == Inv => KeysInLeavesAreUnique
  <1> SUFFICES ASSUME Inv, NEW m1 \in Leaves, NEW m2 \in Leaves,
                      (keysOf[m1] \cap keysOf[m2]) # {}
               PROVE m1 = m2
    BY DEF KeysInLeavesAreUnique
  <1>1. PICK rng, lvl : Aux(rng, lvl) BY DEF Inv
  <1>2. m1 \in Nodes /\ isLeaf[m1] /\ m2 \in Nodes /\ isLeaf[m2] BY DEF Leaves
  <1>3. keysOf[m1] \subseteq rng[m1] /\ keysOf[m2] \subseteq rng[m2]
    BY <1>1, <1>2 DEF Aux, AuxS, AuxR4
  <1> QED BY <1>1, <1>2, <1>3 DEF Aux, AuxS, AuxR6
\* END AGENT HELPERS

THEOREM TypeOkCorrect == Spec => []TypeOk
\* BEGIN AGENT PROOF tlaplus_examples_btree/btree_TypeOkCorrect.tla
  BY InvSpec, InvImpTypeOk, TLP!PTL
\* END AGENT PROOF tlaplus_examples_btree/btree_TypeOkCorrect.tla

THEOREM InnersMustHaveLastCorrect == Spec => []InnersMustHaveLast
\* BEGIN AGENT PROOF tlaplus_examples_btree/btree_InnersMustHaveLastCorrect.tla
  BY InvSpec, InvImpInnersLast, TLP!PTL
\* END AGENT PROOF tlaplus_examples_btree/btree_InnersMustHaveLastCorrect.tla

THEOREM LeavesCantHaveLastCorrect == Spec => []LeavesCantHaveLast
\* BEGIN AGENT PROOF tlaplus_examples_btree/btree_LeavesCantHaveLastCorrect.tla
  BY InvSpec, InvImpLeavesNoLast, TLP!PTL
\* END AGENT PROOF tlaplus_examples_btree/btree_LeavesCantHaveLastCorrect.tla

THEOREM KeyOrderPreservedCorrect == Spec => []KeyOrderPreserved
\* BEGIN AGENT PROOF tlaplus_examples_btree/btree_KeyOrderPreservedCorrect.tla
  BY InvSpec, InvImpKeyOrder, TLP!PTL
\* END AGENT PROOF tlaplus_examples_btree/btree_KeyOrderPreservedCorrect.tla

THEOREM KeysInLeavesAreUniqueCorrect == Spec => []KeysInLeavesAreUnique
\* BEGIN AGENT PROOF tlaplus_examples_btree/btree_KeysInLeavesAreUniqueCorrect.tla
  BY InvSpec, InvImpLeafKeysUnique, TLP!PTL
\* END AGENT PROOF tlaplus_examples_btree/btree_KeysInLeavesAreUniqueCorrect.tla
====
