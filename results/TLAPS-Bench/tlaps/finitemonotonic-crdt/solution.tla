---- MODULE CRDT_proof ----
EXTENDS CRDT_proofDefs

\* BEGIN AGENT HELPERS
LOCAL CrdtFS == INSTANCE FiniteSetTheorems

(***************************************************************************)
(* Auxiliary operators.  Temporal formulas that must be instantiated by    *)
(* first-order reasoning are wrapped in operators that are kept opaque.    *)
(***************************************************************************)
CrdtGossipStep == \E n, o \in Node : Gossip(n,o)
CrdtPairOK(n, v) == counter[n][v] = counter[v][v]
CrdtWF(n, o) == WF_vars(Gossip(n,o))
CrdtBoxWF(n, o) == []CrdtWF(n, o)
CrdtAllWF == \A n, o \in Node : WF_vars(Gossip(n,o))
CrdtLiveHyp == /\ [](TypeOK /\ Safety)
               /\ <>[][CrdtGossipStep]_vars
               /\ \A n, o \in Node : CrdtBoxWF(n, o)
CrdtEvPair(n, v) == CrdtLiveHyp => <>[]CrdtPairOK(n, v)
CrdtAllOK(T) == \A p \in T : CrdtPairOK(p[1], p[2])
CrdtEvAll(T) == CrdtLiveHyp => <>[]CrdtAllOK(T)

LEMMA CrdtFiniteBridge == \A S : CrdtFS!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY DEF CrdtFS!IsFiniteSet, IsFiniteSet

LEMMA CrdtTypeInv == Spec => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_counter => TypeOK'
  BY DEF TypeOK, Next, Increment, Gossip
<1>. QED  BY <1>1, <1>2, PTL DEF Spec

LEMMA CrdtSafetyInv == Spec => [](TypeOK /\ Safety)
<1>1. Init => TypeOK /\ Safety
  BY DEF Init, TypeOK, Safety
<1>2. TypeOK /\ Safety /\ [Next]_counter => (TypeOK /\ Safety)'
  <2>1. TypeOK /\ [Next]_counter => TypeOK'
    BY DEF TypeOK, Next, Increment, Gossip
  <2>2. ASSUME NEW m \in Node
        PROVE  TypeOK /\ Safety /\ Increment(m) => Safety'
    BY DEF TypeOK, Safety, Increment
  <2>3. ASSUME NEW a \in Node, NEW b \in Node
        PROVE  TypeOK /\ Safety /\ Gossip(a, b) => Safety'
    BY DEF TypeOK, Safety, Gossip
  <2>4. TypeOK /\ Safety /\ counter' = counter => Safety'
    BY DEF Safety
  <2>. QED  BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>. QED  BY <1>1, <1>2, PTL DEF Spec

(***************************************************************************)
(* Once only gossip steps occur, every entry counter[n][v] eventually      *)
(* catches up with counter[v][v] for good, thanks to fairness of           *)
(* Gossip(v, n).                                                           *)
(***************************************************************************)
LEMMA CrdtPairLive == ASSUME NEW n \in Node, NEW v \in Node
                      PROVE CrdtEvPair(n, v)
<1>1. CrdtLiveHyp => CrdtBoxWF(v, n)
  BY DEF CrdtLiveHyp
<1>2. TypeOK /\ Safety /\ [CrdtGossipStep]_vars /\ CrdtPairOK(n,v) => CrdtPairOK(n,v)'
  BY DEF TypeOK, Safety, CrdtGossipStep, Gossip, vars, CrdtPairOK
<1>3. TypeOK /\ Safety /\ ~CrdtPairOK(n,v) => ENABLED <<Gossip(v,n)>>_vars
  BY ExpandENABLED DEF TypeOK, Safety, Gossip, vars, CrdtPairOK
<1>4. TypeOK /\ Safety /\ <<Gossip(v,n)>>_vars => CrdtPairOK(n,v)'
  BY DEF TypeOK, Safety, Gossip, vars, CrdtPairOK
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF CrdtLiveHyp, CrdtBoxWF, CrdtWF, CrdtEvPair

(***************************************************************************)
(* Combine the finitely many per-pair results by induction on finite sets. *)
(***************************************************************************)
LEMMA CrdtStepAll ==
  ASSUME NEW T \in SUBSET (Node \X Node), NEW x \in (Node \X Node) \ T
  PROVE  CrdtEvAll(T) => CrdtEvAll(T \cup {x})
<1>1. CrdtEvPair(x[1], x[2])
  BY CrdtPairLive
<1>2. CrdtAllOK(T) /\ CrdtPairOK(x[1], x[2]) => CrdtAllOK(T \cup {x})
  BY DEF CrdtAllOK
<1>. QED BY <1>1, <1>2, PTL DEF CrdtEvAll, CrdtEvPair

LEMMA CrdtStepShape ==
  ASSUME NEW T \in SUBSET (Node \X Node), CrdtFS!IsFiniteSet(T), CrdtEvAll(T),
         NEW x \in (Node \X Node) \ T
  PROVE  CrdtEvAll(T \cup {x})
<1>. HIDE DEF CrdtEvAll
<1>. QED BY CrdtStepAll

LEMMA CrdtAllLive == CrdtEvAll(Node \X Node)
<1>1. CrdtFS!IsFiniteSet(Node \X Node)
  BY NodeAssumption, CrdtFS!FS_Product, CrdtFiniteBridge
<1>2. CrdtEvAll({})
  <2>1. CrdtAllOK({})  BY DEF CrdtAllOK
  <2>. QED BY <2>1, PTL DEF CrdtEvAll
<1>. HIDE DEF CrdtEvAll
<1>. QED BY <1>1, <1>2, CrdtStepShape, CrdtFS!FS_Induction, IsaM("iprover")

LEMMA CrdtAgree ==
  TypeOK /\ CrdtAllOK(Node \X Node) => (\A n, o \in Node : counter[n] = counter[o])
<1>. HAVE TypeOK /\ CrdtAllOK(Node \X Node)
<1>. TAKE n, o \in Node
<1>1. ASSUME NEW w \in Node PROVE counter[n][w] = counter[o][w]
  <2>1. <<n, w>> \in Node \X Node /\ <<o, w>> \in Node \X Node
    OBVIOUS
  <2>2. CrdtPairOK(<<n, w>>[1], <<n, w>>[2]) /\ CrdtPairOK(<<o, w>>[1], <<o, w>>[2])
    BY <2>1 DEF CrdtAllOK
  <2>. QED BY <2>2 DEF CrdtPairOK
<1>. QED BY <1>1 DEF TypeOK
\* END AGENT HELPERS

THEOREM Spec => Monotonicity
\* BEGIN AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_Monotonicity.tla
<1>1. TypeOK /\ [Next]_counter => [Monotonic]_counter
  BY DEF TypeOK, Next, Increment, Gossip, Monotonic
<1>. QED  BY <1>1, CrdtTypeInv, PTL DEF Spec, Monotonicity
\* END AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_Monotonicity.tla

THEOREM OGLiveness == OGSpec => <>(\A n, o \in Node : counter[n] = counter[o])
\* BEGIN AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_OGLiveness.tla
<1>1. OGSpec => CrdtLiveHyp
  <2>1. OGSpec => [](TypeOK /\ Safety)
    BY DEF OGSpec
  <2>2. OGSpec => <>[][CrdtGossipStep]_vars
    BY PTL DEF OGSpec, CrdtGossipStep
  <2>3. ASSUME NEW n \in Node, NEW o \in Node
        PROVE  OGSpec => CrdtBoxWF(n, o)
    <3>1. OGSpec => []CrdtAllWF
      BY DEF OGSpec, CrdtAllWF
    <3>2. CrdtAllWF => CrdtWF(n, o)
      BY DEF CrdtAllWF, CrdtWF
    <3>. QED BY <3>1, <3>2, PTL DEF CrdtBoxWF
  <2>4. OGSpec => \A n, o \in Node : CrdtBoxWF(n, o)
    BY <2>3
  <2>. QED BY <2>1, <2>2, <2>4 DEF CrdtLiveHyp
<1>2. OGSpec => []TypeOK
  BY PTL DEF OGSpec
<1>. QED BY <1>1, <1>2, CrdtAgree, CrdtAllLive, PTL DEF CrdtEvAll
\* END AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_OGLiveness.tla

THEOREM FairSpec => Convergence
\* BEGIN AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_Convergence.tla
<1>1. FairSpec => [](TypeOK /\ Safety)
  BY CrdtSafetyInv DEF FairSpec
<1>2. FairSpec => CrdtLiveHyp
  <2>1. FairSpec => <>[][CrdtGossipStep]_vars
    BY DEF FairSpec, Fairness, CrdtGossipStep
  <2>2. ASSUME NEW n \in Node, NEW o \in Node
        PROVE  FairSpec => CrdtBoxWF(n, o)
    <3>1. FairSpec => CrdtAllWF
      BY DEF FairSpec, Fairness, CrdtAllWF
    <3>2. CrdtAllWF => CrdtWF(n, o)
      BY DEF CrdtAllWF, CrdtWF
    <3>3. CrdtWF(n, o) => []CrdtWF(n, o)
      BY PTL DEF CrdtWF
    <3>. QED BY <3>1, <3>2, <3>3 DEF CrdtBoxWF
  <2>3. FairSpec => \A n, o \in Node : CrdtBoxWF(n, o)
    BY <2>2
  <2>. QED BY <1>1, <2>1, <2>3 DEF CrdtLiveHyp
<1>3. FairSpec => []TypeOK
  BY <1>1, PTL
<1>. QED BY <1>2, <1>3, CrdtAgree, CrdtAllLive, PTL DEF CrdtEvAll, Convergence
\* END AGENT PROOF tlaplus_examples_FiniteMonotonic/CRDT_proof_Convergence.tla
====
