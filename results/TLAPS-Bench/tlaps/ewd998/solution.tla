---- MODULE EWD998_proof ----
EXTENDS EWD998_proofDefs

\* BEGIN AGENT HELPERS
LOCAL FT == INSTANCE FunctionTheorems

(***************************************************************************)
(* Type invariant and inductive invariant.                                 *)
(***************************************************************************)
TypeOKInv ==
  /\ active \in [Node -> BOOLEAN]
  /\ color \in [Node -> Color]
  /\ counter \in [Node -> Int]
  /\ pending \in [Node -> Nat]
  /\ token \in [pos: Node, q: Int, color: Color]

NodeRange(a, b) == {i \in Node : a <= i /\ i <= b}

TokP1 == /\ \A i \in NodeRange(token.pos + 1, N - 1) : ~ active[i]
         /\ token.q = Sum(counter, NodeRange(token.pos + 1, N - 1))
TokP2 == Sum(counter, NodeRange(0, token.pos)) + token.q > 0
TokP3 == \E i \in NodeRange(0, token.pos) : color[i] = "black"
TokP4 == token.color = "black"

SafeInv == /\ B = Sum(counter, Node)
           /\ TokP1 \/ TokP2 \/ TokP3 \/ TokP4

IndInv == TypeOKInv /\ SafeInv

(***************************************************************************)
(* Facts about sums, obtained from the library module FunctionTheorems.    *)
(***************************************************************************)
LEMMA FinBridge == \A S : FT!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY Zenon DEF FT!IsFiniteSet, IsFiniteSet

LEMMA SumBridge == \A f, S : Sum(f, S) = FT!SumFunctionOnSet(f, S)
  BY Zenon DEF Sum, FT!SumFunctionOnSet, FT!FoldFunctionOnSet, FoldFunctionOnSet,
               FT!MapThenFoldSet, MapThenFoldSet

LEMMA NodeSubsetFinite == \A S \in SUBSET Node : IsFiniteSet(S) /\ FT!IsFiniteSet(S)
<1>1. IsFiniteSet(Node)
  <2>1. 0 \in Int /\ N - 1 \in Int BY NAssumption, SMTT("r5")
  <2>. QED BY <2>1, FS_Interval, Zenon DEF Node
<1>. QED BY <1>1, FS_Subset, FinBridge, Zenon

LEMMA SumEmpty == \A f : Sum(f, {}) = 0
  BY FT!SumFunctionOnSetEmpty, SumBridge, Zenon

LEMMA SumInt ==
  ASSUME NEW f, NEW S \in SUBSET Node, \A i \in S : f[i] \in Int
  PROVE  Sum(f, S) \in Int
<1>1. FT!IsFiniteSet(S) BY NodeSubsetFinite, Zenon
<1>2. FT!SumFunctionOnSet(f, S) \in Int BY <1>1, FT!SumFunctionOnSetInt, Zenon
<1>. QED BY <1>2, SumBridge, Zenon

LEMMA SumNat ==
  ASSUME NEW f, NEW S \in SUBSET Node, \A i \in S : f[i] \in Nat
  PROVE  Sum(f, S) \in Nat
<1>1. FT!IsFiniteSet(S) BY NodeSubsetFinite, Zenon
<1>2. FT!SumFunctionOnSet(f, S) \in Nat BY <1>1, FT!SumFunctionOnSetNat, Zenon
<1>. QED BY <1>2, SumBridge, Zenon

LEMMA SumAddIdx ==
  ASSUME NEW f, NEW S \in SUBSET Node, NEW i \in Node \ S,
         \A j \in S \cup {i} : f[j] \in Int
  PROVE  Sum(f, S \cup {i}) = f[i] + Sum(f, S)
<1>1. FT!IsFiniteSet(S) BY NodeSubsetFinite, Zenon
<1>2. FT!SumFunctionOnSet(f, S \cup {i}) = f[i] + FT!SumFunctionOnSet(f, S)
  BY <1>1, FT!SumFunctionOnSetAddIndex, Zenon
<1>. QED BY <1>2, SumBridge, Zenon

LEMMA SumUnion ==
  ASSUME NEW f, NEW S \in SUBSET Node, NEW T \in SUBSET Node, S \cap T = {},
         \A j \in S \cup T : f[j] \in Int
  PROVE  Sum(f, S \cup T) = Sum(f, S) + Sum(f, T)
<1>1. FT!IsFiniteSet(S) /\ FT!IsFiniteSet(T) BY NodeSubsetFinite, Zenon
<1>2. FT!SumFunctionOnSet(f, S \cup T) = FT!SumFunctionOnSet(f, S) + FT!SumFunctionOnSet(f, T)
  BY <1>1, FT!SumFunctionOnSetDisjointUnion, Zenon
<1>. QED BY <1>2, SumBridge, Zenon

LEMMA SumExcept ==
  ASSUME NEW f \in [Node -> Int], NEW i, NEW y \in Int, NEW S \in SUBSET Node
  PROVE  Sum([f EXCEPT ![i] = y], S) =
         IF i \in S THEN Sum(f, S) + y - f[i] ELSE Sum(f, S)
<1>1. FT!IsFiniteSet(S) BY NodeSubsetFinite, Zenon
<1>2. S \in SUBSET (DOMAIN f) /\ \A j \in S : f[j] \in Int BY Zenon
<1>3. FT!SumFunctionOnSet([f EXCEPT ![i] = y], S) =
         IF i \in S THEN FT!SumFunctionOnSet(f, S) + y - f[i] ELSE FT!SumFunctionOnSet(f, S)
  BY <1>1, <1>2, FT!SumFunctionOnSetExcept, Isa
<1>. QED BY <1>3, SumBridge, Zenon

LEMMA SumZero ==
  ASSUME NEW f, NEW S \in SUBSET Node, \A j \in S : f[j] \in Nat
  PROVE  Sum(f, S) = 0 <=> \A j \in S : f[j] = 0
<1>1. FT!IsFiniteSet(S) BY NodeSubsetFinite, Zenon
<1>2. FT!SumFunctionOnSet(f, S) = 0 <=> \A j \in S : f[j] = 0
  BY <1>1, FT!SumFunctionOnSetZero, Zenon
<1>. QED BY <1>2, SumBridge, Zenon

LEMMA SumGeq ==
  ASSUME NEW f, NEW S \in SUBSET Node, \A j \in S : f[j] \in Nat, NEW i \in S
  PROVE  Sum(f, S) >= f[i]
<1>1. (S \ {i}) \cup {i} = S BY Zenon
<1>2. S \ {i} \in SUBSET Node /\ i \in Node \ (S \ {i}) BY Zenon
<1>3. \A j \in (S \ {i}) \cup {i} : f[j] \in Int BY SMTT("r3")
<1>4. Sum(f, (S \ {i}) \cup {i}) = f[i] + Sum(f, S \ {i}) BY <1>2, <1>3, SumAddIdx, Zenon
<1>5. Sum(f, S \ {i}) \in Nat BY SumNat, Zenon
<1>6. f[i] \in Nat BY Zenon
<1>. QED BY <1>1, <1>4, <1>5, <1>6, SMTT("r3")
(***************************************************************************)
(* Facts about ranges of nodes.                                            *)
(***************************************************************************)
LEMMA RangeSub == \A a, b : NodeRange(a, b) \in SUBSET Node
  BY Zenon DEF NodeRange

LEMMA RangeSplit ==
  ASSUME NEW p \in Node
  PROVE  /\ NodeRange(0, p) \cup NodeRange(p + 1, N - 1) = Node
         /\ NodeRange(0, p) \cap NodeRange(p + 1, N - 1) = {}
  BY SMTT("r5") DEF NodeRange, Node

LEMMA RangeStep ==
  ASSUME NEW i \in Node \ {0}
  PROVE  /\ NodeRange(i, N - 1) = NodeRange(i + 1, N - 1) \cup {i}
         /\ i \notin NodeRange(i + 1, N - 1)
         /\ NodeRange(0, i) = NodeRange(0, i - 1) \cup {i}
         /\ i \notin NodeRange(0, i - 1)
         /\ i - 1 \in Node
  BY NAssumption, SMTT("r5") DEF NodeRange, Node

LEMMA RangeEmpty == NodeRange(N, N - 1) = {}
  BY NAssumption, SMTT("r5") DEF NodeRange, Node

LEMMA RangeZero ==
  /\ 0 \in Node
  /\ N - 1 \in Node
  /\ NodeRange(0, 0) = {0}
  /\ Node = NodeRange(1, N - 1) \cup {0}
  /\ 0 \notin NodeRange(1, N - 1)
  BY NAssumption, SMTT("r5") DEF NodeRange, Node

(***************************************************************************)
(* The inductive invariant.                                                *)
(***************************************************************************)
LEMMA InvInit == Init => IndInv
<1>. SUFFICES ASSUME Init PROVE IndInv BY Zenon
<1>1. TypeOKInv BY NAssumption, SMTT("r5") DEF Init, TypeOKInv, Color, Node
<1>2. pending \in [Node -> Nat] /\ \A j \in Node : pending[j] = 0
  BY SMTT("r5") DEF Init
<1>3. counter \in [Node -> Nat] /\ \A j \in Node : counter[j] = 0
  BY SMTT("r5") DEF Init
<1>4. B = 0 BY <1>2, SumZero, Zenon DEF B
<1>5. Sum(counter, Node) = 0 BY <1>3, SumZero, Zenon
<1>6. TokP4 BY Zenon DEF Init, TokP4
<1>. QED BY <1>1, <1>4, <1>5, <1>6, Zenon DEF IndInv, SafeInv

LEMMA InvInitiateProbe ==
  ASSUME IndInv, InitiateProbe
  PROVE  IndInv'
<1>1. TypeOKInv' BY NAssumption, SMTT("r10") DEF IndInv, TypeOKInv, InitiateProbe, Node, Color
<1>2. (B = Sum(counter, Node))' BY Zenon DEF IndInv, SafeInv, InitiateProbe, B
<1>3. TokP1'
  <2>1. token'.pos = N - 1 /\ token'.q = 0 BY Zenon DEF InitiateProbe
  <2>2. NodeRange(token'.pos + 1, N - 1) = {} BY <2>1, RangeEmpty, NAssumption, SMTT("r3")
  <2>. QED BY <2>1, <2>2, SumEmpty, Zenon DEF TokP1
<1>. QED BY <1>1, <1>2, <1>3, Zenon DEF IndInv, SafeInv

LEMMA PassTokenP1 ==
  ASSUME TypeOKInv, NEW i \in Node \ {0}, PassToken(i), TokP1
  PROVE  TokP1'
<1>1. /\ token.pos = i /\ ~active[i]
      /\ token'.pos = i - 1 /\ token'.q = token.q + counter[i]
      /\ active' = active /\ counter' = counter
  BY Zenon DEF PassToken
<1>2. /\ NodeRange(i, N - 1) = NodeRange(i + 1, N - 1) \cup {i}
      /\ i \notin NodeRange(i + 1, N - 1)
  BY RangeStep, Zenon
<1>3. token'.pos + 1 = i BY <1>1, SMTT("r3") DEF Node
<1>4. \A j \in NodeRange(i, N - 1) : ~active'[j]
  BY <1>1, <1>2, Zenon DEF TokP1
<1>5. \A j \in NodeRange(i + 1, N - 1) \cup {i} : counter[j] \in Int
  BY RangeSub, Zenon DEF TypeOKInv
<1>6. Sum(counter, NodeRange(i + 1, N - 1) \cup {i}) = counter[i] + Sum(counter, NodeRange(i + 1, N - 1))
  BY <1>2, <1>5, RangeSub, SumAddIdx, Zenon
<1>7. token'.q = Sum(counter', NodeRange(i, N - 1))
  <2>1. token.q = Sum(counter, NodeRange(i + 1, N - 1)) BY <1>1, Zenon DEF TokP1
  <2>2. Sum(counter, NodeRange(i + 1, N - 1)) \in Int /\ counter[i] \in Int
    BY RangeSub, SumInt, Zenon DEF TypeOKInv
  <2>. QED BY <1>1, <1>2, <1>6, <2>1, <2>2, SMTT("r5")
<1>8. NodeRange(token'.pos + 1, N - 1) = NodeRange(i, N - 1) BY <1>3, Zenon
<1>. QED BY <1>4, <1>7, <1>8, Zenon DEF TokP1

LEMMA InvPassToken ==
  ASSUME IndInv, NEW i \in Node \ {0}, PassToken(i)
  PROVE  IndInv'
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ token.pos = i /\ ~active[i]
      /\ token' = [pos |-> i - 1, q |-> token.q + counter[i],
                   color |-> IF color[i] = "black" THEN "black" ELSE token.color]
      /\ color' = [color EXCEPT ![i] = "white"]
      /\ active' = active /\ counter' = counter /\ pending' = pending
  BY Zenon DEF PassToken
<1>3. /\ NodeRange(0, i) = NodeRange(0, i - 1) \cup {i}
      /\ i \notin NodeRange(0, i - 1)
      /\ i - 1 \in Node
  BY RangeStep, Zenon
<1>4. TypeOKInv' BY <1>1, <1>2, <1>3, SMTT("r10") DEF TypeOKInv, Color
<1>5. (B = Sum(counter, Node))' BY <1>2, Zenon DEF IndInv, SafeInv, B
<1>6. TokP1 => TokP1' BY <1>1, PassTokenP1, Zenon
<1>7. TokP2 => TokP2'
  <2>. SUFFICES ASSUME TokP2 PROVE TokP2' BY Zenon
  <2>1. \A j \in NodeRange(0, i - 1) \cup {i} : counter[j] \in Int
    BY <1>1, RangeSub, Zenon DEF TypeOKInv
  <2>2. Sum(counter, NodeRange(0, i - 1) \cup {i}) = counter[i] + Sum(counter, NodeRange(0, i - 1))
    BY <1>3, <2>1, RangeSub, SumAddIdx, Zenon
  <2>3. Sum(counter, NodeRange(0, i - 1)) \in Int /\ counter[i] \in Int /\ token.q \in Int
    BY <1>1, RangeSub, SumInt, Zenon DEF TypeOKInv
  <2>. QED BY <1>2, <1>3, <2>2, <2>3, SMTT("r5") DEF TokP2
<1>8. TokP3 => TokP3' \/ TokP4'
  <2>. SUFFICES ASSUME NEW j \in NodeRange(0, i), color[j] = "black"
                PROVE  TokP3' \/ TokP4'
    BY <1>2, Zenon DEF TokP3
  <2>1. CASE j = i BY <1>2, <2>1, Zenon DEF TokP4
  <2>2. CASE j # i
    <3>1. j \in NodeRange(0, i - 1) BY <1>3, <2>2, Zenon
    <3>2. color'[j] = "black" BY <1>1, <1>2, <2>2, RangeSub, Zenon DEF TypeOKInv
    <3>. QED BY <1>2, <3>1, <3>2, Zenon DEF TokP3
  <2>. QED BY <2>1, <2>2, Zenon
<1>9. TokP4 => TokP4' BY <1>2, Zenon DEF TokP4
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, Zenon DEF IndInv, SafeInv
LEMMA InvSendMsg ==
  ASSUME IndInv, NEW i \in Node, SendMsg(i)
  PROVE  IndInv'
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. PICK j \in Node \ {i} : pending' = [pending EXCEPT ![j] = pending[j] + 1]
  BY Zenon DEF SendMsg
<1>3. /\ active[i]
      /\ counter' = [counter EXCEPT ![i] = counter[i] + 1]
      /\ active' = active /\ color' = color /\ token' = token
  BY Zenon DEF SendMsg
<1>4. TypeOKInv' BY <1>1, <1>2, <1>3, SMTT("r10") DEF TypeOKInv
<1>5. pending \in [Node -> Int] /\ counter \in [Node -> Int] /\ B \in Int
  BY <1>1, SumInt, SMTT("r5") DEF TypeOKInv, B
<1>6. B' = B + 1
  <2>1. B' = Sum([pending EXCEPT ![j] = pending[j] + 1], Node) BY <1>2, Zenon DEF B
  <2>2. Sum([pending EXCEPT ![j] = pending[j] + 1], Node) = Sum(pending, Node) + (pending[j] + 1) - pending[j]
    BY <1>1, <1>5, SumExcept, SMTT("r5") DEF TypeOKInv
  <2>. QED BY <2>1, <2>2, <1>1, <1>5, SMTT("r5") DEF B, TypeOKInv
<1>7. Sum(counter', Node) = Sum(counter, Node) + 1
  <2>1. Sum([counter EXCEPT ![i] = counter[i] + 1], Node) = Sum(counter, Node) + (counter[i] + 1) - counter[i]
    BY <1>1, <1>5, SumExcept, SMTT("r5") DEF TypeOKInv
  <2>2. Sum(counter, Node) \in Int BY <1>5, SumInt, Zenon
  <2>. QED BY <1>3, <2>1, <2>2, <1>1, SMTT("r5") DEF TypeOKInv
<1>8. (B = Sum(counter, Node))' BY <1>6, <1>7, Zenon DEF IndInv, SafeInv
<1>9. TokP1 => TokP1'
  <2>. SUFFICES ASSUME TokP1 PROVE TokP1' BY Zenon
  <2>1. i \notin NodeRange(token.pos + 1, N - 1) BY <1>3, Zenon DEF TokP1
  <2>2. Sum([counter EXCEPT ![i] = counter[i] + 1], NodeRange(token.pos + 1, N - 1))
          = Sum(counter, NodeRange(token.pos + 1, N - 1))
    <3>1. counter[i] + 1 \in Int BY <1>1, SMTT("r3") DEF TypeOKInv
    <3>2. NodeRange(token.pos + 1, N - 1) \in SUBSET Node BY RangeSub, Zenon
    <3>3. Sum([counter EXCEPT ![i] = counter[i] + 1], NodeRange(token.pos + 1, N - 1))
          = IF i \in NodeRange(token.pos + 1, N - 1)
            THEN Sum(counter, NodeRange(token.pos + 1, N - 1)) + (counter[i] + 1) - counter[i]
            ELSE Sum(counter, NodeRange(token.pos + 1, N - 1))
      BY <1>5, <3>1, <3>2, SumExcept, Isa
    <3>. QED BY <2>1, <3>3, Zenon
  <2>. QED BY <1>3, <2>2, Zenon DEF TokP1
<1>10. TokP2 => TokP2'
  <2>. SUFFICES ASSUME TokP2 PROVE TokP2' BY Zenon
  <2>1. counter[i] + 1 \in Int BY <1>1, SMTT("r3") DEF TypeOKInv
  <2>2. Sum([counter EXCEPT ![i] = counter[i] + 1], NodeRange(0, token.pos))
          = IF i \in NodeRange(0, token.pos)
            THEN Sum(counter, NodeRange(0, token.pos)) + (counter[i] + 1) - counter[i]
            ELSE Sum(counter, NodeRange(0, token.pos))
    <3>1. NodeRange(0, token.pos) \in SUBSET Node BY RangeSub, Zenon
    <3>. QED BY <1>5, <2>1, <3>1, SumExcept, Isa
  <2>3. Sum(counter, NodeRange(0, token.pos)) \in Int /\ token.q \in Int /\ counter[i] \in Int
    BY <1>1, <1>5, RangeSub, SumInt, Zenon DEF TypeOKInv
  <2>. QED BY <1>3, <2>2, <2>3, SMTT("r5") DEF TokP2
<1>11. TokP3 => TokP3' BY <1>3, Zenon DEF TokP3
<1>12. TokP4 => TokP4' BY <1>3, Zenon DEF TokP4
<1>. QED BY <1>4, <1>8, <1>9, <1>10, <1>11, <1>12, Zenon DEF IndInv, SafeInv

LEMMA InvRecvMsg ==
  ASSUME IndInv, NEW i \in Node, RecvMsg(i)
  PROVE  IndInv'
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ pending[i] > 0
      /\ pending' = [pending EXCEPT ![i] = pending[i] - 1]
      /\ counter' = [counter EXCEPT ![i] = counter[i] - 1]
      /\ color' = [color EXCEPT ![i] = "black"]
      /\ active' = [active EXCEPT ![i] = TRUE]
      /\ token' = token
  BY Zenon DEF RecvMsg
<1>3. TypeOKInv' BY <1>1, <1>2, SMTT("r10") DEF TypeOKInv, Color
<1>4. pending \in [Node -> Int] /\ counter \in [Node -> Int] /\ B \in Int /\ Sum(counter, Node) \in Int
  BY <1>1, SumInt, SMTT("r5") DEF TypeOKInv, B
<1>5. B' = B - 1
  <2>1. B' = Sum([pending EXCEPT ![i] = pending[i] - 1], Node) BY <1>2, Zenon DEF B
  <2>2. Sum([pending EXCEPT ![i] = pending[i] - 1], Node) = Sum(pending, Node) + (pending[i] - 1) - pending[i]
    BY <1>1, <1>4, SumExcept, SMTT("r5") DEF TypeOKInv
  <2>. QED BY <2>1, <2>2, <1>1, <1>4, SMTT("r5") DEF B, TypeOKInv
<1>6. Sum(counter', Node) = Sum(counter, Node) - 1
  <2>1. Sum([counter EXCEPT ![i] = counter[i] - 1], Node) = Sum(counter, Node) + (counter[i] - 1) - counter[i]
    BY <1>1, <1>4, SumExcept, SMTT("r5") DEF TypeOKInv
  <2>. QED BY <1>2, <2>1, <1>1, <1>4, SMTT("r5") DEF TypeOKInv
<1>7. (B = Sum(counter, Node))' BY <1>5, <1>6, Zenon DEF IndInv, SafeInv
<1>8. TokP1' \/ TokP2' \/ TokP3' \/ TokP4'
  <2>1. CASE i \in NodeRange(0, token.pos)
    <3>1. color'[i] = "black" BY <1>1, <1>2, Zenon DEF TypeOKInv
    <3>. QED BY <1>2, <2>1, <3>1, Zenon DEF TokP3
  <2>2. CASE i \notin NodeRange(0, token.pos)
    <3>0. token.pos \in Node BY <1>1, Zenon DEF TypeOKInv
    <3>1. /\ NodeRange(0, token.pos) \cup NodeRange(token.pos + 1, N - 1) = Node
          /\ NodeRange(0, token.pos) \cap NodeRange(token.pos + 1, N - 1) = {}
      BY <3>0, RangeSplit, Zenon
    <3>2. counter[i] - 1 \in Int BY <1>1, SMTT("r3") DEF TypeOKInv
    <3>3. Sum(counter', NodeRange(0, token.pos)) = Sum(counter, NodeRange(0, token.pos))
      <4>1. NodeRange(0, token.pos) \in SUBSET Node BY RangeSub, Zenon
      <4>2. Sum([counter EXCEPT ![i] = counter[i] - 1], NodeRange(0, token.pos))
            = IF i \in NodeRange(0, token.pos)
              THEN Sum(counter, NodeRange(0, token.pos)) + (counter[i] - 1) - counter[i]
              ELSE Sum(counter, NodeRange(0, token.pos))
        BY <1>4, <3>2, <4>1, SumExcept, Isa
      <4>. QED BY <1>2, <2>2, <4>2, Zenon
    <3>4. TokP1 => TokP2
      <4>. SUFFICES ASSUME TokP1 PROVE TokP2 BY Zenon
      <4>1. B >= pending[i] BY <1>1, SumGeq, Zenon DEF B, TypeOKInv
      <4>2. Sum(counter, Node) = Sum(counter, NodeRange(0, token.pos)) + Sum(counter, NodeRange(token.pos + 1, N - 1))
        <5>1. \A k \in NodeRange(0, token.pos) \cup NodeRange(token.pos + 1, N - 1) : counter[k] \in Int
          BY <1>1, <3>1, Zenon DEF TypeOKInv
        <5>2. NodeRange(0, token.pos) \in SUBSET Node /\ NodeRange(token.pos + 1, N - 1) \in SUBSET Node
          BY RangeSub, Zenon
        <5>3. Sum(counter, NodeRange(0, token.pos) \cup NodeRange(token.pos + 1, N - 1))
              = Sum(counter, NodeRange(0, token.pos)) + Sum(counter, NodeRange(token.pos + 1, N - 1))
          BY <3>1, <5>1, <5>2, SumUnion, Isa
        <5>. QED BY <3>1, <5>3, Zenon
      <4>3. Sum(counter, NodeRange(0, token.pos)) \in Int /\ Sum(counter, NodeRange(token.pos + 1, N - 1)) \in Int
        BY <1>4, RangeSub, SumInt, Zenon
      <4>4. B = Sum(counter, Node) BY Zenon DEF IndInv, SafeInv
      <4>. QED BY <1>2, <1>4, <4>1, <4>2, <4>3, <4>4, SMTT("r5") DEF TokP1, TokP2
    <3>5. TokP2 => TokP2' BY <1>2, <3>3, Zenon DEF TokP2
    <3>6. TokP3 => TokP3'
      <4>. SUFFICES ASSUME NEW k \in NodeRange(0, token.pos), color[k] = "black"
                    PROVE  TokP3'
        BY Zenon DEF TokP3
      <4>1. color'[k] = "black" BY <1>1, <1>2, RangeSub, Zenon DEF TypeOKInv
      <4>. QED BY <1>2, <4>1, Zenon DEF TokP3
    <3>7. TokP4 => TokP4' BY <1>2, Zenon DEF TokP4
    <3>. QED BY <3>4, <3>5, <3>6, <3>7, Zenon DEF IndInv, SafeInv
  <2>. QED BY <2>1, <2>2, Zenon
<1>. QED BY <1>3, <1>7, <1>8, Zenon DEF IndInv, SafeInv

LEMMA InvDeactivate ==
  ASSUME IndInv, NEW i \in Node, Deactivate(i)
  PROVE  IndInv'
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ active' = [active EXCEPT ![i] = FALSE]
      /\ color' = color /\ counter' = counter /\ pending' = pending /\ token' = token
  BY Zenon DEF Deactivate
<1>3. TypeOKInv' BY <1>1, <1>2, SMTT("r10") DEF TypeOKInv
<1>4. (B = Sum(counter, Node))' BY <1>2, Zenon DEF IndInv, SafeInv, B
<1>5. TokP1 => TokP1'
  <2>. SUFFICES ASSUME TokP1 PROVE TokP1' BY Zenon
  <2>1. \A k \in NodeRange(token.pos + 1, N - 1) : ~active'[k]
    BY <1>1, <1>2, RangeSub, Zenon DEF TokP1, TypeOKInv
  <2>. QED BY <1>2, <2>1, Zenon DEF TokP1
<1>6. (TokP2 => TokP2') /\ (TokP3 => TokP3') /\ (TokP4 => TokP4')
  BY <1>2, Zenon DEF TokP2, TokP3, TokP4
<1>. QED BY <1>3, <1>4, <1>5, <1>6, Zenon DEF IndInv, SafeInv

LEMMA InvUnchanged ==
  ASSUME IndInv, UNCHANGED vars
  PROVE  IndInv'
  BY Zenon DEF vars, IndInv, SafeInv, TypeOKInv, TokP1, TokP2, TokP3, TokP4, B

LEMMA InvNext == IndInv /\ [Next]_vars => IndInv'
<1>. SUFFICES ASSUME IndInv, [Next]_vars PROVE IndInv' BY Zenon
<1>1. CASE InitiateProbe BY <1>1, InvInitiateProbe, Zenon
<1>2. CASE \E i \in Node \ {0} : PassToken(i) BY <1>2, InvPassToken, Zenon
<1>3. CASE \E i \in Node : SendMsg(i) BY <1>3, InvSendMsg, Zenon
<1>4. CASE \E i \in Node : RecvMsg(i) BY <1>4, InvRecvMsg, Zenon
<1>5. CASE \E i \in Node : Deactivate(i) BY <1>5, InvDeactivate, Zenon
<1>6. CASE UNCHANGED vars BY <1>6, InvUnchanged, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, Zenon DEF Next, System, Environment

LEMMA SpecIndInv == Spec => []IndInv
  BY InvInit, InvNext, PTL DEF Spec

(***************************************************************************)
(* The invariant implies the safety property.                              *)
(***************************************************************************)
LEMMA InvSafety == IndInv => TerminationDetection
<1>. SUFFICES ASSUME IndInv, terminationDetected PROVE Termination
  BY Zenon DEF TerminationDetection
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ token.pos = 0 /\ token.color = "white" /\ token.q + counter[0] = 0
      /\ color[0] = "white" /\ ~active[0]
  BY Zenon DEF terminationDetected
<1>3. /\ 0 \in Node
      /\ NodeRange(0, 0) = {0}
      /\ Node = NodeRange(1, N - 1) \cup {0}
      /\ 0 \notin NodeRange(1, N - 1)
  BY RangeZero, Zenon
<1>4. ~TokP4 BY <1>2, Zenon DEF TokP4
<1>5. ~TokP3 BY <1>2, <1>3, Zenon DEF TokP3
<1>6. Sum(counter, NodeRange(1, N - 1) \cup {0}) = counter[0] + Sum(counter, NodeRange(1, N - 1))
  <2>1. \A j \in NodeRange(1, N - 1) \cup {0} : counter[j] \in Int BY <1>1, <1>3, Zenon DEF TypeOKInv
  <2>2. NodeRange(1, N - 1) \in SUBSET Node BY RangeSub, Zenon
  <2>3. 0 \in Node \ NodeRange(1, N - 1) BY <1>3, Zenon
  <2>. QED BY <2>1, <2>2, <2>3, SumAddIdx, Zenon
<1>7. Sum(counter, NodeRange(0, 0)) = counter[0]
  <2>1. Sum(counter, {} \cup {0}) = counter[0] + Sum(counter, {})
    <3>1. \A j \in {} \cup {0} : counter[j] \in Int BY <1>1, <1>3, Zenon DEF TypeOKInv
    <3>. QED BY <1>3, <3>1, SumAddIdx, Zenon
  <2>2. counter[0] \in Int BY <1>1, <1>3, Zenon DEF TypeOKInv
  <2>3. {} \cup {0} = {0} BY Zenon
  <2>. QED BY <1>3, <2>1, <2>2, <2>3, SumEmpty, SMTT("r3")
<1>8. ~TokP2 BY <1>1, <1>2, <1>7, SMTT("r5") DEF TokP2, TypeOKInv
<1>9. TokP1 BY <1>4, <1>5, <1>8, Zenon DEF IndInv, SafeInv
<1>9a. NodeRange(token.pos + 1, N - 1) = NodeRange(1, N - 1) BY <1>2, SMTT("r3")
<1>10. \A i \in Node : ~active[i]
  BY <1>2, <1>3, <1>9, <1>9a, Zenon DEF TokP1
<1>11. B = 0
  <2>1. token.q = Sum(counter, NodeRange(1, N - 1)) BY <1>9, <1>9a, Zenon DEF TokP1
  <2>2. B = Sum(counter, Node) BY Zenon DEF IndInv, SafeInv
  <2>3. Sum(counter, NodeRange(1, N - 1)) \in Int /\ counter[0] \in Int
    BY <1>1, <1>3, RangeSub, SumInt, Zenon DEF TypeOKInv
  <2>. QED BY <1>2, <1>3, <1>6, <2>1, <2>2, <2>3, SMTT("r5")
<1>. QED BY <1>10, <1>11, Zenon DEF Termination
(***************************************************************************)
(* Refinement of the safety part of AsyncTerminationDetection.             *)
(***************************************************************************)
RefInv == IndInv /\ (terminationDetected => TD!terminated)

LEMMA TermTD == TypeOKInv /\ Termination => TD!terminated
<1>. SUFFICES ASSUME TypeOKInv, Termination PROVE TD!terminated BY Zenon
<1>1. pending \in [Node -> Nat] /\ Sum(pending, Node) = 0 BY Zenon DEF TypeOKInv, Termination, B
<1>2. \A i \in Node : pending[i] = 0 BY <1>1, SumZero, Zenon
<1>. QED BY <1>2, Zenon DEF Termination, TD!terminated, TD!Node, Node

LEMMA IndRefInv == IndInv => RefInv
  BY InvSafety, TermTD, Zenon DEF RefInv, IndInv, TerminationDetection

LEMMA SpecRefInv == Spec => []RefInv
  BY SpecIndInv, IndRefInv, PTL

LEMMA BoolFacts ==
  /\ terminationDetected \in BOOLEAN /\ terminationDetected' \in BOOLEAN
  /\ TD!terminated \in BOOLEAN /\ TD!terminated' \in BOOLEAN
  BY Zenon DEF terminationDetected, TD!terminated

LEMMA RefInit == Init => TD!Init
<1>. SUFFICES ASSUME Init PROVE TD!Init BY Zenon
<1>1. ~terminationDetected BY SMTT("r3") DEF Init, terminationDetected
<1>. QED BY <1>1, BoolFacts, SMTT("r5") DEF Init, TD!Init, TD!Node, Node

LEMMA DetectedNoSystem ==
  ASSUME TypeOKInv, terminationDetected, System
  PROVE  FALSE
  BY SMTT("r5") DEF TypeOKInv, terminationDetected, System, InitiateProbe, PassToken, Node

LEMMA RefNext == RefInv /\ RefInv' /\ [Next]_vars => [TD!Next]_TD!vars
<1>. SUFFICES ASSUME RefInv, RefInv', [Next]_vars PROVE [TD!Next]_TD!vars BY Zenon
<1>1. /\ TypeOKInv /\ TypeOKInv'
      /\ terminationDetected => TD!terminated
      /\ terminationDetected' => TD!terminated'
  BY Zenon DEF RefInv, IndInv
<1>2. CASE System
  <2>1. ~terminationDetected BY <1>1, <1>2, DetectedNoSystem, Zenon
  <2>2. active' = active /\ pending' = pending
    BY <1>2, Zenon DEF System, InitiateProbe, PassToken
  <2>3. CASE terminationDetected'
    <3>1. TD!terminated BY <1>1, <2>2, <2>3, Zenon DEF TD!terminated
    <3>2. TD!DetectTermination BY <2>2, <2>3, <3>1, Zenon DEF TD!DetectTermination
    <3>. QED BY <3>2, Zenon DEF TD!Next
  <2>4. CASE ~terminationDetected'
    <3>1. terminationDetected' = terminationDetected BY <2>1, <2>4, BoolFacts, Zenon
    <3>. QED BY <2>2, <3>1, Zenon DEF TD!vars
  <2>. QED BY <2>3, <2>4, Zenon
<1>3. ASSUME NEW i \in Node, SendMsg(i) PROVE [TD!Next]_TD!vars
  <2>1. PICK j \in Node \ {i} : pending' = [pending EXCEPT ![j] = pending[j] + 1]
    BY <1>3, Zenon DEF SendMsg
  <2>2. active[i] /\ active' = active BY <1>3, Zenon DEF SendMsg
  <2>3. ~terminationDetected /\ ~terminationDetected'
    BY <1>1, <2>2, Zenon DEF TD!terminated, TD!Node, Node
  <2>4. terminationDetected' = terminationDetected BY <2>3, BoolFacts, Zenon
  <2>5. TD!SendMsg(i, j) BY <2>1, <2>2, <2>4, Zenon DEF TD!SendMsg
  <2>. QED BY <2>5, Zenon DEF TD!Next, TD!Node, Node
<1>4. ASSUME NEW i \in Node, RecvMsg(i) PROVE [TD!Next]_TD!vars
  <2>1. /\ pending[i] > 0
        /\ pending' = [pending EXCEPT ![i] = pending[i] - 1]
        /\ active' = [active EXCEPT ![i] = TRUE]
    BY <1>4, Zenon DEF RecvMsg
  <2>2. ~terminationDetected BY <1>1, <2>1, SMTT("r3") DEF TD!terminated, TD!Node, Node
  <2>3. ~terminationDetected'
    <3>1. active'[i] BY <1>1, <2>1, Zenon DEF TypeOKInv
    <3>. QED BY <1>1, <3>1, Zenon DEF TD!terminated, TD!Node, Node
  <2>4. TD!RcvMsg(i) BY <2>1, <2>2, <2>3, BoolFacts, SMTT("r5") DEF TD!RcvMsg
  <2>. QED BY <2>4, Zenon DEF TD!Next, TD!Node, Node
<1>5. ASSUME NEW i \in Node, Deactivate(i) PROVE [TD!Next]_TD!vars
  <2>1. /\ active[i]
        /\ active' = [active EXCEPT ![i] = FALSE]
        /\ pending' = pending
    BY <1>5, Zenon DEF Deactivate
  <2>2. ~terminationDetected BY <1>1, <2>1, Zenon DEF TD!terminated, TD!Node, Node
  <2>3. terminationDetected' \in {terminationDetected, TD!terminated'}
    BY <1>1, <2>2, BoolFacts, Zenon
  <2>4. TD!Terminate(i) BY <2>1, <2>3, Zenon DEF TD!Terminate
  <2>. QED BY <2>4, Zenon DEF TD!Next, TD!Node, Node
<1>6. CASE UNCHANGED vars
  BY <1>6, Zenon DEF vars, TD!vars, terminationDetected
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, Zenon DEF Next, Environment
(***************************************************************************)
(* Liveness: once all nodes are terminated, termination is detected.       *)
(* Mu is a measure that decreases with every System step.                  *)
(***************************************************************************)
AllTerm == \A i \in Node : ~ active[i] /\ pending[i] = 0

PhaseZero == /\ token.color = "white"
             /\ TokP1
             /\ \A i \in NodeRange(0, token.pos) : color[i] = "white"

PhaseOne == /\ TokP1
            /\ \A i \in NodeRange(token.pos + 1, N - 1) : color[i] = "white"

Mu == IF PhaseZero THEN token.pos
      ELSE IF PhaseOne THEN N + token.pos
      ELSE 2 * N + token.pos

LSpec == []IndInv /\ [][Next]_vars /\ WF_vars(System)

LiveR(n) == LSpec => ((AllTerm /\ Mu < n) ~> terminationDetected)

LEMMA MuType == TypeOKInv => Mu \in 0 .. (3 * N - 1)
  BY NAssumption, SMTT("r5") DEF TypeOKInv, Mu, Node

LEMMA SumSingle ==
  ASSUME NEW f, NEW i \in Node, f[i] \in Int
  PROVE  Sum(f, {i}) = f[i]
<1>1. Sum(f, {} \cup {i}) = f[i] + Sum(f, {})
  <2>1. \A j \in {} \cup {i} : f[j] \in Int BY Zenon
  <2>2. {} \in SUBSET Node /\ i \in Node \ {} BY Zenon
  <2>. QED BY <2>1, <2>2, SumAddIdx, Zenon
<1>2. {} \cup {i} = {i} BY Zenon
<1>. QED BY <1>1, <1>2, SumEmpty, SMTT("r3")

LEMMA SumNode0 ==
  ASSUME TypeOKInv
  PROVE  /\ Sum(counter, Node) = counter[0] + Sum(counter, NodeRange(1, N - 1))
         /\ Sum(counter, NodeRange(1, N - 1)) \in Int
         /\ counter[0] \in Int
<1>1. /\ 0 \in Node
      /\ Node = NodeRange(1, N - 1) \cup {0}
      /\ 0 \notin NodeRange(1, N - 1)
  BY RangeZero, Zenon
<1>2. \A j \in NodeRange(1, N - 1) \cup {0} : counter[j] \in Int BY <1>1, Zenon DEF TypeOKInv
<1>3. NodeRange(1, N - 1) \in SUBSET Node BY RangeSub, Zenon
<1>4. 0 \in Node \ NodeRange(1, N - 1) BY <1>1, Zenon
<1>5. Sum(counter, NodeRange(1, N - 1) \cup {0}) = counter[0] + Sum(counter, NodeRange(1, N - 1))
  BY <1>2, <1>3, <1>4, SumAddIdx, Zenon
<1>6. \A j \in NodeRange(1, N - 1) : counter[j] \in Int BY <1>2, Zenon
<1>7. Sum(counter, NodeRange(1, N - 1)) \in Int BY <1>3, <1>6, SumInt, Zenon
<1>. QED BY <1>1, <1>5, <1>7, Zenon DEF TypeOKInv

LEMMA AllTermB == ASSUME TypeOKInv, AllTerm PROVE B = 0
<1>1. pending \in [Node -> Nat] /\ \A j \in Node : pending[j] = 0 BY Zenon DEF TypeOKInv, AllTerm
<1>. QED BY <1>1, SumZero, Zenon DEF B

LEMMA Pos0Sum ==
  ASSUME IndInv, AllTerm, token.pos = 0, TokP1
  PROVE  token.q + counter[0] = 0
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. NodeRange(token.pos + 1, N - 1) = NodeRange(1, N - 1) BY SMTT("r3")
<1>3. token.q = Sum(counter, NodeRange(1, N - 1)) BY <1>2, Zenon DEF TokP1
<1>4. B = 0 BY <1>1, AllTermB, Zenon
<1>5. B = Sum(counter, Node) BY Zenon DEF IndInv, SafeInv
<1>6. /\ Sum(counter, Node) = counter[0] + Sum(counter, NodeRange(1, N - 1))
      /\ Sum(counter, NodeRange(1, N - 1)) \in Int
      /\ counter[0] \in Int
  BY <1>1, SumNode0, Zenon
<1>. QED BY <1>3, <1>4, <1>5, <1>6, SMTT("r5")

LEMMA PhaseZeroDetect ==
  ASSUME IndInv, AllTerm, PhaseZero, token.pos = 0
  PROVE  terminationDetected
<1>1. token.q + counter[0] = 0 BY Pos0Sum, Zenon DEF PhaseZero
<1>2. 0 \in Node /\ NodeRange(0, 0) = {0} BY RangeZero, Zenon
<1>3. color[0] = "white" BY <1>2, Zenon DEF PhaseZero
<1>4. ~active[0] BY <1>2, Zenon DEF AllTerm
<1>. QED BY <1>1, <1>3, <1>4, Zenon DEF terminationDetected, PhaseZero

LEMMA EnvDisabled == ASSUME AllTerm, Environment PROVE FALSE
  BY SMTT("r5") DEF AllTerm, Environment, SendMsg, RecvMsg, Deactivate

LEMMA InitiateProbeP1 == InitiateProbe => TokP1'
<1>. SUFFICES ASSUME InitiateProbe PROVE TokP1' BY Zenon
<1>1. token'.pos = N - 1 /\ token'.q = 0 BY Zenon DEF InitiateProbe
<1>2. NodeRange(token'.pos + 1, N - 1) = {} BY <1>1, RangeEmpty, NAssumption, SMTT("r3")
<1>. QED BY <1>1, <1>2, SumEmpty, Zenon DEF TokP1

LEMMA SysStepPass ==
  ASSUME IndInv, AllTerm, NEW i \in Node \ {0}, PassToken(i)
  PROVE  AllTerm' /\ Mu' < Mu
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ token.pos = i /\ ~active[i]
      /\ token' = [pos |-> i - 1, q |-> token.q + counter[i],
                   color |-> IF color[i] = "black" THEN "black" ELSE token.color]
      /\ color' = [color EXCEPT ![i] = "white"]
      /\ active' = active /\ counter' = counter /\ pending' = pending
  BY Zenon DEF PassToken
<1>3. /\ NodeRange(i, N - 1) = NodeRange(i + 1, N - 1) \cup {i}
      /\ NodeRange(0, i) = NodeRange(0, i - 1) \cup {i}
      /\ i \notin NodeRange(0, i - 1)
      /\ i - 1 \in Node
  BY RangeStep, Zenon
<1>4. AllTerm' BY <1>2, Zenon DEF AllTerm
<1>5. TokP1 => TokP1' BY <1>1, PassTokenP1, Zenon
<1>6. /\ NodeRange(token'.pos + 1, N - 1) = NodeRange(i, N - 1)
      /\ NodeRange(0, token'.pos) = NodeRange(0, i - 1)
  BY <1>2, SMTT("r3") DEF Node
<1>7. PhaseZero => PhaseZero'
  <2>. SUFFICES ASSUME PhaseZero PROVE PhaseZero' BY Zenon
  <2>1. color[i] = "white" BY <1>2, <1>3, Zenon DEF PhaseZero
  <2>2. token'.color = "white" BY <1>2, <2>1, Zenon DEF PhaseZero
  <2>3. \A j \in NodeRange(0, i - 1) : color'[j] = "white"
    BY <1>1, <1>2, <1>3, RangeSub, Zenon DEF PhaseZero, TypeOKInv
  <2>. QED BY <1>5, <1>6, <2>2, <2>3, Zenon DEF PhaseZero
<1>8. PhaseOne => PhaseOne'
  <2>. SUFFICES ASSUME PhaseOne PROVE PhaseOne' BY Zenon
  <2>1. \A j \in NodeRange(i, N - 1) : color'[j] = "white"
    BY <1>1, <1>2, <1>3, RangeSub, Zenon DEF PhaseOne, TypeOKInv
  <2>. QED BY <1>5, <1>6, <2>1, Zenon DEF PhaseOne
<1>9. token.pos \in Node /\ token'.pos = token.pos - 1 BY <1>1, <1>2, Zenon DEF TypeOKInv
<1>. QED BY <1>4, <1>7, <1>8, <1>9, NAssumption, SMTT("r5") DEF Mu, Node

LEMMA SysStepInit ==
  ASSUME IndInv, AllTerm, ~terminationDetected, InitiateProbe
  PROVE  AllTerm' /\ Mu' < Mu
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. /\ token.pos = 0
      /\ token' = [pos |-> N - 1, q |-> 0, color |-> "white"]
      /\ color' = [color EXCEPT ![0] = "white"]
      /\ active' = active /\ counter' = counter /\ pending' = pending
  BY Zenon DEF InitiateProbe
<1>3. AllTerm' BY <1>2, Zenon DEF AllTerm
<1>4. ~PhaseZero BY <1>2, PhaseZeroDetect, Zenon
<1>5. TokP1' BY InitiateProbeP1, Zenon
<1>6. NodeRange(token'.pos + 1, N - 1) = {} BY <1>2, RangeEmpty, NAssumption, SMTT("r3")
<1>7. PhaseOne' BY <1>5, <1>6, Zenon DEF PhaseOne
<1>8. PhaseOne => PhaseZero'
  <2>. SUFFICES ASSUME PhaseOne PROVE PhaseZero' BY Zenon
  <2>1. NodeRange(token.pos + 1, N - 1) = NodeRange(1, N - 1) BY <1>2, SMTT("r3")
  <2>2. NodeRange(0, token'.pos) = Node BY <1>2, NAssumption, SMTT("r3") DEF NodeRange, Node
  <2>3. \A j \in Node : color'[j] = "white"
    <3>. SUFFICES ASSUME NEW j \in Node PROVE color'[j] = "white" BY Zenon
    <3>1. CASE j = 0 BY <1>1, <1>2, <3>1, Zenon DEF TypeOKInv
    <3>2. CASE j # 0
      <4>1. j \in NodeRange(1, N - 1) BY <3>2, SMTT("r3") DEF NodeRange, Node
      <4>2. color[j] = "white" BY <2>1, <4>1, Zenon DEF PhaseOne
      <4>. QED BY <1>1, <1>2, <3>2, <4>2, Zenon DEF TypeOKInv
    <3>. QED BY <3>1, <3>2, Zenon
  <2>. QED BY <1>2, <1>5, <2>2, <2>3, Zenon DEF PhaseZero
<1>. QED BY <1>2, <1>3, <1>4, <1>7, <1>8, NAssumption, SMTT("r5") DEF Mu

LEMMA SysStep ==
  ASSUME IndInv, AllTerm, ~terminationDetected, System
  PROVE  AllTerm' /\ Mu' < Mu
  BY SysStepPass, SysStepInit, Zenon DEF System

LEMMA UnchangedLive ==
  ASSUME UNCHANGED vars
  PROVE  /\ AllTerm' <=> AllTerm
         /\ terminationDetected' <=> terminationDetected
         /\ Mu' = Mu
  BY Zenon DEF vars, AllTerm, terminationDetected, Mu, PhaseZero, PhaseOne, TokP1

LEMMA EnabledPass ==
  ASSUME TypeOKInv, token.pos # 0, ~active[token.pos]
  PROVE  ENABLED <<System>>_vars
  BY ExpandENABLED, SMTT("r10") DEF System, PassToken, InitiateProbe, vars, TypeOKInv, Node

LEMMA EnabledInit ==
  ASSUME token.pos = 0,
         token.color = "black" \/ color[0] = "black" \/ counter[0] + token.q > 0,
         [pos |-> N - 1, q |-> 0, color |-> "white"] # token \/ [color EXCEPT ![0] = "white"] # color
  PROVE  ENABLED <<InitiateProbe>>_vars
  BY ExpandENABLED, SMTT("r10") DEF InitiateProbe, vars

LEMMA EnabledMono == ENABLED <<InitiateProbe>>_vars => ENABLED <<System>>_vars
  BY ExpandENABLED, Zenon DEF System, InitiateProbe, PassToken, vars

LEMMA SysEnabled ==
  ASSUME IndInv, AllTerm, ~terminationDetected
  PROVE  ENABLED <<System>>_vars
<1>1. TypeOKInv BY Zenon DEF IndInv
<1>2. CASE token.pos # 0
  <2>1. ~active[token.pos] BY <1>1, Zenon DEF AllTerm, TypeOKInv
  <2>. QED BY <1>1, <1>2, <2>1, EnabledPass, Zenon
<1>3. CASE token.pos = 0
  <2>1. ~active[0] /\ 0 \in Node /\ NodeRange(0, 0) = {0} BY RangeZero, Zenon DEF AllTerm
  <2>2. token.color = "black" \/ color[0] = "black" \/ counter[0] + token.q > 0
    <3>. SUFFICES ASSUME token.color # "black", color[0] # "black"
                  PROVE  counter[0] + token.q > 0
      BY Zenon
    <3>1. token.color = "white" /\ color[0] = "white" BY <1>1, <2>1, Zenon DEF TypeOKInv, Color
    <3>2. token.q + counter[0] # 0 BY <1>3, <2>1, <3>1, Zenon DEF terminationDetected
    <3>3. ~TokP4 BY <3>1, Zenon DEF TokP4
    <3>4. ~TokP3 BY <1>3, <2>1, <3>1, Zenon DEF TokP3
    <3>5. ~TokP1 BY <1>3, <3>2, Pos0Sum, Zenon
    <3>6. TokP2 BY <3>3, <3>4, <3>5, Zenon DEF IndInv, SafeInv
    <3>7. Sum(counter, NodeRange(0, token.pos)) = counter[0]
      <4>1. counter[0] \in Int BY <1>1, <2>1, Zenon DEF TypeOKInv
      <4>2. Sum(counter, {0}) = counter[0] BY <2>1, <4>1, SumSingle, Zenon
      <4>. QED BY <1>3, <2>1, <4>2, Zenon
    <3>8. counter[0] \in Int /\ token.q \in Int BY <1>1, <2>1, Zenon DEF TypeOKInv
    <3>. QED BY <3>6, <3>7, <3>8, SMTT("r3") DEF TokP2
  <2>3. [pos |-> N - 1, q |-> 0, color |-> "white"] # token \/ [color EXCEPT ![0] = "white"] # color
    <3>. SUFFICES ASSUME token = [pos |-> N - 1, q |-> 0, color |-> "white"],
                         color = [color EXCEPT ![0] = "white"]
                  PROVE  FALSE
      BY Zenon
    <3>1. N = 1 /\ token.q = 0 /\ token.color = "white" BY <1>3, NAssumption, SMTT("r3")
    <3>2. color[0] = "white" BY <1>1, <2>1, Zenon DEF TypeOKInv
    <3>3. counter[0] \in Int BY <1>1, <2>1, Zenon DEF TypeOKInv
    <3>4. counter[0] > 0 BY <2>2, <3>1, <3>2, <3>3, SMTT("r3")
    <3>5. NodeRange(1, N - 1) = {} BY <3>1, SMTT("r3") DEF NodeRange, Node
    <3>6. Sum(counter, Node) = counter[0] + Sum(counter, NodeRange(1, N - 1)) BY <1>1, SumNode0, Zenon
    <3>7. Sum(counter, Node) = counter[0] BY <3>3, <3>5, <3>6, SumEmpty, SMTT("r3")
    <3>8. B = 0 /\ B = Sum(counter, Node) BY <1>1, AllTermB, Zenon DEF IndInv, SafeInv
    <3>. QED BY <3>4, <3>7, <3>8, SMTT("r3")
  <2>4. ENABLED <<InitiateProbe>>_vars BY <1>3, <2>2, <2>3, EnabledInit, Zenon
  <2>. QED BY <2>4, EnabledMono, Zenon
<1>. QED BY <1>2, <1>3, Zenon

LEMMA LiveInd == \A n \in Nat : LiveR(n)
<1>1. LiveR(0)
  <2>1. IndInv => ~(AllTerm /\ Mu < 0)
    <3>. SUFFICES ASSUME IndInv PROVE ~(Mu < 0) BY Zenon
    <3>1. Mu \in 0 .. (3 * N - 1) BY MuType, Zenon DEF IndInv
    <3>. QED BY <3>1, SMTT("r3")
  <2>. QED BY <2>1, PTL DEF LiveR, LSpec
<1>2. ASSUME NEW n \in Nat PROVE LiveR(n) => LiveR(n + 1)
  <2>. DEFINE P == AllTerm /\ ~terminationDetected /\ Mu = n
              Q == terminationDetected \/ (AllTerm /\ Mu < n)
  <2>1. IndInv /\ P /\ [Next]_vars => P' \/ Q'
    <3>. SUFFICES ASSUME IndInv, P, [Next]_vars PROVE P' \/ Q' BY Zenon
    <3>1. CASE System
      <4>1. AllTerm' /\ Mu' < Mu BY <3>1, SysStep, Zenon
      <4>. QED BY <4>1, Zenon
    <3>2. CASE Environment BY <3>2, EnvDisabled, Zenon
    <3>3. CASE UNCHANGED vars BY <3>3, UnchangedLive, Zenon
    <3>. QED BY <3>1, <3>2, <3>3, Zenon DEF Next
  <2>2. IndInv /\ P /\ <<System>>_vars => Q'
    BY SysStep, Zenon
  <2>3. IndInv /\ P => ENABLED <<System>>_vars
    BY SysEnabled, Zenon
  <2>4. LSpec => (P ~> Q) BY <2>1, <2>2, <2>3, PTL DEF LSpec
  <2>5. IndInv => ((AllTerm /\ Mu < n + 1) => (P \/ Q))
    <3>. SUFFICES ASSUME IndInv, AllTerm, Mu < n + 1 PROVE P \/ Q BY Zenon
    <3>1. Mu \in 0 .. (3 * N - 1) BY MuType, Zenon DEF IndInv
    <3>. QED BY <3>1, SMTT("r3")
  <2>. QED BY <2>4, <2>5, PTL DEF LiveR, LSpec
<1>3. \A n \in Nat : LiveR(n) => LiveR(n + 1) BY <1>2, Zenon
<1>. QED BY <1>1, <1>3, NatInduction, Isa

LEMMA LiveTerm == Spec => (AllTerm ~> terminationDetected)
<1>1. 3 * N \in Nat BY NAssumption, SMTT("r3")
<1>2. LiveR(3 * N) BY <1>1, LiveInd, Zenon
<1>3. IndInv => (AllTerm => AllTerm /\ Mu < 3 * N)
  <2>. SUFFICES ASSUME IndInv, AllTerm PROVE Mu < 3 * N BY Zenon
  <2>1. Mu \in 0 .. (3 * N - 1) BY MuType, Zenon DEF IndInv
  <2>. QED BY <2>1, NAssumption, SMTT("r3")
<1>4. Spec => LSpec BY SpecIndInv, PTL DEF Spec, LSpec
<1>. QED BY <1>2, <1>3, <1>4, SpecIndInv, PTL DEF LiveR

LEMMA EnabledDT == ENABLED <<TD!DetectTermination>>_TD!vars => TD!terminated /\ ~terminationDetected
  BY ExpandENABLED, SMTT("r5") DEF TD!DetectTermination, TD!vars, terminationDetected

LEMMA LiveWF == Spec => WF_TD!vars(TD!DetectTermination)
<1>1. TD!terminated => AllTerm BY Zenon DEF TD!terminated, TD!Node, Node, AllTerm
<1>. QED BY EnabledDT, LiveTerm, <1>1, PTL
\* END AGENT HELPERS

THEOREM Refinement == Spec => TD!Spec
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/EWD998_proof_Refinement.tla
BY RefInit, RefNext, LiveWF, SpecRefInv, PTL DEF Spec, TD!Spec
\* END AGENT PROOF tlaplus_examples_ewd998/EWD998_proof_Refinement.tla

THEOREM TerminationDetectionInv == Spec => []TerminationDetection
\* BEGIN AGENT PROOF tlaplus_examples_ewd998/EWD998_proof_TerminationDetectionInv.tla
BY InvSafety, SpecIndInv, PTL
\* END AGENT PROOF tlaplus_examples_ewd998/EWD998_proof_TerminationDetectionInv.tla
====
