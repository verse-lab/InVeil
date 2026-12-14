---- MODULE ReachableProofs ----
EXTENDS ReachableProofsDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Inductive invariant.  RchIndInv is inductive and, by RchClosedReach     *)
(* below, implies the partial-correctness property: when pc = "Done" we    *)
(* have vroot = {}, so marked is closed under Succ and therefore           *)
(* Reachable = ReachableFrom(marked) = marked.                             *)
(***************************************************************************)
RchTypeOK == /\ marked \in SUBSET Nodes
             /\ vroot \in SUBSET Nodes
             /\ pc \in {"a", "Done"}
             /\ (pc = "Done") => (vroot = {})

RchClosed == \A x \in marked : Succ[x] \subseteq (marked \cup vroot)

RchInv == Reachable = ReachableFrom(marked \cup vroot)

RchIndInv == RchTypeOK /\ RchClosed /\ RchInv

(***************************************************************************)
(* Every node is reachable from itself (via the one-element path).         *)
(***************************************************************************)
LEMMA RchSingletonPath ==
  ASSUME NEW n \in Nodes
  PROVE  ExistsPath(n, n)
<1>1. <<n>> \in Seq(Nodes) /\ Len(<<n>>) = 1 /\ <<n>>[1] = n
  BY SMTT("r5")
<1>2. IsPathFromTo(<<n>>, n, n)
  BY <1>1, SMTT("r5") DEF IsPathFromTo
<1>. QED
  BY <1>1, <1>2, SMTT("r5") DEF ExistsPath

(***************************************************************************)
(* A path can be extended at its front by an edge v -> m.                  *)
(***************************************************************************)
LEMMA RchPrependPath ==
  ASSUME NEW v \in Nodes, NEW m \in Succ[v], NEW n, ExistsPath(m, n)
  PROVE  ExistsPath(v, n)
<1>1. PICK p \in Seq(Nodes) : IsPathFromTo(p, m, n)
  BY SMTT("r5") DEF ExistsPath
<1>. DEFINE q == [i \in 1..(Len(p)+1) |-> IF i = 1 THEN v ELSE p[i-1]]
<1>2. Len(p) \in Nat /\ Len(p) > 0 /\ p \in [1..Len(p) -> Nodes]
  BY <1>1, SMTT("r5") DEF IsPathFromTo
<1>3. q \in Seq(Nodes) /\ Len(q) = Len(p) + 1
  BY <1>2, SMTT("r10")
<1>4. q[1] = v /\ q[Len(q)] = n
  BY <1>1, <1>2, <1>3, SMTT("r10") DEF IsPathFromTo
<1>5. \A i \in 1..(Len(q)-1) : q[i+1] \in Succ[q[i]]
  <2>1. SUFFICES ASSUME NEW i \in 1..(Len(q)-1)
                 PROVE  q[i+1] \in Succ[q[i]]
    BY SMTT("r5")
  <2>2. CASE i = 1
    BY <1>1, <1>2, <1>3, <2>2, SMTT("r10") DEF IsPathFromTo
  <2>3. CASE i # 1
    <3>1. i - 1 \in 1..(Len(p)-1)
      BY <1>2, <1>3, <2>3, SMTT("r5")
    <3>2. p[(i-1)+1] \in Succ[p[i-1]]
      BY <1>1, <3>1, SMTT("r5") DEF IsPathFromTo
    <3>. QED
      BY <1>2, <1>3, <2>3, <3>2, SMTT("r10")
  <2>. QED
    BY <2>2, <2>3, SMTT("r5")
<1>. QED
  BY <1>3, <1>4, <1>5, SMTT("r10") DEF ExistsPath, IsPathFromTo

(***************************************************************************)
(* A path that starts in a set S closed under Succ stays inside S.         *)
(***************************************************************************)
LEMMA RchClosedPath ==
  ASSUME NEW S, \A x \in S : Succ[x] \subseteq S,
         NEW p \in Seq(Nodes), Len(p) > 0, p[1] \in S,
         \A i \in 1..(Len(p)-1) : p[i+1] \in Succ[p[i]]
  PROVE  p[Len(p)] \in S
<1>0. Len(p) \in Nat
  BY SMTT("r5")
<1>. DEFINE P(k) == (k + 1 <= Len(p)) => p[k+1] \in S
<1>1. P(0)
  BY SMTT("r5")
<1>2. ASSUME NEW k \in Nat, P(k)
      PROVE  P(k+1)
  <2>. SUFFICES ASSUME k + 2 <= Len(p)
                PROVE  p[k+2] \in S
    BY SMTT("r5")
  <2>1. p[k+1] \in S
    BY <1>0, <1>2, SMTT("r5")
  <2>2. k+1 \in 1..(Len(p)-1)
    BY <1>0, SMTT("r5")
  <2>3. p[k+2] \in Succ[p[k+1]]
    BY <2>2, SMTT("r5")
  <2>. QED
    BY <2>1, <2>3, SMTT("r5")
<1>3. \A k \in Nat : P(k)
  <2>. HIDE DEF P
  <2>. QED
    BY <1>1, <1>2, NatInduction, Isa
<1>4. Len(p) - 1 \in Nat
  BY <1>0, SMTT("r5")
<1>. QED
  BY <1>3, <1>4, <1>0, SMTT("r5")

(***************************************************************************)
(* A set of nodes closed under Succ is exactly the set reachable from it.  *)
(***************************************************************************)
LEMMA RchClosedReach ==
  ASSUME NEW S \in SUBSET Nodes, \A x \in S : Succ[x] \subseteq S
  PROVE  ReachableFrom(S) = S
<1>1. ASSUME NEW n \in ReachableFrom(S)
      PROVE  n \in S
  <2>1. PICK m \in S : ExistsPath(m, n)
    BY SMTT("r5") DEF ReachableFrom
  <2>2. PICK p \in Seq(Nodes) : IsPathFromTo(p, m, n)
    BY <2>1, SMTT("r5") DEF ExistsPath
  <2>. QED
    BY <2>2, RchClosedPath, SMTT("r10") DEF IsPathFromTo
<1>2. ASSUME NEW n \in S
      PROVE  n \in ReachableFrom(S)
  BY RchSingletonPath, SMTT("r5") DEF ReachableFrom
<1>. QED
  BY <1>1, <1>2, Zenon

(***************************************************************************)
(* Adding the successors of a member v of S does not change the set of     *)
(* nodes reachable from S.                                                 *)
(***************************************************************************)
LEMMA RchAddSucc ==
  ASSUME NEW S \in SUBSET Nodes, NEW v \in S
  PROVE  ReachableFrom(S \cup Succ[v]) = ReachableFrom(S)
<1>1. ASSUME NEW n \in ReachableFrom(S \cup Succ[v])
      PROVE  n \in ReachableFrom(S)
  <2>1. n \in Nodes
    BY SMTT("r5") DEF ReachableFrom
  <2>2. PICK m \in S \cup Succ[v] : ExistsPath(m, n)
    BY SMTT("r5") DEF ReachableFrom
  <2>3. CASE m \in S
    BY <2>1, <2>2, <2>3, SMTT("r5") DEF ReachableFrom
  <2>4. CASE m \in Succ[v]
    <3>1. ExistsPath(v, n)
      BY <2>2, <2>4, RchPrependPath, SMTT("r5")
    <3>. QED
      BY <3>1, <2>1, SMTT("r5") DEF ReachableFrom
  <2>. QED
    BY <2>3, <2>4, SMTT("r5")
<1>2. ReachableFrom(S) \subseteq ReachableFrom(S \cup Succ[v])
  BY SMTT("r5") DEF ReachableFrom
<1>. QED
  BY <1>1, <1>2, Zenon
\* END AGENT HELPERS

THEOREM Spec => []((pc = "Done") => (marked = Reachable))
\* BEGIN AGENT PROOF tlaplus_examples_MisraReachability/ReachableProofs_line197.tla
<1>1. Init => RchIndInv
  <2>. SUFFICES ASSUME Init
                PROVE  RchIndInv
    BY SMTT("r5")
  <2>1. RchTypeOK
    BY RootAssump, SMTT("r5") DEF Init, RchTypeOK
  <2>2. RchClosed
    BY SMTT("r5") DEF Init, RchClosed
  <2>3. marked \cup vroot = {Root}
    BY SMTT("r5") DEF Init
  <2>4. RchInv
    BY <2>3, SMTT("r5") DEF RchInv, Reachable
  <2>. QED
    BY <2>1, <2>2, <2>4, SMTT("r5") DEF RchIndInv
<1>2. RchIndInv /\ [Next]_vars => RchIndInv'
  <2>. SUFFICES ASSUME RchIndInv, [Next]_vars
                PROVE  RchIndInv'
    BY SMTT("r5")
  <2>. USE DEF RchIndInv, RchTypeOK, RchClosed, RchInv
  <2>1. CASE a
    <3>1. CASE vroot # {}
      <4>1. pc' = "a"
        BY <2>1, <3>1, SMTT("r5") DEF a
      <4>2. PICK v \in vroot : IF v \notin marked
                                THEN /\ marked' = (marked \cup {v})
                                     /\ vroot' = (vroot \cup Succ[v])
                                ELSE /\ vroot' = vroot \ {v}
                                     /\ UNCHANGED marked
        BY <2>1, <3>1, SMTT("r5") DEF a
      <4>3. CASE v \notin marked
        <5>1. marked' = marked \cup {v} /\ vroot' = vroot \cup Succ[v]
          BY <4>2, <4>3, SMTT("r5")
        <5>2. Succ[v] \subseteq Nodes
          BY SuccAssump, SMTT("r5")
        <5>3. RchTypeOK'
          BY <4>1, <5>1, <5>2, SMTT("r10")
        <5>4. RchClosed'
          BY <5>1, SMTT("r10")
        <5>5. marked' \cup vroot' = (marked \cup vroot) \cup Succ[v]
          BY <5>1, SMTT("r10")
        <5>6. ReachableFrom((marked \cup vroot) \cup Succ[v])
                = ReachableFrom(marked \cup vroot)
          BY RchAddSucc, SMTT("r10")
        <5>7. RchInv'
          BY <5>5, <5>6, SMTT("r10")
        <5>. QED
          BY <5>3, <5>4, <5>7, SMTT("r5")
      <4>4. CASE v \in marked
        <5>1. marked' = marked /\ vroot' = vroot \ {v}
          BY <4>2, <4>4, SMTT("r5")
        <5>2. marked' \cup vroot' = marked \cup vroot
          BY <5>1, <4>4, SMTT("r10")
        <5>. QED
          BY <4>1, <5>1, <5>2, SMTT("r10")
      <4>. QED
        BY <4>3, <4>4, SMTT("r5")
    <3>2. CASE vroot = {}
      <4>1. pc' = "Done" /\ marked' = marked /\ vroot' = vroot
        BY <2>1, <3>2, SMTT("r5") DEF a
      <4>. QED
        BY <4>1, <3>2, SMTT("r10")
    <3>. QED
      BY <3>1, <3>2, SMTT("r5")
  <2>2. CASE Terminating
    BY <2>2, SMTT("r10") DEF Terminating, vars
  <2>3. CASE UNCHANGED vars
    BY <2>3, SMTT("r10") DEF vars
  <2>. QED
    BY <2>1, <2>2, <2>3, SMTT("r5") DEF Next
<1>3. RchIndInv => ((pc = "Done") => (marked = Reachable))
  <2>. SUFFICES ASSUME RchIndInv, pc = "Done"
                PROVE  marked = Reachable
    BY SMTT("r5")
  <2>1. vroot = {}
    BY SMTT("r5") DEF RchIndInv, RchTypeOK
  <2>2. \A x \in marked : Succ[x] \subseteq marked
    BY <2>1, SMTT("r5") DEF RchIndInv, RchClosed
  <2>3. ReachableFrom(marked) = marked
    BY <2>2, RchClosedReach, SMTT("r5") DEF RchIndInv, RchTypeOK
  <2>. QED
    BY <2>1, <2>3, SMTT("r10") DEF RchIndInv, RchInv
<1>. QED
  BY <1>1, <1>2, <1>3, PTL DEF Spec
\* END AGENT PROOF tlaplus_examples_MisraReachability/ReachableProofs_line197.tla
====
