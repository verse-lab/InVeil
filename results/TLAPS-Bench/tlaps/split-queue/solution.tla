---- MODULE ivy_examples_split_queue_2_new ----
EXTENDS ivy_examples_split_queue_2_newDefs

\* BEGIN AGENT HELPERS
LOCAL SQNI == INSTANCE NaturalsInduction

(***************************************************************************)
(* Inductive invariant: typing, plus firstq is the least begun-but-undone  *)
(* index whenever such an index exists.                                    *)
(***************************************************************************)
SQInv ==
  /\ begun \in [Nat -> BOOLEAN]
  /\ done \in [Nat -> BOOLEAN]
  /\ queue \in [Nat -> BOOLEAN]
  /\ firstq \in Nat
  /\ HasUndoneFrom(begun, done) => FirstUndoneFrom(firstq, begun, done)

(***************************************************************************)
(* Predicates for the liveness argument about a fixed index x.  The        *)
(* measure is x - firstq: SQB(x, k) says it is below k, SQE(x, k) says it  *)
(* equals k.  SQE1/SQE2 split on the kind of the first undone message,     *)
(* which determines whether Recv1 or Recv2 is enabled.                     *)
(***************************************************************************)
SQB(x, k) == begun[x] /\ ~done[x] /\ firstq + k > x
SQE(x, k) == begun[x] /\ ~done[x] /\ firstq + k = x
SQE1(x, k) == SQE(x, k) /\ queue[firstq]
SQE2(x, k) == SQE(x, k) /\ ~queue[firstq]
SQT(x, k) == Spec => (SQB(x, k) ~> done[x])

LEMMA SQInitInv == Init => SQInv
  BY SMTT("r10") DEF Init, SQInv, HasUndoneFrom

LEMMA SQNextInv == SQInv /\ [Next]_vars => SQInv'
  <1>. SUFFICES ASSUME SQInv, [Next]_vars PROVE SQInv'
    BY Zenon
  <1>1. CASE \E lt \in Nat, kind \in BOOLEAN : Send(lt, kind)
    <2>. PICK lt \in Nat, kind \in BOOLEAN : Send(lt, kind) BY <1>1, Zenon
    <2>. QED BY SMTT("r30") DEF SQInv, Send, UpdateFirstq, FirstUndoneFrom
  <1>2. CASE Recv1
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>2, Zenon DEF Recv1
    <2>. QED BY SMTT("r30") DEF SQInv, UpdateFirstq, FirstUndoneFrom
  <1>3. CASE Recv2
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ ~queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>3, Zenon DEF Recv2
    <2>. QED BY SMTT("r30") DEF SQInv, UpdateFirstq, FirstUndoneFrom
  <1>4. CASE UNCHANGED vars
    BY <1>4, SMTT("r10") DEF SQInv, vars
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, Zenon DEF Next

LEMMA SQSpecInv == Spec => []SQInv
  BY SQInitInv, SQNextInv, PTL DEF Spec, SafetySpec

LEMMA SQFirstUnique ==
  ASSUME NEW m1, NEW m2, NEW b, NEW d,
         FirstUndoneFrom(m1, b, d), FirstUndoneFrom(m2, b, d)
  PROVE  m1 = m2
  BY SMTT("r10") DEF FirstUndoneFrom

(***************************************************************************)
(* A Send step preserves SQE(x, k), firstq, and the kind of the first      *)
(* undone message (the new index lies above every begun index).            *)
(***************************************************************************)
LEMMA SQSendKeeps ==
  ASSUME NEW x \in Nat, NEW k \in Nat, NEW lt \in Nat, NEW kind \in BOOLEAN,
         SQInv, SQE(x, k), Send(lt, kind)
  PROVE  /\ SQE(x, k)'
         /\ firstq' = firstq
         /\ queue'[firstq'] = queue[firstq]
  <1>1. FirstUndoneFrom(firstq, begun, done)
    BY SMTT("r10") DEF SQInv, SQE, HasUndoneFrom
  <1>2. x < lt BY SMTT("r10") DEF Send, SQE
  <1>3. HasUndoneFrom(begun', done')
    BY <1>2, SMTT("r10") DEF Send, SQE, HasUndoneFrom, SQInv
  <1>4. FirstUndoneFrom(firstq', begun', done')
    BY <1>3, SMTT("r10") DEF Send, UpdateFirstq
  <1>5. firstq' = firstq
    BY <1>1, <1>2, <1>4, SMTT("r30") DEF Send, FirstUndoneFrom, SQInv
  <1>. QED BY <1>1, <1>2, <1>5, SMTT("r30") DEF Send, SQE, SQInv, FirstUndoneFrom

(***************************************************************************)
(* A receive step (of either kind) removes the first undone index, so      *)
(* either x becomes done or the measure x - firstq strictly decreases.     *)
(***************************************************************************)
LEMMA SQRecvProg ==
  ASSUME NEW x \in Nat, NEW k \in Nat, SQInv, SQE(x, k),
         NEW x0 \in Nat, FirstUndoneFrom(x0, begun, done),
         done' = [done EXCEPT ![x0] = TRUE],
         UpdateFirstq(begun, done'),
         UNCHANGED << begun, queue >>
  PROVE  (done[x] \/ SQB(x, k))'
  <1>1. FirstUndoneFrom(firstq, begun, done)
    BY SMTT("r10") DEF SQInv, SQE, HasUndoneFrom
  <1>2. x0 = firstq BY <1>1, SQFirstUnique, Zenon
  <1>3. CASE x0 = x
    BY <1>3, SMTT("r10") DEF SQInv
  <1>4. CASE x0 # x
    <2>1. HasUndoneFrom(begun', done')
      BY <1>4, SMTT("r10") DEF SQE, HasUndoneFrom, SQInv
    <2>2. FirstUndoneFrom(firstq', begun, done')
      BY <2>1, SMTT("r10") DEF UpdateFirstq
    <2>3. firstq' > firstq
      BY <1>1, <1>2, <2>2, SMTT("r30") DEF FirstUndoneFrom, SQInv
    <2>. QED BY <1>4, <2>3, <2>2, SMTT("r30") DEF SQB, SQE, SQInv, FirstUndoneFrom
  <1>. QED BY <1>3, <1>4, Zenon

LEMMA SQStep1 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE1(x, k) /\ [Next]_vars => SQE1(x, k)' \/ (done[x] \/ SQB(x, k))'
  <1>. SUFFICES ASSUME SQInv, SQE1(x, k), [Next]_vars
                PROVE  SQE1(x, k)' \/ (done[x] \/ SQB(x, k))'
    BY Zenon
  <1>1. CASE \E lt \in Nat, kind \in BOOLEAN : Send(lt, kind)
    <2>. PICK lt \in Nat, kind \in BOOLEAN : Send(lt, kind) BY <1>1, Zenon
    <2>. QED BY SQSendKeeps, SMTT("r10") DEF SQE1
  <1>2. CASE Recv1
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>2, Zenon DEF Recv1
    <2>. QED BY SQRecvProg, Zenon DEF SQE1
  <1>3. CASE Recv2
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ ~queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>3, Zenon DEF Recv2
    <2>. QED BY SQRecvProg, Zenon DEF SQE1
  <1>4. CASE UNCHANGED vars
    BY <1>4, SMTT("r10") DEF SQE1, SQE, vars
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, Zenon DEF Next

LEMMA SQStep2 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE2(x, k) /\ [Next]_vars => SQE2(x, k)' \/ (done[x] \/ SQB(x, k))'
  <1>. SUFFICES ASSUME SQInv, SQE2(x, k), [Next]_vars
                PROVE  SQE2(x, k)' \/ (done[x] \/ SQB(x, k))'
    BY Zenon
  <1>1. CASE \E lt \in Nat, kind \in BOOLEAN : Send(lt, kind)
    <2>. PICK lt \in Nat, kind \in BOOLEAN : Send(lt, kind) BY <1>1, Zenon
    <2>. QED BY SQSendKeeps, SMTT("r10") DEF SQE2
  <1>2. CASE Recv1
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>2, Zenon DEF Recv1
    <2>. QED BY SQRecvProg, Zenon DEF SQE2
  <1>3. CASE Recv2
    <2>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                           /\ ~queue[x0]
                           /\ done' = [done EXCEPT ![x0] = TRUE]
                           /\ UpdateFirstq(begun, done')
                           /\ UNCHANGED << begun, queue >>
      BY <1>3, Zenon DEF Recv2
    <2>. QED BY SQRecvProg, Zenon DEF SQE2
  <1>4. CASE UNCHANGED vars
    BY <1>4, SMTT("r10") DEF SQE2, SQE, vars
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, Zenon DEF Next

LEMMA SQProg1 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE1(x, k) /\ <<Recv1>>_vars => (done[x] \/ SQB(x, k))'
  <1>. SUFFICES ASSUME SQInv, SQE1(x, k), Recv1
                PROVE  (done[x] \/ SQB(x, k))'
    BY Zenon
  <1>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                         /\ queue[x0]
                         /\ done' = [done EXCEPT ![x0] = TRUE]
                         /\ UpdateFirstq(begun, done')
                         /\ UNCHANGED << begun, queue >>
    BY Zenon DEF Recv1
  <1>. QED BY SQRecvProg, Zenon DEF SQE1

LEMMA SQProg2 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE2(x, k) /\ <<Recv2>>_vars => (done[x] \/ SQB(x, k))'
  <1>. SUFFICES ASSUME SQInv, SQE2(x, k), Recv2
                PROVE  (done[x] \/ SQB(x, k))'
    BY Zenon
  <1>. PICK x0 \in Nat : /\ FirstUndoneFrom(x0, begun, done)
                         /\ ~queue[x0]
                         /\ done' = [done EXCEPT ![x0] = TRUE]
                         /\ UpdateFirstq(begun, done')
                         /\ UNCHANGED << begun, queue >>
    BY Zenon DEF Recv2
  <1>. QED BY SQRecvProg, Zenon DEF SQE2

(***************************************************************************)
(* Least-number principle, needed for the firstq' witness of ENABLED.      *)
(***************************************************************************)
LEMMA SQMinExists ==
  ASSUME NEW b, NEW d, HasUndoneFrom(b, d)
  PROVE  \E m : FirstUndoneFrom(m, b, d)
  <1>. PICK n \in Nat : b[n] /\ ~d[n] BY Zenon DEF HasUndoneFrom
  <1>. DEFINE P(i) == b[i] /\ ~d[i]
  <1>0. P(n) BY Zenon DEF P
  <1>. HIDE DEF P
  <1>1. \E m \in Nat : P(m) /\ \A j \in 0 .. m-1 : ~P(j)
    BY <1>0, SQNI!SmallestNatural, Isa
  <1>. PICK m \in Nat : P(m) /\ \A j \in 0 .. m-1 : ~P(j) BY <1>1, Zenon
  <1>2. FirstUndoneFrom(m, b, d)
    BY SMTT("r30") DEF FirstUndoneFrom, P
  <1>. QED BY <1>2, Zenon

LEMMA SQEnabled1 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE1(x, k) => ENABLED <<Recv1>>_vars
  <1>. SUFFICES ASSUME SQInv, SQE1(x, k)
                PROVE ENABLED <<Recv1>>_vars
    BY Zenon
  <1>0. FirstUndoneFrom(firstq, begun, done)
    BY SMTT("r10") DEF SQInv, SQE1, SQE, HasUndoneFrom
  <1>. DEFINE D1 == [done EXCEPT ![firstq] = TRUE]
  <1>1. \E fq : IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
    BY SQMinExists, Zenon
  <1>. PICK fq : IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
    BY <1>1, Zenon
  <1>2. /\ \E x0 \in Nat :
             /\ FirstUndoneFrom(x0, begun, done)
             /\ queue[x0]
             /\ D1 = [done EXCEPT ![x0] = TRUE]
             /\ IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
             /\ begun = begun /\ queue = queue
        /\ ~(begun = begun /\ D1 = done /\ queue = queue /\ fq = firstq)
    <2>1. D1 # done BY <1>0, SMTT("r10") DEF FirstUndoneFrom, SQInv
    <2>. QED BY <1>0, <2>1, SMTT("r10") DEF SQInv, SQE1, FirstUndoneFrom
  <1>. QED BY <1>2, ExpandENABLED, Zenon DEF Recv1, vars, UpdateFirstq, FirstUndoneFrom, HasUndoneFrom

LEMMA SQEnabled2 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  SQInv /\ SQE2(x, k) => ENABLED <<Recv2>>_vars
  <1>. SUFFICES ASSUME SQInv, SQE2(x, k)
                PROVE ENABLED <<Recv2>>_vars
    BY Zenon
  <1>0. FirstUndoneFrom(firstq, begun, done)
    BY SMTT("r10") DEF SQInv, SQE2, SQE, HasUndoneFrom
  <1>. DEFINE D1 == [done EXCEPT ![firstq] = TRUE]
  <1>1. \E fq : IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
    BY SQMinExists, Zenon
  <1>. PICK fq : IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
    BY <1>1, Zenon
  <1>2. /\ \E x0 \in Nat :
             /\ FirstUndoneFrom(x0, begun, done)
             /\ ~queue[x0]
             /\ D1 = [done EXCEPT ![x0] = TRUE]
             /\ IF HasUndoneFrom(begun, D1) THEN FirstUndoneFrom(fq, begun, D1) ELSE fq = firstq
             /\ begun = begun /\ queue = queue
        /\ ~(begun = begun /\ D1 = done /\ queue = queue /\ fq = firstq)
    <2>1. D1 # done BY <1>0, SMTT("r10") DEF FirstUndoneFrom, SQInv
    <2>. QED BY <1>0, <2>1, SMTT("r10") DEF SQInv, SQE2, FirstUndoneFrom
  <1>. QED BY <1>2, ExpandENABLED, Zenon DEF Recv2, vars, UpdateFirstq, FirstUndoneFrom, HasUndoneFrom

(***************************************************************************)
(* WF1 instances: from SQE1 (resp. SQE2), weak fairness of Recv1 (resp.    *)
(* Recv2) eventually makes x done or decreases the measure.                *)
(***************************************************************************)
LEMMA SQWF1 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  Spec => (SQE1(x, k) ~> (done[x] \/ SQB(x, k)))
  <1>1. SQInv /\ SQE1(x, k) /\ [Next]_vars => SQE1(x, k)' \/ (done[x] \/ SQB(x, k))'
    BY SQStep1, Zenon
  <1>2. SQInv /\ SQE1(x, k) /\ <<Recv1>>_vars => (done[x] \/ SQB(x, k))'
    BY SQProg1, Zenon
  <1>3. SQInv /\ SQE1(x, k) => ENABLED <<Recv1>>_vars
    BY SQEnabled1, Zenon
  <1>. QED BY <1>1, <1>2, <1>3, SQSpecInv, PTL DEF Spec, SafetySpec

LEMMA SQWF2 ==
  ASSUME NEW x \in Nat, NEW k \in Nat
  PROVE  Spec => (SQE2(x, k) ~> (done[x] \/ SQB(x, k)))
  <1>1. SQInv /\ SQE2(x, k) /\ [Next]_vars => SQE2(x, k)' \/ (done[x] \/ SQB(x, k))'
    BY SQStep2, Zenon
  <1>2. SQInv /\ SQE2(x, k) /\ <<Recv2>>_vars => (done[x] \/ SQB(x, k))'
    BY SQProg2, Zenon
  <1>3. SQInv /\ SQE2(x, k) => ENABLED <<Recv2>>_vars
    BY SQEnabled2, Zenon
  <1>. QED BY <1>1, <1>2, <1>3, SQSpecInv, PTL DEF Spec, SafetySpec

(***************************************************************************)
(* Induction on the measure bound k: SQB(x, k) ~> done[x] for every k.     *)
(***************************************************************************)
LEMMA SQInd ==
  ASSUME NEW x \in Nat
  PROVE  \A k \in Nat : SQT(x, k)
  <1>1. SQT(x, 0)
    <2>1. SQInv /\ SQB(x, 0) => FALSE
      BY SMTT("r10") DEF SQInv, SQB, HasUndoneFrom, FirstUndoneFrom
    <2>. QED BY <2>1, SQSpecInv, PTL DEF SQT
  <1>2. ASSUME NEW k \in Nat PROVE SQT(x, k) => SQT(x, k+1)
    <2>1. Spec => (SQE1(x, k) ~> (done[x] \/ SQB(x, k))) BY SQWF1, SMTT("r10")
    <2>2. Spec => (SQE2(x, k) ~> (done[x] \/ SQB(x, k))) BY SQWF2, SMTT("r10")
    <2>3. SQInv /\ SQB(x, k+1) => SQB(x, k) \/ SQE1(x, k) \/ SQE2(x, k)
      BY SMTT("r10") DEF SQInv, SQB, SQE1, SQE2, SQE
    <2>. QED BY <2>1, <2>2, <2>3, SQSpecInv, PTL DEF SQT
  <1>. HIDE DEF SQT
  <1>. QED BY <1>1, <1>2, SQNI!NatInduction, Isa
\* END AGENT HELPERS

THEOREM Liveness == Spec => WorkCompletion
\* BEGIN AGENT PROOF ivy_examples_split_queue_2_new/ivy_examples_split_queue_2_new_Liveness.tla
<1>1. ASSUME NEW x \in Nat PROVE Spec => (begun[x] ~> done[x])
  <2>1. SQT(x, x+1) BY SQInd, SMTT("r10")
  <2>2. SQInv /\ begun[x] => done[x] \/ SQB(x, x+1)
    BY SMTT("r10") DEF SQInv, SQB
  <2>. QED BY <2>1, <2>2, SQSpecInv, PTL DEF SQT
<1>. QED BY <1>1, SMTT("r10") DEF WorkCompletion
\* END AGENT PROOF ivy_examples_split_queue_2_new/ivy_examples_split_queue_2_new_Liveness.tla
====
