---- MODULE Peterson ----
EXTENDS PetersonDefs

\* BEGIN AGENT HELPERS
(***************************************************************************)
(* Inductive invariant.                                                    *)
(***************************************************************************)
PtLabels == {"a0", "a1", "a2", "a3a", "a3b", "cs", "a4"}

PtTypeOK == /\ flag \in [{0,1} -> BOOLEAN]
            /\ turn \in {0,1}
            /\ pc \in [{0,1} -> PtLabels]

PtInv == /\ PtTypeOK
         /\ \A i \in {0,1} :
              /\ flag[i] <=> pc[i] \in {"a2", "a3a", "a3b", "cs", "a4"}
              /\ pc[i] \in {"cs", "a4"} =>
                    /\ pc[Not(i)] \notin {"cs", "a4"}
                    /\ pc[Not(i)] \in {"a3a", "a3b"} => turn = i

LEMMA PtInvInit == Init => PtInv
BY SMTT("r10") DEF Init, PtInv, PtTypeOK, PtLabels, ProcSet, Not

LEMMA PtInvStep == PtInv /\ [Next]_vars => PtInv'
<1> SUFFICES ASSUME PtInv, [Next]_vars PROVE PtInv'
  BY SMTT("r5")
<1>1. CASE UNCHANGED vars
  BY <1>1, SMTT("r10") DEF PtInv, PtTypeOK, PtLabels, vars, Not
<1>2. ASSUME NEW self \in {0,1}, proc(self) PROVE PtInv'
  <2>1. CASE a0(self) BY <2>1, SMTT("r10") DEF a0, PtInv, PtTypeOK, PtLabels, Not
  <2>2. CASE a1(self) BY <2>2, SMTT("r10") DEF a1, PtInv, PtTypeOK, PtLabels, Not
  <2>3. CASE a2(self) BY <2>3, SMTT("r10") DEF a2, PtInv, PtTypeOK, PtLabels, Not
  <2>4. CASE a3a(self) BY <2>4, SMTT("r10") DEF a3a, PtInv, PtTypeOK, PtLabels, Not
  <2>5. CASE a3b(self) BY <2>5, SMTT("r10") DEF a3b, PtInv, PtTypeOK, PtLabels, Not
  <2>6. CASE cs(self) BY <2>6, SMTT("r10") DEF cs, PtInv, PtTypeOK, PtLabels, Not
  <2>7. CASE a4(self) BY <2>7, SMTT("r10") DEF a4, PtInv, PtTypeOK, PtLabels, Not
  <2>. QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, SMTT("r5") DEF proc
<1>. QED BY <1>1, <1>2, SMTT("r5") DEF Next

LEMMA PtInvSpec == Spec => []PtInv
BY PtInvInit, PtInvStep, PTL DEF Spec

(***************************************************************************)
(* Liveness.  State predicates used in the leads-to chain, for a process  *)
(* i and the other process j.                                              *)
(***************************************************************************)
PtAt(i, l) == pc[i] = l
PtWt(i) == pc[i] \in {"a3a", "a3b"}
PtTn(i, l) == pc[i] = l /\ turn = i
PtJw(i, j, l) == PtWt(i) /\ turn = j /\ pc[j] = l

PtCtx(i, j) == []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j))
PtGoal(i) == []<>PtAt(i, "cs")
PtEn(k) == ENABLED <<proc(k)>>_vars

LEMMA PtEnabled ==
  ASSUME NEW i \in {0,1}
  PROVE  PtTypeOK => PtEn(i)
<1> SUFFICES ASSUME PtTypeOK PROVE ENABLED <<proc(i)>>_vars
  BY SMTT("r5") DEF PtEn
<1> USE DEF proc, a0, a1, a2, a3a, a3b, cs, a4, vars
<1>1. CASE pc[i] = "a0"
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "a1"]>> # <<flag, turn, pc>>
    BY <1>1, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>1, <2>1, ExpandENABLED, SMTT("r5")
<1>2. CASE pc[i] = "a1"
  <2>1. <<[flag EXCEPT ![i] = TRUE], turn, [pc EXCEPT ![i] = "a2"]>> # <<flag, turn, pc>>
    BY <1>2, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>2, <2>1, ExpandENABLED, SMTT("r5")
<1>3. CASE pc[i] = "a2"
  <2>1. <<flag, Not(i), [pc EXCEPT ![i] = "a3a"]>> # <<flag, turn, pc>>
    BY <1>3, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>3, <2>1, ExpandENABLED, SMTT("r5")
<1>4. CASE pc[i] = "a3a" /\ flag[Not(i)]
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "a3b"]>> # <<flag, turn, pc>>
    BY <1>4, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>4, <2>1, ExpandENABLED, SMTT("r5")
<1>5. CASE pc[i] = "a3a" /\ ~flag[Not(i)]
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "cs"]>> # <<flag, turn, pc>>
    BY <1>5, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>5, <2>1, ExpandENABLED, SMTT("r5")
<1>6. CASE pc[i] = "a3b" /\ turn = Not(i)
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "a3a"]>> # <<flag, turn, pc>>
    BY <1>6, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>6, <2>1, ExpandENABLED, SMTT("r5")
<1>7. CASE pc[i] = "a3b" /\ turn # Not(i)
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "cs"]>> # <<flag, turn, pc>>
    BY <1>7, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>7, <2>1, ExpandENABLED, SMTT("r5")
<1>8. CASE pc[i] = "cs"
  <2>1. <<flag, turn, [pc EXCEPT ![i] = "a4"]>> # <<flag, turn, pc>>
    BY <1>8, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>8, <2>1, ExpandENABLED, SMTT("r5")
<1>9. CASE pc[i] = "a4"
  <2>1. <<[flag EXCEPT ![i] = FALSE], turn, [pc EXCEPT ![i] = "a0"]>> # <<flag, turn, pc>>
    BY <1>9, SMTT("r5") DEF PtTypeOK, PtLabels
  <2>. QED BY <1>9, <2>1, ExpandENABLED, SMTT("r5")
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, SMTT("r5") DEF PtTypeOK, PtLabels

LEMMA PtLive ==
  ASSUME NEW i \in {0,1}, NEW j \in {0,1}, i # j
  PROVE  PtCtx(i, j) => PtGoal(i)
<1> USE DEF Not
<1>0a. PtInv => PtEn(i)
  BY PtEnabled, SMTT("r5") DEF PtInv
<1>0b. PtInv => PtEn(j)
  BY PtEnabled, SMTT("r5") DEF PtInv
\* ---- process i progresses on its own: a4 -> a0 -> a1 -> a2 -> waiting
<1>1. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtAt(i, "a4") ~> PtAt(i, "a0"))
  <2>1. PtInv /\ PtAt(i, "a4") /\ [Next]_vars => PtAt(i, "a4")' \/ PtAt(i, "a0")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtAt(i, "a4") /\ <<proc(i)>>_vars => PtAt(i, "a0")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
<1>2. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtAt(i, "a0") ~> PtAt(i, "a1"))
  <2>1. PtInv /\ PtAt(i, "a0") /\ [Next]_vars => PtAt(i, "a0")' \/ PtAt(i, "a1")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtAt(i, "a0") /\ <<proc(i)>>_vars => PtAt(i, "a1")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
<1>3. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtAt(i, "a1") ~> PtAt(i, "a2"))
  <2>1. PtInv /\ PtAt(i, "a1") /\ [Next]_vars => PtAt(i, "a1")' \/ PtAt(i, "a2")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtAt(i, "a1") /\ <<proc(i)>>_vars => PtAt(i, "a2")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
<1>4. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtAt(i, "a2") ~> PtWt(i))
  <2>1. PtInv /\ PtAt(i, "a2") /\ [Next]_vars => PtAt(i, "a2")' \/ PtWt(i)'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtAt(i, "a2") /\ <<proc(i)>>_vars => PtWt(i)'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
\* ---- process i waiting and turn = i
<1>5. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtTn(i, "a3b") ~> PtAt(i, "cs"))
  <2>1. PtInv /\ PtTn(i, "a3b") /\ [Next]_vars => PtTn(i, "a3b")' \/ PtAt(i, "cs")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtTn, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtTn(i, "a3b") /\ <<proc(i)>>_vars => PtAt(i, "cs")'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtTn, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
<1>6. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => (PtTn(i, "a3a") ~> (PtTn(i, "a3b") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtTn(i, "a3a") /\ [Next]_vars => PtTn(i, "a3a")' \/ (PtTn(i, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtTn, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtTn(i, "a3a") /\ <<proc(i)>>_vars => (PtTn(i, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtTn, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0a, PTL DEF PtEn
\* ---- process i waiting and turn = j: j progresses until it hands the turn to i
<1>7. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a3a") ~> (PtJw(i, j, "a3b") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a3a") /\ [Next]_vars => PtJw(i, j, "a3a")' \/ (PtJw(i, j, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a3a") /\ <<proc(j)>>_vars => (PtJw(i, j, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>8. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a3b") ~> (PtJw(i, j, "cs") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a3b") /\ [Next]_vars => PtJw(i, j, "a3b")' \/ (PtJw(i, j, "cs") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a3b") /\ <<proc(j)>>_vars => (PtJw(i, j, "cs") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>9. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "cs") ~> (PtJw(i, j, "a4") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "cs") /\ [Next]_vars => PtJw(i, j, "cs")' \/ (PtJw(i, j, "a4") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "cs") /\ <<proc(j)>>_vars => (PtJw(i, j, "a4") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>10. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a4") ~> (PtJw(i, j, "a0") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a4") /\ [Next]_vars => PtJw(i, j, "a4")' \/ (PtJw(i, j, "a0") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a4") /\ <<proc(j)>>_vars => (PtJw(i, j, "a0") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>11. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a0") ~> (PtJw(i, j, "a1") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a0") /\ [Next]_vars => PtJw(i, j, "a0")' \/ (PtJw(i, j, "a1") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a0") /\ <<proc(j)>>_vars => (PtJw(i, j, "a1") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>12. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a1") ~> (PtJw(i, j, "a2") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a1") /\ [Next]_vars => PtJw(i, j, "a1")' \/ (PtJw(i, j, "a2") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a1") /\ <<proc(j)>>_vars => (PtJw(i, j, "a2") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
<1>13. []PtInv /\ [][Next]_vars /\ WF_vars(proc(j)) => (PtJw(i, j, "a2") ~> (PtTn(i, "a3a") \/ PtTn(i, "a3b") \/ PtAt(i, "cs")))
  <2>1. PtInv /\ PtJw(i, j, "a2") /\ [Next]_vars => PtJw(i, j, "a2")' \/ (PtTn(i, "a3a") \/ PtTn(i, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, PtTn, Next, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>2. PtInv /\ PtJw(i, j, "a2") /\ <<proc(j)>>_vars => (PtTn(i, "a3a") \/ PtTn(i, "a3b") \/ PtAt(i, "cs"))'
    BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtAt, PtWt, PtJw, PtTn, proc, a0, a1, a2, a3a, a3b, cs, a4, vars
  <2>. QED BY <2>1, <2>2, <1>0b, PTL DEF PtEn
\* ---- case splits (state level)
<1>14. PtInv => (PtWt(i) => \/ PtTn(i, "a3a") \/ PtTn(i, "a3b")
                             \/ PtJw(i, j, "a3a") \/ PtJw(i, j, "a3b") \/ PtJw(i, j, "cs")
                             \/ PtJw(i, j, "a4") \/ PtJw(i, j, "a0") \/ PtJw(i, j, "a1")
                             \/ PtJw(i, j, "a2"))
  BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtWt, PtTn, PtJw
<1>15. PtInv => \/ PtAt(i, "a0") \/ PtAt(i, "a1") \/ PtAt(i, "a2") \/ PtWt(i)
                \/ PtAt(i, "cs") \/ PtAt(i, "a4")
  BY SMTT("r30") DEF PtInv, PtTypeOK, PtLabels, PtWt, PtAt
\* ---- combine the leads-to properties
<1>16. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) => ((PtTn(i, "a3a") \/ PtTn(i, "a3b")) ~> PtAt(i, "cs"))
  BY <1>5, <1>6, PTL
<1>17. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtJw(i, j, "a2") ~> PtAt(i, "cs"))
  BY <1>13, <1>16, PTL
<1>18. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtJw(i, j, "a0") ~> PtAt(i, "cs"))
  BY <1>11, <1>12, <1>17, PTL
<1>19. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtJw(i, j, "cs") ~> PtAt(i, "cs"))
  BY <1>9, <1>10, <1>18, PTL
<1>20. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtJw(i, j, "a3a") ~> PtAt(i, "cs"))
  BY <1>7, <1>8, <1>19, PTL
<1>21. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtWt(i) ~> PtAt(i, "cs"))
  BY <1>14, <1>16, <1>17, <1>18, <1>19, <1>20, <1>8, <1>9, <1>10, <1>11, <1>12, PTL
<1>22. []PtInv /\ [][Next]_vars /\ WF_vars(proc(i)) /\ WF_vars(proc(j)) => (PtAt(i, "a4") ~> PtAt(i, "cs"))
  BY <1>1, <1>2, <1>3, <1>4, <1>21, PTL
<1>. QED
  BY <1>15, <1>1, <1>2, <1>3, <1>4, <1>21, <1>22, PTL DEF PtCtx, PtGoal
\* END AGENT HELPERS

THEOREM Spec => []MutualExclusion
\* BEGIN AGENT PROOF Peterson/Peterson_MutualExclusion.tla
<1>1. PtInv => MutualExclusion
  BY SMTT("r10") DEF PtInv, PtTypeOK, PtLabels, MutualExclusion, Not
<1>. QED BY <1>1, PtInvSpec, PTL
\* END AGENT PROOF Peterson/Peterson_MutualExclusion.tla

THEOREM FairSpec => Liveness
\* BEGIN AGENT PROOF Peterson/Peterson_Liveness.tla
<1>1. PtCtx(0, 1) => PtGoal(0)
  BY PtLive, SMTT("r5")
<1>2. PtCtx(1, 0) => PtGoal(1)
  BY PtLive, SMTT("r5")
<1>3. FairSpec => []PtInv
  BY PtInvSpec, PTL DEF FairSpec
<1>4. FairSpec => [][Next]_vars /\ WF_vars(proc(0)) /\ WF_vars(proc(1))
  BY PTL DEF FairSpec, Spec, Fairness
<1>5. PtAt(0, "cs") <=> CS(0)
  BY SMTT("r5") DEF PtAt, CS
<1>6. PtAt(1, "cs") <=> CS(1)
  BY SMTT("r5") DEF PtAt, CS
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF PtCtx, PtGoal, Liveness
\* END AGENT PROOF Peterson/Peterson_Liveness.tla
====
