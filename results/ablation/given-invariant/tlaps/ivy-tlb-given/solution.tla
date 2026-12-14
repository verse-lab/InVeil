---- MODULE ivy_examples_tlb ----
EXTENDS ivy_examples_tlbDefs

LOCAL TlbFS == INSTANCE FiniteSetTheorems

TlbIInact == {InitiatorLockPmap, InitiatorForSend, InitiatorCheckCpuPmap,
              InitiatorLockAction, InitiatorSetActionNeeded,
              InitiatorUnlockAction, InitiatorInterrupt,
              InitiatorWaitForQuiescence, InitiatorUpdateEntry,
              InitiatorMaybeRefreshOwnTlb, InitiatorUnlockPmap,
              InitiatorReactivate}
TlbRInact == {ResponderLockAction, ResponderRefreshTlb,
              ResponderClearActionNeeded, ResponderUnlockAction,
              ResponderReactivate}
TlbPcVals == {Boot, MainCheck, MainChoose, MainHandleInterrupt,
              InitiatorDeactivate, ResponderCheck, ResponderDeactivate}
             \cup TlbIInact \cup TlbRInact
TlbPLock == {InitiatorForSend, InitiatorCheckCpuPmap, InitiatorLockAction,
             InitiatorSetActionNeeded, InitiatorUnlockAction,
             InitiatorInterrupt, InitiatorWaitForQuiescence,
             InitiatorUpdateEntry, InitiatorMaybeRefreshOwnTlb,
             InitiatorUnlockPmap}
TlbRLock == {ResponderRefreshTlb, ResponderClearActionNeeded,
             ResponderUnlockAction}
TlbIAL == {InitiatorSetActionNeeded, InitiatorUnlockAction}
TlbCur == {InitiatorCheckCpuPmap, InitiatorLockAction,
           InitiatorSetActionNeeded, InitiatorUnlockAction, InitiatorInterrupt}
TlbMatch == {InitiatorLockAction, InitiatorSetActionNeeded,
             InitiatorUnlockAction, InitiatorInterrupt}
TlbPh1 == {InitiatorForSend} \cup TlbCur
TlbRWait == {ResponderCheck, ResponderDeactivate, ResponderLockAction,
             ResponderReactivate}

TlbTypeOK ==
  /\ pc \in [Processor -> TlbPcVals]
  /\ userpmap \in [Processor -> PMap]
  /\ writepmap \in [Processor -> PMap]
  /\ actionlock \in [Processor -> BOOLEAN]
  /\ actionneeded \in [Processor -> BOOLEAN]
  /\ active \in [Processor -> BOOLEAN]
  /\ interrupt \in [Processor -> BOOLEAN]
  /\ currentcpu \in [Processor -> Processor]
  /\ plock \in [PMap -> BOOLEAN]
  /\ tlb \in [Processor -> PageEntry]
  /\ pentry \in [PMap -> PageEntry]
  /\ todo \in [Processor -> [Processor -> BOOLEAN]]
  /\ error \in BOOLEAN

TlbNonBoot == {c \in Processor : pc[c] # Boot}

TlbProc(p) ==
  /\ actionneeded[p]
  /\ pc[p] \notin {Boot} \cup TlbRLock
  /\ (interrupt[p] \/ pc[p] \in TlbRWait)

TlbPQ(p) ==
  /\ actionneeded[p]
  /\ \/ pc[p] \in TlbRWait
     \/ interrupt[p] /\ pc[p] \in {MainHandleInterrupt} \cup TlbIInact

TlbNeeds(p) ==
  \/ pc[p] = ResponderRefreshTlb
  \/ pc[p] = InitiatorMaybeRefreshOwnTlb /\ userpmap[p] = writepmap[p]
  \/ TlbPQ(p)

TlbRel(q, p) == p # q /\ pc[p] # Boot /\ userpmap[p] = writepmap[q]

TlbActiveInv ==
  \A p \in Processor : active[p] <=> pc[p] \notin TlbIInact \cup TlbRInact
TlbALInv ==
  \A c \in Processor :
    actionlock[c] <=> (pc[c] \in TlbRLock
                       \/ \E q \in Processor : pc[q] \in TlbIAL /\ currentcpu[q] = c)
TlbALExcl ==
  \A q \in Processor : pc[q] \in TlbIAL => pc[currentcpu[q]] \notin TlbRLock
TlbALUniq ==
  \A q1, q2 \in Processor :
    pc[q1] \in TlbIAL /\ pc[q2] \in TlbIAL /\ currentcpu[q1] = currentcpu[q2]
      => q1 = q2
TlbPLInv ==
  \A m \in PMap :
    plock[m] <=> \E p \in Processor : pc[p] \in TlbPLock /\ writepmap[p] = m
TlbPLUniq ==
  \A p, q \in Processor :
    pc[p] \in TlbPLock /\ pc[q] \in TlbPLock /\ writepmap[p] = writepmap[q]
      => p = q
TlbMatchInv ==
  \A q \in Processor : pc[q] \in TlbMatch => userpmap[currentcpu[q]] = writepmap[q]
TlbCurInv ==
  \A q \in Processor : pc[q] \in TlbCur => pc[currentcpu[q]] # Boot
TlbTodoInv ==
  \A q, c \in Processor : todo[q][c] => pc[c] # Boot
TlbPartialInv ==
  \A q \in Processor :
    pc[q] \in {InitiatorUnlockAction, InitiatorInterrupt} =>
      /\ actionneeded[currentcpu[q]]
      /\ pc[currentcpu[q]] \notin {Boot} \cup TlbRLock
TlbPh1Inv ==
  \A q, p \in Processor :
    (/\ pc[q] \in TlbPh1
     /\ TlbRel(q, p)
     /\ ~todo[q][p]
     /\ ~(p = currentcpu[q] /\ pc[q] \in TlbCur)) => TlbProc(p)
TlbPh2Inv ==
  \A q, p \in Processor :
    pc[q] = InitiatorWaitForQuiescence /\ TlbRel(q, p) =>
      TlbProc(p) /\ (~todo[q][p] => TlbPQ(p))
TlbPh3Inv ==
  \A q, p \in Processor :
    pc[q] = InitiatorUpdateEntry /\ TlbRel(q, p) => TlbPQ(p)
TlbFreshInv ==
  \A p \in Processor :
    pc[p] # Boot /\ tlb[p] # pentry[userpmap[p]] => TlbNeeds(p)

TlbInvRest ==
  /\ ~error
  /\ TlbActiveInv
  /\ TlbALInv
  /\ TlbALExcl
  /\ TlbALUniq
  /\ TlbPLInv
  /\ TlbPLUniq
  /\ TlbMatchInv
  /\ TlbCurInv
  /\ TlbTodoInv
  /\ TlbPartialInv
  /\ TlbPh1Inv
  /\ TlbPh2Inv
  /\ TlbPh3Inv
  /\ TlbFreshInv

TlbInv ==
  /\ TlbTypeOK
  /\ TlbFS!IsFiniteSet(TlbNonBoot)
  /\ TlbInvRest


GivenInvariant == TlbInv

\* BEGIN AGENT HELPERS
USE DEF Boot, MainCheck, MainChoose, MainHandleInterrupt, InitiatorDeactivate,
        InitiatorLockPmap, InitiatorForSend, InitiatorCheckCpuPmap,
        InitiatorLockAction, InitiatorSetActionNeeded, InitiatorUnlockAction,
        InitiatorInterrupt, InitiatorWaitForQuiescence, InitiatorUpdateEntry,
        InitiatorMaybeRefreshOwnTlb, InitiatorUnlockPmap, InitiatorReactivate,
        ResponderCheck, ResponderDeactivate, ResponderLockAction,
        ResponderRefreshTlb, ResponderClearActionNeeded, ResponderUnlockAction,
        ResponderReactivate,
        TlbIInact, TlbRInact, TlbPcVals, TlbPLock, TlbRLock, TlbIAL, TlbCur,
        TlbMatch, TlbPh1, TlbRWait

LEMMA TlbPresBoot ==
  ASSUME TlbInv, NEW p \in Processor, NEW m \in PMap, BootProcessor(p, m)
  PROVE  TlbInv'
<1> USE DEF TlbInv, BootProcessor, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot \cup {p} BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, TlbFS!FS_AddElement, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv, TlbCurInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel, TlbPLInv
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel, TlbPLInv
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel, TlbPLInv
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresMainCheck ==
  ASSUME TlbInv, NEW p \in Processor, MainCheckTlb(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, MainCheckTlb, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresChooseInit ==
  ASSUME TlbInv, NEW p \in Processor, ChooseInitiator(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ChooseInitiator, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresSkipInit ==
  ASSUME TlbInv, NEW p \in Processor, SkipInitiator(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, SkipInitiator, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresHandleIntr ==
  ASSUME TlbInv, NEW p \in Processor, HandleInterrupt(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, HandleInterrupt, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresBeginSd ==
  ASSUME TlbInv, NEW p \in Processor, NEW m \in PMap, BeginShootdown(p, m)
  PROVE  TlbInv'
<1> USE DEF TlbInv, BeginShootdown, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresAcqPmap ==
  ASSUME TlbInv, NEW p \in Processor, AcquirePmapLock(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, AcquirePmapLock, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq, TlbPLInv
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresSelCpu ==
  ASSUME TlbInv, NEW p \in Processor, NEW cpu \in Processor, SelectShootdownCpu(p, cpu)
  PROVE  TlbInv'
<1> USE DEF TlbInv, SelectShootdownCpu, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv, TlbTodoInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresExitSd ==
  ASSUME TlbInv, NEW p \in Processor, ExitShootdownCpuLoop(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ExitShootdownCpuLoop, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel, TlbPh1Inv
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresChkCpu ==
  ASSUME TlbInv, NEW p \in Processor, CheckCpuPmap(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, CheckCpuPmap, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresAcqAL ==
  ASSUME TlbInv, NEW p \in Processor, AcquireActionLockForCpu(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, AcquireActionLockForCpu, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl, TlbALInv
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq, TlbALInv
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresSetAN ==
  ASSUME TlbInv, NEW p \in Processor, SetActionNeeded(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, SetActionNeeded, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv, TlbCurInv, TlbALExcl
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresUnlAL ==
  ASSUME TlbInv, NEW p \in Processor, UnlockActionForCpu(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, UnlockActionForCpu, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30") DEF TlbALInv
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv, TlbALUniq, TlbALExcl
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresIntrCpu ==
  ASSUME TlbInv, NEW p \in Processor, InterruptCpu(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, InterruptCpu, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel, TlbPartialInv
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresWaitQ ==
  ASSUME TlbInv, NEW p \in Processor, NEW cpu \in Processor, WaitForCpuQuiescence(p, cpu)
  PROVE  TlbInv'
<1> USE DEF TlbInv, WaitForCpuQuiescence, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel, TlbActiveInv
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresExitQ ==
  ASSUME TlbInv, NEW p \in Processor, ExitQuiescenceLoop(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ExitQuiescenceLoop, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel, TlbPh2Inv, TlbProc
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresUpdEnt ==
  ASSUME TlbInv, NEW p \in Processor, NEW e \in PageEntry, UpdatePageEntry(p, e)
  PROVE  TlbInv'
<1> USE DEF TlbInv, UpdatePageEntry, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ, TlbPh3Inv, TlbRel
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresMaybeRef ==
  ASSUME TlbInv, NEW p \in Processor, MaybeRefreshOwnTlb(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, MaybeRefreshOwnTlb, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresUnlPmap ==
  ASSUME TlbInv, NEW p \in Processor, UnlockPmap(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, UnlockPmap, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30") DEF TlbPLInv
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv, TlbPLUniq
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresReactI ==
  ASSUME TlbInv, NEW p \in Processor, ReactivateInitiator(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ReactivateInitiator, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresChkAN ==
  ASSUME TlbInv, NEW p \in Processor, CheckActionNeeded(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, CheckActionNeeded, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresDeactR ==
  ASSUME TlbInv, NEW p \in Processor, DeactivateResponder(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, DeactivateResponder, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresAcqRAL ==
  ASSUME TlbInv, NEW p \in Processor, AcquireResponderActionLock(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, AcquireResponderActionLock, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30") DEF TlbALInv, TlbMatchInv, TlbPLInv
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv, TlbMatchInv, TlbPLInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl, TlbALInv, TlbMatchInv, TlbPLInv
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv, TlbMatchInv, TlbPLInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel, TlbPLInv
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel, TlbPLInv
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel, TlbPLInv
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresRefTlb ==
  ASSUME TlbInv, NEW p \in Processor, RefreshTlbFromPmap(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, RefreshTlbFromPmap, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresClrAN ==
  ASSUME TlbInv, NEW p \in Processor, ClearActionNeeded(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ClearActionNeeded, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresUnlRAL ==
  ASSUME TlbInv, NEW p \in Processor, UnlockResponderAction(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, UnlockResponderAction, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30") DEF TlbALInv
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv, TlbALExcl
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbPresReactR ==
  ASSUME TlbInv, NEW p \in Processor, ReactivateResponder(p)
  PROVE  TlbInv'
<1> USE DEF TlbInv, ReactivateResponder, TlbInvRest, TlbTypeOK
<1>0. error' = error BY SMTT("r30")
<1>1. TlbTypeOK' BY <1>0, SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)'
  <2>1. TlbNonBoot' = TlbNonBoot BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, Zenon
<1>3. (~error)' BY <1>0, SMTT("r30")
<1>4. TlbActiveInv' BY <1>0, SMTT("r30") DEF TlbActiveInv
<1>5. TlbALInv' BY <1>0, SMTT("r30") DEF TlbALInv
<1>6. TlbALExcl' BY <1>0, SMTT("r30") DEF TlbALExcl
<1>7. TlbALUniq' BY <1>0, SMTT("r30") DEF TlbALUniq
<1>8. TlbPLInv' BY <1>0, SMTT("r30") DEF TlbPLInv
<1>9. TlbPLUniq' BY <1>0, SMTT("r30") DEF TlbPLUniq
<1>10. TlbMatchInv' BY <1>0, SMTT("r30") DEF TlbMatchInv
<1>11. TlbCurInv' BY <1>0, SMTT("r30") DEF TlbCurInv
<1>12. TlbTodoInv' BY <1>0, SMTT("r30") DEF TlbTodoInv
<1>13. TlbPartialInv' BY <1>0, SMTT("r30") DEF TlbPartialInv
<1>14. TlbPh1Inv' BY <1>0, SMTT("r30") DEF TlbPh1Inv, TlbProc, TlbRel
<1>15. TlbPh2Inv' BY <1>0, SMTT("r30") DEF TlbPh2Inv, TlbProc, TlbPQ, TlbRel
<1>16. TlbPh3Inv' BY <1>0, SMTT("r30") DEF TlbPh3Inv, TlbPQ, TlbRel
<1>17. TlbFreshInv' BY <1>0, SMTT("r30") DEF TlbFreshInv, TlbNeeds, TlbPQ
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, Zenon

LEMMA TlbInitInv == Init => TlbInv
<1> SUFFICES ASSUME Init PROVE TlbInv BY Zenon
<1> USE DEF Init, TlbInv, TlbInvRest, TlbTypeOK
<1>1. TlbTypeOK BY SMTT("r30")
<1>2. TlbFS!IsFiniteSet(TlbNonBoot)
  <2>1. TlbNonBoot = {} BY SMTT("r30") DEF TlbNonBoot
  <2>. QED BY <2>1, TlbFS!FS_EmptySet, Zenon
<1>3. TlbInvRest
  BY SMTT("r30") DEF TlbActiveInv, TlbALInv, TlbALExcl, TlbALUniq, TlbPLInv,
     TlbPLUniq, TlbMatchInv, TlbCurInv, TlbTodoInv, TlbPartialInv, TlbPh1Inv,
     TlbPh2Inv, TlbPh3Inv, TlbFreshInv, TlbRel
<1>. QED BY <1>1, <1>2, <1>3, Zenon

LEMMA TlbNextInv == TlbInv /\ Next => TlbInv'
<1> SUFFICES ASSUME TlbInv, Next PROVE TlbInv' BY Zenon
<1>1. PICK p \in Processor : Step(p) BY Zenon DEF Next
<1>2. CASE BootStep(p) BY <1>2, TlbPresBoot, Zenon DEF BootStep
<1>3. CASE MainCheckTlb(p) BY <1>3, TlbPresMainCheck, Zenon
<1>4. CASE ChooseInitiator(p) BY <1>4, TlbPresChooseInit, Zenon
<1>5. CASE SkipInitiator(p) BY <1>5, TlbPresSkipInit, Zenon
<1>6. CASE HandleInterrupt(p) BY <1>6, TlbPresHandleIntr, Zenon
<1>7. CASE \E m \in PMap : BeginShootdown(p, m) BY <1>7, TlbPresBeginSd, Zenon
<1>8. CASE AcquirePmapLock(p) BY <1>8, TlbPresAcqPmap, Zenon
<1>9. CASE \E cpu \in Processor : SelectShootdownCpu(p, cpu) BY <1>9, TlbPresSelCpu, Zenon
<1>10. CASE ExitShootdownCpuLoop(p) BY <1>10, TlbPresExitSd, Zenon
<1>11. CASE CheckCpuPmap(p) BY <1>11, TlbPresChkCpu, Zenon
<1>12. CASE AcquireActionLockForCpu(p) BY <1>12, TlbPresAcqAL, Zenon
<1>13. CASE SetActionNeeded(p) BY <1>13, TlbPresSetAN, Zenon
<1>14. CASE UnlockActionForCpu(p) BY <1>14, TlbPresUnlAL, Zenon
<1>15. CASE InterruptCpu(p) BY <1>15, TlbPresIntrCpu, Zenon
<1>16. CASE \E cpu \in Processor : WaitForCpuQuiescence(p, cpu) BY <1>16, TlbPresWaitQ, Zenon
<1>17. CASE ExitQuiescenceLoop(p) BY <1>17, TlbPresExitQ, Zenon
<1>18. CASE \E e \in PageEntry : UpdatePageEntry(p, e) BY <1>18, TlbPresUpdEnt, Zenon
<1>19. CASE MaybeRefreshOwnTlb(p) BY <1>19, TlbPresMaybeRef, Zenon
<1>20. CASE UnlockPmap(p) BY <1>20, TlbPresUnlPmap, Zenon
<1>21. CASE ReactivateInitiator(p) BY <1>21, TlbPresReactI, Zenon
<1>22. CASE CheckActionNeeded(p) BY <1>22, TlbPresChkAN, Zenon
<1>23. CASE DeactivateResponder(p) BY <1>23, TlbPresDeactR, Zenon
<1>24. CASE AcquireResponderActionLock(p) BY <1>24, TlbPresAcqRAL, Zenon
<1>25. CASE RefreshTlbFromPmap(p) BY <1>25, TlbPresRefTlb, Zenon
<1>26. CASE ClearActionNeeded(p) BY <1>26, TlbPresClrAN, Zenon
<1>27. CASE UnlockResponderAction(p) BY <1>27, TlbPresUnlRAL, Zenon
<1>28. CASE ReactivateResponder(p) BY <1>28, TlbPresReactR, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10,
            <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19,
            <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, Zenon
       DEF Step

LEMMA TlbStutInv == TlbInv /\ UNCHANGED vars => TlbInv'
<1> SUFFICES ASSUME TlbInv, UNCHANGED vars PROVE TlbInv' BY Zenon
<1>1. /\ pc' = pc /\ userpmap' = userpmap /\ writepmap' = writepmap
      /\ actionlock' = actionlock /\ actionneeded' = actionneeded
      /\ active' = active /\ interrupt' = interrupt /\ currentcpu' = currentcpu
      /\ plock' = plock /\ tlb' = tlb /\ pentry' = pentry /\ todo' = todo
      /\ error' = error
  BY Zenon DEF vars
<1>2. TlbNonBoot' = TlbNonBoot BY <1>1, SMTT("r10") DEF TlbNonBoot
<1>3. TlbTypeOK' BY <1>1, SMTT("r10") DEF TlbInv, TlbTypeOK
<1>4. TlbInvRest'
  BY <1>1, SMTT("r30") DEF TlbInv, TlbInvRest, TlbActiveInv, TlbALInv, TlbALExcl, TlbALUniq, TlbPLInv,
     TlbPLUniq, TlbMatchInv, TlbCurInv, TlbTodoInv, TlbPartialInv, TlbPh1Inv,
     TlbPh2Inv, TlbPh3Inv, TlbFreshInv, TlbRel, TlbProc, TlbPQ, TlbNeeds
<1>. QED BY <1>2, <1>3, <1>4, Zenon DEF TlbInv

TlbWFAll == \A p \in Processor : WF_vars(Step(p))
TlbSFBootAll == \A p \in Processor : SF_vars(BootStep(p))
TlbSFPmapAll == \A p \in Processor : SF_vars(AcquirePmapLock(p))
TlbSFRespAll == \A p \in Processor : SF_vars(AcquireResponderActionLock(p))
TlbL == /\ []TlbInv
        /\ [][Next]_vars
        /\ TlbWFAll
        /\ TlbSFBootAll
        /\ TlbSFPmapAll
        /\ TlbSFRespAll

TlbLeads(A, B) == A ~> B
TlbWFS(q) == WF_vars(Step(q))
TlbSFB(q) == SF_vars(BootStep(q))
TlbSFP(q) == SF_vars(AcquirePmapLock(q))
TlbSFR(q) == SF_vars(AcquireResponderActionLock(q))

TlbLtMC(p) == (pc[p] = MainCheck) ~> (pc[p] = MainChoose)
TlbLtMCh(p) == (pc[p] = MainChoose) ~> (pc[p] = InitiatorDeactivate \/ pc[p] = MainHandleInterrupt)
TlbLtMHIi(p) == (pc[p] = MainHandleInterrupt /\ interrupt[p]) ~> (pc[p] = ResponderCheck)
TlbLtRChA(p) == (pc[p] = ResponderCheck /\ actionneeded[p]) ~> (pc[p] = ResponderDeactivate)
TlbLtRDe(p) == (pc[p] = ResponderDeactivate) ~> (pc[p] = ResponderLockAction)
TlbLtRRe(p) == (pc[p] = ResponderReactivate) ~> (pc[p] = ResponderCheck)
TlbLtIDe(p) == (pc[p] = InitiatorDeactivate) ~> (pc[p] = InitiatorLockPmap)
TlbLtRRT(p) == (pc[p] = ResponderRefreshTlb) ~> (pc[p] = ResponderClearActionNeeded)
TlbLtRCA(p) == (pc[p] = ResponderClearActionNeeded) ~> (pc[p] = ResponderUnlockAction)
TlbLtRUA(p) == (pc[p] = ResponderUnlockAction) ~> (pc[p] = ResponderReactivate)
TlbLtLock(m) == plock[m] ~> ~plock[m]
TlbLtProg(p) == TRUE ~> ProcessorMakesProgress(p)

TlbPin(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13) ==
  /\ pc' = a1 /\ userpmap' = a2 /\ writepmap' = a3 /\ actionlock' = a4
  /\ actionneeded' = a5 /\ active' = a6 /\ interrupt' = a7 /\ currentcpu' = a8
  /\ plock' = a9 /\ tlb' = a10 /\ pentry' = a11 /\ todo' = a12 /\ error' = a13

TlbOthers(q) ==
  /\ pc'[q] = pc[q]
  /\ userpmap'[q] = userpmap[q]
  /\ writepmap'[q] = writepmap[q]
  /\ currentcpu'[q] = currentcpu[q]
  /\ todo'[q] = todo[q]
  /\ tlb'[q] = tlb[q]
  /\ active'[q] = active[q]
  /\ (interrupt[q] => interrupt'[q])
  /\ (actionneeded[q] => actionneeded'[q])

LEMMA TlbFrame ==
  ASSUME TlbInv, [Next]_vars, NEW q \in Processor
  PROVE  Step(q) \/ TlbOthers(q)
<1> USE DEF TlbInv, TlbTypeOK
<1>1. CASE UNCHANGED vars BY <1>1, SMTT("r10") DEF vars, TlbOthers
<1>2. CASE Next
  <2>1. PICK p \in Processor : Step(p) BY <1>2, Zenon DEF Next
  <2>2. CASE p = q BY <2>1, <2>2, Zenon
  <2>3. CASE p # q
    <3>. USE <2>3
    <3>1. CASE BootStep(p) BY <3>1, SMTT("r30") DEF BootStep, BootProcessor, TlbOthers
    <3>2. CASE MainCheckTlb(p) BY <3>2, SMTT("r30") DEF MainCheckTlb, TlbOthers
    <3>3. CASE ChooseInitiator(p) BY <3>3, SMTT("r30") DEF ChooseInitiator, TlbOthers
    <3>4. CASE SkipInitiator(p) BY <3>4, SMTT("r30") DEF SkipInitiator, TlbOthers
    <3>5. CASE HandleInterrupt(p) BY <3>5, SMTT("r30") DEF HandleInterrupt, TlbOthers
    <3>6. CASE \E m \in PMap : BeginShootdown(p, m) BY <3>6, SMTT("r30") DEF BeginShootdown, TlbOthers
    <3>7. CASE AcquirePmapLock(p) BY <3>7, SMTT("r30") DEF AcquirePmapLock, TlbOthers
    <3>8. CASE \E cpu \in Processor : SelectShootdownCpu(p, cpu) BY <3>8, SMTT("r30") DEF SelectShootdownCpu, TlbOthers
    <3>9. CASE ExitShootdownCpuLoop(p) BY <3>9, SMTT("r30") DEF ExitShootdownCpuLoop, TlbOthers
    <3>10. CASE CheckCpuPmap(p) BY <3>10, SMTT("r30") DEF CheckCpuPmap, TlbOthers
    <3>11. CASE AcquireActionLockForCpu(p) BY <3>11, SMTT("r30") DEF AcquireActionLockForCpu, TlbOthers
    <3>12. CASE SetActionNeeded(p) BY <3>12, SMTT("r30") DEF SetActionNeeded, TlbOthers
    <3>13. CASE UnlockActionForCpu(p) BY <3>13, SMTT("r30") DEF UnlockActionForCpu, TlbOthers
    <3>14. CASE InterruptCpu(p) BY <3>14, SMTT("r30") DEF InterruptCpu, TlbOthers
    <3>15. CASE \E cpu \in Processor : WaitForCpuQuiescence(p, cpu) BY <3>15, SMTT("r30") DEF WaitForCpuQuiescence, TlbOthers
    <3>16. CASE ExitQuiescenceLoop(p) BY <3>16, SMTT("r30") DEF ExitQuiescenceLoop, TlbOthers
    <3>17. CASE \E e \in PageEntry : UpdatePageEntry(p, e) BY <3>17, SMTT("r30") DEF UpdatePageEntry, TlbOthers
    <3>18. CASE MaybeRefreshOwnTlb(p) BY <3>18, SMTT("r30") DEF MaybeRefreshOwnTlb, TlbOthers
    <3>19. CASE UnlockPmap(p) BY <3>19, SMTT("r30") DEF UnlockPmap, TlbOthers
    <3>20. CASE ReactivateInitiator(p) BY <3>20, SMTT("r30") DEF ReactivateInitiator, TlbOthers
    <3>21. CASE CheckActionNeeded(p) BY <3>21, SMTT("r30") DEF CheckActionNeeded, TlbOthers
    <3>22. CASE DeactivateResponder(p) BY <3>22, SMTT("r30") DEF DeactivateResponder, TlbOthers
    <3>23. CASE AcquireResponderActionLock(p) BY <3>23, SMTT("r30") DEF AcquireResponderActionLock, TlbOthers
    <3>24. CASE RefreshTlbFromPmap(p) BY <3>24, SMTT("r30") DEF RefreshTlbFromPmap, TlbOthers
    <3>25. CASE ClearActionNeeded(p) BY <3>25, SMTT("r30") DEF ClearActionNeeded, TlbOthers
    <3>26. CASE UnlockResponderAction(p) BY <3>26, SMTT("r30") DEF UnlockResponderAction, TlbOthers
    <3>27. CASE ReactivateResponder(p) BY <3>27, SMTT("r30") DEF ReactivateResponder, TlbOthers
    <3>. QED BY <2>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10,
                <3>11, <3>12, <3>13, <3>14, <3>15, <3>16, <3>17, <3>18, <3>19, <3>20,
                <3>21, <3>22, <3>23, <3>24, <3>25, <3>26, <3>27, Zenon DEF Step
  <2>. QED BY <2>2, <2>3, Zenon
<1>. QED BY <1>1, <1>2, Zenon

LEMMA TlbLWF ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbWFS(q)
BY Isa DEF TlbL, TlbWFAll, TlbWFS

LEMMA TlbLSFBoot ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbSFB(q)
BY Isa DEF TlbL, TlbSFBootAll, TlbSFB

LEMMA TlbLSFPmap ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbSFP(q)
BY Isa DEF TlbL, TlbSFPmapAll, TlbSFP

LEMMA TlbLSFResp ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbSFR(q)
BY Isa DEF TlbL, TlbSFRespAll, TlbSFR

LEMMA TlbSafeInv == SafetySpec => []TlbInv
<1>1. TlbInv /\ [Next]_vars => TlbInv' BY TlbNextInv, TlbStutInv, Zenon
<1>. QED BY TlbInitInv, <1>1, PTL DEF SafetySpec

LEMMA TlbSpecL == Spec => TlbL
<1>1. Spec => []TlbInv BY TlbSafeInv, PTL DEF Spec
<1>2. Spec => [][Next]_vars BY PTL DEF Spec, SafetySpec
<1>3. Spec => TlbWFAll /\ TlbSFBootAll /\ TlbSFPmapAll /\ TlbSFRespAll
  BY PTL DEF Spec, TlbWFAll, TlbSFBootAll, TlbSFPmapAll, TlbSFRespAll
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TlbL

TlbTD(q) == {c \in Processor : todo[q][c]}
TlbTDC(q) == TlbFS!Cardinality(TlbTD(q))

LEMMA TlbTDFin ==
  ASSUME TlbInv, NEW q \in Processor
  PROVE  /\ TlbFS!IsFiniteSet(TlbTD(q))
         /\ TlbTDC(q) \in TlbFS!Nat
<1>1. TlbTD(q) \subseteq TlbNonBoot BY SMTT("r10") DEF TlbInv, TlbInvRest, TlbTodoInv, TlbTD, TlbNonBoot, TlbTypeOK
<1>2. TlbFS!IsFiniteSet(TlbNonBoot) BY Zenon DEF TlbInv
<1>3. TlbFS!IsFiniteSet(TlbTD(q)) BY <1>1, <1>2, TlbFS!FS_Subset, Zenon
<1>. QED BY <1>3, TlbFS!FS_CardinalityType, Zenon DEF TlbTDC

LEMMA TlbTDCZero ==
  ASSUME TlbInv, NEW q \in Processor
  PROVE  (TlbTDC(q) = 0) <=> (\A c \in Processor : ~todo[q][c])
<1>1. TlbFS!IsFiniteSet(TlbTD(q)) BY TlbTDFin, Zenon
<1>2. (TlbTDC(q) = 0) <=> (TlbTD(q) = {}) BY <1>1, TlbFS!FS_EmptySet, Zenon DEF TlbTDC
<1>3. (TlbTD(q) = {}) <=> (\A c \in Processor : ~todo[q][c]) BY SMTT("r10") DEF TlbTD
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbTDCSame ==
  ASSUME NEW q \in Processor, todo'[q] = todo[q]
  PROVE  TlbTDC(q)' = TlbTDC(q)
<1>1. TlbTD(q)' = TlbTD(q) BY SMTT("r10") DEF TlbTD
<1>. QED BY <1>1, Zenon DEF TlbTDC

LEMMA TlbTDCDec ==
  ASSUME TlbInv, NEW q \in Processor, NEW cpu \in Processor, todo[q][cpu],
         todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
  PROVE  /\ TlbTDC(q)' \in TlbFS!Nat
         /\ TlbTDC(q) = TlbFS!+(TlbTDC(q)', 1)
<1>1. TlbFS!IsFiniteSet(TlbTD(q)) BY TlbTDFin, Zenon
<1>2. todo[q] \in [Processor -> BOOLEAN] BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>3. TlbTD(q)' = TlbTD(q) \ {cpu} BY <1>2, SMTT("r10") DEF TlbTD
<1>4. cpu \in TlbTD(q) BY SMTT("r10") DEF TlbTD
<1>5. /\ TlbFS!IsFiniteSet(TlbTD(q) \ {cpu})
      /\ TlbFS!Cardinality(TlbTD(q) \ {cpu}) = TlbFS!-(TlbFS!Cardinality(TlbTD(q)), 1)
  BY <1>1, <1>4, TlbFS!FS_RemoveElement, Zenon
<1>6. TlbFS!Cardinality(TlbTD(q)) \in TlbFS!Nat BY <1>1, TlbFS!FS_CardinalityType, Zenon
<1>7. TlbFS!Cardinality(TlbTD(q) \ {cpu}) \in TlbFS!Nat BY <1>5, TlbFS!FS_CardinalityType, Zenon
<1>8. TlbFS!Cardinality(TlbTD(q)) # 0 BY <1>1, <1>4, TlbFS!FS_EmptySet, Zenon
<1>. QED BY <1>3, <1>5, <1>6, <1>7, <1>8, SMTT("r10") DEF TlbTDC

LEMMA TlbAtBoot ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = Boot, Step(q)
  PROVE  /\ pc'[q] = MainCheck
         /\ \E m \in PMap : ~plock[m]
<1>1. BootStep(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, BootStep, BootProcessor

LEMMA TlbAtMC ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainCheck, Step(q)
  PROVE  pc'[q] = MainChoose
<1>1. MainCheckTlb(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, MainCheckTlb

LEMMA TlbAtMCh ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainChoose, Step(q)
  PROVE  pc'[q] = InitiatorDeactivate \/ pc'[q] = MainHandleInterrupt
<1>1. ChooseInitiator(q) \/ SkipInitiator(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, ChooseInitiator, SkipInitiator

LEMMA TlbAtMHI ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainHandleInterrupt, Step(q)
  PROVE  pc'[q] = IF interrupt[q] THEN ResponderCheck ELSE MainCheck
<1>1. HandleInterrupt(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, HandleInterrupt

LEMMA TlbAtIDe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorDeactivate, Step(q)
  PROVE  pc'[q] = InitiatorLockPmap
<1>1. \E m \in PMap : BeginShootdown(q, m) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, BeginShootdown

LEMMA TlbAtILP ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorLockPmap, Step(q)
  PROVE  /\ ~plock[writepmap[q]]
         /\ pc'[q] = InitiatorForSend
         /\ writepmap'[q] = writepmap[q]
<1>1. AcquirePmapLock(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, AcquirePmapLock

LEMMA TlbAtIFS ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorForSend, Step(q)
  PROVE  /\ writepmap'[q] = writepmap[q]
         /\ \/ /\ pc'[q] = InitiatorCheckCpuPmap
               /\ \E cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
            \/ /\ pc'[q] = InitiatorWaitForQuiescence
               /\ \A cpu \in Processor : ~todo[q][cpu]
<1>1. (\E cpu \in Processor : SelectShootdownCpu(q, cpu)) \/ ExitShootdownCpuLoop(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, SelectShootdownCpu, ExitShootdownCpuLoop

LEMMA TlbAtICC ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorCheckCpuPmap, Step(q)
  PROVE  /\ pc'[q] = InitiatorLockAction \/ pc'[q] = InitiatorForSend
         /\ todo'[q] = todo[q] /\ writepmap'[q] = writepmap[q]
<1>1. CheckCpuPmap(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, CheckCpuPmap

LEMMA TlbAtILA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorLockAction, Step(q)
  PROVE  /\ ~actionlock[currentcpu[q]]
         /\ pc'[q] = InitiatorSetActionNeeded
         /\ todo'[q] = todo[q] /\ writepmap'[q] = writepmap[q]
<1>1. AcquireActionLockForCpu(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, AcquireActionLockForCpu

LEMMA TlbAtISA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorSetActionNeeded, Step(q)
  PROVE  /\ pc'[q] = InitiatorUnlockAction
         /\ todo'[q] = todo[q] /\ writepmap'[q] = writepmap[q]
<1>1. SetActionNeeded(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, SetActionNeeded

LEMMA TlbAtIUA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUnlockAction, Step(q)
  PROVE  /\ pc'[q] = InitiatorInterrupt
         /\ todo'[q] = todo[q] /\ writepmap'[q] = writepmap[q]
<1>1. UnlockActionForCpu(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, UnlockActionForCpu

LEMMA TlbAtIIn ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorInterrupt, Step(q)
  PROVE  /\ pc'[q] = InitiatorForSend
         /\ todo'[q] = todo[q] /\ writepmap'[q] = writepmap[q]
<1>1. InterruptCpu(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, InterruptCpu

LEMMA TlbAtIWQ ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorWaitForQuiescence, Step(q)
  PROVE  /\ writepmap'[q] = writepmap[q]
         /\ \/ /\ pc'[q] = InitiatorWaitForQuiescence
               /\ \E cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
            \/ /\ pc'[q] = InitiatorUpdateEntry
               /\ \A cpu \in Processor : ~todo[q][cpu]
<1>1. (\E cpu \in Processor : WaitForCpuQuiescence(q, cpu)) \/ ExitQuiescenceLoop(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, WaitForCpuQuiescence, ExitQuiescenceLoop

LEMMA TlbAtIUE ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUpdateEntry, Step(q)
  PROVE  pc'[q] = InitiatorMaybeRefreshOwnTlb /\ writepmap'[q] = writepmap[q]
<1>1. \E e \in PageEntry : UpdatePageEntry(q, e) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, UpdatePageEntry

LEMMA TlbAtIMR ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorMaybeRefreshOwnTlb, Step(q)
  PROVE  pc'[q] = InitiatorUnlockPmap /\ writepmap'[q] = writepmap[q]
<1>1. MaybeRefreshOwnTlb(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, MaybeRefreshOwnTlb

LEMMA TlbAtIUP ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUnlockPmap, Step(q)
  PROVE  pc'[q] = InitiatorReactivate /\ plock'[writepmap[q]] = FALSE
<1>1. UnlockPmap(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, UnlockPmap

LEMMA TlbAtIRe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorReactivate, Step(q)
  PROVE  pc'[q] = MainHandleInterrupt
<1>1. ReactivateInitiator(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, ReactivateInitiator

LEMMA TlbAtRCh ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderCheck, Step(q)
  PROVE  pc'[q] = IF actionneeded[q] THEN ResponderDeactivate ELSE MainCheck
<1>1. CheckActionNeeded(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, CheckActionNeeded

LEMMA TlbAtRDe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderDeactivate, Step(q)
  PROVE  pc'[q] = ResponderLockAction
<1>1. DeactivateResponder(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, DeactivateResponder

LEMMA TlbAtRLA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderLockAction, Step(q)
  PROVE  ~plock[userpmap[q]] /\ pc'[q] = ResponderRefreshTlb
<1>1. AcquireResponderActionLock(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, AcquireResponderActionLock

LEMMA TlbAtRRT ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderRefreshTlb, Step(q)
  PROVE  pc'[q] = ResponderClearActionNeeded
<1>1. RefreshTlbFromPmap(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, RefreshTlbFromPmap

LEMMA TlbAtRCA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderClearActionNeeded, Step(q)
  PROVE  pc'[q] = ResponderUnlockAction
<1>1. ClearActionNeeded(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, ClearActionNeeded

LEMMA TlbAtRUA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderUnlockAction, Step(q)
  PROVE  pc'[q] = ResponderReactivate
<1>1. UnlockResponderAction(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, UnlockResponderAction

LEMMA TlbAtRRe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderReactivate, Step(q)
  PROVE  pc'[q] = ResponderCheck
<1>1. ReactivateResponder(q) BY Zenon DEF Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>1, SMTT("r30") DEF TlbInv, TlbTypeOK, ReactivateResponder

LEMMA TlbNoEnterRLock ==
  ASSUME TlbInv, NEW c \in Processor, pc[c] \notin TlbRLock, Step(c)
  PROVE  pc'[c] \notin TlbRLock \/ (pc[c] = ResponderLockAction /\ ~plock[userpmap[c]])
BY SMTT("r30") DEF TlbInv, TlbTypeOK, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder

LEMMA TlbNonBootStep ==
  ASSUME TlbInv, NEW c \in Processor, pc[c] # Boot, Step(c)
  PROVE  pc'[c] # Boot /\ userpmap'[c] = userpmap[c]
BY SMTT("r30") DEF TlbInv, TlbTypeOK, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder

LEMMA TlbIInactStep ==
  ASSUME TlbInv, NEW c \in Processor, pc[c] \in TlbIInact, Step(c)
  PROVE  pc'[c] \in TlbIInact \/ pc'[c] = MainHandleInterrupt
BY SMTT("r30") DEF TlbInv, TlbTypeOK, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder

LEMMA TlbPLockStep ==
  ASSUME TlbInv, NEW h \in Processor, pc[h] \in TlbPLock, Step(h)
  PROVE  /\ writepmap'[h] = writepmap[h]
         /\ \/ pc'[h] \in TlbPLock
            \/ pc[h] = InitiatorUnlockPmap /\ plock'[writepmap[h]] = FALSE
BY SMTT("r30") DEF TlbInv, TlbTypeOK, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder

LEMMA TlbEnMC ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainCheck
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = MainChoose] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainChoose], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainChoose], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnMCh ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainChoose
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorDeactivate] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorDeactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorDeactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnMHI ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = MainHandleInterrupt
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = IF interrupt[q] THEN ResponderCheck ELSE MainCheck] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF interrupt[q] THEN ResponderCheck ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![q] = FALSE], currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF interrupt[q] THEN ResponderCheck ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![q] = FALSE], currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIDe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorDeactivate
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorLockPmap] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorLockPmap], userpmap, [writepmap EXCEPT ![q] = writepmap[q]], actionlock, actionneeded, [active EXCEPT ![q] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorLockPmap], userpmap, [writepmap EXCEPT ![q] = writepmap[q]], actionlock, actionneeded, [active EXCEPT ![q] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIFSa ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorForSend, NEW cpu \in Processor, todo[q][cpu]
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorCheckCpuPmap] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorCheckCpuPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, [currentcpu EXCEPT ![q] = cpu], plock, tlb, pentry, [todo EXCEPT ![q][cpu] = FALSE], error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorCheckCpuPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, [currentcpu EXCEPT ![q] = cpu], plock, tlb, pentry, [todo EXCEPT ![q][cpu] = FALSE], error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIFSb ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorForSend, \A cpu \in Processor : ~todo[q][cpu]
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorWaitForQuiescence] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorWaitForQuiescence], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![q] = [x \in Processor |-> pc[x] # Boot /\ x # q]], error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorWaitForQuiescence], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![q] = [x \in Processor |-> pc[x] # Boot /\ x # q]], error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnICC ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorCheckCpuPmap
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = IF userpmap[currentcpu[q]] = writepmap[q] THEN InitiatorLockAction ELSE InitiatorForSend] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF userpmap[currentcpu[q]] = writepmap[q] THEN InitiatorLockAction ELSE InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF userpmap[currentcpu[q]] = writepmap[q] THEN InitiatorLockAction ELSE InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnILA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorLockAction, ~actionlock[currentcpu[q]]
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorSetActionNeeded] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorSetActionNeeded], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[q]] = TRUE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorSetActionNeeded], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[q]] = TRUE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnISA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorSetActionNeeded
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorUnlockAction] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![currentcpu[q]] = TRUE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![currentcpu[q]] = TRUE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIUA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUnlockAction
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorInterrupt] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorInterrupt], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[q]] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorInterrupt], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[q]] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIIn ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorInterrupt
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorForSend] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![currentcpu[q]] = TRUE], currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![currentcpu[q]] = TRUE], currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIWQa ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorWaitForQuiescence, NEW cpu \in Processor, todo[q][cpu], ~active[cpu] \/ userpmap[cpu] # writepmap[q]
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [todo EXCEPT ![q][cpu] = FALSE] # todo BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin(pc, userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![q][cpu] = FALSE], error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin(pc, userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![q][cpu] = FALSE], error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIWQb ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorWaitForQuiescence, \A cpu \in Processor : ~todo[q][cpu]
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorUpdateEntry] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUpdateEntry], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUpdateEntry], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIUE ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUpdateEntry
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorMaybeRefreshOwnTlb] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorMaybeRefreshOwnTlb], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, [pentry EXCEPT ![writepmap[q]] = pentry[writepmap[q]]], todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorMaybeRefreshOwnTlb], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, [pentry EXCEPT ![writepmap[q]] = pentry[writepmap[q]]], todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIMR ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorMaybeRefreshOwnTlb
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorUnlockPmap] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUnlockPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, IF userpmap[q] = writepmap[q] THEN [tlb EXCEPT ![q] = pentry[writepmap[q]]] ELSE tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorUnlockPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, IF userpmap[q] = writepmap[q] THEN [tlb EXCEPT ![q] = pentry[writepmap[q]]] ELSE tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIUP ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorUnlockPmap
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorReactivate] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorReactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, [plock EXCEPT ![writepmap[q]] = FALSE], tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = InitiatorReactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, [plock EXCEPT ![writepmap[q]] = FALSE], tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnIRe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorReactivate
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = MainHandleInterrupt] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainHandleInterrupt], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainHandleInterrupt], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRCh ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderCheck
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = IF actionneeded[q] THEN ResponderDeactivate ELSE MainCheck] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF actionneeded[q] THEN ResponderDeactivate ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = IF actionneeded[q] THEN ResponderDeactivate ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRDe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderDeactivate
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderLockAction] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderLockAction], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderLockAction], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRRT ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderRefreshTlb
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderClearActionNeeded] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderClearActionNeeded], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, [tlb EXCEPT ![q] = pentry[userpmap[q]]], pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderClearActionNeeded], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, [tlb EXCEPT ![q] = pentry[userpmap[q]]], pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRCA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderClearActionNeeded
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderUnlockAction] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![q] = FALSE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![q] = FALSE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRUA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderUnlockAction
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderReactivate] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderReactivate], userpmap, writepmap, [actionlock EXCEPT ![q] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderReactivate], userpmap, writepmap, [actionlock EXCEPT ![q] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnRRe ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderReactivate
  PROVE  ENABLED <<Step(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderCheck] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderCheck], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = ResponderCheck], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![q] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error)) => ENABLED <<Step(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator, SkipInitiator,
  HandleInterrupt, BeginShootdown, AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop,
  CheckCpuPmap, AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
  WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb, UnlockPmap,
  ReactivateInitiator, CheckActionNeeded, DeactivateResponder, AcquireResponderActionLock,
  RefreshTlbFromPmap, ClearActionNeeded, UnlockResponderAction, ReactivateResponder
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnBoot ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = Boot, NEW m \in PMap, ~plock[m]
  PROVE  ENABLED <<BootStep(q)>>_vars
<1>1. [pc EXCEPT ![q] = MainCheck] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>2. ENABLED (<<BootStep(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainCheck], [userpmap EXCEPT ![q] = m],
        writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock,
        [tlb EXCEPT ![q] = pentry[m]], pentry, todo, error))
  BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, TlbPin, BootStep, BootProcessor
<1>3. ENABLED (<<BootStep(q)>>_vars /\ TlbPin([pc EXCEPT ![q] = MainCheck], [userpmap EXCEPT ![q] = m],
        writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock,
        [tlb EXCEPT ![q] = pentry[m]], pentry, todo, error)) => ENABLED <<BootStep(q)>>_vars
  BY ExpandENABLED, IsaMT("(-) (rule impI, (erule exE)+, (erule conjE)+, (rule exI)+, rule conjI, assumption, assumption)", 120) DEF vars, TlbPin, BootStep, BootProcessor
<1>. QED BY <1>2, <1>3, Zenon

LEMMA TlbEnILP ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorLockPmap, ~plock[writepmap[q]]
  PROVE  ENABLED <<AcquirePmapLock(q)>>_vars
<1>1. [pc EXCEPT ![q] = InitiatorForSend] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>. QED BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, AcquirePmapLock

LEMMA TlbEnRLA ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = ResponderLockAction, ~plock[userpmap[q]]
  PROVE  ENABLED <<AcquireResponderActionLock(q)>>_vars
<1>1. [pc EXCEPT ![q] = ResponderRefreshTlb] # pc BY SMTT("r10") DEF TlbInv, TlbTypeOK
<1>. QED BY <1>1, ExpandENABLED, SMTT("r30") DEF TlbInv, TlbTypeOK, vars, AcquireResponderActionLock

LEMMA TlbWMC ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtMC(q)
<1>1. TlbInv /\ (pc[q] = MainCheck) /\ [Next]_vars => (pc[q] = MainCheck)' \/ (pc[q] = MainChoose)'
  BY TlbFrame, TlbAtMC, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = MainCheck) /\ <<Step(q)>>_vars => (pc[q] = MainChoose)'
  BY TlbAtMC, Zenon
<1>3. TlbInv /\ (pc[q] = MainCheck) => ENABLED <<Step(q)>>_vars
  BY TlbEnMC, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtMC, TlbWFS

LEMMA TlbWMCh ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtMCh(q)
<1>1. TlbInv /\ (pc[q] = MainChoose) /\ [Next]_vars => (pc[q] = MainChoose)' \/ (pc[q] = InitiatorDeactivate \/ pc[q] = MainHandleInterrupt)'
  BY TlbFrame, TlbAtMCh, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = MainChoose) /\ <<Step(q)>>_vars => (pc[q] = InitiatorDeactivate \/ pc[q] = MainHandleInterrupt)'
  BY TlbAtMCh, Zenon
<1>3. TlbInv /\ (pc[q] = MainChoose) => ENABLED <<Step(q)>>_vars
  BY TlbEnMCh, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtMCh, TlbWFS

LEMMA TlbWMHI ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = MainHandleInterrupt, pc[q] = ResponderCheck \/ pc[q] = MainCheck)
<1>1. TlbInv /\ (pc[q] = MainHandleInterrupt) /\ [Next]_vars => (pc[q] = MainHandleInterrupt)' \/ (pc[q] = ResponderCheck \/ pc[q] = MainCheck)'
  BY TlbFrame, TlbAtMHI, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = MainHandleInterrupt) /\ <<Step(q)>>_vars => (pc[q] = ResponderCheck \/ pc[q] = MainCheck)'
  BY TlbAtMHI, Zenon
<1>3. TlbInv /\ (pc[q] = MainHandleInterrupt) => ENABLED <<Step(q)>>_vars
  BY TlbEnMHI, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWMHIi ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtMHIi(q)
<1>1. TlbInv /\ (pc[q] = MainHandleInterrupt /\ interrupt[q]) /\ [Next]_vars => (pc[q] = MainHandleInterrupt /\ interrupt[q])' \/ (pc[q] = ResponderCheck)'
  BY TlbFrame, TlbAtMHI, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = MainHandleInterrupt /\ interrupt[q]) /\ <<Step(q)>>_vars => (pc[q] = ResponderCheck)'
  BY TlbAtMHI, Zenon
<1>3. TlbInv /\ (pc[q] = MainHandleInterrupt /\ interrupt[q]) => ENABLED <<Step(q)>>_vars
  BY TlbEnMHI, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtMHIi, TlbWFS

LEMMA TlbWIDe ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtIDe(q)
<1>1. TlbInv /\ (pc[q] = InitiatorDeactivate) /\ [Next]_vars => (pc[q] = InitiatorDeactivate)' \/ (pc[q] = InitiatorLockPmap)'
  BY TlbFrame, TlbAtIDe, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorDeactivate) /\ <<Step(q)>>_vars => (pc[q] = InitiatorLockPmap)'
  BY TlbAtIDe, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorDeactivate) => ENABLED <<Step(q)>>_vars
  BY TlbEnIDe, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtIDe, TlbWFS

LEMMA TlbWIUE ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorUpdateEntry, pc[q] = InitiatorMaybeRefreshOwnTlb)
<1>1. TlbInv /\ (pc[q] = InitiatorUpdateEntry) /\ [Next]_vars => (pc[q] = InitiatorUpdateEntry)' \/ (pc[q] = InitiatorMaybeRefreshOwnTlb)'
  BY TlbFrame, TlbAtIUE, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorUpdateEntry) /\ <<Step(q)>>_vars => (pc[q] = InitiatorMaybeRefreshOwnTlb)'
  BY TlbAtIUE, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorUpdateEntry) => ENABLED <<Step(q)>>_vars
  BY TlbEnIUE, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIMR ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorMaybeRefreshOwnTlb, pc[q] = InitiatorUnlockPmap)
<1>1. TlbInv /\ (pc[q] = InitiatorMaybeRefreshOwnTlb) /\ [Next]_vars => (pc[q] = InitiatorMaybeRefreshOwnTlb)' \/ (pc[q] = InitiatorUnlockPmap)'
  BY TlbFrame, TlbAtIMR, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorMaybeRefreshOwnTlb) /\ <<Step(q)>>_vars => (pc[q] = InitiatorUnlockPmap)'
  BY TlbAtIMR, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorMaybeRefreshOwnTlb) => ENABLED <<Step(q)>>_vars
  BY TlbEnIMR, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIUP ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorUnlockPmap, pc[q] = InitiatorReactivate)
<1>1. TlbInv /\ (pc[q] = InitiatorUnlockPmap) /\ [Next]_vars => (pc[q] = InitiatorUnlockPmap)' \/ (pc[q] = InitiatorReactivate)'
  BY TlbFrame, TlbAtIUP, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorUnlockPmap) /\ <<Step(q)>>_vars => (pc[q] = InitiatorReactivate)'
  BY TlbAtIUP, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorUnlockPmap) => ENABLED <<Step(q)>>_vars
  BY TlbEnIUP, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIRe ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorReactivate, pc[q] = MainHandleInterrupt)
<1>1. TlbInv /\ (pc[q] = InitiatorReactivate) /\ [Next]_vars => (pc[q] = InitiatorReactivate)' \/ (pc[q] = MainHandleInterrupt)'
  BY TlbFrame, TlbAtIRe, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorReactivate) /\ <<Step(q)>>_vars => (pc[q] = MainHandleInterrupt)'
  BY TlbAtIRe, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorReactivate) => ENABLED <<Step(q)>>_vars
  BY TlbEnIRe, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWRCh ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = ResponderCheck, pc[q] = ResponderDeactivate \/ pc[q] = MainCheck)
<1>1. TlbInv /\ (pc[q] = ResponderCheck) /\ [Next]_vars => (pc[q] = ResponderCheck)' \/ (pc[q] = ResponderDeactivate \/ pc[q] = MainCheck)'
  BY TlbFrame, TlbAtRCh, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderCheck) /\ <<Step(q)>>_vars => (pc[q] = ResponderDeactivate \/ pc[q] = MainCheck)'
  BY TlbAtRCh, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderCheck) => ENABLED <<Step(q)>>_vars
  BY TlbEnRCh, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWRChA ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRChA(q)
<1>1. TlbInv /\ (pc[q] = ResponderCheck /\ actionneeded[q]) /\ [Next]_vars => (pc[q] = ResponderCheck /\ actionneeded[q])' \/ (pc[q] = ResponderDeactivate)'
  BY TlbFrame, TlbAtRCh, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderCheck /\ actionneeded[q]) /\ <<Step(q)>>_vars => (pc[q] = ResponderDeactivate)'
  BY TlbAtRCh, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderCheck /\ actionneeded[q]) => ENABLED <<Step(q)>>_vars
  BY TlbEnRCh, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRChA, TlbWFS

LEMMA TlbWRDe ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRDe(q)
<1>1. TlbInv /\ (pc[q] = ResponderDeactivate) /\ [Next]_vars => (pc[q] = ResponderDeactivate)' \/ (pc[q] = ResponderLockAction)'
  BY TlbFrame, TlbAtRDe, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderDeactivate) /\ <<Step(q)>>_vars => (pc[q] = ResponderLockAction)'
  BY TlbAtRDe, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderDeactivate) => ENABLED <<Step(q)>>_vars
  BY TlbEnRDe, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRDe, TlbWFS

LEMMA TlbWRRT ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRRT(q)
<1>1. TlbInv /\ (pc[q] = ResponderRefreshTlb) /\ [Next]_vars => (pc[q] = ResponderRefreshTlb)' \/ (pc[q] = ResponderClearActionNeeded)'
  BY TlbFrame, TlbAtRRT, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderRefreshTlb) /\ <<Step(q)>>_vars => (pc[q] = ResponderClearActionNeeded)'
  BY TlbAtRRT, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderRefreshTlb) => ENABLED <<Step(q)>>_vars
  BY TlbEnRRT, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRRT, TlbWFS

LEMMA TlbWRCA ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRCA(q)
<1>1. TlbInv /\ (pc[q] = ResponderClearActionNeeded) /\ [Next]_vars => (pc[q] = ResponderClearActionNeeded)' \/ (pc[q] = ResponderUnlockAction)'
  BY TlbFrame, TlbAtRCA, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderClearActionNeeded) /\ <<Step(q)>>_vars => (pc[q] = ResponderUnlockAction)'
  BY TlbAtRCA, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderClearActionNeeded) => ENABLED <<Step(q)>>_vars
  BY TlbEnRCA, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRCA, TlbWFS

LEMMA TlbWRUA ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRUA(q)
<1>1. TlbInv /\ (pc[q] = ResponderUnlockAction) /\ [Next]_vars => (pc[q] = ResponderUnlockAction)' \/ (pc[q] = ResponderReactivate)'
  BY TlbFrame, TlbAtRUA, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderUnlockAction) /\ <<Step(q)>>_vars => (pc[q] = ResponderReactivate)'
  BY TlbAtRUA, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderUnlockAction) => ENABLED <<Step(q)>>_vars
  BY TlbEnRUA, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRUA, TlbWFS

LEMMA TlbWRRe ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtRRe(q)
<1>1. TlbInv /\ (pc[q] = ResponderReactivate) /\ [Next]_vars => (pc[q] = ResponderReactivate)' \/ (pc[q] = ResponderCheck)'
  BY TlbFrame, TlbAtRRe, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderReactivate) /\ <<Step(q)>>_vars => (pc[q] = ResponderCheck)'
  BY TlbAtRRe, Zenon
<1>3. TlbInv /\ (pc[q] = ResponderReactivate) => ENABLED <<Step(q)>>_vars
  BY TlbEnRRe, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLtRRe, TlbWFS

LEMMA TlbWIUPm ==
  ASSUME NEW q \in Processor, NEW m
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m, ~plock[m])
<1>1. TlbInv /\ (pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m) /\ [Next]_vars => (pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m)' \/ (~plock[m])'
  BY TlbFrame, TlbAtIUP, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m) /\ <<Step(q)>>_vars => (~plock[m])'
  BY TlbAtIUP, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m) => ENABLED <<Step(q)>>_vars
  BY TlbEnIUP, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWICCn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n), (pc[q] = InitiatorLockAction \/ pc[q] = InitiatorForSend) /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n)) /\ [Next]_vars => (pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n))' \/ ((pc[q] = InitiatorLockAction \/ pc[q] = InitiatorForSend) /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbFrame, TlbAtICC, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n)) /\ <<Step(q)>>_vars => ((pc[q] = InitiatorLockAction \/ pc[q] = InitiatorForSend) /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbAtICC, TlbTDCSame, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n)) => ENABLED <<Step(q)>>_vars
  BY TlbEnICC, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWISAn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n), pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)) /\ [Next]_vars => (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))' \/ (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbFrame, TlbAtISA, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)) /\ <<Step(q)>>_vars => (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbAtISA, TlbTDCSame, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)) => ENABLED <<Step(q)>>_vars
  BY TlbEnISA, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIUAn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n), pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n)) /\ [Next]_vars => (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n))' \/ (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbFrame, TlbAtIUA, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n)) /\ <<Step(q)>>_vars => (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbAtIUA, TlbTDCSame, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n)) => ENABLED <<Step(q)>>_vars
  BY TlbEnIUA, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIInn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n), pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n)) /\ [Next]_vars => (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n))' \/ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbFrame, TlbAtIIn, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n)) /\ <<Step(q)>>_vars => (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbAtIIn, TlbTDCSame, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n)) => ENABLED <<Step(q)>>_vars
  BY TlbEnIIn, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbStepIFS ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, pc[q] = InitiatorForSend,
         TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)), Step(q)
  PROVE  \/ pc'[q] = InitiatorWaitForQuiescence
         \/ pc'[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q)', n)
<1>1. CASE pc'[q] = InitiatorWaitForQuiescence BY <1>1, Zenon
<1>2. CASE /\ pc'[q] = InitiatorCheckCpuPmap
           /\ \E cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
  <2>1. PICK cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
    BY <1>2, Zenon
  <2>2. TlbTDC(q)' \in TlbFS!Nat /\ TlbTDC(q) = TlbFS!+(TlbTDC(q)', 1) BY <2>1, TlbTDCDec, Zenon
  <2>3. TlbFS!\leq(TlbTDC(q)', n) BY <2>2, SMTT("r10")
  <2>. QED BY <1>2, <2>3, Zenon
<1>. QED BY <1>1, <1>2, TlbAtIFS, Zenon

LEMMA TlbStepIFS0 ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorForSend, TlbFS!\leq(TlbTDC(q), 0), Step(q)
  PROVE  pc'[q] = InitiatorWaitForQuiescence
<1>1. TlbTDC(q) \in TlbFS!Nat BY TlbTDFin, Zenon
<1>2. TlbTDC(q) = 0 BY <1>1, SMTT("r10")
<1>3. \A cpu \in Processor : ~todo[q][cpu] BY <1>2, TlbTDCZero, Zenon
<1>. QED BY <1>3, TlbAtIFS, Zenon

LEMMA TlbZeroNoTodo ==
  ASSUME TlbInv, NEW q \in Processor, TlbFS!\leq(TlbTDC(q), 0)
  PROVE  \A cpu \in Processor : ~todo[q][cpu]
<1>1. TlbTDC(q) \in TlbFS!Nat BY TlbTDFin, Zenon
<1>2. TlbTDC(q) = 0 BY <1>1, SMTT("r10")
<1>. QED BY <1>2, TlbTDCZero, Zenon

LEMMA TlbWIFSn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)),
                          \/ pc[q] = InitiatorWaitForQuiescence
                          \/ pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1))) /\ [Next]_vars
        => \/ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)))'
           \/ (\/ pc[q] = InitiatorWaitForQuiescence
               \/ pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbFrame, TlbStepIFS, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1))) /\ <<Step(q)>>_vars
        => (\/ pc[q] = InitiatorWaitForQuiescence
            \/ pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbStepIFS, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1))) => ENABLED <<Step(q)>>_vars
  BY TlbEnIFSa, TlbEnIFSb, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWIFS0 ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0),
                          pc[q] = InitiatorWaitForQuiescence)
<1>1. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0)) /\ [Next]_vars
        => (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0))' \/ (pc[q] = InitiatorWaitForQuiescence)'
  BY TlbFrame, TlbStepIFS0, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0)) /\ <<Step(q)>>_vars
        => (pc[q] = InitiatorWaitForQuiescence)'
  BY TlbStepIFS0, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0)) => ENABLED <<Step(q)>>_vars
  BY TlbZeroNoTodo, TlbEnIFSb, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbStepIWQ0 ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorWaitForQuiescence, TlbFS!\leq(TlbTDC(q), 0), Step(q)
  PROVE  pc'[q] = InitiatorUpdateEntry
BY TlbZeroNoTodo, TlbAtIWQ, Zenon

LEMMA TlbWIWQ0 ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0),
                          pc[q] = InitiatorUpdateEntry)
<1>1. TlbInv /\ (pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0)) /\ [Next]_vars
        => (pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0))' \/ (pc[q] = InitiatorUpdateEntry)'
  BY TlbFrame, TlbStepIWQ0, TlbTDCSame, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0)) /\ <<Step(q)>>_vars
        => (pc[q] = InitiatorUpdateEntry)'
  BY TlbStepIWQ0, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0)) => ENABLED <<Step(q)>>_vars
  BY TlbZeroNoTodo, TlbEnIWQb, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

(***************************************************************************)
(* InitiatorLockAction: the action lock of the target cpu becomes free.    *)
(***************************************************************************)
LEMMA TlbLAStab ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor,
         pc[q] = InitiatorLockAction, TlbFS!\leq(TlbTDC(q), n), currentcpu[q] = c, [Next]_vars
  PROVE  \/ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c)'
         \/ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))'
BY TlbFrame, TlbAtILA, TlbTDCSame, Zenon DEF TlbOthers

LEMMA TlbLANoRLock ==
  ASSUME TlbInv, NEW q \in Processor, NEW c \in Processor,
         pc[q] = InitiatorLockAction, currentcpu[q] = c, pc[c] \notin TlbRLock, [Next]_vars
  PROVE  pc'[c] \notin TlbRLock
<1>1. plock[userpmap[c]]
  BY SMTT("r30") DEF TlbInv, TlbInvRest, TlbMatchInv, TlbPLInv, TlbTypeOK
<1>2. CASE Step(c) BY <1>1, <1>2, TlbNoEnterRLock, Zenon
<1>3. CASE TlbOthers(c) BY <1>3, Zenon DEF TlbOthers
<1>. QED BY <1>2, <1>3, TlbFrame, Zenon

LEMMA TlbLAFree ==
  ASSUME TlbInv, NEW q \in Processor, pc[q] = InitiatorLockAction, pc[currentcpu[q]] \notin TlbRLock
  PROVE  ~actionlock[currentcpu[q]]
BY SMTT("r30") DEF TlbInv, TlbInvRest, TlbALInv, TlbMatchInv, TlbPLUniq, TlbTypeOK

LEMMA TlbWLAc ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                            /\ pc[c] \notin TlbRLock,
                          pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbInv /\ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                   /\ pc[c] \notin TlbRLock) /\ [Next]_vars
        => \/ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                 /\ pc[c] \notin TlbRLock)'
           \/ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbLAStab, TlbLANoRLock, Zenon
<1>2. TlbInv /\ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                   /\ pc[c] \notin TlbRLock) /\ <<Step(q)>>_vars
        => (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbAtILA, TlbTDCSame, Zenon
<1>3. TlbInv /\ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                   /\ pc[c] \notin TlbRLock) => ENABLED <<Step(q)>>_vars
  BY TlbLAFree, TlbEnILA, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWLAcAll ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c,
                          pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                         /\ pc[c] \notin TlbRLock,
                       pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWLAc, Zenon
<1>2. TlbInv /\ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c) /\ [Next]_vars
        => \/ (pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c)'
           \/ (pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))'
  BY TlbLAStab, Zenon
<1>3. TlbL => TlbLtRRT(c) BY TlbWRRT, Zenon
<1>4. TlbL => TlbLtRCA(c) BY TlbWRCA, Zenon
<1>5. TlbL => TlbLtRUA(c) BY TlbWRUA, Zenon
<1>6. \/ pc[c] \notin TlbRLock
      \/ pc[c] = ResponderRefreshTlb
      \/ pc[c] = ResponderClearActionNeeded
      \/ pc[c] = ResponderUnlockAction
  BY Zenon
<1>7. pc[c] = ResponderReactivate => pc[c] \notin TlbRLock BY Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, PTL DEF TlbL, TlbLeads, TlbLtRRT, TlbLtRCA, TlbLtRUA

LEMMA TlbWILAn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n),
                          pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
<1>1. \A c \in Processor :
        TlbL => [](pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                   => <>(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)))
  <2> SUFFICES ASSUME NEW c \in Processor
                 PROVE  TlbL => [](pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                                  => <>(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)))
    BY Zenon
  <2>2. TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c,
                         pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
    BY TlbWLAcAll, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLeads
<1>2. TlbL => [](\A c \in Processor :
                   pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
                   => <>(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)))
  BY <1>1, Isa
<1>3. (\A c \in Processor :
         pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n) /\ currentcpu[q] = c
         => <>(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)))
      => (TlbInv /\ pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n)
          => <>(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n)))
  <2>1. TlbInv => currentcpu[q] \in Processor BY SMTT("r10") DEF TlbInv, TlbTypeOK
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLeads

(***************************************************************************)
(* InitiatorWaitForQuiescence: some cpu c in the todo set of q eventually  *)
(* becomes permanently inactive (or q's step is enabled anyway).           *)
(***************************************************************************)
TlbWP(q, n, c) ==
  /\ pc[q] = InitiatorWaitForQuiescence
  /\ TlbTDC(q) = TlbFS!+(n, 1)
  /\ todo[q][c]
TlbWQ(q, n) ==
  \/ pc[q] = InitiatorUpdateEntry
  \/ pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n)

LEMMA TlbWQStep ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor,
         TlbWP(q, n, c), Step(q)
  PROVE  TlbWQ(q, n)'
<1>1. \/ /\ pc'[q] = InitiatorWaitForQuiescence
         /\ \E cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
      \/ pc'[q] = InitiatorUpdateEntry
  BY TlbAtIWQ, Zenon DEF TlbWP
<1>2. CASE pc'[q] = InitiatorUpdateEntry BY <1>2, Zenon DEF TlbWQ
<1>3. CASE /\ pc'[q] = InitiatorWaitForQuiescence
           /\ \E cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
  <2>1. PICK cpu \in Processor : todo[q][cpu] /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
    BY <1>3, Zenon
  <2>2. TlbTDC(q)' \in TlbFS!Nat /\ TlbTDC(q) = TlbFS!+(TlbTDC(q)', 1) BY <2>1, TlbTDCDec, Zenon
  <2>3. TlbFS!\leq(TlbTDC(q)', n) BY <2>2, SMTT("r10") DEF TlbWP
  <2>. QED BY <1>3, <2>3, Zenon DEF TlbWQ
<1>. QED BY <1>1, <1>2, <1>3, Zenon

LEMMA TlbWQStab ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor,
         TlbWP(q, n, c), [Next]_vars
  PROVE  TlbWP(q, n, c)' \/ TlbWQ(q, n)'
<1>1. CASE Step(q) BY <1>1, TlbWQStep, Zenon
<1>2. CASE TlbOthers(q)
  <2>1. TlbTDC(q)' = TlbTDC(q) BY <1>2, TlbTDCSame, Zenon DEF TlbOthers
  <2>. QED BY <1>2, <2>1, Zenon DEF TlbWP, TlbOthers
<1>. QED BY <1>1, <1>2, TlbFrame, Zenon

LEMMA TlbRelStab ==
  ASSUME TlbInv, NEW q \in Processor, NEW c \in Processor,
         pc[q] = InitiatorWaitForQuiescence, pc[c] # Boot, [Next]_vars
  PROVE  TlbRel(q, c)' <=> TlbRel(q, c)
<1>1. writepmap'[q] = writepmap[q]
  <2>1. CASE Step(q) BY <2>1, TlbAtIWQ, Zenon
  <2>2. CASE TlbOthers(q) BY <2>2, Zenon DEF TlbOthers
  <2>. QED BY <2>1, <2>2, TlbFrame, Zenon
<1>2. pc'[c] # Boot /\ userpmap'[c] = userpmap[c]
  <2>1. CASE Step(c) BY <2>1, TlbNonBootStep, Zenon
  <2>2. CASE TlbOthers(c) BY <2>2, Zenon DEF TlbOthers
  <2>. QED BY <2>1, <2>2, TlbFrame, Zenon
<1>. QED BY <1>1, <1>2, Zenon DEF TlbRel

LEMMA TlbWPFacts ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor, TlbWP(q, n, c)
  PROVE  /\ pc[c] # Boot
         /\ pc[q] = InitiatorWaitForQuiescence
         /\ (~TlbRel(q, c) => (~active[c] \/ userpmap[c] # writepmap[q]))
         /\ (TlbRel(q, c) => plock[userpmap[c]])
         /\ (pc[c] \in TlbIInact \cup TlbRInact => ~active[c])
BY SMTT("r30") DEF TlbWP, TlbInv, TlbInvRest, TlbTodoInv, TlbActiveInv, TlbPLInv, TlbRel, TlbTypeOK

LEMMA TlbWCStab ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor,
         TlbWP(q, n, c), TlbRel(q, c), [Next]_vars
  PROVE  (TlbWP(q, n, c) /\ TlbRel(q, c))' \/ TlbWQ(q, n)'
BY TlbWQStab, TlbRelStab, TlbWPFacts, Zenon

LEMMA TlbWQ1 ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(TlbWP(q, n, c) /\ ~TlbRel(q, c), TlbWQ(q, n))
<1>1. TlbInv /\ (TlbWP(q, n, c) /\ ~TlbRel(q, c)) /\ [Next]_vars
        => (TlbWP(q, n, c) /\ ~TlbRel(q, c))' \/ TlbWQ(q, n)'
  BY TlbWQStab, TlbRelStab, TlbWPFacts, Zenon
<1>2. TlbInv /\ (TlbWP(q, n, c) /\ ~TlbRel(q, c)) /\ <<Step(q)>>_vars => TlbWQ(q, n)'
  BY TlbWQStep, Zenon
<1>3. TlbInv /\ (TlbWP(q, n, c) /\ ~TlbRel(q, c)) => ENABLED <<Step(q)>>_vars
  <2> SUFFICES ASSUME TlbInv, TlbWP(q, n, c), ~TlbRel(q, c) PROVE ENABLED <<Step(q)>>_vars
    BY Zenon
  <2>2. pc[q] = InitiatorWaitForQuiescence /\ todo[q][c] /\ (~active[c] \/ userpmap[c] # writepmap[q])
    BY TlbWPFacts, Zenon DEF TlbWP
  <2>. QED BY <2>2, TlbEnIWQa, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWQ2 ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction, TlbWQ(q, n))
<1>1. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction) /\ [Next]_vars
        => (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction)' \/ TlbWQ(q, n)'
  <2> SUFFICES ASSUME TlbInv, TlbWP(q, n, c), TlbRel(q, c), pc[c] = ResponderLockAction, [Next]_vars
                 PROVE  (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction)' \/ TlbWQ(q, n)'
    BY Zenon
  <2>2. plock[userpmap[c]] BY TlbWPFacts, Zenon
  <2>3. pc'[c] = ResponderLockAction
    <3>1. CASE Step(c) BY <2>2, <3>1, TlbAtRLA, Zenon
    <3>2. CASE TlbOthers(c) BY <3>2, Zenon DEF TlbOthers
    <3>. QED BY <3>1, <3>2, TlbFrame, Zenon
  <2>. QED BY <2>3, TlbWCStab, Zenon
<1>2. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction) /\ <<Step(q)>>_vars
        => TlbWQ(q, n)'
  BY TlbWQStep, Zenon
<1>3. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction) => ENABLED <<Step(q)>>_vars
  <2> SUFFICES ASSUME TlbInv, TlbWP(q, n, c), TlbRel(q, c), pc[c] = ResponderLockAction
                 PROVE  ENABLED <<Step(q)>>_vars
    BY Zenon
  <2>2. pc[q] = InitiatorWaitForQuiescence /\ todo[q][c] /\ ~active[c]
    BY TlbWPFacts, Zenon DEF TlbWP, TlbRInact
  <2>. QED BY <2>2, TlbEnIWQa, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWQ3 ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact,
                          TlbWQ(q, n) \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt))
<1>1. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact) /\ [Next]_vars
        => \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact)'
           \/ (TlbWQ(q, n) \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt))'
  <2> SUFFICES ASSUME TlbInv, TlbWP(q, n, c), TlbRel(q, c), pc[c] \in TlbIInact, [Next]_vars
                 PROVE  \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact)'
                        \/ (TlbWQ(q, n) \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt))'
    BY Zenon
  <2>2. pc'[c] \in TlbIInact \/ pc'[c] = MainHandleInterrupt
    <3>1. CASE Step(c) BY <3>1, TlbIInactStep, Zenon
    <3>2. CASE TlbOthers(c) BY <3>2, Zenon DEF TlbOthers
    <3>. QED BY <3>1, <3>2, TlbFrame, Zenon
  <2>. QED BY <2>2, TlbWCStab, Zenon
<1>2. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact) /\ <<Step(q)>>_vars
        => (TlbWQ(q, n) \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt))'
  BY TlbWQStep, Zenon
<1>3. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact) => ENABLED <<Step(q)>>_vars
  <2> SUFFICES ASSUME TlbInv, TlbWP(q, n, c), TlbRel(q, c), pc[c] \in TlbIInact
                 PROVE  ENABLED <<Step(q)>>_vars
    BY Zenon
  <2>2. pc[q] = InitiatorWaitForQuiescence /\ todo[q][c] /\ ~active[c]
    BY TlbWPFacts, Zenon DEF TlbWP
  <2>. QED BY <2>2, TlbEnIWQa, Zenon
<1>4. TlbL => TlbWFS(q) BY TlbLWF, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads, TlbWFS

LEMMA TlbWQSide ==
  ASSUME TlbInv, NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor,
         TlbWP(q, n, c), TlbRel(q, c)
  PROVE  /\ pc[c] = MainHandleInterrupt => interrupt[c]
         /\ pc[c] = ResponderCheck => actionneeded[c]
         /\ \/ pc[c] = MainCheck
            \/ pc[c] = MainChoose
            \/ pc[c] = MainHandleInterrupt
            \/ pc[c] = InitiatorDeactivate
            \/ pc[c] = ResponderCheck
            \/ pc[c] = ResponderDeactivate
            \/ pc[c] = ResponderLockAction
            \/ pc[c] = ResponderReactivate
            \/ pc[c] \in TlbIInact
BY SMTT("r30") DEF TlbInv, TlbInvRest, TlbPh2Inv, TlbProc, TlbWP, TlbTypeOK

LEMMA TlbWQC ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c), TlbWQ(q, n))
<1>1. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderLockAction, TlbWQ(q, n))
  BY TlbWQ2, Zenon
<1>2. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact,
                       TlbWQ(q, n) \/ (TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt))
  BY TlbWQ3, Zenon
<1>3. TlbInv /\ (TlbWP(q, n, c) /\ TlbRel(q, c)) /\ [Next]_vars
        => (TlbWP(q, n, c) /\ TlbRel(q, c))' \/ TlbWQ(q, n)'
  BY TlbWCStab, Zenon
<1>4. TlbInv /\ TlbWP(q, n, c) /\ TlbRel(q, c) =>
        /\ pc[c] = MainHandleInterrupt => interrupt[c]
        /\ pc[c] = ResponderCheck => actionneeded[c]
        /\ \/ pc[c] = MainCheck
           \/ pc[c] = MainChoose
           \/ pc[c] = MainHandleInterrupt
           \/ pc[c] = InitiatorDeactivate
           \/ pc[c] = ResponderCheck
           \/ pc[c] = ResponderDeactivate
           \/ pc[c] = ResponderLockAction
           \/ pc[c] = ResponderReactivate
           \/ pc[c] \in TlbIInact
  BY TlbWQSide, Zenon
<1>5. TlbL => TlbLtMC(c) BY TlbWMC, Zenon
<1>6. TlbL => TlbLtMCh(c) BY TlbWMCh, Zenon
<1>7. TlbL => TlbLtMHIi(c) BY TlbWMHIi, Zenon
<1>8. TlbL => TlbLtRChA(c) BY TlbWRChA, Zenon
<1>9. TlbL => TlbLtRDe(c) BY TlbWRDe, Zenon
<1>10. TlbL => TlbLtRRe(c) BY TlbWRRe, Zenon
<1>11. TlbL => TlbLtIDe(c) BY TlbWIDe, Zenon
<1>12. pc[c] = InitiatorLockPmap => pc[c] \in TlbIInact BY Zenon
<1>13. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderDeactivate, TlbWQ(q, n))
  BY <1>1, <1>3, <1>9, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>14. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderCheck, TlbWQ(q, n))
  BY <1>13, <1>3, <1>4, <1>8, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>15. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainHandleInterrupt, TlbWQ(q, n))
  BY <1>14, <1>3, <1>4, <1>7, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>16. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = ResponderReactivate, TlbWQ(q, n))
  BY <1>14, <1>3, <1>10, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>17. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] \in TlbIInact, TlbWQ(q, n))
  BY <1>2, <1>15, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>18. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = InitiatorDeactivate, TlbWQ(q, n))
  BY <1>17, <1>3, <1>11, <1>12, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>19. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainChoose, TlbWQ(q, n))
  BY <1>18, <1>15, <1>3, <1>6, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>20. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c) /\ pc[c] = MainCheck, TlbWQ(q, n))
  BY <1>19, <1>3, <1>5, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe
<1>. QED BY <1>1, <1>4, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, PTL DEF TlbL, TlbLeads, TlbLtMC, TlbLtMCh, TlbLtMHIi, TlbLtRChA, TlbLtRDe, TlbLtRRe, TlbLtIDe

LEMMA TlbWQPc ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat, NEW c \in Processor
  PROVE  TlbL => TlbLeads(TlbWP(q, n, c), TlbWQ(q, n))
<1>1. TlbL => TlbLeads(TlbWP(q, n, c) /\ TlbRel(q, c), TlbWQ(q, n)) BY TlbWQC, Zenon
<1>2. TlbL => TlbLeads(TlbWP(q, n, c) /\ ~TlbRel(q, c), TlbWQ(q, n)) BY TlbWQ1, Zenon
<1>. QED BY <1>1, <1>2, PTL DEF TlbLeads

LEMMA TlbWIWQn ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)),
                          TlbWQ(q, n))
<1>1. \A c \in Processor : TlbL => [](TlbWP(q, n, c) => <>TlbWQ(q, n))
  <2> SUFFICES ASSUME NEW c \in Processor PROVE TlbL => [](TlbWP(q, n, c) => <>TlbWQ(q, n))
    BY Zenon
  <2>2. TlbL => TlbLeads(TlbWP(q, n, c), TlbWQ(q, n)) BY TlbWQPc, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLeads
<1>2. TlbL => [](\A c \in Processor : TlbWP(q, n, c) => <>TlbWQ(q, n)) BY <1>1, Isa
<1>3. (\A c \in Processor : TlbWP(q, n, c) => <>TlbWQ(q, n))
        => (TlbInv /\ pc[q] = InitiatorWaitForQuiescence /\ TlbTDC(q) = TlbFS!+(n, 1) => <>TlbWQ(q, n))
  <2>1. TlbInv /\ TlbTDC(q) = TlbFS!+(n, 1) => \E c \in Processor : todo[q][c]
    <3> SUFFICES ASSUME TlbInv, TlbTDC(q) = TlbFS!+(n, 1) PROVE \E c \in Processor : todo[q][c]
      BY Zenon
    <3>2. TlbTDC(q) # 0 BY SMTT("r10")
    <3>. QED BY <3>2, TlbTDCZero, Zenon
  <2>. QED BY <2>1, Zenon DEF TlbWP
<1>4. TlbInv /\ pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1))
        => (pc[q] = InitiatorWaitForQuiescence /\ TlbTDC(q) = TlbFS!+(n, 1)) \/ TlbWQ(q, n)
  <2> SUFFICES ASSUME TlbInv, pc[q] = InitiatorWaitForQuiescence, TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1))
                 PROVE  (pc[q] = InitiatorWaitForQuiescence /\ TlbTDC(q) = TlbFS!+(n, 1)) \/ TlbWQ(q, n)
    BY Zenon
  <2>2. TlbTDC(q) \in TlbFS!Nat BY TlbTDFin, Zenon
  <2>3. TlbTDC(q) = TlbFS!+(n, 1) \/ TlbFS!\leq(TlbTDC(q), n) BY <2>2, SMTT("r10")
  <2>. QED BY <2>3, Zenon DEF TlbWQ
<1>. QED BY <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads

(***************************************************************************)
(* Termination of the two loops of an initiator, by induction on the size  *)
(* of its todo set.                                                        *)
(***************************************************************************)
TlbInSend(q) == pc[q] \in {InitiatorForSend, InitiatorCheckCpuPmap, InitiatorLockAction,
                           InitiatorSetActionNeeded, InitiatorUnlockAction, InitiatorInterrupt}
TlbLtBody(q, n) == (TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n))
                     ~> (pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), n))
TlbLtSend(q, n) == (TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n)) ~> (pc[q] = InitiatorWaitForQuiescence)
TlbLtWait(q, n) == (pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n))
                     ~> (pc[q] = InitiatorUpdateEntry)

LEMMA TlbBodyN ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  TlbL => TlbLtBody(q, n)
<1>1. TlbL => TlbLeads(pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n),
                       (pc[q] = InitiatorLockAction \/ pc[q] = InitiatorForSend) /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWICCn, Zenon
<1>2. TlbL => TlbLeads(pc[q] = InitiatorLockAction /\ TlbFS!\leq(TlbTDC(q), n),
                       pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWILAn, Zenon
<1>3. TlbL => TlbLeads(pc[q] = InitiatorSetActionNeeded /\ TlbFS!\leq(TlbTDC(q), n),
                       pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWISAn, Zenon
<1>4. TlbL => TlbLeads(pc[q] = InitiatorUnlockAction /\ TlbFS!\leq(TlbTDC(q), n),
                       pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWIUAn, Zenon
<1>5. TlbL => TlbLeads(pc[q] = InitiatorInterrupt /\ TlbFS!\leq(TlbTDC(q), n),
                       pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWIInn, Zenon
<1>6. TlbInSend(q) => \/ pc[q] = InitiatorForSend
                      \/ pc[q] = InitiatorCheckCpuPmap
                      \/ pc[q] = InitiatorLockAction
                      \/ pc[q] = InitiatorSetActionNeeded
                      \/ pc[q] = InitiatorUnlockAction
                      \/ pc[q] = InitiatorInterrupt
  BY Zenon DEF TlbInSend
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF TlbLeads, TlbLtBody

LEMMA TlbSendStep ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  (TlbL => TlbLtSend(q, n)) => (TlbL => TlbLtSend(q, TlbFS!+(n, 1)))
<1>0. TlbFS!+(n, 1) \in TlbFS!Nat BY SMTT("r10")
<1>1. TlbL => TlbLtBody(q, TlbFS!+(n, 1)) BY <1>0, TlbBodyN, Zenon
<1>2. TlbL => TlbLeads(pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)),
                       \/ pc[q] = InitiatorWaitForQuiescence
                       \/ pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n))
  BY TlbWIFSn, Zenon
<1>3. pc[q] = InitiatorCheckCpuPmap /\ TlbFS!\leq(TlbTDC(q), n) => TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n)
  BY Zenon DEF TlbInSend
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TlbLeads, TlbLtBody, TlbLtSend

LEMMA TlbSendInd ==
  ASSUME NEW q \in Processor
  PROVE  \A n \in TlbFS!Nat : TlbL => TlbLtSend(q, n)
<1> DEFINE PP(n) == TlbL => TlbLtSend(q, n)
<1>1. PP(0)
  <2>0. 0 \in TlbFS!Nat BY SMTT("r10")
  <2>1. TlbL => TlbLtBody(q, 0) BY <2>0, TlbBodyN, Zenon
  <2>2. TlbL => TlbLeads(pc[q] = InitiatorForSend /\ TlbFS!\leq(TlbTDC(q), 0),
                         pc[q] = InitiatorWaitForQuiescence)
    BY TlbWIFS0, Zenon
  <2>. QED BY <2>1, <2>2, PTL DEF TlbLeads, TlbLtBody, TlbLtSend
<1>2. \A n \in TlbFS!Nat : PP(n) => PP(TlbFS!+(n, 1))
  BY TlbSendStep, Zenon
<1> HIDE DEF PP
<1>3. \A n \in TlbFS!Nat : PP(n) BY <1>1, <1>2, TlbFS!NatInduction, Isa
<1>. QED BY <1>3, Zenon DEF PP

LEMMA TlbSendDone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(TlbInSend(q), pc[q] = InitiatorWaitForQuiescence)
<1>1. \A n \in TlbFS!Nat :
        TlbL => [](TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n) => <>(pc[q] = InitiatorWaitForQuiescence))
  <2> SUFFICES ASSUME NEW n \in TlbFS!Nat
                 PROVE  TlbL => [](TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n)
                                     => <>(pc[q] = InitiatorWaitForQuiescence))
    BY Zenon
  <2>2. TlbL => TlbLtSend(q, n) BY TlbSendInd, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLtSend
<1>2. TlbL => [](\A n \in TlbFS!Nat :
                   TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n) => <>(pc[q] = InitiatorWaitForQuiescence))
  BY <1>1, Isa
<1>3. (\A n \in TlbFS!Nat :
         TlbInSend(q) /\ TlbFS!\leq(TlbTDC(q), n) => <>(pc[q] = InitiatorWaitForQuiescence))
      => (TlbInv /\ TlbInSend(q) => <>(pc[q] = InitiatorWaitForQuiescence))
  <2>1. TlbInv => TlbTDC(q) \in TlbFS!Nat /\ TlbFS!\leq(TlbTDC(q), TlbTDC(q))
    <3> SUFFICES ASSUME TlbInv PROVE TlbTDC(q) \in TlbFS!Nat /\ TlbFS!\leq(TlbTDC(q), TlbTDC(q))
      BY Zenon
    <3>2. TlbTDC(q) \in TlbFS!Nat BY TlbTDFin, Zenon
    <3>. QED BY <3>2, SMTT("r10")
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLeads

LEMMA TlbWaitStep ==
  ASSUME NEW q \in Processor, NEW n \in TlbFS!Nat
  PROVE  (TlbL => TlbLtWait(q, n)) => (TlbL => TlbLtWait(q, TlbFS!+(n, 1)))
<1>1. TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), TlbFS!+(n, 1)),
                       TlbWQ(q, n))
  BY TlbWIWQn, Zenon
<1>2. TlbWQ(q, n) => \/ pc[q] = InitiatorUpdateEntry
                     \/ pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n)
  BY Zenon DEF TlbWQ
<1>. QED BY <1>1, <1>2, PTL DEF TlbLeads, TlbLtWait

LEMMA TlbWaitInd ==
  ASSUME NEW q \in Processor
  PROVE  \A n \in TlbFS!Nat : TlbL => TlbLtWait(q, n)
<1> DEFINE PP(n) == TlbL => TlbLtWait(q, n)
<1>1. PP(0)
  <2>1. TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), 0),
                         pc[q] = InitiatorUpdateEntry)
    BY TlbWIWQ0, Zenon
  <2>. QED BY <2>1, PTL DEF TlbLeads, TlbLtWait
<1>2. \A n \in TlbFS!Nat : PP(n) => PP(TlbFS!+(n, 1)) BY TlbWaitStep, Zenon
<1> HIDE DEF PP
<1>3. \A n \in TlbFS!Nat : PP(n) BY <1>1, <1>2, TlbFS!NatInduction, Isa
<1>. QED BY <1>3, Zenon DEF PP

LEMMA TlbWaitDone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence, pc[q] = InitiatorUpdateEntry)
<1>1. \A n \in TlbFS!Nat :
        TlbL => [](pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n)
                     => <>(pc[q] = InitiatorUpdateEntry))
  <2> SUFFICES ASSUME NEW n \in TlbFS!Nat
                 PROVE  TlbL => [](pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n)
                                     => <>(pc[q] = InitiatorUpdateEntry))
    BY Zenon
  <2>2. TlbL => TlbLtWait(q, n) BY TlbWaitInd, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLtWait
<1>2. TlbL => [](\A n \in TlbFS!Nat :
                   pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n)
                   => <>(pc[q] = InitiatorUpdateEntry))
  BY <1>1, Isa
<1>3. (\A n \in TlbFS!Nat :
         pc[q] = InitiatorWaitForQuiescence /\ TlbFS!\leq(TlbTDC(q), n) => <>(pc[q] = InitiatorUpdateEntry))
      => (TlbInv /\ pc[q] = InitiatorWaitForQuiescence => <>(pc[q] = InitiatorUpdateEntry))
  <2>1. TlbInv => TlbTDC(q) \in TlbFS!Nat /\ TlbFS!\leq(TlbTDC(q), TlbTDC(q))
    <3> SUFFICES ASSUME TlbInv PROVE TlbTDC(q) \in TlbFS!Nat /\ TlbFS!\leq(TlbTDC(q), TlbTDC(q))
      BY Zenon
    <3>2. TlbTDC(q) \in TlbFS!Nat BY TlbTDFin, Zenon
    <3>. QED BY <3>2, SMTT("r10")
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLeads

(***************************************************************************)
(* Every pmap lock that is held is eventually released.                    *)
(***************************************************************************)
LEMMA TlbPLockDone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] \in TlbPLock, pc[q] = InitiatorUnlockPmap)
<1>1. TlbL => TlbLeads(TlbInSend(q), pc[q] = InitiatorWaitForQuiescence) BY TlbSendDone, Zenon
<1>2. TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence, pc[q] = InitiatorUpdateEntry)
  BY TlbWaitDone, Zenon
<1>3. TlbL => TlbLeads(pc[q] = InitiatorUpdateEntry, pc[q] = InitiatorMaybeRefreshOwnTlb)
  BY TlbWIUE, Zenon
<1>4. TlbL => TlbLeads(pc[q] = InitiatorMaybeRefreshOwnTlb, pc[q] = InitiatorUnlockPmap)
  BY TlbWIMR, Zenon
<1>5. pc[q] \in TlbPLock => \/ TlbInSend(q)
                           \/ pc[q] = InitiatorWaitForQuiescence
                           \/ pc[q] = InitiatorUpdateEntry
                           \/ pc[q] = InitiatorMaybeRefreshOwnTlb
                           \/ pc[q] = InitiatorUnlockPmap
  BY Zenon DEF TlbInSend
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TlbLeads

LEMMA TlbHStab ==
  ASSUME TlbInv, NEW q \in Processor, NEW m, pc[q] \in TlbPLock, writepmap[q] = m, [Next]_vars
  PROVE  (pc[q] \in TlbPLock /\ writepmap[q] = m)' \/ (~plock[m])'
<1>1. CASE Step(q) BY <1>1, TlbPLockStep, Zenon
<1>2. CASE TlbOthers(q) BY <1>2, Zenon DEF TlbOthers
<1>. QED BY <1>1, <1>2, TlbFrame, Zenon

LEMMA TlbHRelease ==
  ASSUME NEW q \in Processor, NEW m
  PROVE  TlbL => TlbLeads(pc[q] \in TlbPLock /\ writepmap[q] = m, ~plock[m])
<1>1. TlbL => TlbLeads(pc[q] \in TlbPLock, pc[q] = InitiatorUnlockPmap) BY TlbPLockDone, Zenon
<1>2. TlbL => TlbLeads(pc[q] = InitiatorUnlockPmap /\ writepmap[q] = m, ~plock[m]) BY TlbWIUPm, Zenon
<1>3. TlbInv /\ (pc[q] \in TlbPLock /\ writepmap[q] = m) /\ [Next]_vars
        => (pc[q] \in TlbPLock /\ writepmap[q] = m)' \/ (~plock[m])'
  BY TlbHStab, SMTT("r10")
<1>4. pc[q] = InitiatorUnlockPmap => pc[q] \in TlbPLock BY SMTT("r10")
<1>. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbL, TlbLeads

LEMMA TlbLockFree ==
  ASSUME NEW m \in PMap
  PROVE  TlbL => TlbLtLock(m)
<1>1. \A q \in Processor : TlbL => [](pc[q] \in TlbPLock /\ writepmap[q] = m => <>(~plock[m]))
  <2> SUFFICES ASSUME NEW q \in Processor
                 PROVE  TlbL => [](pc[q] \in TlbPLock /\ writepmap[q] = m => <>(~plock[m]))
    BY Zenon
  <2>2. TlbL => TlbLeads(pc[q] \in TlbPLock /\ writepmap[q] = m, ~plock[m]) BY TlbHRelease, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLeads
<1>2. TlbL => [](\A q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m => <>(~plock[m]))
  BY <1>1, Isa
<1>3. (\A q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m => <>(~plock[m]))
      => (TlbInv /\ plock[m] => <>(~plock[m]))
  <2>1. TlbInv /\ plock[m] => \E q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m
    BY SMTT("r10") DEF TlbInv, TlbInvRest, TlbPLInv
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLtLock

(***************************************************************************)
(* Steps under strong fairness.                                            *)
(***************************************************************************)
TlbM0 == CHOOSE m \in PMap : TRUE

LEMMA TlbBootDone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = Boot, pc[q] = MainCheck)
<1>0. TlbM0 \in PMap BY NonemptySets, Zenon DEF TlbM0
<1>1. TlbInv /\ pc[q] = Boot /\ [Next]_vars => (pc[q] = Boot)' \/ (pc[q] = MainCheck)'
  BY TlbFrame, TlbAtBoot, Zenon DEF TlbOthers
<1>2. TlbInv /\ pc[q] = Boot /\ <<BootStep(q)>>_vars => (pc[q] = MainCheck)'
  BY SMTT("r10") DEF BootStep, BootProcessor, TlbInv, TlbTypeOK
<1>3. TlbInv /\ pc[q] = Boot /\ ~plock[TlbM0] => ENABLED <<BootStep(q)>>_vars
  BY <1>0, TlbEnBoot, Zenon
<1>4. TlbL => TlbLtLock(TlbM0) BY <1>0, TlbLockFree, Zenon
<1>5. TlbL => TlbSFB(q) BY TlbLSFBoot, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TlbL, TlbLtLock, TlbLeads, TlbSFB

LEMMA TlbILPm ==
  ASSUME NEW q \in Processor, NEW m \in PMap
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorLockPmap /\ writepmap[q] = m, pc[q] = InitiatorForSend)
<1>1. TlbInv /\ (pc[q] = InitiatorLockPmap /\ writepmap[q] = m) /\ [Next]_vars
        => (pc[q] = InitiatorLockPmap /\ writepmap[q] = m)' \/ (pc[q] = InitiatorForSend)'
  BY TlbFrame, TlbAtILP, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = InitiatorLockPmap /\ writepmap[q] = m) /\ <<AcquirePmapLock(q)>>_vars
        => (pc[q] = InitiatorForSend)'
  BY SMTT("r10") DEF AcquirePmapLock, TlbInv, TlbTypeOK
<1>3. TlbInv /\ (pc[q] = InitiatorLockPmap /\ writepmap[q] = m) /\ ~plock[m]
        => ENABLED <<AcquirePmapLock(q)>>_vars
  BY TlbEnILP, Zenon
<1>4. TlbL => TlbLtLock(m) BY TlbLockFree, Zenon
<1>5. TlbL => TlbSFP(q) BY TlbLSFPmap, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TlbL, TlbLtLock, TlbLeads, TlbSFP

LEMMA TlbILPDone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = InitiatorLockPmap, pc[q] = InitiatorForSend)
<1>1. \A m \in PMap : TlbL => [](pc[q] = InitiatorLockPmap /\ writepmap[q] = m => <>(pc[q] = InitiatorForSend))
  <2> SUFFICES ASSUME NEW m \in PMap
                 PROVE  TlbL => [](pc[q] = InitiatorLockPmap /\ writepmap[q] = m => <>(pc[q] = InitiatorForSend))
    BY Zenon
  <2>2. TlbL => TlbLeads(pc[q] = InitiatorLockPmap /\ writepmap[q] = m, pc[q] = InitiatorForSend)
    BY TlbILPm, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLeads
<1>2. TlbL => [](\A m \in PMap : pc[q] = InitiatorLockPmap /\ writepmap[q] = m => <>(pc[q] = InitiatorForSend))
  BY <1>1, Isa
<1>3. (\A m \in PMap : pc[q] = InitiatorLockPmap /\ writepmap[q] = m => <>(pc[q] = InitiatorForSend))
      => (TlbInv /\ pc[q] = InitiatorLockPmap => <>(pc[q] = InitiatorForSend))
  <2>1. TlbInv => writepmap[q] \in PMap BY SMTT("r10") DEF TlbInv, TlbTypeOK
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLeads

LEMMA TlbRLAm ==
  ASSUME NEW q \in Processor, NEW m \in PMap
  PROVE  TlbL => TlbLeads(pc[q] = ResponderLockAction /\ userpmap[q] = m, pc[q] = ResponderRefreshTlb)
<1>1. TlbInv /\ (pc[q] = ResponderLockAction /\ userpmap[q] = m) /\ [Next]_vars
        => (pc[q] = ResponderLockAction /\ userpmap[q] = m)' \/ (pc[q] = ResponderRefreshTlb)'
  BY TlbFrame, TlbAtRLA, Zenon DEF TlbOthers
<1>2. TlbInv /\ (pc[q] = ResponderLockAction /\ userpmap[q] = m) /\ <<AcquireResponderActionLock(q)>>_vars
        => (pc[q] = ResponderRefreshTlb)'
  BY SMTT("r10") DEF AcquireResponderActionLock, TlbInv, TlbTypeOK
<1>3. TlbInv /\ (pc[q] = ResponderLockAction /\ userpmap[q] = m) /\ ~plock[m]
        => ENABLED <<AcquireResponderActionLock(q)>>_vars
  BY TlbEnRLA, Zenon
<1>4. TlbL => TlbLtLock(m) BY TlbLockFree, Zenon
<1>5. TlbL => TlbSFR(q) BY TlbLSFResp, Zenon
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TlbL, TlbLtLock, TlbLeads, TlbSFR

LEMMA TlbRLADone ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(pc[q] = ResponderLockAction, pc[q] = ResponderRefreshTlb)
<1>1. \A m \in PMap : TlbL => [](pc[q] = ResponderLockAction /\ userpmap[q] = m => <>(pc[q] = ResponderRefreshTlb))
  <2> SUFFICES ASSUME NEW m \in PMap
                 PROVE  TlbL => [](pc[q] = ResponderLockAction /\ userpmap[q] = m => <>(pc[q] = ResponderRefreshTlb))
    BY Zenon
  <2>2. TlbL => TlbLeads(pc[q] = ResponderLockAction /\ userpmap[q] = m, pc[q] = ResponderRefreshTlb)
    BY TlbRLAm, Zenon
  <2>. QED BY <2>2, PTL DEF TlbLeads
<1>2. TlbL => [](\A m \in PMap : pc[q] = ResponderLockAction /\ userpmap[q] = m => <>(pc[q] = ResponderRefreshTlb))
  BY <1>1, Isa
<1>3. (\A m \in PMap : pc[q] = ResponderLockAction /\ userpmap[q] = m => <>(pc[q] = ResponderRefreshTlb))
      => (TlbInv /\ pc[q] = ResponderLockAction => <>(pc[q] = ResponderRefreshTlb))
  <2>1. TlbInv => userpmap[q] \in PMap BY SMTT("r10") DEF TlbInv, TlbTypeOK
  <2>. QED BY <2>1, Zenon
<1>. QED BY <1>2, <1>3, PTL DEF TlbL, TlbLeads

(***************************************************************************)
(* Every processor makes progress infinitely often.                        *)
(***************************************************************************)
LEMMA TlbProgResp ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(\/ pc[q] = ResponderRefreshTlb
                          \/ pc[q] = ResponderClearActionNeeded
                          \/ pc[q] = ResponderLockAction
                          \/ pc[q] = ResponderDeactivate
                          \/ pc[q] = ResponderCheck
                          \/ pc[q] = ResponderReactivate
                          \/ pc[q] = ResponderUnlockAction
                          \/ pc[q] = MainCheck
                          \/ pc[q] = MainHandleInterrupt,
                          ProcessorMakesProgress(q))
<1>1. TlbL => TlbLtRRT(q) BY TlbWRRT, Zenon
<1>2. TlbL => TlbLeads(pc[q] = ResponderLockAction, pc[q] = ResponderRefreshTlb) BY TlbRLADone, Zenon
<1>3. TlbL => TlbLtRDe(q) BY TlbWRDe, Zenon
<1>4. TlbL => TlbLeads(pc[q] = ResponderCheck, pc[q] = ResponderDeactivate \/ pc[q] = MainCheck)
  BY TlbWRCh, Zenon
<1>5. TlbL => TlbLtRRe(q) BY TlbWRRe, Zenon
<1>6. TlbL => TlbLtRUA(q) BY TlbWRUA, Zenon
<1>7. TlbL => TlbLeads(pc[q] = MainHandleInterrupt, pc[q] = ResponderCheck \/ pc[q] = MainCheck)
  BY TlbWMHI, Zenon
<1>8. /\ pc[q] = MainCheck => ProcessorMakesProgress(q)
      /\ pc[q] = ResponderClearActionNeeded => ProcessorMakesProgress(q)
  BY Zenon DEF ProcessorMakesProgress
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, PTL DEF TlbLeads, TlbLtRRT, TlbLtRDe, TlbLtRRe, TlbLtRUA

LEMMA TlbProgInit ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLeads(\/ pc[q] = InitiatorReactivate
                          \/ pc[q] = InitiatorUnlockPmap
                          \/ pc[q] = InitiatorMaybeRefreshOwnTlb
                          \/ pc[q] = InitiatorUpdateEntry
                          \/ pc[q] = InitiatorWaitForQuiescence
                          \/ TlbInSend(q)
                          \/ pc[q] = InitiatorLockPmap
                          \/ pc[q] = InitiatorDeactivate
                          \/ pc[q] = MainChoose
                          \/ pc[q] = Boot,
                          ProcessorMakesProgress(q))
<1>0. TlbL => TlbLeads(\/ pc[q] = ResponderRefreshTlb
                       \/ pc[q] = ResponderClearActionNeeded
                       \/ pc[q] = ResponderLockAction
                       \/ pc[q] = ResponderDeactivate
                       \/ pc[q] = ResponderCheck
                       \/ pc[q] = ResponderReactivate
                       \/ pc[q] = ResponderUnlockAction
                       \/ pc[q] = MainCheck
                       \/ pc[q] = MainHandleInterrupt,
                       ProcessorMakesProgress(q))
  BY TlbProgResp, Zenon
<1>1. TlbL => TlbLeads(pc[q] = InitiatorReactivate, pc[q] = MainHandleInterrupt) BY TlbWIRe, Zenon
<1>2. TlbL => TlbLeads(pc[q] = InitiatorUnlockPmap, pc[q] = InitiatorReactivate) BY TlbWIUP, Zenon
<1>3. TlbL => TlbLeads(pc[q] = InitiatorMaybeRefreshOwnTlb, pc[q] = InitiatorUnlockPmap) BY TlbWIMR, Zenon
<1>4. TlbL => TlbLeads(pc[q] = InitiatorUpdateEntry, pc[q] = InitiatorMaybeRefreshOwnTlb) BY TlbWIUE, Zenon
<1>5. TlbL => TlbLeads(pc[q] = InitiatorWaitForQuiescence, pc[q] = InitiatorUpdateEntry) BY TlbWaitDone, Zenon
<1>6. TlbL => TlbLeads(TlbInSend(q), pc[q] = InitiatorWaitForQuiescence) BY TlbSendDone, Zenon
<1>7. TlbL => TlbLeads(pc[q] = InitiatorLockPmap, pc[q] = InitiatorForSend) BY TlbILPDone, Zenon
<1>8. TlbL => TlbLtIDe(q) BY TlbWIDe, Zenon
<1>9. TlbL => TlbLtMCh(q) BY TlbWMCh, Zenon
<1>10. TlbL => TlbLeads(pc[q] = Boot, pc[q] = MainCheck) BY TlbBootDone, Zenon
<1>11. pc[q] = InitiatorForSend => TlbInSend(q) BY Zenon DEF TlbInSend
<1>. QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, PTL DEF TlbLeads, TlbLtIDe, TlbLtMCh

LEMMA TlbProg ==
  ASSUME NEW q \in Processor
  PROVE  TlbL => TlbLtProg(q)
<1>1. TlbL => TlbLeads(\/ pc[q] = ResponderRefreshTlb
                       \/ pc[q] = ResponderClearActionNeeded
                       \/ pc[q] = ResponderLockAction
                       \/ pc[q] = ResponderDeactivate
                       \/ pc[q] = ResponderCheck
                       \/ pc[q] = ResponderReactivate
                       \/ pc[q] = ResponderUnlockAction
                       \/ pc[q] = MainCheck
                       \/ pc[q] = MainHandleInterrupt,
                       ProcessorMakesProgress(q))
  BY TlbProgResp, Zenon
<1>2. TlbL => TlbLeads(\/ pc[q] = InitiatorReactivate
                       \/ pc[q] = InitiatorUnlockPmap
                       \/ pc[q] = InitiatorMaybeRefreshOwnTlb
                       \/ pc[q] = InitiatorUpdateEntry
                       \/ pc[q] = InitiatorWaitForQuiescence
                       \/ TlbInSend(q)
                       \/ pc[q] = InitiatorLockPmap
                       \/ pc[q] = InitiatorDeactivate
                       \/ pc[q] = MainChoose
                       \/ pc[q] = Boot,
                       ProcessorMakesProgress(q))
  BY TlbProgInit, Zenon
<1>3. TlbInv => \/ pc[q] = ResponderRefreshTlb
                \/ pc[q] = ResponderClearActionNeeded
                \/ pc[q] = ResponderLockAction
                \/ pc[q] = ResponderDeactivate
                \/ pc[q] = ResponderCheck
                \/ pc[q] = ResponderReactivate
                \/ pc[q] = ResponderUnlockAction
                \/ pc[q] = MainCheck
                \/ pc[q] = MainHandleInterrupt
                \/ pc[q] = InitiatorReactivate
                \/ pc[q] = InitiatorUnlockPmap
                \/ pc[q] = InitiatorMaybeRefreshOwnTlb
                \/ pc[q] = InitiatorUpdateEntry
                \/ pc[q] = InitiatorWaitForQuiescence
                \/ TlbInSend(q)
                \/ pc[q] = InitiatorLockPmap
                \/ pc[q] = InitiatorDeactivate
                \/ pc[q] = MainChoose
                \/ pc[q] = Boot
  BY SMTT("r10") DEF TlbInv, TlbTypeOK, TlbInSend
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF TlbL, TlbLeads, TlbLtProg
\* END AGENT HELPERS

THEOREM Safety == /\ (SafetySpec => []NoError)
    /\ (GivenInvariant => NoError)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla
<1>1. Init => GivenInvariant BY TlbInitInv, Zenon DEF GivenInvariant
<1>2. GivenInvariant /\ Next => GivenInvariant' BY TlbNextInv, Zenon DEF GivenInvariant
<1>3. GivenInvariant => NoError BY Zenon DEF GivenInvariant, TlbInv, TlbInvRest, NoError
<1>4. GivenInvariant /\ [Next]_vars => GivenInvariant'
  BY <1>2, TlbStutInv, Zenon DEF GivenInvariant
<1>5. SafetySpec => []GivenInvariant BY <1>1, <1>4, PTL DEF SafetySpec
<1>6. SafetySpec => []NoError BY <1>5, <1>3, PTL
<1>7. [][GivenInvariant /\ Next => GivenInvariant']_vars BY <1>2, PTL
<1>. QED BY <1>1, <1>3, <1>6, <1>7, Zenon
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla

THEOREM Liveness == Spec => NonStarvation
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
<1>1. Spec => TlbL BY TlbSpecL, Zenon
<1>2. \A p \in Processor : TlbL => TlbLtProg(p) BY TlbProg, Zenon
<1>3. TlbL => \A p \in Processor : TlbLtProg(p) BY <1>2, Zenon
<1>4. (\A p \in Processor : TlbLtProg(p)) => NonStarvation BY Zenon DEF NonStarvation, TlbLtProg
<1>. QED BY <1>1, <1>3, <1>4, Zenon
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
====
