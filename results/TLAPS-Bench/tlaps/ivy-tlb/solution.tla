---- MODULE ivy_examples_tlb ----
EXTENDS ivy_examples_tlbDefs

\* BEGIN AGENT HELPERS
LOCAL TlbFS == INSTANCE FiniteSetTheorems

USE DEF Boot, MainCheck, MainChoose, MainHandleInterrupt,
        InitiatorDeactivate, InitiatorLockPmap, InitiatorForSend,
        InitiatorCheckCpuPmap, InitiatorLockAction, InitiatorSetActionNeeded,
        InitiatorUnlockAction, InitiatorInterrupt, InitiatorWaitForQuiescence,
        InitiatorUpdateEntry, InitiatorMaybeRefreshOwnTlb, InitiatorUnlockPmap,
        InitiatorReactivate, ResponderCheck, ResponderDeactivate,
        ResponderLockAction, ResponderRefreshTlb, ResponderClearActionNeeded,
        ResponderUnlockAction, ResponderReactivate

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

LEMMA TlbInvariant == SafetySpec => []TlbInv
<1>1. Init => TlbInv
  <2> SUFFICES ASSUME Init PROVE TlbInv
    BY SMTT("r5")
  <2> USE SMTT("r5")
  <2>1. TlbNonBoot = {}
    BY DEF Init, TlbNonBoot
  <2>2. TlbFS!IsFiniteSet(TlbNonBoot)
    BY <2>1, TlbFS!FS_EmptySet
  <2>3. TlbTypeOK
    BY DEF Init, TlbTypeOK, TlbPcVals, TlbIInact, TlbRInact
  <2>4. TlbInvRest
    BY DEF Init, TlbInvRest, TlbActiveInv, TlbALInv, TlbALExcl, TlbALUniq,
       TlbPLInv, TlbPLUniq, TlbMatchInv, TlbCurInv, TlbTodoInv, TlbPartialInv,
       TlbPh1Inv, TlbPh2Inv, TlbPh3Inv, TlbFreshInv, TlbIInact, TlbRInact,
       TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRel
  <2>5. QED BY <2>2, <2>3, <2>4 DEF TlbInv
<1>2. TlbInv /\ [Next]_vars => TlbInv'
  <2> SUFFICES ASSUME TlbInv, [Next]_vars PROVE TlbInv'
    BY SMTT("r5")
  <2> USE SMTT("r10")
  <2>1. error' = error
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbALInv, TlbPLInv, TlbMatchInv, TlbFreshInv, TlbNeeds,
       TlbPQ, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2> SUFFICES ASSUME error' = error PROVE TlbInv'
    BY <2>1
  <2>3. pc' \in [Processor -> TlbPcVals]
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbTypeOK, TlbPcVals, TlbIInact, TlbRInact
  <2>4. todo' \in [Processor -> [Processor -> BOOLEAN]]
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbTypeOK
  <2>5. /\ userpmap' \in [Processor -> PMap]
        /\ writepmap' \in [Processor -> PMap]
        /\ actionlock' \in [Processor -> BOOLEAN]
        /\ actionneeded' \in [Processor -> BOOLEAN]
        /\ active' \in [Processor -> BOOLEAN]
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbTypeOK
  <2>50. /\ interrupt' \in [Processor -> BOOLEAN]
         /\ currentcpu' \in [Processor -> Processor]
         /\ plock' \in [PMap -> BOOLEAN]
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbTypeOK
  <2>52. /\ tlb' \in [Processor -> PageEntry]
         /\ pentry' \in [PMap -> PageEntry]
         /\ error' \in BOOLEAN
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbTypeOK
  <2>51. TlbTypeOK'
    BY <2>3, <2>4, <2>5, <2>50, <2>52 DEF TlbTypeOK
  <2>6. TlbFS!IsFiniteSet(TlbNonBoot)'
    <3>1. CASE UNCHANGED vars
      <4>1. TlbNonBoot' = TlbNonBoot
        BY <3>1 DEF vars, TlbNonBoot
      <4>2. QED BY <4>1 DEF TlbInv
    <3>2. CASE Next
      <4>1. PICK p \in Processor : Step(p)
        BY <3>2 DEF Next
      <4>2. CASE BootStep(p)
        <5>1. TlbNonBoot' \subseteq TlbNonBoot \cup {p}
          BY <4>2 DEF BootStep, BootProcessor, TlbInv, TlbTypeOK, TlbNonBoot
        <5>2. TlbFS!IsFiniteSet(TlbNonBoot \cup {p})
          BY TlbFS!FS_AddElement DEF TlbInv
        <5>3. QED BY <5>1, <5>2, TlbFS!FS_Subset
      <4>3. CASE ~BootStep(p)
        <5>1. TlbNonBoot' = TlbNonBoot
          BY <4>1, <4>3 DEF Step, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder, TlbInv, TlbTypeOK, TlbNonBoot
        <5>2. QED BY <5>1 DEF TlbInv
      <4>4. QED BY <4>2, <4>3
    <3>3. QED BY <3>1, <3>2
  <2>7. TlbActiveInv' /\ TlbTodoInv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbActiveInv, TlbTodoInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>8. TlbALInv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbALInv, TlbALExcl, TlbALUniq, TlbMatchInv, TlbPLInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>9. TlbALExcl'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbALExcl, TlbALInv, TlbMatchInv, TlbPLInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>10. TlbALUniq'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbALUniq, TlbALInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>11. TlbPLUniq'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPLUniq, TlbPLInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>12. TlbPLInv' /\ TlbMatchInv' /\ TlbCurInv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPLInv, TlbPLUniq, TlbMatchInv, TlbCurInv, TlbTodoInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>13. TlbPartialInv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPartialInv, TlbALExcl, TlbCurInv, TlbMatchInv, TlbPLInv, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>14. TlbPh1Inv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPh1Inv, TlbPartialInv, TlbTodoInv, TlbMatchInv, TlbPLInv, TlbCurInv, TlbProc, TlbRel, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>15. TlbPh2Inv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPh1Inv, TlbPh2Inv, TlbActiveInv, TlbPLInv, TlbProc, TlbPQ, TlbRel, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>16. TlbPh3Inv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbPh2Inv, TlbPh3Inv, TlbPLInv, TlbPQ, TlbRel, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>17. TlbFreshInv'
    BY DEF Next, vars, Step, BootStep, BootProcessor, MainCheckTlb, ChooseInitiator,
     SkipInitiator, HandleInterrupt, BeginShootdown, AcquirePmapLock,
     SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry,
     MaybeRefreshOwnTlb, UnlockPmap, ReactivateInitiator, CheckActionNeeded,
     DeactivateResponder, AcquireResponderActionLock, RefreshTlbFromPmap,
     ClearActionNeeded, UnlockResponderAction, ReactivateResponder,
       TlbInv, TlbInvRest, TlbTypeOK, TlbFreshInv, TlbPh3Inv, TlbNeeds, TlbPQ, TlbRel, TlbIInact, TlbRInact, TlbPLock, TlbRLock, TlbIAL, TlbCur, TlbMatch, TlbPh1, TlbRWait
  <2>18. QED BY <2>51, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14, <2>15, <2>16, <2>17 DEF TlbInv, TlbInvRest
<1>3. QED BY <1>1, <1>2, PTL DEF SafetySpec

TlbTrig(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13) == TRUE

TlbEn(c) == ENABLED <<Step(c)>>_vars
TlbEnBo(c) == ENABLED <<BootStep(c)>>_vars
TlbEnLo(c) == ENABLED <<AcquirePmapLock(c)>>_vars
TlbEnRe(c) == ENABLED <<AcquireResponderActionLock(c)>>_vars

TlbWFc(c) == WF_vars(Step(c))
TlbSFb(c) == SF_vars(BootStep(c))
TlbSFl(c) == SF_vars(AcquirePmapLock(c))
TlbSFr(c) == SF_vars(AcquireResponderActionLock(c))

TlbLive ==
  /\ []TlbInv
  /\ [][Next]_vars
  /\ \A p \in Processor : TlbWFc(p)
  /\ \A p \in Processor : TlbSFb(p)
  /\ \A p \in Processor : TlbSFl(p)
  /\ \A p \in Processor : TlbSFr(p)

LEMMA TlbSpecLive == Spec => TlbLive
  BY TlbInvariant, PTL DEF Spec, SafetySpec, TlbLive, TlbWFc, TlbSFb, TlbSFl, TlbSFr

TlbTodoSet(q) == {x \in Processor : todo[q][x]}

TlbFrame(c) ==
  /\ pc'[c] = pc[c]
  /\ userpmap'[c] = userpmap[c]
  /\ writepmap'[c] = writepmap[c]
  /\ currentcpu'[c] = currentcpu[c]
  /\ todo'[c] = todo[c]
  /\ active'[c] = active[c]
  /\ interrupt[c] => interrupt'[c]
  /\ actionneeded[c] => actionneeded'[c]

LEMMA TlbNextFrame ==
  ASSUME TlbTypeOK, [Next]_vars, NEW c \in Processor
  PROVE  Step(c) \/ TlbFrame(c)
  BY SMTT("r10") DEF Next, vars, TlbFrame, TlbTypeOK, Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder

LEMMA TlbFrameTodo ==
  ASSUME NEW c \in Processor, todo'[c] = todo[c]
  PROVE  TlbTodoSet(c)' = TlbTodoSet(c)
  BY SMTT("r3") DEF TlbTodoSet

LEMMA TlbTodoRemove ==
  ASSUME TlbTypeOK, NEW c \in Processor, NEW cpu \in Processor, todo[c][cpu],
         todo'[c] = [todo[c] EXCEPT ![cpu] = FALSE]
  PROVE  /\ TlbTodoSet(c)' \subseteq TlbTodoSet(c)
         /\ TlbTodoSet(c)' # TlbTodoSet(c)
  BY SMTT("r5") DEF TlbTodoSet, TlbTypeOK

TlbSucBoot(c) ==
  pc[c] = Boot => pc'[c] = MainCheck
TlbSucMainCheck(c) ==
  pc[c] = MainCheck => pc'[c] = MainChoose
TlbSucMainChoose(c) ==
  pc[c] = MainChoose => pc'[c] \in {InitiatorDeactivate, MainHandleInterrupt}
TlbSucMHI(c) ==
  pc[c] = MainHandleInterrupt =>
    pc'[c] = IF interrupt[c] THEN ResponderCheck ELSE MainCheck
TlbSucIDeact(c) ==
  pc[c] = InitiatorDeactivate => pc'[c] = InitiatorLockPmap
TlbSucLockPmap(c) ==
  pc[c] = InitiatorLockPmap => pc'[c] = InitiatorForSend
TlbSuccA(c) ==
  /\ TlbSucBoot(c)
  /\ TlbSucMainCheck(c)
  /\ TlbSucMainChoose(c)
  /\ TlbSucMHI(c)
  /\ TlbSucIDeact(c)
  /\ TlbSucLockPmap(c)

TlbSucForSend(c) ==
  pc[c] = InitiatorForSend =>
    \/ /\ pc'[c] = InitiatorCheckCpuPmap
       /\ \E cpu \in Processor :
            todo[c][cpu] /\ todo'[c] = [todo[c] EXCEPT ![cpu] = FALSE]
    \/ /\ pc'[c] = InitiatorWaitForQuiescence
       /\ \A cpu \in Processor : ~todo[c][cpu]
TlbSucChkCpu(c) ==
  pc[c] = InitiatorCheckCpuPmap =>
    pc'[c] \in {InitiatorLockAction, InitiatorForSend} /\ todo'[c] = todo[c]
TlbSucLockAction(c) ==
  pc[c] = InitiatorLockAction =>
    pc'[c] = InitiatorSetActionNeeded /\ todo'[c] = todo[c]
TlbSucSetAN(c) ==
  pc[c] = InitiatorSetActionNeeded =>
    pc'[c] = InitiatorUnlockAction /\ todo'[c] = todo[c]
TlbSucUnlAc(c) ==
  pc[c] = InitiatorUnlockAction =>
    pc'[c] = InitiatorInterrupt /\ todo'[c] = todo[c]
TlbSucIntr(c) ==
  pc[c] = InitiatorInterrupt =>
    pc'[c] = InitiatorForSend /\ todo'[c] = todo[c]
TlbSucWFQ(c) ==
  pc[c] = InitiatorWaitForQuiescence =>
    \/ /\ pc'[c] = InitiatorWaitForQuiescence
       /\ \E cpu \in Processor :
            todo[c][cpu] /\ todo'[c] = [todo[c] EXCEPT ![cpu] = FALSE]
    \/ /\ pc'[c] = InitiatorUpdateEntry
       /\ \A cpu \in Processor : ~todo[c][cpu]
TlbSucUpd(c) ==
  pc[c] = InitiatorUpdateEntry => pc'[c] = InitiatorMaybeRefreshOwnTlb
TlbSucMayRef(c) ==
  pc[c] = InitiatorMaybeRefreshOwnTlb => pc'[c] = InitiatorUnlockPmap
TlbSucUnlPM(c) ==
  pc[c] = InitiatorUnlockPmap =>
    pc'[c] = InitiatorReactivate /\ ~plock'[writepmap[c]]
TlbSucIReact(c) ==
  pc[c] = InitiatorReactivate => pc'[c] = MainHandleInterrupt
TlbSuccB(c) ==
  /\ TlbSucForSend(c)
  /\ TlbSucChkCpu(c)
  /\ TlbSucLockAction(c)
  /\ TlbSucSetAN(c)
  /\ TlbSucUnlAc(c)
  /\ TlbSucIntr(c)
  /\ TlbSucWFQ(c)
  /\ TlbSucUpd(c)
  /\ TlbSucMayRef(c)
  /\ TlbSucUnlPM(c)
  /\ TlbSucIReact(c)

TlbSucRCheck(c) ==
  pc[c] = ResponderCheck =>
    pc'[c] = IF actionneeded[c] THEN ResponderDeactivate ELSE MainCheck
TlbSucRDeact(c) ==
  pc[c] = ResponderDeactivate => pc'[c] = ResponderLockAction
TlbSucRLock(c) ==
  pc[c] = ResponderLockAction =>
    pc'[c] = ResponderRefreshTlb /\ ~plock[userpmap[c]]
TlbSucRRefresh(c) ==
  pc[c] = ResponderRefreshTlb => pc'[c] = ResponderClearActionNeeded
TlbSucRClear(c) ==
  pc[c] = ResponderClearActionNeeded => pc'[c] = ResponderUnlockAction
TlbSucRUnlock(c) ==
  pc[c] = ResponderUnlockAction => pc'[c] = ResponderReactivate
TlbSucRReact(c) ==
  pc[c] = ResponderReactivate => pc'[c] = ResponderCheck
TlbSucWp(c) ==
  pc[c] # InitiatorDeactivate => writepmap'[c] = writepmap[c]
TlbSucCc(c) ==
  pc[c] # InitiatorForSend => currentcpu'[c] = currentcpu[c]
TlbSucUp(c) ==
  pc[c] # Boot => userpmap'[c] = userpmap[c]
TlbSuccC(c) ==
  /\ TlbSucRCheck(c)
  /\ TlbSucRDeact(c)
  /\ TlbSucRLock(c)
  /\ TlbSucRRefresh(c)
  /\ TlbSucRClear(c)
  /\ TlbSucRUnlock(c)
  /\ TlbSucRReact(c)
  /\ TlbSucWp(c)
  /\ TlbSucCc(c)
  /\ TlbSucUp(c)

LEMMA TlbStepSuccA ==
  ASSUME TlbTypeOK, NEW c \in Processor, Step(c)
  PROVE  TlbSuccA(c)
  BY SMTT("r10") DEF TlbSuccA, TlbSucBoot, TlbSucMainCheck, TlbSucMainChoose, TlbSucMHI, TlbSucIDeact, TlbSucLockPmap, TlbTypeOK, Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder

LEMMA TlbStepSuccB ==
  ASSUME TlbTypeOK, NEW c \in Processor, Step(c)
  PROVE  TlbSuccB(c)
  BY SMTT("r10") DEF TlbSuccB, TlbSucForSend, TlbSucChkCpu, TlbSucLockAction, TlbSucSetAN, TlbSucUnlAc, TlbSucIntr, TlbSucWFQ, TlbSucUpd, TlbSucMayRef, TlbSucUnlPM, TlbSucIReact, TlbTypeOK, Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder

LEMMA TlbStepSuccC ==
  ASSUME TlbTypeOK, NEW c \in Processor, Step(c)
  PROVE  TlbSuccC(c)
  BY SMTT("r10") DEF TlbSuccC, TlbSucRCheck, TlbSucRDeact, TlbSucRLock, TlbSucRRefresh, TlbSucRClear, TlbSucRUnlock, TlbSucRReact, TlbSucWp, TlbSucCc, TlbSucUp, TlbTypeOK, Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder

TlbM0 == CHOOSE m \in PMap : TRUE
TlbE0 == CHOOSE e \in PageEntry : TRUE
TlbCpu0(c) == CHOOSE x \in Processor : todo[c][x]
TlbCpuW(c) == CHOOSE x \in Processor :
                todo[c][x] /\ (~active[x] \/ userpmap[x] # writepmap[c])

TlbEnCondA(c) ==
  pc[c] \in {MainCheck, MainChoose, MainHandleInterrupt, InitiatorDeactivate,
                ResponderReactivate, ResponderCheck, ResponderDeactivate,
                ResponderRefreshTlb, ResponderClearActionNeeded, ResponderUnlockAction}

TlbEnCondB(c) ==
  \/ pc[c] \in {InitiatorForSend, InitiatorCheckCpuPmap, InitiatorSetActionNeeded,
                InitiatorUnlockAction, InitiatorInterrupt}
  \/ pc[c] = InitiatorLockAction /\ ~actionlock[currentcpu[c]]

TlbEnCondC(c) ==
  \/ pc[c] \in {InitiatorUpdateEntry, InitiatorMaybeRefreshOwnTlb,
                InitiatorUnlockPmap, InitiatorReactivate}
  \/ /\ pc[c] = InitiatorWaitForQuiescence
     /\ \E cpu \in Processor :
          todo[c][cpu] /\ (~active[cpu] \/ userpmap[cpu] # writepmap[c])
  \/ /\ pc[c] = InitiatorWaitForQuiescence
     /\ \A cpu \in Processor : ~todo[c][cpu]

LEMMA TlbEnStepA ==
  ASSUME NEW c \in Processor, TlbTypeOK, TlbEnCondA(c)
  PROVE  TlbEn(c)
<1>0. TlbM0 \in PMap /\ TlbE0 \in PageEntry
  BY NonemptySets, SMTT("r2") DEF TlbM0, TlbE0
<1>1. /\ TlbTrig([pc EXCEPT ![c] = MainChoose], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorDeactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = IF interrupt[c] THEN ResponderCheck ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![c] = FALSE], currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorLockPmap], userpmap, [writepmap EXCEPT ![c] = TlbM0], actionlock, actionneeded, [active EXCEPT ![c] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = ResponderCheck], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![c] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = IF actionneeded[c] THEN ResponderDeactivate ELSE MainCheck], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = ResponderLockAction], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![c] = FALSE], interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = ResponderClearActionNeeded], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, [tlb EXCEPT ![c] = pentry[userpmap[c]]], pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = ResponderUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![c] = FALSE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = ResponderReactivate], userpmap, writepmap, [actionlock EXCEPT ![c] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>0, <1>1, ExpandENABLED, SMTT("r10") DEF TlbTypeOK, TlbEnCondA, TlbCpu0, TlbCpuW, vars,
     Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<Step(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEn

LEMMA TlbEnStepB ==
  ASSUME NEW c \in Processor, TlbTypeOK, TlbEnCondB(c)
  PROVE  TlbEn(c)
<1>0. TlbM0 \in PMap /\ TlbE0 \in PageEntry
  BY NonemptySets, SMTT("r2") DEF TlbM0, TlbE0
<1>1. /\ TlbTrig([pc EXCEPT ![c] = InitiatorCheckCpuPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, [currentcpu EXCEPT ![c] = TlbCpu0(c)], plock, tlb, pentry, [todo EXCEPT ![c][TlbCpu0(c)] = FALSE], error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorWaitForQuiescence], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![c] = [q \in Processor |-> pc[q] # Boot /\ q # c]], error)
       /\ TlbTrig([pc EXCEPT ![c] = IF userpmap[currentcpu[c]] = writepmap[c] THEN InitiatorLockAction ELSE InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorSetActionNeeded], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[c]] = TRUE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorUnlockAction], userpmap, writepmap, actionlock, [actionneeded EXCEPT ![currentcpu[c]] = TRUE], active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorInterrupt], userpmap, writepmap, [actionlock EXCEPT ![currentcpu[c]] = FALSE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, [interrupt EXCEPT ![currentcpu[c]] = TRUE], currentcpu, plock, tlb, pentry, todo, error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>0, <1>1, ExpandENABLED, SMTT("r10") DEF TlbTypeOK, TlbEnCondB, TlbCpu0, TlbCpuW, vars,
     Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<Step(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEn

LEMMA TlbEnStepC ==
  ASSUME NEW c \in Processor, TlbTypeOK, TlbEnCondC(c)
  PROVE  TlbEn(c)
<1>0. TlbM0 \in PMap /\ TlbE0 \in PageEntry
  BY NonemptySets, SMTT("r2") DEF TlbM0, TlbE0
<1>1. /\ TlbTrig(pc, userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, [todo EXCEPT ![c][TlbCpuW(c)] = FALSE], error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorUpdateEntry], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorMaybeRefreshOwnTlb], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, tlb, [pentry EXCEPT ![writepmap[c]] = TlbE0], todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorUnlockPmap], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, IF userpmap[c] = writepmap[c] THEN [tlb EXCEPT ![c] = pentry[writepmap[c]]] ELSE tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = InitiatorReactivate], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, [plock EXCEPT ![writepmap[c]] = FALSE], tlb, pentry, todo, error)
       /\ TlbTrig([pc EXCEPT ![c] = MainHandleInterrupt], userpmap, writepmap, actionlock, actionneeded, [active EXCEPT ![c] = TRUE], interrupt, currentcpu, plock, tlb, pentry, todo, error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>0, <1>1, ExpandENABLED, SMTT("r10") DEF TlbTypeOK, TlbEnCondC, TlbCpu0, TlbCpuW, vars,
     Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder
<1>3. ENABLED (<<Step(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<Step(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEn

LEMMA TlbEnBoot ==
  ASSUME NEW c \in Processor, TlbTypeOK, pc[c] = Boot, NEW m \in PMap, ~plock[m]
  PROVE  TlbEnBo(c)
<1>1. TlbTrig([pc EXCEPT ![c] = MainCheck], [userpmap EXCEPT ![c] = m], writepmap, actionlock, actionneeded, active, interrupt, currentcpu, plock, [tlb EXCEPT ![c] = pentry[m]], pentry, todo, error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<BootStep(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>1, ExpandENABLED, SMTT("r5") DEF TlbTypeOK, vars, BootStep, BootProcessor
<1>3. ENABLED (<<BootStep(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<BootStep(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEnBo

LEMMA TlbEnLock ==
  ASSUME NEW c \in Processor, TlbTypeOK, pc[c] = InitiatorLockPmap, ~plock[writepmap[c]]
  PROVE  TlbEnLo(c)
<1>1. TlbTrig([pc EXCEPT ![c] = InitiatorForSend], userpmap, writepmap, actionlock, actionneeded, active, interrupt, currentcpu, [plock EXCEPT ![writepmap[c]] = TRUE], tlb, pentry, [todo EXCEPT ![c] = [q \in Processor |-> pc[q] # Boot /\ q # c]], error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<AcquirePmapLock(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>1, ExpandENABLED, SMTT("r5") DEF TlbTypeOK, vars, AcquirePmapLock
<1>3. ENABLED (<<AcquirePmapLock(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<AcquirePmapLock(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEnLo

LEMMA TlbEnResp ==
  ASSUME NEW c \in Processor, TlbTypeOK, pc[c] = ResponderLockAction, ~plock[userpmap[c]]
  PROVE  TlbEnRe(c)
<1>1. TlbTrig([pc EXCEPT ![c] = ResponderRefreshTlb], userpmap, writepmap, [actionlock EXCEPT ![c] = TRUE], actionneeded, active, interrupt, currentcpu, plock, tlb, pentry, todo, error)
  BY SMTT("r5") DEF TlbTrig
<1>2. ENABLED (<<AcquireResponderActionLock(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
  BY <1>1, ExpandENABLED, SMTT("r5") DEF TlbTypeOK, vars, AcquireResponderActionLock
<1>3. ENABLED (<<AcquireResponderActionLock(c)>>_vars /\ TlbTrig(pc', userpmap', writepmap', actionlock', actionneeded', active', interrupt', currentcpu', plock', tlb', pentry', todo', error'))
        => ENABLED <<AcquireResponderActionLock(c)>>_vars
  BY ExpandENABLED, AutoUSE, SMTT("r3") DEF TlbTrig
<1>4. QED BY <1>2, <1>3, SMTT("r2") DEF TlbEnRe

LEMMA TlbFair ==
  ASSUME NEW c \in Processor
  PROVE  TlbLive => (TlbWFc(c) /\ TlbSFb(c) /\ TlbSFl(c) /\ TlbSFr(c))
  BY Zenon DEF TlbLive

TlbLTMainCheck(c) == TlbLive => ((pc[c] = MainCheck) ~> (pc[c] = MainChoose))

LEMMA TlbLSMainCheck ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTMainCheck(c)
<1>1. /\ TlbInv /\ (pc[c] = MainCheck) /\ [Next]_vars => (pc[c] = MainCheck)' \/ (pc[c] = MainChoose)'
      /\ TlbInv /\ (pc[c] = MainCheck) /\ <<Step(c)>>_vars => (pc[c] = MainChoose)'
      /\ TlbInv /\ (pc[c] = MainCheck) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccA, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucMainCheck, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTMainCheck

TlbLTMainChoose(c) == TlbLive => ((pc[c] = MainChoose) ~> (pc[c] \in {InitiatorDeactivate, MainHandleInterrupt}))

LEMMA TlbLSMainChoose ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTMainChoose(c)
<1>1. /\ TlbInv /\ (pc[c] = MainChoose) /\ [Next]_vars => (pc[c] = MainChoose)' \/ (pc[c] \in {InitiatorDeactivate, MainHandleInterrupt})'
      /\ TlbInv /\ (pc[c] = MainChoose) /\ <<Step(c)>>_vars => (pc[c] \in {InitiatorDeactivate, MainHandleInterrupt})'
      /\ TlbInv /\ (pc[c] = MainChoose) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccA, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucMainChoose, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTMainChoose

TlbLTMHI(c) == TlbLive => ((pc[c] = MainHandleInterrupt) ~> (pc[c] \in {ResponderCheck, MainCheck}))

LEMMA TlbLSMHI ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTMHI(c)
<1>1. /\ TlbInv /\ (pc[c] = MainHandleInterrupt) /\ [Next]_vars => (pc[c] = MainHandleInterrupt)' \/ (pc[c] \in {ResponderCheck, MainCheck})'
      /\ TlbInv /\ (pc[c] = MainHandleInterrupt) /\ <<Step(c)>>_vars => (pc[c] \in {ResponderCheck, MainCheck})'
      /\ TlbInv /\ (pc[c] = MainHandleInterrupt) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccA, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucMHI, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTMHI

TlbLTMHIi(c) == TlbLive => ((pc[c] = MainHandleInterrupt /\ interrupt[c]) ~> (pc[c] = ResponderCheck))

LEMMA TlbLSMHIi ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTMHIi(c)
<1>1. /\ TlbInv /\ (pc[c] = MainHandleInterrupt /\ interrupt[c]) /\ [Next]_vars => (pc[c] = MainHandleInterrupt /\ interrupt[c])' \/ (pc[c] = ResponderCheck)'
      /\ TlbInv /\ (pc[c] = MainHandleInterrupt /\ interrupt[c]) /\ <<Step(c)>>_vars => (pc[c] = ResponderCheck)'
      /\ TlbInv /\ (pc[c] = MainHandleInterrupt /\ interrupt[c]) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccA, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucMHI, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTMHIi

TlbLTIDeact(c) == TlbLive => ((pc[c] = InitiatorDeactivate) ~> (pc[c] = InitiatorLockPmap))

LEMMA TlbLSIDeact ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTIDeact(c)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorDeactivate) /\ [Next]_vars => (pc[c] = InitiatorDeactivate)' \/ (pc[c] = InitiatorLockPmap)'
      /\ TlbInv /\ (pc[c] = InitiatorDeactivate) /\ <<Step(c)>>_vars => (pc[c] = InitiatorLockPmap)'
      /\ TlbInv /\ (pc[c] = InitiatorDeactivate) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccA, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucIDeact, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTIDeact

TlbLTRCheck(c) == TlbLive => ((pc[c] = ResponderCheck) ~> (pc[c] \in {ResponderDeactivate, MainCheck}))

LEMMA TlbLSRCheck ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRCheck(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderCheck) /\ [Next]_vars => (pc[c] = ResponderCheck)' \/ (pc[c] \in {ResponderDeactivate, MainCheck})'
      /\ TlbInv /\ (pc[c] = ResponderCheck) /\ <<Step(c)>>_vars => (pc[c] \in {ResponderDeactivate, MainCheck})'
      /\ TlbInv /\ (pc[c] = ResponderCheck) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRCheck, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRCheck

TlbLTRChecka(c) == TlbLive => ((pc[c] = ResponderCheck /\ actionneeded[c]) ~> (pc[c] = ResponderDeactivate))

LEMMA TlbLSRChecka ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRChecka(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderCheck /\ actionneeded[c]) /\ [Next]_vars => (pc[c] = ResponderCheck /\ actionneeded[c])' \/ (pc[c] = ResponderDeactivate)'
      /\ TlbInv /\ (pc[c] = ResponderCheck /\ actionneeded[c]) /\ <<Step(c)>>_vars => (pc[c] = ResponderDeactivate)'
      /\ TlbInv /\ (pc[c] = ResponderCheck /\ actionneeded[c]) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRCheck, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRChecka

TlbLTRDeact(c) == TlbLive => ((pc[c] = ResponderDeactivate) ~> (pc[c] = ResponderLockAction))

LEMMA TlbLSRDeact ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRDeact(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderDeactivate) /\ [Next]_vars => (pc[c] = ResponderDeactivate)' \/ (pc[c] = ResponderLockAction)'
      /\ TlbInv /\ (pc[c] = ResponderDeactivate) /\ <<Step(c)>>_vars => (pc[c] = ResponderLockAction)'
      /\ TlbInv /\ (pc[c] = ResponderDeactivate) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRDeact, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRDeact

TlbLTRRefresh(c) == TlbLive => ((pc[c] = ResponderRefreshTlb) ~> (pc[c] = ResponderClearActionNeeded))

LEMMA TlbLSRRefresh ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRRefresh(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderRefreshTlb) /\ [Next]_vars => (pc[c] = ResponderRefreshTlb)' \/ (pc[c] = ResponderClearActionNeeded)'
      /\ TlbInv /\ (pc[c] = ResponderRefreshTlb) /\ <<Step(c)>>_vars => (pc[c] = ResponderClearActionNeeded)'
      /\ TlbInv /\ (pc[c] = ResponderRefreshTlb) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRRefresh, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRRefresh

TlbLTRClear(c) == TlbLive => ((pc[c] = ResponderClearActionNeeded) ~> (pc[c] = ResponderUnlockAction))

LEMMA TlbLSRClear ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRClear(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderClearActionNeeded) /\ [Next]_vars => (pc[c] = ResponderClearActionNeeded)' \/ (pc[c] = ResponderUnlockAction)'
      /\ TlbInv /\ (pc[c] = ResponderClearActionNeeded) /\ <<Step(c)>>_vars => (pc[c] = ResponderUnlockAction)'
      /\ TlbInv /\ (pc[c] = ResponderClearActionNeeded) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRClear, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRClear

TlbLTRUnlock(c) == TlbLive => ((pc[c] = ResponderUnlockAction) ~> (pc[c] = ResponderReactivate))

LEMMA TlbLSRUnlock ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRUnlock(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderUnlockAction) /\ [Next]_vars => (pc[c] = ResponderUnlockAction)' \/ (pc[c] = ResponderReactivate)'
      /\ TlbInv /\ (pc[c] = ResponderUnlockAction) /\ <<Step(c)>>_vars => (pc[c] = ResponderReactivate)'
      /\ TlbInv /\ (pc[c] = ResponderUnlockAction) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRUnlock, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRUnlock

TlbLTRReact(c) == TlbLive => ((pc[c] = ResponderReactivate) ~> (pc[c] = ResponderCheck))

LEMMA TlbLSRReact ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRReact(c)
<1>1. /\ TlbInv /\ (pc[c] = ResponderReactivate) /\ [Next]_vars => (pc[c] = ResponderReactivate)' \/ (pc[c] = ResponderCheck)'
      /\ TlbInv /\ (pc[c] = ResponderReactivate) /\ <<Step(c)>>_vars => (pc[c] = ResponderCheck)'
      /\ TlbInv /\ (pc[c] = ResponderReactivate) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnStepA, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRReact, TlbEnCondA
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTRReact

TlbLTIReact(c) == TlbLive => ((pc[c] = InitiatorReactivate) ~> (pc[c] = MainHandleInterrupt))

LEMMA TlbLSIReact ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTIReact(c)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorReactivate) /\ [Next]_vars => (pc[c] = InitiatorReactivate)' \/ (pc[c] = MainHandleInterrupt)'
      /\ TlbInv /\ (pc[c] = InitiatorReactivate) /\ <<Step(c)>>_vars => (pc[c] = MainHandleInterrupt)'
      /\ TlbInv /\ (pc[c] = InitiatorReactivate) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbEnStepC, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucIReact, TlbEnCondC
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTIReact

TlbLTForSendE(c, m) == TlbLive => ((pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) ~> (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m))

LEMMA TlbLSForSendE ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTForSendE(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) /\ [Next]_vars => (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = {})' \/ (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) /\ <<Step(c)>>_vars => (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, TlbEnStepB, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucForSend, TlbSuccC, TlbSucWp, TlbTodoSet, TlbEnCondB
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTForSendE

TlbLTChkCpu(c, m, W) == TlbLive => ((pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) ~> (pc[c] \in {InitiatorLockAction, InitiatorForSend} /\ writepmap[c] = m /\ TlbTodoSet(c) \in W))

LEMMA TlbLSChkCpu ==
  ASSUME NEW c \in Processor, NEW m \in PMap, NEW W
  PROVE  TlbLTChkCpu(c, m, W)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ [Next]_vars => (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)' \/ (pc[c] \in {InitiatorLockAction, InitiatorForSend} /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
      /\ TlbInv /\ (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ <<Step(c)>>_vars => (pc[c] \in {InitiatorLockAction, InitiatorForSend} /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucChkCpu, TlbSuccC, TlbSucWp
<1>2. /\ TlbInv /\ (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) => TlbEn(c)
      /\ TlbLive => TlbWFc(c)
  BY TlbEnStepB, TlbFair, SMTT("r3") DEF TlbInv, TlbEnCondB, TlbTodoSet
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTChkCpu

TlbLTSetAN(c, m, W) == TlbLive => ((pc[c] = InitiatorSetActionNeeded /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) ~> (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W))

LEMMA TlbLSSetAN ==
  ASSUME NEW c \in Processor, NEW m \in PMap, NEW W
  PROVE  TlbLTSetAN(c, m, W)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorSetActionNeeded /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ [Next]_vars => (pc[c] = InitiatorSetActionNeeded /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)' \/ (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
      /\ TlbInv /\ (pc[c] = InitiatorSetActionNeeded /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ <<Step(c)>>_vars => (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucSetAN, TlbSuccC, TlbSucWp
<1>2. /\ TlbInv /\ (pc[c] = InitiatorSetActionNeeded /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) => TlbEn(c)
      /\ TlbLive => TlbWFc(c)
  BY TlbEnStepB, TlbFair, SMTT("r3") DEF TlbInv, TlbEnCondB, TlbTodoSet
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTSetAN

TlbLTUnlAc(c, m, W) == TlbLive => ((pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) ~> (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W))

LEMMA TlbLSUnlAc ==
  ASSUME NEW c \in Processor, NEW m \in PMap, NEW W
  PROVE  TlbLTUnlAc(c, m, W)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ [Next]_vars => (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)' \/ (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
      /\ TlbInv /\ (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ <<Step(c)>>_vars => (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucUnlAc, TlbSuccC, TlbSucWp
<1>2. /\ TlbInv /\ (pc[c] = InitiatorUnlockAction /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) => TlbEn(c)
      /\ TlbLive => TlbWFc(c)
  BY TlbEnStepB, TlbFair, SMTT("r3") DEF TlbInv, TlbEnCondB, TlbTodoSet
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTUnlAc

TlbLTIntr(c, m, W) == TlbLive => ((pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) ~> (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) \in W))

LEMMA TlbLSIntr ==
  ASSUME NEW c \in Processor, NEW m \in PMap, NEW W
  PROVE  TlbLTIntr(c, m, W)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ [Next]_vars => (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)' \/ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
      /\ TlbInv /\ (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) /\ <<Step(c)>>_vars => (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) \in W)'
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucIntr, TlbSuccC, TlbSucWp
<1>2. /\ TlbInv /\ (pc[c] = InitiatorInterrupt /\ writepmap[c] = m /\ TlbTodoSet(c) \in W) => TlbEn(c)
      /\ TlbLive => TlbWFc(c)
  BY TlbEnStepB, TlbFair, SMTT("r3") DEF TlbInv, TlbEnCondB, TlbTodoSet
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTIntr

TlbLTWFQE(c, m) == TlbLive => ((pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) ~> (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m))

LEMMA TlbLSWFQE ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTWFQE(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) /\ [Next]_vars => (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m /\ TlbTodoSet(c) = {})' \/ (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) /\ <<Step(c)>>_vars => (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorWaitForQuiescence /\ writepmap[c] = m /\ TlbTodoSet(c) = {}) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, TlbEnStepC, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucWFQ, TlbSuccC, TlbSucWp, TlbTodoSet, TlbEnCondC
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTWFQE

TlbLTUpd(c, m) == TlbLive => ((pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m) ~> (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m))

LEMMA TlbLSUpd ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTUpd(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m) /\ [Next]_vars => (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m)' \/ (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m) /\ <<Step(c)>>_vars => (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorUpdateEntry /\ writepmap[c] = m) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbEnStepC, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucUpd, TlbSuccC, TlbSucWp, TlbEnCondC
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTUpd

TlbLTMayRef(c, m) == TlbLive => ((pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m) ~> (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m))

LEMMA TlbLSMayRef ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTMayRef(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m) /\ [Next]_vars => (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m)' \/ (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m) /\ <<Step(c)>>_vars => (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorMaybeRefreshOwnTlb /\ writepmap[c] = m) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbStepSuccC, TlbEnStepC, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucMayRef, TlbSuccC, TlbSucWp, TlbEnCondC
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTMayRef

TlbLTUnlPM(c, m) == TlbLive => ((pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m) ~> (pc[c] = InitiatorReactivate /\ ~plock[m]))

LEMMA TlbLSUnlPM ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTUnlPM(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m) /\ [Next]_vars => (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m)' \/ (pc[c] = InitiatorReactivate /\ ~plock[m])'
      /\ TlbInv /\ (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m) /\ <<Step(c)>>_vars => (pc[c] = InitiatorReactivate /\ ~plock[m])'
      /\ TlbInv /\ (pc[c] = InitiatorUnlockPmap /\ writepmap[c] = m) => TlbEn(c)
  BY TlbNextFrame, TlbStepSuccB, TlbEnStepC, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccB, TlbSucUnlPM, TlbEnCondC
<1>2. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTUnlPM

TlbLTForSendNE(c, m, U) == TlbLive => ((pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}) ~> (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in (SUBSET U) \ {U}))

LEMMA TlbLSForSendNE ==
  ASSUME NEW c \in Processor, NEW m \in PMap, NEW U
  PROVE  TlbLTForSendNE(c, m, U)
<1>0. TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}) /\ Step(c) => (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in (SUBSET U) \ {U})'
  <2> SUFFICES ASSUME TlbInv, pc[c] = InitiatorForSend, writepmap[c] = m,
                      TlbTodoSet(c) = U, U # {}, Step(c)
               PROVE  pc'[c] = InitiatorCheckCpuPmap /\ writepmap'[c] = m
                      /\ TlbTodoSet(c)' \in (SUBSET U) \ {U}
    BY SMTT("r5")
  <2>1. TlbSucForSend(c) /\ TlbSucWp(c)
    BY TlbStepSuccB, TlbStepSuccC, SMTT("r2") DEF TlbInv, TlbSuccB, TlbSuccC
  <2>2. ~(\A cpu \in Processor : ~todo[c][cpu])
    BY SMTT("r3") DEF TlbTodoSet
  <2>3. PICK cpu \in Processor : /\ todo[c][cpu]
                                 /\ todo'[c] = [todo[c] EXCEPT ![cpu] = FALSE]
                                 /\ pc'[c] = InitiatorCheckCpuPmap
    BY <2>1, <2>2, SMTT("r3") DEF TlbSucForSend
  <2>4. TlbTodoSet(c)' \subseteq TlbTodoSet(c) /\ TlbTodoSet(c)' # TlbTodoSet(c)
    BY <2>3, TlbTodoRemove, SMTT("r2") DEF TlbInv
  <2>5. QED BY <2>1, <2>3, <2>4, SMTT("r3") DEF TlbSucWp
<1>1. TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}) /\ [Next]_vars => (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {})' \/ (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in (SUBSET U) \ {U})'
  <2> SUFFICES ASSUME TlbInv, pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}, [Next]_vars PROVE (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {})' \/ (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in (SUBSET U) \ {U})'
    BY SMTT("r5")
  <2>1. Step(c) \/ TlbFrame(c) BY TlbNextFrame, SMTT("r2") DEF TlbInv
  <2>2. CASE Step(c) BY <2>2, <1>0, SMTT("r2")
  <2>3. CASE TlbFrame(c) BY <2>3, TlbFrameTodo, SMTT("r3") DEF TlbFrame
  <2>4. QED BY SMTT("r5"), <2>1, <2>2, <2>3
<1>2. TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}) /\ <<Step(c)>>_vars => (pc[c] = InitiatorCheckCpuPmap /\ writepmap[c] = m /\ TlbTodoSet(c) \in (SUBSET U) \ {U})'
  BY <1>0, SMTT("r2")
<1>3. TlbInv /\ (pc[c] = InitiatorForSend /\ writepmap[c] = m /\ TlbTodoSet(c) = U /\ U # {}) => TlbEn(c)
  BY TlbEnStepB, SMTT("r3") DEF TlbInv, TlbEnCondB
<1>4. TlbLive => TlbWFc(c)
  BY SMTT("r5"), TlbFair
<1>5. QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTForSendNE

LEMMA TlbLAFree ==
  ASSUME TlbInv, NEW q \in Processor, NEW r \in Processor,
         pc[q] = InitiatorLockAction, currentcpu[q] = r, pc[r] \notin TlbRLock
  PROVE  ~actionlock[r]
  BY SMTT("r5") DEF TlbInv, TlbInvRest, TlbALInv, TlbMatchInv, TlbPLUniq, TlbIAL,
     TlbMatch, TlbPLock, TlbRLock, TlbTypeOK

LEMMA TlbALRise ==
  ASSUME TlbTypeOK, [Next]_vars, NEW r \in Processor, ~actionlock[r], actionlock'[r]
  PROVE  \/ \E p \in Processor : /\ pc[p] = InitiatorLockAction
                                 /\ currentcpu[p] = r
                                 /\ pc'[p] = InitiatorSetActionNeeded
         \/ pc[r] = ResponderLockAction /\ ~plock[userpmap[r]]
  BY SMTT("r10") DEF TlbTypeOK, Next, vars, Step, BootStep, BootProcessor,
     MainCheckTlb, ChooseInitiator, SkipInitiator, HandleInterrupt, BeginShootdown,
     AcquirePmapLock, SelectShootdownCpu, ExitShootdownCpuLoop, CheckCpuPmap,
     AcquireActionLockForCpu, SetActionNeeded, UnlockActionForCpu, InterruptCpu,
     WaitForCpuQuiescence, ExitQuiescenceLoop, UpdatePageEntry, MaybeRefreshOwnTlb,
     UnlockPmap, ReactivateInitiator, CheckActionNeeded, DeactivateResponder,
     AcquireResponderActionLock, RefreshTlbFromPmap, ClearActionNeeded,
     UnlockResponderAction, ReactivateResponder

TlbLAF(q, r, m, W) ==
  /\ pc[q] = InitiatorLockAction
  /\ currentcpu[q] = r
  /\ writepmap[q] = m
  /\ TlbTodoSet(q) \in W
TlbLAT(q, m, W) ==
  /\ pc[q] = InitiatorSetActionNeeded
  /\ writepmap[q] = m
  /\ TlbTodoSet(q) \in W

LEMMA TlbLAFr ==
  ASSUME TlbInv, NEW q \in Processor, NEW r \in Processor, NEW m, NEW W, TlbLAF(q, r, m, W)
  PROVE  /\ Step(q) => TlbLAT(q, m, W)'
         /\ [Next]_vars => TlbLAF(q, r, m, W)' \/ TlbLAT(q, m, W)'
<1>1. Step(q) => TlbLAT(q, m, W)'
  BY TlbStepSuccB, TlbStepSuccC, TlbFrameTodo, SMTT("r5")
     DEF TlbInv, TlbSuccB, TlbSucLockAction, TlbSuccC, TlbSucWp, TlbLAF, TlbLAT
<1>2. QED BY <1>1, TlbNextFrame, TlbFrameTodo, SMTT("r5") DEF TlbInv, TlbFrame, TlbLAF

LEMMA TlbLAFrameFree ==
  ASSUME TlbInv, [Next]_vars, NEW q \in Processor, NEW r \in Processor, NEW m, NEW W,
         TlbLAF(q, r, m, W), ~actionlock[r]
  PROVE  (TlbLAF(q, r, m, W) /\ ~actionlock[r])' \/ TlbLAT(q, m, W)'
  BY TlbLAFr, TlbALRise, SMTT("r10") DEF TlbInv, TlbInvRest, TlbLAF, TlbMatchInv,
     TlbPLUniq, TlbPLInv, TlbMatch, TlbPLock, TlbTypeOK

TlbLTLAa(q, r, m, W) ==
  TlbLive => ((TlbLAF(q, r, m, W) /\ ~actionlock[r]) ~> TlbLAT(q, m, W))

LEMMA TlbLAa ==
  ASSUME NEW q \in Processor, NEW r \in Processor, NEW m, NEW W
  PROVE  TlbLTLAa(q, r, m, W)
<1>1. /\ TlbInv /\ (TlbLAF(q, r, m, W) /\ ~actionlock[r]) /\ [Next]_vars
           => (TlbLAF(q, r, m, W) /\ ~actionlock[r])' \/ TlbLAT(q, m, W)'
      /\ TlbInv /\ (TlbLAF(q, r, m, W) /\ ~actionlock[r]) /\ <<Step(q)>>_vars
           => TlbLAT(q, m, W)'
      /\ TlbInv /\ (TlbLAF(q, r, m, W) /\ ~actionlock[r]) => TlbEn(q)
  BY TlbLAFrameFree, TlbLAFr, TlbEnStepB, SMTT("r5") DEF TlbInv, TlbEnCondB, TlbLAF
<1>2. TlbLive => TlbWFc(q)
  BY SMTT("r5"), TlbFair
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTLAa

TlbLTLAb(q, r, m, W) ==
  TlbLive => ((TlbLAF(q, r, m, W) /\ pc[r] \in TlbRLock)
                ~> ((TlbLAF(q, r, m, W) /\ pc[r] = ResponderReactivate) \/ TlbLAT(q, m, W)))

LEMMA TlbLAb ==
  ASSUME NEW q \in Processor, NEW r \in Processor, NEW m, NEW W
  PROVE  TlbLTLAb(q, r, m, W)
<1>0. TlbInv /\ TlbLAF(q, r, m, W) /\ [Next]_vars
        => TlbLAF(q, r, m, W)' \/ TlbLAT(q, m, W)'
  BY SMTT("r5"), TlbLAFr
<1>1. /\ TlbLTRRefresh(r) /\ TlbLTRClear(r) /\ TlbLTRUnlock(r)
      /\ pc[r] \in TlbRLock => \/ pc[r] = ResponderRefreshTlb
                               \/ pc[r] = ResponderClearActionNeeded
                               \/ pc[r] = ResponderUnlockAction
  BY TlbLSRRefresh, TlbLSRClear, TlbLSRUnlock, SMTT("r3") DEF TlbRLock
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTLAb, TlbLTRRefresh, TlbLTRClear, TlbLTRUnlock

TlbLTLAc(q, r, m, W) == TlbLive => (TlbLAF(q, r, m, W) ~> TlbLAT(q, m, W))

LEMMA TlbLAc ==
  ASSUME NEW q \in Processor, NEW r \in Processor, NEW m, NEW W
  PROVE  TlbLTLAc(q, r, m, W)
<1>1. /\ TlbInv /\ TlbLAF(q, r, m, W)
           => \/ TlbLAF(q, r, m, W) /\ ~actionlock[r]
              \/ TlbLAF(q, r, m, W) /\ pc[r] \in TlbRLock
      /\ TlbInv /\ TlbLAF(q, r, m, W) /\ pc[r] = ResponderReactivate
           => TlbLAF(q, r, m, W) /\ ~actionlock[r]
      /\ TlbLTLAa(q, r, m, W) /\ TlbLTLAb(q, r, m, W)
  BY TlbLAFree, TlbLAa, TlbLAb, SMTT("r3") DEF TlbLAF, TlbRLock
<1>2. QED BY <1>1, PTL DEF TlbLive, TlbLTLAa, TlbLTLAb, TlbLTLAc

TlbLTLAw(q, m, W) ==
  TlbLive => ((pc[q] = InitiatorLockAction /\ writepmap[q] = m /\ TlbTodoSet(q) \in W)
                ~> TlbLAT(q, m, W))

LEMMA TlbLAwait ==
  ASSUME NEW q \in Processor, NEW m, NEW W
  PROVE  TlbLTLAw(q, m, W)
<1>1. [](\A r \in Processor : TlbLAF(q, r, m, W) => <>TlbLAT(q, m, W))
        => []((\E r \in Processor : TlbLAF(q, r, m, W)) => <>TlbLAT(q, m, W))
  <2>1. (\A r \in Processor : TlbLAF(q, r, m, W) => <>TlbLAT(q, m, W))
          => ((\E r \in Processor : TlbLAF(q, r, m, W)) => <>TlbLAT(q, m, W))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. TlbInv /\ pc[q] = InitiatorLockAction /\ writepmap[q] = m /\ TlbTodoSet(q) \in W
        => \E r \in Processor : TlbLAF(q, r, m, W)
  BY SMTT("r3") DEF TlbInv, TlbTypeOK, TlbLAF
<1>3. ASSUME TlbLive
      PROVE  (pc[q] = InitiatorLockAction /\ writepmap[q] = m /\ TlbTodoSet(q) \in W)
               ~> TlbLAT(q, m, W)
  <2>1. \A r \in Processor : [](TlbLAF(q, r, m, W) => <>TlbLAT(q, m, W))
    <3>0. ASSUME NEW r \in Processor PROVE [](TlbLAF(q, r, m, W) => <>TlbLAT(q, m, W))
      <4>1. TlbLTLAc(q, r, m, W)
        BY SMTT("r5"), TlbLAc
      <4>2. QED BY <4>1, <1>3, PTL DEF TlbLTLAc
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A r \in Processor : TlbLAF(q, r, m, W) => <>TlbLAT(q, m, W))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <1>2, <1>3, <2>2, PTL DEF TlbLive
<1>4. QED BY SMTT("r5"), <1>3 DEF TlbLTLAw

TlbLTBody(q, m, W) ==
  TlbLive => ((pc[q] \in TlbCur /\ writepmap[q] = m /\ TlbTodoSet(q) \in W)
                ~> (pc[q] = InitiatorForSend /\ writepmap[q] = m /\ TlbTodoSet(q) \in W))

LEMMA TlbBody ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW W
  PROVE  TlbLTBody(q, m, W)
<1>1. /\ TlbLTChkCpu(q, m, W) /\ TlbLTLAw(q, m, W) /\ TlbLTSetAN(q, m, W)
      /\ TlbLTUnlAc(q, m, W) /\ TlbLTIntr(q, m, W)
      /\ pc[q] \in TlbCur => \/ pc[q] = InitiatorCheckCpuPmap
                             \/ pc[q] = InitiatorLockAction
                             \/ pc[q] = InitiatorSetActionNeeded
                             \/ pc[q] = InitiatorUnlockAction
                             \/ pc[q] = InitiatorInterrupt
      /\ pc[q] \in {InitiatorLockAction, InitiatorForSend}
           => pc[q] = InitiatorLockAction \/ pc[q] = InitiatorForSend
  BY TlbLSChkCpu, TlbLAwait, TlbLSSetAN, TlbLSUnlAc, TlbLSIntr, SMTT("r3") DEF TlbCur
<1>2. QED BY <1>1, PTL
          DEF TlbLTBody, TlbLTChkCpu, TlbLTLAw, TlbLTSetAN, TlbLTUnlAc, TlbLTIntr, TlbLAT

TlbFSA(q, m, U) == pc[q] = InitiatorForSend /\ writepmap[q] = m /\ TlbTodoSet(q) = U
TlbFSB(q, m) == pc[q] = InitiatorWaitForQuiescence /\ writepmap[q] = m
TlbLTFS(q, m, U) == TlbLive => (TlbFSA(q, m, U) ~> TlbFSB(q, m))
TlbLTFSE(q, m, S) == TlbLive => ((\E U \in S : TlbFSA(q, m, U)) ~> TlbFSB(q, m))

LEMMA TlbFSComb ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW S
  PROVE  (\A U \in S : TlbLTFS(q, m, U)) => TlbLTFSE(q, m, S)
<1>1. [](\A U \in S : TlbFSA(q, m, U) => <>TlbFSB(q, m))
        => []((\E U \in S : TlbFSA(q, m, U)) => <>TlbFSB(q, m))
  <2>1. (\A U \in S : TlbFSA(q, m, U) => <>TlbFSB(q, m))
          => ((\E U \in S : TlbFSA(q, m, U)) => <>TlbFSB(q, m))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. ASSUME \A U \in S : TlbLTFS(q, m, U), TlbLive
      PROVE  (\E U \in S : TlbFSA(q, m, U)) ~> TlbFSB(q, m)
  <2>1. \A U \in S : [](TlbFSA(q, m, U) => <>TlbFSB(q, m))
    <3>0. ASSUME NEW U \in S PROVE [](TlbFSA(q, m, U) => <>TlbFSB(q, m))
      <4>1. TlbLTFS(q, m, U)
        BY SMTT("r5"), <1>2
      <4>2. QED BY <4>1, <1>2, PTL DEF TlbLTFS
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A U \in S : TlbFSA(q, m, U) => <>TlbFSB(q, m))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <2>2, PTL
<1>3. QED BY SMTT("r5"), <1>2 DEF TlbLTFSE

LEMMA TlbFSStep ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW T
  PROVE  (\A U \in (SUBSET T) \ {T} : TlbLTFS(q, m, U)) => TlbLTFS(q, m, T)
<1>0. /\ T = {} => (TlbFSA(q, m, T) => (pc[q] = InitiatorForSend /\ writepmap[q] = m
                                        /\ TlbTodoSet(q) = {}))
      /\ T # {} => (TlbFSA(q, m, T) => (pc[q] = InitiatorForSend /\ writepmap[q] = m
                                        /\ TlbTodoSet(q) = T /\ T # {}))
      /\ pc[q] = InitiatorCheckCpuPmap => pc[q] \in TlbCur
      /\ (pc[q] = InitiatorForSend /\ writepmap[q] = m /\ TlbTodoSet(q) \in (SUBSET T) \ {T})
           => \E U \in (SUBSET T) \ {T} : TlbFSA(q, m, U)
  BY SMTT("r3") DEF TlbFSA, TlbCur
<1>1. CASE T = {}
  <2>1. TlbLTForSendE(q, m) BY SMTT("r5"), TlbLSForSendE
  <2>2. QED BY <1>0, <1>1, <2>1, PTL DEF TlbLTForSendE, TlbFSB, TlbLTFS
<1>2. CASE T # {}
  <2>1. TlbLTForSendNE(q, m, T) /\ TlbLTBody(q, m, (SUBSET T) \ {T})
    BY SMTT("r5"), TlbLSForSendNE, TlbBody
  <2>2. ASSUME \A U \in (SUBSET T) \ {T} : TlbLTFS(q, m, U)
        PROVE  TlbLTFS(q, m, T)
    <3>1. TlbLTFSE(q, m, (SUBSET T) \ {T}) BY SMTT("r5"), <2>2, TlbFSComb
    <3>2. QED BY <1>0, <1>2, <2>1, <3>1, PTL
              DEF TlbLTForSendNE, TlbLTBody, TlbLTFSE, TlbLTFS, TlbFSB
  <2>3. QED BY SMTT("r5"), <2>2
<1>3. QED BY SMTT("r5"), <1>1, <1>2

LEMMA TlbFSLoop ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW S, TlbFS!IsFiniteSet(S)
  PROVE  TlbLTFS(q, m, S)
<1> DEFINE TlbPPfs(U) == TlbLTFS(q, m, U)
<1>1. ASSUME NEW T \in SUBSET S, \A U \in (SUBSET T) \ {T} : TlbPPfs(U)
      PROVE  TlbPPfs(T)
  BY SMTT("r5"), <1>1, TlbFSStep
<1> HIDE DEF TlbPPfs
<1>2. TlbPPfs(S) BY <1>1, TlbFS!FS_WFInduction, Isa
<1>3. QED BY SMTT("r5"), <1>2 DEF TlbPPfs

TlbFinSub == {X \in SUBSET Processor : TlbFS!IsFiniteSet(X)}

LEMMA TlbTodoFinite ==
  ASSUME TlbInv, NEW q \in Processor
  PROVE  TlbTodoSet(q) \in TlbFinSub
<1>1. TlbTodoSet(q) \subseteq TlbNonBoot
  BY SMTT("r3") DEF TlbInv, TlbInvRest, TlbTodoInv, TlbTodoSet, TlbNonBoot
<1>2. QED BY SMTT("r5"), <1>1, TlbFS!FS_Subset DEF TlbInv, TlbFinSub, TlbTodoSet

TlbLTFSAll(q, m) ==
  TlbLive => ((pc[q] = InitiatorForSend /\ writepmap[q] = m) ~> TlbFSB(q, m))

LEMMA TlbFSAll ==
  ASSUME NEW q \in Processor, NEW m \in PMap
  PROVE  TlbLTFSAll(q, m)
<1>1. \A U \in TlbFinSub : TlbLTFS(q, m, U)
  BY SMTT("r5"), TlbFSLoop DEF TlbFinSub
<1>2. /\ (\A U \in TlbFinSub : TlbLTFS(q, m, U)) => TlbLTFSE(q, m, TlbFinSub)
      /\ TlbInv /\ pc[q] = InitiatorForSend /\ writepmap[q] = m
           => \E U \in TlbFinSub : TlbFSA(q, m, U)
  BY TlbFSComb, TlbTodoFinite, SMTT("r3") DEF TlbFSA
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbLTFSE, TlbLTFSAll

TlbWQA(q, m, T) ==
  pc[q] = InitiatorWaitForQuiescence /\ writepmap[q] = m /\ TlbTodoSet(q) = T
TlbWQT(q, m, T) ==
  /\ pc[q] = InitiatorWaitForQuiescence
  /\ writepmap[q] = m
  /\ TlbTodoSet(q) \in (SUBSET T) \ {T}
TlbWQR(q, m, T, c) == TlbWQA(q, m, T) /\ c # q /\ userpmap[c] = m

LEMMA TlbWQStep ==
  ASSUME TlbInv, NEW q \in Processor, NEW m, NEW T, T # {}, TlbWQA(q, m, T), Step(q)
  PROVE  TlbWQT(q, m, T)'
<1>1. PICK cpu \in Processor : /\ todo[q][cpu]
                               /\ todo'[q] = [todo[q] EXCEPT ![cpu] = FALSE]
                               /\ pc'[q] = InitiatorWaitForQuiescence
                               /\ writepmap'[q] = writepmap[q]
  BY TlbStepSuccB, TlbStepSuccC, SMTT("r5")
     DEF TlbInv, TlbSuccB, TlbSucWFQ, TlbSuccC, TlbSucWp, TlbWQA, TlbTodoSet
<1>2. QED BY <1>1, TlbTodoRemove, SMTT("r3") DEF TlbInv, TlbWQA, TlbWQT

LEMMA TlbWQFrame ==
  ASSUME TlbInv, [Next]_vars, NEW q \in Processor, NEW m, NEW T, T # {}, TlbWQA(q, m, T)
  PROVE  TlbWQA(q, m, T)' \/ TlbWQT(q, m, T)'
  BY TlbNextFrame, TlbWQStep, TlbFrameTodo, SMTT("r5") DEF TlbInv, TlbFrame, TlbWQA

LEMMA TlbWQFacts ==
  ASSUME TlbInv, NEW q \in Processor, NEW m, NEW T, NEW c \in Processor, c \in T,
         TlbWQA(q, m, T)
  PROVE  /\ todo[q][c]
         /\ pc[c] # Boot
         /\ plock[m]
         /\ ~active[q]
         /\ c # q /\ userpmap[c] = m =>
              /\ actionneeded[c]
              /\ pc[c] \in {MainCheck, MainChoose, MainHandleInterrupt, InitiatorDeactivate,
                            ResponderCheck, ResponderDeactivate, ResponderLockAction,
                            ResponderReactivate} \cup TlbIInact
              /\ pc[c] = MainHandleInterrupt => interrupt[c]
              /\ pc[c] \in TlbIInact \cup {ResponderLockAction, ResponderReactivate}
                   => ~active[c]
<1>1. /\ todo[q][c]
      /\ pc[c] # Boot
      /\ plock[m]
      /\ ~active[q]
  BY SMTT("r5") DEF TlbInv, TlbInvRest, TlbWQA, TlbTodoSet, TlbTodoInv, TlbPLInv, TlbPLock,
     TlbTypeOK, TlbActiveInv, TlbIInact, TlbRInact
<1>2. c # q /\ userpmap[c] = m => TlbProc(c)
  BY <1>1, SMTT("r5") DEF TlbInv, TlbInvRest, TlbPh2Inv, TlbRel, TlbWQA
<1>3. QED BY <1>1, <1>2, SMTT("r5") DEF TlbInv, TlbInvRest, TlbProc, TlbTypeOK, TlbPcVals,
          TlbActiveInv, TlbIInact, TlbRInact, TlbRLock, TlbRWait

LEMMA TlbWQUp ==
  ASSUME TlbInv, [Next]_vars, NEW q \in Processor, NEW m, NEW T, NEW c \in Processor, c \in T,
         TlbWQA(q, m, T)
  PROVE  userpmap'[c] = userpmap[c]
  BY TlbWQFacts, TlbNextFrame, TlbStepSuccC, SMTT("r3") DEF TlbInv, TlbSuccC, TlbSucUp, TlbFrame

LEMMA TlbWQRFrame ==
  ASSUME TlbInv, [Next]_vars, NEW q \in Processor, NEW m, NEW T, T # {},
         NEW c \in Processor, c \in T, TlbWQR(q, m, T, c)
  PROVE  TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY TlbWQFrame, TlbWQUp, SMTT("r3") DEF TlbWQR

TlbLTWQ1(q, m, T, c) ==
  TlbLive => ((TlbWQA(q, m, T) /\ (c = q \/ userpmap[c] # m)) ~> TlbWQT(q, m, T))

LEMMA TlbWQ1 ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQ1(q, m, T, c)
<1>1. /\ TlbInv /\ (TlbWQA(q, m, T) /\ (c = q \/ userpmap[c] # m)) /\ [Next]_vars
           => (TlbWQA(q, m, T) /\ (c = q \/ userpmap[c] # m))' \/ TlbWQT(q, m, T)'
      /\ TlbInv /\ (TlbWQA(q, m, T) /\ (c = q \/ userpmap[c] # m)) /\ <<Step(q)>>_vars
           => TlbWQT(q, m, T)'
  BY TlbWQFrame, TlbWQUp, TlbWQStep, SMTT("r5")
<1>2. /\ TlbInv /\ (TlbWQA(q, m, T) /\ (c = q \/ userpmap[c] # m)) => TlbEn(q)
      /\ TlbLive => TlbWFc(q)
  BY TlbWQFacts, TlbEnStepC, TlbFair, SMTT("r5") DEF TlbInv, TlbEnCondC, TlbWQA
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTWQ1

TlbLTWQ2(q, m, T, c) ==
  TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = ResponderLockAction) ~> TlbWQT(q, m, T))

LEMMA TlbWQ2 ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQ2(q, m, T, c)
<1>1. /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] = ResponderLockAction) /\ [Next]_vars
           => (TlbWQR(q, m, T, c) /\ pc[c] = ResponderLockAction)' \/ TlbWQT(q, m, T)'
      /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] = ResponderLockAction) /\ <<Step(q)>>_vars
           => TlbWQT(q, m, T)'
  BY TlbWQRFrame, TlbWQFacts, TlbNextFrame, TlbStepSuccC, TlbWQStep, SMTT("r5")
     DEF TlbInv, TlbSuccC, TlbSucRLock, TlbWQR, TlbFrame
<1>2. /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] = ResponderLockAction) => TlbEn(q)
      /\ TlbLive => TlbWFc(q)
  BY TlbWQFacts, TlbEnStepC, TlbFair, SMTT("r5") DEF TlbInv, TlbEnCondC, TlbWQR, TlbWQA
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTWQ2

TlbLTWQ3(q, m, T, c) ==
  TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate})
                ~> (TlbWQT(q, m, T)
                    \/ (TlbWQR(q, m, T, c)
                        /\ pc[c] \in {MainHandleInterrupt, ResponderCheck})))

LEMMA TlbWQ3Move ==
  ASSUME TlbTypeOK, NEW c \in Processor, Step(c),
         pc[c] \in TlbIInact \cup {ResponderReactivate}
  PROVE  pc'[c] \in TlbIInact \cup {ResponderReactivate, MainHandleInterrupt, ResponderCheck}
  BY TlbStepSuccA, TlbStepSuccB, TlbStepSuccC, SMTT("r5")
     DEF TlbSuccA, TlbSuccB, TlbSuccC, TlbSucLockPmap,
         TlbSucForSend, TlbSucChkCpu, TlbSucLockAction, TlbSucSetAN, TlbSucUnlAc,
         TlbSucIntr, TlbSucWFQ, TlbSucUpd, TlbSucMayRef, TlbSucUnlPM, TlbSucIReact,
         TlbSucRReact, TlbIInact

LEMMA TlbWQ3 ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQ3(q, m, T, c)
<1>1. /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate})
           /\ [Next]_vars
           => \/ (TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate})'
              \/ (TlbWQT(q, m, T)
                  \/ (TlbWQR(q, m, T, c) /\ pc[c] \in {MainHandleInterrupt, ResponderCheck}))'
      /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate})
           /\ <<Step(q)>>_vars => TlbWQT(q, m, T)'
  BY TlbWQRFrame, TlbNextFrame, TlbWQ3Move, TlbWQStep, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbWQR
<1>2. /\ TlbInv /\ (TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate})
           => TlbEn(q)
      /\ TlbLive => TlbWFc(q)
  BY TlbWQFacts, TlbEnStepC, TlbFair, SMTT("r5") DEF TlbInv, TlbEnCondC, TlbWQR, TlbWQA
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbWFc, TlbEn, TlbLTWQ3

TlbLTWQSRD(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = ResponderDeactivate) ~> TlbWQT(q, m, T))

LEMMA TlbWQSRD ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSRD(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTRDeact(c) /\ TlbLTWQ2(q, m, T, c)
  BY TlbWQFacts, TlbLSRDeact, TlbWQ2, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSRD, TlbLTRDeact, TlbLTWQ2

TlbLTWQSRC(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = ResponderCheck) ~> TlbWQT(q, m, T))

LEMMA TlbWQSRC ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSRC(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTRChecka(c) /\ TlbLTWQSRD(q, m, T, c)
  BY TlbWQFacts, TlbLSRChecka, TlbWQSRD, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSRC, TlbLTRChecka, TlbLTWQSRD

TlbLTWQSMHI(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = MainHandleInterrupt) ~> TlbWQT(q, m, T))

LEMMA TlbWQSMHI ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSMHI(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTMHIi(c) /\ TlbLTWQSRC(q, m, T, c)
  BY TlbWQFacts, TlbLSMHIi, TlbWQSRC, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSMHI, TlbLTMHIi, TlbLTWQSRC

TlbLTWQSII(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] \in TlbIInact \cup {ResponderReactivate}) ~> TlbWQT(q, m, T))

LEMMA TlbWQSII ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSII(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTWQ3(q, m, T, c) /\ TlbLTWQSMHI(q, m, T, c) /\ TlbLTWQSRC(q, m, T, c)
      /\ pc[c] \in {MainHandleInterrupt, ResponderCheck}
           => pc[c] = MainHandleInterrupt \/ pc[c] = ResponderCheck
  BY TlbWQFacts, TlbWQ3, TlbWQSMHI, TlbWQSRC, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSII, TlbLTWQ3, TlbLTWQSMHI, TlbLTWQSRC

TlbLTWQSID(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = InitiatorDeactivate) ~> TlbWQT(q, m, T))

LEMMA TlbWQSID ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSID(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTIDeact(c) /\ TlbLTWQSII(q, m, T, c)
      /\ pc[c] = InitiatorLockPmap => pc[c] \in TlbIInact \cup {ResponderReactivate}
  BY TlbWQFacts, TlbLSIDeact, TlbWQSII, SMTT("r3") DEF TlbWQR, TlbIInact
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSID, TlbLTIDeact, TlbLTWQSII

TlbLTWQSMCh(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = MainChoose) ~> TlbWQT(q, m, T))

LEMMA TlbWQSMCh ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSMCh(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTMainChoose(c) /\ TlbLTWQSID(q, m, T, c) /\ TlbLTWQSMHI(q, m, T, c)
      /\ pc[c] \in {InitiatorDeactivate, MainHandleInterrupt}
           => pc[c] = InitiatorDeactivate \/ pc[c] = MainHandleInterrupt
  BY TlbWQFacts, TlbLSMainChoose, TlbWQSID, TlbWQSMHI, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSMCh, TlbLTMainChoose, TlbLTWQSID, TlbLTWQSMHI

TlbLTWQSMC(q, m, T, c) == TlbLive => ((TlbWQR(q, m, T, c) /\ pc[c] = MainCheck) ~> TlbWQT(q, m, T))

LEMMA TlbWQSMC ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSMC(q, m, T, c)
<1>0. TlbInv /\ TlbWQR(q, m, T, c) /\ [Next]_vars => TlbWQR(q, m, T, c)' \/ TlbWQT(q, m, T)'
  BY SMTT("r5"), TlbWQRFrame
<1>1. /\ TlbInv /\ TlbWQR(q, m, T, c)
           => (actionneeded[c] /\ (pc[c] = MainHandleInterrupt => interrupt[c]))
      /\ TlbLTMainCheck(c) /\ TlbLTWQSMCh(q, m, T, c)
  BY TlbWQFacts, TlbLSMainCheck, TlbWQSMCh, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>0, <1>1, PTL DEF TlbLive, TlbLTWQSMC, TlbLTMainCheck, TlbLTWQSMCh

TlbLTWQSAll(q, m, T, c) == TlbLive => (TlbWQR(q, m, T, c) ~> TlbWQT(q, m, T))

LEMMA TlbWQSAll ==
  ASSUME NEW q \in Processor, NEW m, NEW T, T # {}, NEW c \in Processor, c \in T
  PROVE  TlbLTWQSAll(q, m, T, c)
<1>1. /\ TlbLTWQSMC(q, m, T, c) /\ TlbLTWQSMCh(q, m, T, c) /\ TlbLTWQSMHI(q, m, T, c)
      /\ TlbLTWQSID(q, m, T, c) /\ TlbLTWQSRC(q, m, T, c) /\ TlbLTWQSRD(q, m, T, c)
      /\ TlbLTWQ2(q, m, T, c) /\ TlbLTWQSII(q, m, T, c)
      /\ TlbInv /\ TlbWQR(q, m, T, c) =>
           \/ pc[c] = MainCheck \/ pc[c] = MainChoose \/ pc[c] = MainHandleInterrupt
           \/ pc[c] = InitiatorDeactivate \/ pc[c] = ResponderCheck
           \/ pc[c] = ResponderDeactivate \/ pc[c] = ResponderLockAction
           \/ pc[c] \in TlbIInact \cup {ResponderReactivate}
  BY TlbWQSMC, TlbWQSMCh, TlbWQSMHI, TlbWQSID, TlbWQSRC, TlbWQSRD, TlbWQ2, TlbWQSII,
     TlbWQFacts, SMTT("r3") DEF TlbWQR
<1>2. QED BY <1>1, PTL
          DEF TlbLive, TlbLTWQSAll, TlbLTWQSMC, TlbLTWQSMCh, TlbLTWQSMHI, TlbLTWQSID,
              TlbLTWQSRC, TlbLTWQSRD, TlbLTWQ2, TlbLTWQSII

TlbPick(T) == CHOOSE x \in T : TRUE
TlbLTWQStep(q, m, T) == TlbLive => (TlbWQA(q, m, T) ~> TlbWQT(q, m, T))

LEMMA TlbWQStepAll ==
  ASSUME NEW q \in Processor, NEW m, NEW T \in SUBSET Processor, T # {}
  PROVE  TlbLTWQStep(q, m, T)
<1>1. TlbPick(T) \in T /\ TlbPick(T) \in Processor
  BY SMTT("r2") DEF TlbPick
<1>2. /\ TlbLTWQ1(q, m, T, TlbPick(T))
      /\ TlbLTWQSAll(q, m, T, TlbPick(T))
      /\ TlbWQA(q, m, T) => \/ TlbWQA(q, m, T) /\ (TlbPick(T) = q \/ userpmap[TlbPick(T)] # m)
                            \/ TlbWQR(q, m, T, TlbPick(T))
  BY <1>1, TlbWQ1, TlbWQSAll, SMTT("r3") DEF TlbWQR
<1>3. QED BY <1>2, PTL DEF TlbLive, TlbLTWQStep, TlbLTWQ1, TlbLTWQSAll

TlbWQB(q, m) == pc[q] = InitiatorUpdateEntry /\ writepmap[q] = m
TlbLTWQL(q, m, U) == TlbLive => (TlbWQA(q, m, U) ~> TlbWQB(q, m))
TlbLTWQE(q, m, S) == TlbLive => ((\E U \in S : TlbWQA(q, m, U)) ~> TlbWQB(q, m))

LEMMA TlbWQComb ==
  ASSUME NEW q \in Processor, NEW m, NEW S
  PROVE  (\A U \in S : TlbLTWQL(q, m, U)) => TlbLTWQE(q, m, S)
<1>1. [](\A U \in S : TlbWQA(q, m, U) => <>TlbWQB(q, m))
        => []((\E U \in S : TlbWQA(q, m, U)) => <>TlbWQB(q, m))
  <2>1. (\A U \in S : TlbWQA(q, m, U) => <>TlbWQB(q, m))
          => ((\E U \in S : TlbWQA(q, m, U)) => <>TlbWQB(q, m))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. ASSUME \A U \in S : TlbLTWQL(q, m, U), TlbLive
      PROVE  (\E U \in S : TlbWQA(q, m, U)) ~> TlbWQB(q, m)
  <2>1. \A U \in S : [](TlbWQA(q, m, U) => <>TlbWQB(q, m))
    <3>0. ASSUME NEW U \in S PROVE [](TlbWQA(q, m, U) => <>TlbWQB(q, m))
      <4>1. TlbLTWQL(q, m, U)
        BY SMTT("r5"), <1>2
      <4>2. QED BY <4>1, <1>2, PTL DEF TlbLTWQL
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A U \in S : TlbWQA(q, m, U) => <>TlbWQB(q, m))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <2>2, PTL
<1>3. QED BY SMTT("r5"), <1>2 DEF TlbLTWQE

LEMMA TlbWQLStep ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW T \in SUBSET Processor
  PROVE  (\A U \in (SUBSET T) \ {T} : TlbLTWQL(q, m, U)) => TlbLTWQL(q, m, T)
<1>0. /\ T = {} => (TlbWQA(q, m, T) => (pc[q] = InitiatorWaitForQuiescence
                                        /\ writepmap[q] = m /\ TlbTodoSet(q) = {}))
      /\ TlbWQT(q, m, T) => \E U \in (SUBSET T) \ {T} : TlbWQA(q, m, U)
  BY SMTT("r3") DEF TlbWQA, TlbWQT
<1>1. CASE T = {}
  <2>1. TlbLTWFQE(q, m) BY SMTT("r5"), TlbLSWFQE
  <2>2. QED BY <1>0, <1>1, <2>1, PTL DEF TlbLTWFQE, TlbWQB, TlbLTWQL
<1>2. CASE T # {}
  <2>1. TlbLTWQStep(q, m, T) BY SMTT("r5"), <1>2, TlbWQStepAll
  <2>2. ASSUME \A U \in (SUBSET T) \ {T} : TlbLTWQL(q, m, U)
        PROVE  TlbLTWQL(q, m, T)
    <3>1. TlbLTWQE(q, m, (SUBSET T) \ {T}) BY SMTT("r5"), <2>2, TlbWQComb
    <3>2. QED BY <1>0, <2>1, <3>1, PTL DEF TlbLTWQStep, TlbLTWQE, TlbLTWQL
  <2>3. QED BY SMTT("r5"), <2>2
<1>3. QED BY SMTT("r5"), <1>1, <1>2

LEMMA TlbWQLoop ==
  ASSUME NEW q \in Processor, NEW m \in PMap, NEW S, TlbFS!IsFiniteSet(S)
  PROVE  S \in SUBSET Processor => TlbLTWQL(q, m, S)
<1> DEFINE TlbPPwq(U) == U \in SUBSET Processor => TlbLTWQL(q, m, U)
<1>1. ASSUME NEW T \in SUBSET S, \A U \in (SUBSET T) \ {T} : TlbPPwq(U)
      PROVE  TlbPPwq(T)
  <2> SUFFICES ASSUME T \in SUBSET Processor PROVE TlbLTWQL(q, m, T)
    BY SMTT("r5")
  <2>1. \A U \in (SUBSET T) \ {T} : TlbLTWQL(q, m, U)
    BY SMTT("r5"), <1>1
  <2>2. QED BY SMTT("r5"), <2>1, TlbWQLStep
<1> HIDE DEF TlbPPwq
<1>2. TlbPPwq(S) BY <1>1, TlbFS!FS_WFInduction, Isa
<1>3. QED BY SMTT("r5"), <1>2 DEF TlbPPwq

TlbLTWQAll(q, m) ==
  TlbLive => ((pc[q] = InitiatorWaitForQuiescence /\ writepmap[q] = m) ~> TlbWQB(q, m))

LEMMA TlbWQAll ==
  ASSUME NEW q \in Processor, NEW m \in PMap
  PROVE  TlbLTWQAll(q, m)
<1>1. \A U \in TlbFinSub : TlbLTWQL(q, m, U)
  BY SMTT("r5"), TlbWQLoop DEF TlbFinSub
<1>2. /\ (\A U \in TlbFinSub : TlbLTWQL(q, m, U)) => TlbLTWQE(q, m, TlbFinSub)
      /\ TlbInv /\ pc[q] = InitiatorWaitForQuiescence /\ writepmap[q] = m
           => \E U \in TlbFinSub : TlbWQA(q, m, U)
  BY TlbWQComb, TlbTodoFinite, SMTT("r3") DEF TlbWQA
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbLTWQE, TlbLTWQAll

TlbLTHold(q, m) ==
  TlbLive => ((pc[q] \in TlbPLock /\ writepmap[q] = m)
                ~> (pc[q] = InitiatorReactivate /\ ~plock[m]))

LEMMA TlbHold ==
  ASSUME NEW q \in Processor, NEW m \in PMap
  PROVE  TlbLTHold(q, m)
<1>1. /\ TlbLTBody(q, m, SUBSET Processor) /\ TlbLTFSAll(q, m) /\ TlbLTWQAll(q, m)
      /\ TlbLTUpd(q, m) /\ TlbLTMayRef(q, m) /\ TlbLTUnlPM(q, m)
      /\ pc[q] \in TlbPLock =>
           \/ pc[q] = InitiatorForSend \/ pc[q] \in TlbCur
           \/ pc[q] = InitiatorWaitForQuiescence \/ pc[q] = InitiatorUpdateEntry
           \/ pc[q] = InitiatorMaybeRefreshOwnTlb \/ pc[q] = InitiatorUnlockPmap
      /\ TlbTodoSet(q) \in SUBSET Processor
  BY TlbBody, TlbFSAll, TlbWQAll, TlbLSUpd, TlbLSMayRef, TlbLSUnlPM, SMTT("r3")
     DEF TlbPLock, TlbCur, TlbTodoSet
<1>2. QED BY <1>1, PTL
          DEF TlbLTHold, TlbLTBody, TlbLTFSAll, TlbFSB, TlbLTWQAll, TlbWQB, TlbLTUpd,
              TlbLTMayRef, TlbLTUnlPM

TlbLTFree(m) == TlbLive => (plock[m] ~> ~plock[m])

LEMMA TlbFree ==
  ASSUME NEW m \in PMap
  PROVE  TlbLTFree(m)
<1>1. [](\A q \in Processor : (pc[q] \in TlbPLock /\ writepmap[q] = m) => <>~plock[m])
        => []((\E q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m) => <>~plock[m])
  <2>1. (\A q \in Processor : (pc[q] \in TlbPLock /\ writepmap[q] = m) => <>~plock[m])
          => ((\E q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m) => <>~plock[m])
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. TlbInv /\ plock[m] => \E q \in Processor : pc[q] \in TlbPLock /\ writepmap[q] = m
  BY SMTT("r3") DEF TlbInv, TlbInvRest, TlbPLInv
<1>3. ASSUME TlbLive
      PROVE  plock[m] ~> ~plock[m]
  <2>1. \A q \in Processor : [](((pc[q] \in TlbPLock /\ writepmap[q] = m)) => <>~plock[m])
    <3>0. ASSUME NEW q \in Processor PROVE [](((pc[q] \in TlbPLock /\ writepmap[q] = m)) => <>~plock[m])
      <4>1. TlbLTHold(q, m) BY SMTT("r5"), TlbHold
      <4>2. QED BY <4>1, <1>3, PTL DEF TlbLTHold
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A q \in Processor : (pc[q] \in TlbPLock /\ writepmap[q] = m) => <>~plock[m])
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <1>2, <1>3, <2>2, PTL DEF TlbLive
<1>4. QED BY SMTT("r5"), <1>3 DEF TlbLTFree

TlbLTFreeIO(m) == TlbLive => []<>~plock[m]

LEMMA TlbFreeIO ==
  ASSUME NEW m \in PMap
  PROVE  TlbLTFreeIO(m)
<1>1. TlbLTFree(m) BY SMTT("r5"), TlbFree
<1>2. QED BY <1>1, PTL DEF TlbLTFree, TlbLTFreeIO

TlbLTBoot(c) == TlbLive => ((pc[c] = Boot) ~> (pc[c] = MainCheck))

LEMMA TlbBoot ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTBoot(c)
<1>1. /\ TlbInv /\ pc[c] = Boot /\ [Next]_vars => (pc[c] = Boot)' \/ (pc[c] = MainCheck)'
      /\ TlbInv /\ pc[c] = Boot /\ <<BootStep(c)>>_vars => (pc[c] = MainCheck)'
      /\ TlbInv /\ pc[c] = Boot /\ ~plock[TlbM0] => TlbEnBo(c)
  BY NonemptySets, TlbNextFrame, TlbStepSuccA, TlbEnBoot, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucBoot, TlbTypeOK, BootStep, BootProcessor, TlbM0
<1>2. TlbLTFreeIO(TlbM0) /\ (TlbLive => TlbSFb(c))
  BY NonemptySets, TlbFreeIO, TlbFair, SMTT("r3") DEF TlbM0
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbSFb, TlbEnBo, TlbLTBoot, TlbLTFreeIO

TlbLTLockPm(c, m) ==
  TlbLive => ((pc[c] = InitiatorLockPmap /\ writepmap[c] = m)
                ~> (pc[c] = InitiatorForSend /\ writepmap[c] = m))

LEMMA TlbLockPm ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTLockPm(c, m)
<1>1. /\ TlbInv /\ (pc[c] = InitiatorLockPmap /\ writepmap[c] = m) /\ [Next]_vars
           => (pc[c] = InitiatorLockPmap /\ writepmap[c] = m)'
              \/ (pc[c] = InitiatorForSend /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorLockPmap /\ writepmap[c] = m)
           /\ <<AcquirePmapLock(c)>>_vars => (pc[c] = InitiatorForSend /\ writepmap[c] = m)'
      /\ TlbInv /\ (pc[c] = InitiatorLockPmap /\ writepmap[c] = m) /\ ~plock[m] => TlbEnLo(c)
  BY TlbNextFrame, TlbStepSuccA, TlbStepSuccC, TlbEnLock, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccA, TlbSucLockPmap, TlbSuccC, TlbSucWp, TlbTypeOK,
         AcquirePmapLock
<1>2. TlbLTFreeIO(m) /\ (TlbLive => TlbSFl(c))
  BY TlbFreeIO, TlbFair, SMTT("r3")
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbSFl, TlbEnLo, TlbLTLockPm, TlbLTFreeIO

TlbLTRespL(c, m) ==
  TlbLive => ((pc[c] = ResponderLockAction /\ userpmap[c] = m)
                ~> (pc[c] = ResponderRefreshTlb))

LEMMA TlbRespL ==
  ASSUME NEW c \in Processor, NEW m \in PMap
  PROVE  TlbLTRespL(c, m)
<1>1. /\ TlbInv /\ (pc[c] = ResponderLockAction /\ userpmap[c] = m) /\ [Next]_vars
           => (pc[c] = ResponderLockAction /\ userpmap[c] = m)'
              \/ (pc[c] = ResponderRefreshTlb)'
      /\ TlbInv /\ (pc[c] = ResponderLockAction /\ userpmap[c] = m)
           /\ <<AcquireResponderActionLock(c)>>_vars => (pc[c] = ResponderRefreshTlb)'
      /\ TlbInv /\ (pc[c] = ResponderLockAction /\ userpmap[c] = m) /\ ~plock[m]
           => TlbEnRe(c)
  BY TlbNextFrame, TlbStepSuccC, TlbEnResp, SMTT("r5")
     DEF TlbInv, TlbFrame, TlbSuccC, TlbSucRLock, TlbTypeOK, AcquireResponderActionLock
<1>2. TlbLTFreeIO(m) /\ (TlbLive => TlbSFr(c))
  BY TlbFreeIO, TlbFair, SMTT("r3")
<1>3. QED BY <1>1, <1>2, PTL DEF TlbLive, TlbSFr, TlbEnRe, TlbLTRespL, TlbLTFreeIO

TlbLTHoldAll(c) == TlbLive => ((pc[c] \in TlbPLock) ~> (pc[c] = InitiatorReactivate))

LEMMA TlbHoldAll ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTHoldAll(c)
<1>1. [](\A m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m) => <>(pc[c] = InitiatorReactivate))
        => []((\E m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m)) => <>(pc[c] = InitiatorReactivate))
  <2>1. (\A m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m) => <>(pc[c] = InitiatorReactivate))
          => ((\E m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m)) => <>(pc[c] = InitiatorReactivate))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. TlbInv /\ (pc[c] \in TlbPLock) => \E m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m)
  BY SMTT("r3") DEF TlbInv, TlbTypeOK
<1>3. ASSUME TlbLive
      PROVE  (pc[c] \in TlbPLock) ~> (pc[c] = InitiatorReactivate)
  <2>1. \A m \in PMap : []((pc[c] \in TlbPLock /\ writepmap[c] = m) => <>(pc[c] = InitiatorReactivate))
    <3>0. ASSUME NEW m \in PMap PROVE []((pc[c] \in TlbPLock /\ writepmap[c] = m) => <>(pc[c] = InitiatorReactivate))
      <4>1. TlbLTHold(c, m) BY SMTT("r5"), TlbHold
      <4>2. QED BY <4>1, <1>3, PTL DEF TlbLTHold
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A m \in PMap : (pc[c] \in TlbPLock /\ writepmap[c] = m) => <>(pc[c] = InitiatorReactivate))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <1>2, <1>3, <2>2, PTL DEF TlbLive
<1>4. QED BY SMTT("r5"), <1>3 DEF TlbLTHoldAll

TlbLTLockPmAll(c) == TlbLive => ((pc[c] = InitiatorLockPmap) ~> (pc[c] = InitiatorForSend))

LEMMA TlbLockPmAll ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTLockPmAll(c)
<1>1. [](\A m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m) => <>(pc[c] = InitiatorForSend))
        => []((\E m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m)) => <>(pc[c] = InitiatorForSend))
  <2>1. (\A m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m) => <>(pc[c] = InitiatorForSend))
          => ((\E m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m)) => <>(pc[c] = InitiatorForSend))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. TlbInv /\ (pc[c] = InitiatorLockPmap) => \E m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m)
  BY SMTT("r3") DEF TlbInv, TlbTypeOK
<1>3. ASSUME TlbLive
      PROVE  (pc[c] = InitiatorLockPmap) ~> (pc[c] = InitiatorForSend)
  <2>1. \A m \in PMap : []((pc[c] = InitiatorLockPmap /\ writepmap[c] = m) => <>(pc[c] = InitiatorForSend))
    <3>0. ASSUME NEW m \in PMap PROVE []((pc[c] = InitiatorLockPmap /\ writepmap[c] = m) => <>(pc[c] = InitiatorForSend))
      <4>1. TlbLTLockPm(c, m) BY SMTT("r5"), TlbLockPm
      <4>2. QED BY <4>1, <1>3, PTL DEF TlbLTLockPm
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A m \in PMap : (pc[c] = InitiatorLockPmap /\ writepmap[c] = m) => <>(pc[c] = InitiatorForSend))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <1>2, <1>3, <2>2, PTL DEF TlbLive
<1>4. QED BY SMTT("r5"), <1>3 DEF TlbLTLockPmAll

TlbLTRespLAll(c) == TlbLive => ((pc[c] = ResponderLockAction) ~> (pc[c] = ResponderRefreshTlb))

LEMMA TlbRespLAll ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTRespLAll(c)
<1>1. [](\A m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m) => <>(pc[c] = ResponderRefreshTlb))
        => []((\E m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m)) => <>(pc[c] = ResponderRefreshTlb))
  <2>1. (\A m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m) => <>(pc[c] = ResponderRefreshTlb))
          => ((\E m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m)) => <>(pc[c] = ResponderRefreshTlb))
    BY SMTT("r5")
  <2>2. QED BY <2>1, PTL
<1>2. TlbInv /\ (pc[c] = ResponderLockAction) => \E m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m)
  BY SMTT("r3") DEF TlbInv, TlbTypeOK
<1>3. ASSUME TlbLive
      PROVE  (pc[c] = ResponderLockAction) ~> (pc[c] = ResponderRefreshTlb)
  <2>1. \A m \in PMap : []((pc[c] = ResponderLockAction /\ userpmap[c] = m) => <>(pc[c] = ResponderRefreshTlb))
    <3>0. ASSUME NEW m \in PMap PROVE []((pc[c] = ResponderLockAction /\ userpmap[c] = m) => <>(pc[c] = ResponderRefreshTlb))
      <4>1. TlbLTRespL(c, m) BY SMTT("r5"), TlbRespL
      <4>2. QED BY <4>1, <1>3, PTL DEF TlbLTRespL
    <3>9. QED BY <3>0, SMTT("r5")
  <2>2. [](\A m \in PMap : (pc[c] = ResponderLockAction /\ userpmap[c] = m) => <>(pc[c] = ResponderRefreshTlb))
    BY SMTT("r5"), <2>1
  <2>3. QED BY <1>1, <1>2, <1>3, <2>2, PTL DEF TlbLive
<1>4. QED BY SMTT("r5"), <1>3 DEF TlbLTRespLAll

TlbGoalR(c) ==
  pc[c] \in {ResponderCheck, ResponderDeactivate, ResponderLockAction, ResponderRefreshTlb,
             ResponderClearActionNeeded, ResponderUnlockAction, ResponderReactivate,
             MainCheck}
TlbLTProgR(c) == TlbLive => (TlbGoalR(c) ~> ProcessorMakesProgress(c))

LEMMA TlbProgR ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTProgR(c)
<1>1. /\ TlbLTRCheck(c) /\ TlbLTRDeact(c) /\ TlbLTRespLAll(c) /\ TlbLTRRefresh(c)
      /\ TlbLTRUnlock(c) /\ TlbLTRReact(c)
      /\ TlbGoalR(c) => \/ pc[c] = ResponderCheck \/ pc[c] = ResponderDeactivate
                        \/ pc[c] = ResponderLockAction \/ pc[c] = ResponderRefreshTlb
                        \/ pc[c] = ResponderClearActionNeeded \/ pc[c] = ResponderUnlockAction
                        \/ pc[c] = ResponderReactivate \/ pc[c] = MainCheck
      /\ pc[c] \in {ResponderDeactivate, MainCheck}
           => pc[c] = ResponderDeactivate \/ pc[c] = MainCheck
      /\ (pc[c] = MainCheck \/ pc[c] = ResponderClearActionNeeded)
           => ProcessorMakesProgress(c)
  BY TlbLSRCheck, TlbLSRDeact, TlbRespLAll, TlbLSRRefresh, TlbLSRUnlock, TlbLSRReact,
     SMTT("r3") DEF TlbGoalR, ProcessorMakesProgress
<1>2. QED BY <1>1, PTL
          DEF TlbLive, TlbLTProgR, TlbLTRCheck, TlbLTRDeact, TlbLTRespLAll, TlbLTRRefresh,
              TlbLTRUnlock, TlbLTRReact

TlbLTProg(c) == TlbLive => (TRUE ~> ProcessorMakesProgress(c))

LEMMA TlbProgress ==
  ASSUME NEW c \in Processor
  PROVE  TlbLTProg(c)
<1>1. /\ TlbLTProgR(c) /\ TlbLTMHI(c) /\ TlbLTIReact(c) /\ TlbLTHoldAll(c)
      /\ TlbLTLockPmAll(c) /\ TlbLTIDeact(c) /\ TlbLTMainChoose(c) /\ TlbLTBoot(c)
      /\ TlbInv =>
           \/ TlbGoalR(c)
           \/ pc[c] = Boot \/ pc[c] = MainChoose \/ pc[c] = MainHandleInterrupt
           \/ pc[c] = InitiatorDeactivate \/ pc[c] = InitiatorLockPmap
           \/ pc[c] \in TlbPLock \/ pc[c] = InitiatorReactivate
      /\ pc[c] \in {ResponderCheck, MainCheck} => TlbGoalR(c)
      /\ pc[c] = MainCheck => TlbGoalR(c)
      /\ pc[c] = ResponderRefreshTlb => TlbGoalR(c)
      /\ pc[c] = InitiatorForSend => pc[c] \in TlbPLock
      /\ pc[c] \in {InitiatorDeactivate, MainHandleInterrupt}
           => pc[c] = InitiatorDeactivate \/ pc[c] = MainHandleInterrupt
  BY TlbProgR, TlbLSMHI, TlbLSIReact, TlbHoldAll, TlbLockPmAll, TlbLSIDeact,
     TlbLSMainChoose, TlbBoot, SMTT("r3")
     DEF TlbInv, TlbTypeOK, TlbPcVals, TlbIInact, TlbRInact, TlbPLock, TlbGoalR
<1>2. QED BY <1>1, PTL
          DEF TlbLive, TlbLTProg, TlbLTProgR, TlbLTMHI, TlbLTIReact, TlbLTHoldAll,
              TlbLTLockPmAll, TlbLTIDeact, TlbLTMainChoose, TlbLTBoot
\* END AGENT HELPERS

THEOREM Safety == SafetySpec => []NoError
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla
<1>1. TlbInv => NoError
  BY SMTT("r5") DEF TlbInv, TlbInvRest, NoError
<1>2. QED BY <1>1, TlbInvariant, PTL
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla

THEOREM Liveness == Spec => NonStarvation
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
<1>1. Spec => TlbLive BY SMTT("r5"), TlbSpecLive
<1>2. \A p \in Processor : TlbLive => (TRUE ~> ProcessorMakesProgress(p))
  <2>0. ASSUME NEW p \in Processor PROVE TlbLive => (TRUE ~> ProcessorMakesProgress(p))
    <3>1. TlbLTProg(p) BY SMTT("r5"), TlbProgress
    <3>2. QED BY SMTT("r5"), <3>1 DEF TlbLTProg
  <2>9. QED BY <2>0, SMTT("r5")
<1>3. QED BY SMTT("r5"), <1>1, <1>2 DEF NonStarvation
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
====
