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
\* END AGENT HELPERS

THEOREM Safety == /\ (SafetySpec => []NoError)
    /\ (GivenInvariant => NoError)
    /\ (Init => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_vars)
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla
PROOF OMITTED
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Safety.tla

THEOREM Liveness == Spec => NonStarvation
\* BEGIN AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
PROOF OMITTED
\* END AGENT PROOF ivy_examples_tlb/ivy_examples_tlb_Liveness.tla
====
