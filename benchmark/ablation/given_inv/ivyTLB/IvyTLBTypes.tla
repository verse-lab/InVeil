---- MODULE IvyTLBTypes ----
EXTENDS ivy_examples_tlbDefs

\* The field types implicit in the Veil state. This module is used only
\* for the symbolic VC comparison.
PcLabels ==
  {Boot, MainCheck, MainChoose, MainHandleInterrupt,
   InitiatorDeactivate, InitiatorLockPmap, InitiatorForSend,
   InitiatorCheckCpuPmap, InitiatorLockAction, InitiatorSetActionNeeded,
   InitiatorUnlockAction, InitiatorInterrupt, InitiatorWaitForQuiescence,
   InitiatorUpdateEntry, InitiatorMaybeRefreshOwnTlb, InitiatorUnlockPmap,
   InitiatorReactivate, ResponderCheck, ResponderDeactivate,
   ResponderLockAction, ResponderRefreshTlb, ResponderClearActionNeeded,
   ResponderUnlockAction, ResponderReactivate}

TypeOK ==
  /\ pc \in [Processor -> PcLabels]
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

====
