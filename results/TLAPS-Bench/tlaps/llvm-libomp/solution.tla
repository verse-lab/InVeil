---- MODULE libomp ----
EXTENDS libompDefs

\* BEGIN AGENT HELPERS
LOCAL TL == INSTANCE TLAPS

OmpPCs == {"idle", "barrier_gather", "barrier_tasks", "barrier_task_wait",
           "barrier_release", "barrier_sync", "done"}
OmpLate == {"barrier_task_wait", "barrier_release", "barrier_sync", "done"}

OmpRealSlot(t) == IF inSerial[t] THEN savedSlot[t] ELSE taskTeamSlot[t]
OmpFlipped(t) == pc[t] \in {"barrier_sync", "done"} /\ ~cancelled
OmpBase == IF OmpFlipped(Primary) THEN 1 - OmpRealSlot(Primary) ELSE OmpRealSlot(Primary)

OmpPTypes ==
  /\ pc \in [Thread -> OmpPCs]
  /\ cancelled \in BOOLEAN
  /\ taskTeamSlot \in [Thread -> {0, 1}]
  /\ inSerial \in [Thread -> BOOLEAN]
  /\ savedSlot \in [Thread -> {0, 1, Nil}]
OmpP1 == \A t \in Thread : inSerial[t] => savedSlot[t] \in {0, 1} /\ pc[t] \in {"idle", "barrier_tasks"}
OmpP2 == \A t \in Thread : pc[t] \in {"barrier_release", "barrier_sync"} =>
           ~cancelled /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
OmpP3 == pc[Primary] \in {"barrier_gather", "barrier_tasks"} /\ ~cancelled => \A t \in Thread : pc[t] # "done"
OmpP4 == pc[Primary] = "idle" => ~cancelled /\ \A t \in Thread : pc[t] \in {"idle", "barrier_gather"}
OmpP5 == \A t \in Thread : OmpRealSlot(t) = IF OmpFlipped(t) THEN 1 - OmpBase ELSE OmpBase
OmpParity == OmpPTypes /\ OmpP1 /\ OmpP2 /\ OmpP3 /\ OmpP4 /\ OmpP5

OmpParVars == <<pc, cancelled, taskTeamSlot, inSerial, savedSlot>>

LEMMA OmpPrimaryThread == Primary \in Thread /\ Primary \notin Workers /\ Nil \notin Thread /\ Nil \notin Task
  BY ThreadDomain, SentinelDistinct, TL!SMTT("r30") DEF Primary, Workers

LEMMA OmpParityInit == Init => OmpParity
  BY OmpPrimaryThread, TL!SMTT("r30") DEF Init, OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
     OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParityFrame ==
  ASSUME OmpParity, UNCHANGED OmpParVars
  PROVE  OmpParity'
  BY TL!SMTT("r30") DEF OmpParVars, OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
     OmpRealSlot, OmpFlipped, OmpBase

LEMMA OmpP5Frame ==
  ASSUME OmpP5,
         \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u),
         \A u \in Thread : OmpFlipped(u)' <=> OmpFlipped(u)
  PROVE  OmpP5'
<1>1. OmpBase' = OmpBase BY OmpPrimaryThread, TL!SMTT("r30") DEF OmpBase
<1>. QED BY <1>1, TL!SMTT("r30") DEF OmpP5

LEMMA OmpParPrimaryEnterBarrier ==
  ASSUME OmpParity, PrimaryEnterBarrier PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_gather"]
      /\ pc[Primary] = "idle"
      /\ ~inSerial[Primary]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF PrimaryEnterBarrier, serialVars
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParWorkerEnterBarrier ==
  ASSUME OmpParity, NEW t \in Workers, WorkerEnterBarrier(t) PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![t] = "barrier_gather"]
      /\ pc[t] = "idle"
      /\ ~inSerial[t]
      /\ t \in Thread
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF WorkerEnterBarrier, serialVars, parityVars, Workers
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParWorkerStartTasks ==
  ASSUME OmpParity, NEW t \in Workers, WorkerStartTasks(t) PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![t] = "barrier_tasks"]
      /\ pc[t] = "barrier_gather"
      /\ t \in Thread
      /\ AllGathered
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF WorkerStartTasks, serialVars, parityVars, Workers
<1>2. pc[Primary] # "idle"
  BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF AllGathered
<1>. QED BY <1>1, <1>2, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParPrimaryStartTaskWait ==
  ASSUME OmpParity, PrimaryStartTaskWait PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_tasks"]
      /\ pc[Primary] = "barrier_gather"
      /\ ~cancelled
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF PrimaryStartTaskWait, serialVars, parityVars
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParPrimaryTaskTeamWait ==
  ASSUME OmpParity, PrimaryTaskTeamWait PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_task_wait"]
      /\ pc[Primary] = "barrier_tasks"
      /\ ~cancelled
      /\ ~inSerial[Primary]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF PrimaryTaskTeamWait, serialVars
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParPrimaryRelease ==
  ASSUME OmpParity, PrimaryRelease PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_release"]
      /\ pc[Primary] = "barrier_task_wait"
      /\ ~cancelled
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF PrimaryRelease, serialVars, parityVars
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParWorkerReceiveRelease ==
  ASSUME OmpParity, NEW t \in Workers, WorkerReceiveRelease(t) PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![t] = "barrier_release"]
      /\ pc[t] = "barrier_tasks"
      /\ t \in Thread
      /\ ~inSerial[t]
      /\ ~cancelled
      /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF WorkerReceiveRelease, serialVars, parityVars, Workers
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParTaskTeamSync ==
  ASSUME OmpParity, NEW t \in Thread, TaskTeamSync(t) PROVE OmpParity'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![t] = "barrier_sync"]
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = 1 - taskTeamSlot[t]]
      /\ pc[t] = "barrier_release"
      /\ ~inSerial[t]
      /\ UNCHANGED <<cancelled, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF TaskTeamSync, serialVars
<1>2. ~cancelled /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP2
<1>3. OmpPTypes' BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpPCs
<1>4. OmpP1' BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1
<1>5. OmpP2' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP2
<1>6. OmpP3' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP3
<1>7. OmpP4' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP4
<1>8. OmpP5'
  <2>1. OmpBase' = OmpBase BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpRealSlot, OmpFlipped
  <2>2. \A u \in Thread \ {t} : OmpRealSlot(u)' = OmpRealSlot(u) /\ (OmpFlipped(u)' <=> OmpFlipped(u))
    BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot, OmpFlipped
  <2>3. OmpRealSlot(t)' = 1 - OmpRealSlot(t) /\ OmpFlipped(t)' /\ ~OmpFlipped(t)
    BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot, OmpFlipped
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r30") DEF OmpParity, OmpP5, OmpPTypes
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, TL!SMTT("r30") DEF OmpParity

LEMMA OmpParBarrierDone ==
  ASSUME OmpParity, NEW t \in Thread, BarrierDone(t) PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![t] = "done"]
      /\ pc[t] = "barrier_sync"
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF BarrierDone, serialVars, parityVars
<1>2. ~cancelled /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP2
<1>. QED BY <1>1, <1>2, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParStartNextRound ==
  ASSUME OmpParity, StartNextRound PROVE OmpParity'
<1> USE OmpPrimaryThread
<1>1. /\ \A u \in Thread : pc[u] = "done"
      /\ pc' = [u \in Thread |-> "idle"]
      /\ cancelled' = FALSE
      /\ UNCHANGED <<taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF StartNextRound, serialVars, parityVars
<1>2. \A u \in Thread : ~inSerial[u]
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP1
<1>3. \A u \in Thread : OmpRealSlot(u) = OmpRealSlot(Primary)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP5, OmpFlipped
<1>4. OmpPTypes' BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpPCs
<1>5. OmpP1' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1
<1>6. OmpP2' BY <1>1, TL!SMTT("r30") DEF OmpP2
<1>7. OmpP3' BY <1>1, TL!SMTT("r30") DEF OmpP3
<1>8. OmpP4' BY <1>1, TL!SMTT("r30") DEF OmpP4
<1>9. OmpP5'
  <2>1. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u) /\ ~OmpFlipped(u)'
    BY <1>1, TL!SMTT("r30") DEF OmpRealSlot, OmpFlipped
  <2>2. OmpBase' = OmpRealSlot(Primary)
    BY <2>1, TL!SMTT("r30") DEF OmpBase
  <2>. QED BY <1>3, <2>1, <2>2, TL!SMTT("r30") DEF OmpP5
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, TL!SMTT("r30") DEF OmpParity

LEMMA OmpParCancelBarrier ==
  ASSUME OmpParity, CancelBarrier PROVE OmpParity'
<1> USE OmpPrimaryThread
<1>1. /\ ~cancelled
      /\ pc[Primary] \in {"barrier_gather", "barrier_tasks"}
      /\ cancelled' = TRUE
      /\ UNCHANGED <<pc, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF CancelBarrier, serialVars, parityVars
<1>2. \A u \in Thread : pc[u] \notin {"barrier_release", "barrier_sync", "done"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP2, OmpP3
<1>3. \A u \in Thread : ~OmpFlipped(u) /\ ~OmpFlipped(u)'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpFlipped
<1>4. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u)
  BY <1>1, TL!SMTT("r30") DEF OmpRealSlot
<1>5. OmpP5' BY <1>3, <1>4, OmpP5Frame, TL!SMTT("r30") DEF OmpParity
<1>. QED BY <1>1, <1>2, <1>5, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4

LEMMA OmpParPrimaryCancelledBarrier ==
  ASSUME OmpParity, PrimaryCancelledBarrier PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "done"]
      /\ pc[Primary] \in {"barrier_gather", "barrier_tasks", "barrier_task_wait"}
      /\ cancelled
      /\ ~inSerial[Primary]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF PrimaryCancelledBarrier, serialVars, parityVars
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParWorkerCancelledBarrier ==
  ASSUME OmpParity, NEW t \in Workers, WorkerCancelledBarrier(t) PROVE OmpParity'
<1>1. /\ pc' = [pc EXCEPT ![t] = "done"]
      /\ pc[t] \in {"barrier_gather", "barrier_tasks"}
      /\ t \in Thread
      /\ cancelled
      /\ ~inSerial[t]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot>>
  BY TL!SMTT("r30") DEF WorkerCancelledBarrier, serialVars, parityVars, Workers
<1>. QED BY <1>1, OmpPrimaryThread, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4, OmpP5,
       OmpRealSlot, OmpFlipped, OmpBase, OmpPCs

LEMMA OmpParSerialEntry ==
  ASSUME OmpParity, NEW t \in Thread, SerializedParallelEntry(t) PROVE OmpParity'
<1>1. /\ pc[t] \in {"idle", "barrier_tasks"}
      /\ ~inSerial[t]
      /\ savedSlot' = [savedSlot EXCEPT ![t] = taskTeamSlot[t]]
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = 0]
      /\ inSerial' = [inSerial EXCEPT ![t] = TRUE]
      /\ UNCHANGED <<pc, cancelled>>
  BY TL!SMTT("r30") DEF SerializedParallelEntry
<1>2. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot
<1>3. \A u \in Thread : OmpFlipped(u)' <=> OmpFlipped(u)
  BY <1>1, TL!SMTT("r30") DEF OmpFlipped
<1>4. OmpP5' BY <1>2, <1>3, OmpP5Frame, TL!SMTT("r30") DEF OmpParity
<1>. QED BY <1>1, <1>4, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4

LEMMA OmpParSerialExit ==
  ASSUME OmpParity, NEW t \in Thread, SerializedParallelExit(t) PROVE OmpParity'
<1>1. /\ inSerial[t]
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = savedSlot[t]]
      /\ savedSlot' = [savedSlot EXCEPT ![t] = Nil]
      /\ inSerial' = [inSerial EXCEPT ![t] = FALSE]
      /\ UNCHANGED <<pc, cancelled>>
  BY TL!SMTT("r30") DEF SerializedParallelExit
<1>2. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot
<1>3. \A u \in Thread : OmpFlipped(u)' <=> OmpFlipped(u)
  BY <1>1, TL!SMTT("r30") DEF OmpFlipped
<1>4. OmpP5' BY <1>2, <1>3, OmpP5Frame, TL!SMTT("r30") DEF OmpParity
<1>. QED BY <1>1, <1>4, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP2, OmpP3, OmpP4

LEMMA OmpParityStep == OmpParity /\ [Next]_allVars => OmpParity'
<1> SUFFICES ASSUME OmpParity, [Next]_allVars PROVE OmpParity' BY TL!SMTT("r30")
<1>1. CASE PrimaryEnterBarrier
  BY <1>1, OmpParPrimaryEnterBarrier, TL!SMTT("r30")
<1>2. CASE \E t \in Workers : WorkerEnterBarrier(t)
  BY <1>2, OmpParWorkerEnterBarrier, TL!SMTT("r30")
<1>3. CASE \E t \in Workers : WorkerStartTasks(t)
  BY <1>3, OmpParWorkerStartTasks, TL!SMTT("r30")
<1>4. CASE PrimaryStartTaskWait
  BY <1>4, OmpParPrimaryStartTaskWait, TL!SMTT("r30")
<1>5. CASE \E t \in Thread : ScheduleTask(t)
  <2>1. UNCHANGED OmpParVars BY <1>5, TL!SMTT("r30") DEF ScheduleTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>6. CASE \E t \in Thread : ScheduleDetachTask(t)
  <2>1. UNCHANGED OmpParVars BY <1>6, TL!SMTT("r30") DEF ScheduleDetachTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>7. CASE \E t \in Thread : ExecuteTask(t)
  <2>1. UNCHANGED OmpParVars BY <1>7, TL!SMTT("r30") DEF ExecuteTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>8. CASE \E thief, victim \in Thread : StealTask(thief, victim)
  <2>1. UNCHANGED OmpParVars BY <1>8, TL!SMTT("r30") DEF StealTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>9. CASE \E t \in Thread, task \in Task : CompleteTask(t, task)
  <2>1. UNCHANGED OmpParVars BY <1>9, TL!SMTT("r30") DEF CompleteTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>10. CASE \E t \in Thread, task \in Task : DetachTask(t, task)
  <2>1. UNCHANGED OmpParVars BY <1>10, TL!SMTT("r30") DEF DetachTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>11. CASE \E task \in Task : FulfillEvent(task)
  <2>1. UNCHANGED OmpParVars BY <1>11, TL!SMTT("r30") DEF FulfillEvent, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>12. CASE \E task \in Task : EarlyFulfillEvent(task)
  <2>1. UNCHANGED OmpParVars BY <1>12, TL!SMTT("r30") DEF EarlyFulfillEvent, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>13. CASE \E task \in Task : ProxyTaskComplete(task)
  <2>1. UNCHANGED OmpParVars BY <1>13, TL!SMTT("r30") DEF ProxyTaskComplete, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>14. CASE \E t \in Thread : ThreadFinishTasks(t)
  <2>1. UNCHANGED OmpParVars BY <1>14, TL!SMTT("r30") DEF ThreadFinishTasks, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>15. CASE \E t \in Thread : ThreadFinishTasksWeak(t)
  <2>1. UNCHANGED OmpParVars BY <1>15, TL!SMTT("r30") DEF ThreadFinishTasksWeak, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>16. CASE PrimaryTaskTeamWait
  BY <1>16, OmpParPrimaryTaskTeamWait, TL!SMTT("r30")
<1>17. CASE PrimaryRelease
  BY <1>17, OmpParPrimaryRelease, TL!SMTT("r30")
<1>18. CASE \E t \in Workers : WorkerReceiveRelease(t)
  BY <1>18, OmpParWorkerReceiveRelease, TL!SMTT("r30")
<1>19. CASE \E t \in Thread : TaskTeamSync(t)
  BY <1>19, OmpParTaskTeamSync, TL!SMTT("r30")
<1>20. CASE \E t \in Thread : BarrierDone(t)
  BY <1>20, OmpParBarrierDone, TL!SMTT("r30")
<1>21. CASE StartNextRound
  BY <1>21, OmpParStartNextRound, TL!SMTT("r30")
<1>22. CASE \E task \in Task : CancelQueuedTask(task)
  <2>1. UNCHANGED OmpParVars BY <1>22, TL!SMTT("r30") DEF CancelQueuedTask, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>23. CASE CancelBarrier
  BY <1>23, OmpParCancelBarrier, TL!SMTT("r30")
<1>24. CASE PrimaryCancelledBarrier
  BY <1>24, OmpParPrimaryCancelledBarrier, TL!SMTT("r30")
<1>25. CASE \E t \in Workers : WorkerCancelledBarrier(t)
  BY <1>25, OmpParWorkerCancelledBarrier, TL!SMTT("r30")
<1>26. CASE ReapTeam
  <2>1. UNCHANGED OmpParVars BY <1>26, TL!SMTT("r30") DEF ReapTeam, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>27. CASE \E t \in Workers : ReapThread(t)
  <2>1. UNCHANGED OmpParVars BY <1>27, TL!SMTT("r30") DEF ReapThread, OmpParVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>28. CASE \E t \in Thread : SerializedParallelEntry(t)
  BY <1>28, OmpParSerialEntry, TL!SMTT("r30")
<1>29. CASE \E t \in Thread : SerializedParallelExit(t)
  BY <1>29, OmpParSerialExit, TL!SMTT("r30")
<1>30. CASE UNCHANGED allVars
  <2>1. UNCHANGED OmpParVars BY <1>30, TL!SMTT("r30") DEF allVars, OmpParVars, barrierVars, parityVars, serialVars
  <2>. QED BY <2>1, OmpParityFrame, TL!SMTT("r30")
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15,
     <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30,
     TL!SMTT("r30") DEF Next

LEMMA OmpParitySpec == Spec => []OmpParity
<1>1. Init => OmpParity BY OmpParityInit, TL!SMTT("r30")
<1>2. OmpParity /\ [Next]_allVars => OmpParity' BY OmpParityStep, TL!SMTT("r30")
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec

LOCAL FST == INSTANCE FiniteSetTheorems

OmpPhases == {"free", "queued", "executing", "detached", "fulfilled", "completed", "cancelled"}
OmpStates == {"active", "finished", "reaped"}
OmpUnfin == {t \in Thread : ~threadFinished[t]}

OmpTTypes ==
  /\ threadFinished \in [Thread -> BOOLEAN]
  /\ threadState \in [Thread -> OmpStates]
  /\ taskPhase \in [Task -> OmpPhases]
  /\ taskOwner \in [Task -> Thread \cup {Nil}]
  /\ taskSlot \in [Task -> {0, 1, Nil}]
  /\ serialOwner \in [Task -> Thread \cup {Nil}]
  /\ taskRoot \in [Task -> Thread \cup {Nil}]
  /\ pendingTasks \in [Thread -> SUBSET Task]
  /\ taskTeamActive \in [{0, 1} -> BOOLEAN]
  /\ taskTeamRetired \in [{0, 1} -> BOOLEAN]
  /\ unfinished \in [{0, 1} -> Int]
OmpT1 == \A task \in Task : LiveTask(task) => taskRoot[task] \in Thread /\ task \in pendingTasks[taskRoot[task]]
OmpT2 == \A t \in Thread : threadFinished[t] => pendingTasks[t] = {}
OmpT3 == \A t \in Thread : threadState[t] = "active" => ~threadFinished[t]
OmpT4 == \A t \in Thread : pc[t] \in {"idle", "barrier_gather"} => ~threadFinished[t]
OmpT5 == \A task \in Task : LiveTask(task) /\ serialOwner[task] # Nil => inSerial[serialOwner[task]]
OmpT6 == pc[Primary] \in {"barrier_gather", "barrier_tasks"} =>
           unfinished[OmpRealSlot(Primary)] = Cardinality(OmpUnfin)
OmpT7 == (pc[Primary] \in {"barrier_gather", "barrier_tasks"} \/ cancelled) =>
           taskTeamActive[OmpBase] /\ ~taskTeamRetired[OmpBase]
OmpT8 == pc[Primary] = "idle" => ~taskTeamRetired[OmpBase]
OmpT9 == (pc[Primary] \in OmpLate /\ ~cancelled) => ~taskTeamActive[OmpBase] /\ taskTeamRetired[OmpBase]
OmpT10 == (pc[Primary] \in OmpLate /\ ~cancelled) =>
            \A t \in Thread : pc[t] \notin {"idle", "barrier_gather"} /\ (pc[t] = "barrier_tasks" => threadFinished[t])
OmpT11 == \A slot \in {0, 1} : taskTeamRetired[slot] =>
            \A task \in Task : LiveTask(task) /\ serialOwner[task] = Nil => taskSlot[task] # slot
OmpT12 == ActiveTasksImplyActiveTeam
OmpTask == OmpTTypes /\ OmpT1 /\ OmpT2 /\ OmpT3 /\ OmpT4 /\ OmpT5 /\ OmpT6 /\ OmpT7 /\ OmpT8
           /\ OmpT9 /\ OmpT10 /\ OmpT11 /\ OmpT12

OmpParentOf(t) ==
  IF \E pt \in Task : taskOwner[pt] = t /\ taskPhase[pt] = "executing"
  THEN CHOOSE pt \in Task : taskOwner[pt] = t /\ taskPhase[pt] = "executing"
  ELSE Nil
OmpRootOf(t) == IF OmpParentOf(t) = Nil THEN t ELSE taskRoot[OmpParentOf(t)]

LEMMA OmpBrCard == \A S : FST!Cardinality(S) = Cardinality(S)
  BY TL!Zenon DEF FST!Cardinality, Cardinality
LEMMA OmpBrFin == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY TL!Zenon DEF FST!IsFiniteSet, IsFiniteSet

LEMMA OmpCardRemove ==
  ASSUME NEW S, IsFiniteSet(S), NEW x \in S PROVE Cardinality(S \ {x}) = Cardinality(S) - 1
  BY FST!FS_RemoveElement, OmpBrCard, OmpBrFin, TL!SMTT("r30")
LEMMA OmpCardAdd ==
  ASSUME NEW S, IsFiniteSet(S), NEW x, x \notin S PROVE Cardinality(S \cup {x}) = Cardinality(S) + 1
  BY FST!FS_AddElement, OmpBrCard, OmpBrFin, TL!SMTT("r30")
LEMMA OmpCardZero ==
  ASSUME NEW S, IsFiniteSet(S), Cardinality(S) = 0 PROVE S = {}
  BY FST!FS_EmptySet, OmpBrCard, OmpBrFin, TL!SMTT("r30")
LEMMA OmpCardNat ==
  ASSUME NEW S, IsFiniteSet(S) PROVE Cardinality(S) \in Nat
  BY FST!FS_CardinalityType, OmpBrCard, OmpBrFin, TL!SMTT("r30")
LEMMA OmpSubThreadFinite ==
  ASSUME NEW S \in SUBSET Thread PROVE IsFiniteSet(S)
  BY ThreadDomain, FST!FS_Subset, OmpBrCard, OmpBrFin, TL!SMTT("r30")

LEMMA OmpUnfinFinite == IsFiniteSet(OmpUnfin)
  BY OmpSubThreadFinite, TL!SMTT("r30") DEF OmpUnfin

LEMMA OmpParentProp ==
  ASSUME NEW t
  PROVE  \/ OmpParentOf(t) = Nil
         \/ /\ OmpParentOf(t) \in Task
            /\ taskOwner[OmpParentOf(t)] = t
            /\ taskPhase[OmpParentOf(t)] = "executing"
  BY TL!SMTT("r30") DEF OmpParentOf

\* ---- frame lemmas ----
\* phase-related conjuncts preserved when Primary's pc and control vars are unchanged
LEMMA OmpPhaseFrame ==
  ASSUME OmpTask, pc'[Primary] = pc[Primary],
         UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished,
                     taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9'
<1>1. OmpBase' = OmpBase BY TL!SMTT("r30") DEF OmpBase, OmpFlipped, OmpRealSlot
<1>2. OmpRealSlot(Primary)' = OmpRealSlot(Primary) BY TL!SMTT("r30") DEF OmpRealSlot
<1>3. OmpUnfin' = OmpUnfin BY TL!SMTT("r30") DEF OmpUnfin
<1>. QED BY <1>1, <1>2, <1>3, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9

\* conjuncts that do not mention pc/cancelled/slots
LEMMA OmpDataFrame ==
  ASSUME OmpTask,
         UNCHANGED <<threadFinished, threadState, taskPhase, taskOwner, taskSlot, serialOwner, taskRoot,
                     pendingTasks, taskTeamActive, taskTeamRetired, unfinished, inSerial>>
  PROVE  OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT1, OmpT2, OmpT3, OmpT5, OmpT11, OmpT12,
     ActiveTasksImplyActiveTeam, LiveTask

\* conjuncts that only mention control vars
LEMMA OmpCtrlFrame ==
  ASSUME OmpTask,
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished,
                     taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
<1>1. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' BY OmpPhaseFrame, TL!SMTT("r30")
<1>2. OmpT4' /\ OmpT10' BY TL!SMTT("r30") DEF OmpTask, OmpT4, OmpT10
<1>. QED BY <1>1, <1>2, TL!SMTT("r30")

LEMMA OmpTaskFullFrame ==
  ASSUME OmpTask,
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpTask'
  BY OmpDataFrame, OmpCtrlFrame, TL!SMTT("r30") DEF OmpTask

\* ---- derived facts ----
LEMMA OmpUnflippedSlot ==
  ASSUME OmpParity, NEW t \in Thread,
         pc[t] \in {"idle", "barrier_gather", "barrier_tasks", "barrier_task_wait", "barrier_release"}
  PROVE  OmpRealSlot(t) = OmpBase
  BY TL!SMTT("r30") DEF OmpParity, OmpP5, OmpFlipped

LEMMA OmpSchedSlot ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, pc[t] \in {"idle", "barrier_tasks"},
         ~threadFinished[t], ~cancelled, ~inSerial[t]
  PROVE  taskTeamSlot[t] = OmpBase /\ ~taskTeamRetired[OmpBase]
<1> USE OmpPrimaryThread
<1>1. OmpRealSlot(t) = OmpBase BY OmpUnflippedSlot, TL!SMTT("r30")
<1>2. taskTeamSlot[t] = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpRealSlot
<1>3. ~taskTeamRetired[OmpBase]
  <2>1. CASE pc[Primary] = "idle" BY <2>1, TL!SMTT("r30") DEF OmpTask, OmpT8
  <2>2. CASE pc[Primary] \in {"barrier_gather", "barrier_tasks"} BY <2>2, TL!SMTT("r30") DEF OmpTask, OmpT7
  <2>3. CASE pc[Primary] \in OmpLate BY <2>3, TL!SMTT("r30") DEF OmpTask, OmpT10
  <2>. QED BY <2>1, <2>2, <2>3, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpPCs, OmpLate
<1>. QED BY <1>2, <1>3, TL!SMTT("r30")

LEMMA OmpExecSlot ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, pc[t] = "barrier_tasks", ~threadFinished[t], ~inSerial[t]
  PROVE  taskTeamSlot[t] = OmpBase /\ taskTeamActive[OmpBase]
<1> USE OmpPrimaryThread
<1>1. OmpRealSlot(t) = OmpBase BY OmpUnflippedSlot, TL!SMTT("r30")
<1>2. taskTeamSlot[t] = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpRealSlot
<1>3. pc[Primary] # "idle" BY TL!SMTT("r30") DEF OmpParity, OmpP4
<1>4. ~(pc[Primary] \in OmpLate /\ ~cancelled) BY TL!SMTT("r30") DEF OmpTask, OmpT10
<1>5. pc[Primary] \in {"barrier_gather", "barrier_tasks"} \/ cancelled
  BY <1>3, <1>4, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpPCs, OmpLate
<1>6. taskTeamActive[OmpBase] BY <1>5, TL!SMTT("r30") DEF OmpTask, OmpT7
<1>. QED BY <1>2, <1>6, TL!SMTT("r30")

LEMMA OmpStealSlot ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, pc[t] = "barrier_tasks", ~inSerial[t],
         NEW task \in Task, taskSlot[task] = taskTeamSlot[t], serialOwner[task] = Nil,
         taskPhase[task] = "queued"
  PROVE  /\ taskTeamSlot[t] = OmpBase
         /\ taskTeamActive[OmpBase]
         /\ pc[Primary] \in {"barrier_gather", "barrier_tasks"} \/ cancelled
<1> USE OmpPrimaryThread
<1>1. OmpRealSlot(t) = OmpBase BY OmpUnflippedSlot, TL!SMTT("r30")
<1>2. taskTeamSlot[t] = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpRealSlot
<1>3. pc[Primary] # "idle" BY TL!SMTT("r30") DEF OmpParity, OmpP4
<1>4. ~(pc[Primary] \in OmpLate /\ ~cancelled)
  <2> SUFFICES ASSUME pc[Primary] \in OmpLate, ~cancelled PROVE FALSE BY TL!SMTT("r30")
  <2>1. taskTeamRetired[OmpBase] BY TL!SMTT("r30") DEF OmpTask, OmpT9
  <2>2. OmpBase \in {0, 1} BY <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes
  <2>. QED BY <2>1, <2>2, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT11, LiveTask
<1>5. pc[Primary] \in {"barrier_gather", "barrier_tasks"} \/ cancelled
  BY <1>3, <1>4, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpPCs, OmpLate
<1>6. taskTeamActive[OmpBase] BY <1>5, TL!SMTT("r30") DEF OmpTask, OmpT7
<1>. QED BY <1>2, <1>5, <1>6, TL!SMTT("r30")

LEMMA OmpAllFinished ==
  ASSUME OmpTask, pc[Primary] \in {"barrier_gather", "barrier_tasks"},
         unfinished[OmpRealSlot(Primary)] = 0
  PROVE  /\ \A u \in Thread : threadFinished[u]
         /\ \A u \in Thread : pendingTasks[u] = {}
         /\ \A x \in Task : ~LiveTask(x)
<1>1. Cardinality(OmpUnfin) = 0 BY TL!SMTT("r30") DEF OmpTask, OmpT6
<1>2. OmpUnfin = {} BY <1>1, OmpUnfinFinite, OmpCardZero, TL!SMTT("r30")
<1>3. \A u \in Thread : threadFinished[u] BY <1>2, TL!SMTT("r30") DEF OmpUnfin
<1>4. \A u \in Thread : pendingTasks[u] = {} BY <1>3, TL!SMTT("r30") DEF OmpTask, OmpT2
<1>5. \A x \in Task : ~LiveTask(x) BY <1>4, TL!SMTT("r30") DEF OmpTask, OmpT1
<1>. QED BY <1>3, <1>4, <1>5, TL!SMTT("r30")

LEMMA OmpTaskInit == Init => OmpTask
<1> SUFFICES ASSUME Init PROVE OmpTask BY TL!SMTT("r30")
<1> USE OmpPrimaryThread
<1>1. OmpTTypes BY TL!SMTT("r30") DEF Init, OmpTTypes, OmpStates, OmpPhases
<1>2. OmpT1 /\ OmpT2 /\ OmpT3 /\ OmpT4 /\ OmpT5 /\ OmpT11 /\ OmpT12
  BY TL!SMTT("r30") DEF Init, OmpT1, OmpT2, OmpT3, OmpT4, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>3. OmpT6 /\ OmpT7 /\ OmpT9 /\ OmpT10 BY TL!SMTT("r30") DEF Init, OmpT6, OmpT7, OmpT9, OmpT10, OmpLate
<1>4. OmpT8
  <2>1. OmpBase \in {0, 1} BY TL!SMTT("r30") DEF Init, OmpBase, OmpFlipped, OmpRealSlot
  <2>. QED BY <2>1, TL!SMTT("r30") DEF Init, OmpT8
<1>. QED BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r30") DEF OmpTask

\* ---- per-action preservation of OmpTask ----
LEMMA OmpTskPrimaryEnterBarrier ==
  ASSUME OmpParity, OmpTask, PrimaryEnterBarrier PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_gather"]
      /\ pc[Primary] = "idle"
      /\ ~inSerial[Primary]
      /\ taskTeamActive' = [taskTeamActive EXCEPT ![taskTeamSlot[Primary]] = TRUE]
      /\ unfinished' = [unfinished EXCEPT ![taskTeamSlot[Primary]] = NumThreads]
      /\ taskTeamRetired' = [taskTeamRetired EXCEPT ![taskTeamSlot[Primary]] = FALSE]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks>>
  BY TL!SMTT("r30") DEF PrimaryEnterBarrier, CurrentSlot, lifecycleVars, taskVars, serialVars
<1>2. /\ taskTeamSlot[Primary] \in {0, 1}
      /\ OmpBase' = taskTeamSlot[Primary]
      /\ OmpRealSlot(Primary)' = taskTeamSlot[Primary]
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpFlipped, OmpRealSlot
<1>3. \A u \in Thread : pc[u] \in {"idle", "barrier_gather"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP4
<1>4. OmpUnfin' = Thread
  BY <1>1, <1>3, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpUnfin
<1>5. NumThreads \in Nat /\ Cardinality(OmpUnfin') = NumThreads
  BY <1>4, ThreadDomain, OmpCardNat, TL!SMTT("r30") DEF NumThreads
<1>6. OmpTTypes' BY <1>1, <1>2, <1>5, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>7. OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT3, OmpT5, LiveTask
<1>8. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>9. OmpT6' BY <1>1, <1>2, <1>5, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT6
<1>10. OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT7, OmpT8, OmpT9, OmpT10, OmpLate, OmpParity, OmpPTypes
<1>11. OmpT11' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT11, LiveTask
<1>12. OmpT12' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT12, ActiveTasksImplyActiveTeam
<1>. QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskWorkerEnterBarrier ==
  ASSUME OmpParity, OmpTask, NEW t \in Workers, WorkerEnterBarrier(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ t \in Thread /\ t # Primary
      /\ pc' = [pc EXCEPT ![t] = "barrier_gather"]
      /\ pc[t] = "idle"
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF WorkerEnterBarrier, Workers, parityVars, lifecycleVars, taskVars, serialVars
<1>2. pc'[Primary] = pc[Primary] BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>3. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>4. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' BY <1>1, <1>2, OmpPhaseFrame, TL!SMTT("r30")
<1>5. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>6. OmpT10' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT10, OmpParity, OmpPTypes
<1>. QED BY <1>3, <1>4, <1>5, <1>6, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskWorkerStartTasks ==
  ASSUME OmpParity, OmpTask, NEW t \in Workers, WorkerStartTasks(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ t \in Thread /\ t # Primary
      /\ pc' = [pc EXCEPT ![t] = "barrier_tasks"]
      /\ pc[t] = "barrier_gather"
      /\ threadState' = [threadState EXCEPT ![t] = "active"]
      /\ threadFinished' = [threadFinished EXCEPT ![t] = FALSE]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF WorkerStartTasks, Workers, parityVars, taskVars, serialVars
<1>2. threadFinished' = threadFinished
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT4
<1>3. pc'[Primary] = pc[Primary] BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>4. OmpTTypes' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>5. OmpT1' /\ OmpT2' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>6. OmpT3' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT3
<1>7. OmpT4' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>8. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' BY <1>1, <1>2, <1>3, OmpPhaseFrame, TL!SMTT("r30")
<1>9. OmpT10' BY <1>1, <1>2, <1>3, TL!SMTT("r30") DEF OmpTask, OmpT10, OmpParity, OmpPTypes
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskPrimaryStartTaskWait ==
  ASSUME OmpParity, OmpTask, PrimaryStartTaskWait PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_tasks"]
      /\ pc[Primary] = "barrier_gather"
      /\ ~cancelled
      /\ threadState' = [threadState EXCEPT ![Primary] = "active"]
      /\ threadFinished' = [threadFinished EXCEPT ![Primary] = FALSE]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF PrimaryStartTaskWait, parityVars, taskVars, serialVars
<1>2. threadFinished' = threadFinished
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT4
<1>3. OmpBase' = OmpBase /\ OmpRealSlot(Primary)' = OmpRealSlot(Primary)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpFlipped, OmpRealSlot
<1>4. OmpUnfin' = OmpUnfin BY <1>2, TL!SMTT("r30") DEF OmpUnfin
<1>5. OmpTTypes' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>6. OmpT1' /\ OmpT2' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>7. OmpT3' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT3
<1>8. OmpT4' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>9. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
  BY <1>1, <1>3, <1>4, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9, OmpT10, OmpLate, OmpParity, OmpPTypes
<1>. QED BY <1>5, <1>6, <1>7, <1>8, <1>9, TL!SMTT("r30") DEF OmpTask

\* common core of ScheduleTask / ScheduleDetachTask
OmpSchedCore(t, task) ==
  /\ taskRoot' = [taskRoot EXCEPT ![task] = OmpRootOf(t)]
  /\ pendingTasks' = [pendingTasks EXCEPT ![OmpRootOf(t)] = pendingTasks[OmpRootOf(t)] \cup {task}]
  /\ serialOwner' = [serialOwner EXCEPT ![task] = IF inSerial[t] THEN t ELSE Nil]
  /\ taskPhase' = [taskPhase EXCEPT ![task] = "queued"]
  /\ taskOwner' = [taskOwner EXCEPT ![task] = Nil]
  /\ taskSlot' = [taskSlot EXCEPT ![task] = taskTeamSlot[t]]

LEMMA OmpTskSchedCore ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, NEW task \in Task,
         pc[t] \in {"idle", "barrier_tasks"}, ~cancelled, ~threadFinished[t],
         taskPhase[task] = "free", OmpSchedCore(t, task),
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpTask'
<1> USE OmpPrimaryThread
<1>1. OmpRootOf(t) \in Thread /\ ~threadFinished[OmpRootOf(t)]
  <2>1. CASE OmpParentOf(t) = Nil BY <2>1, TL!SMTT("r30") DEF OmpRootOf
  <2>2. CASE OmpParentOf(t) # Nil
    <3>1. OmpParentOf(t) \in Task /\ taskPhase[OmpParentOf(t)] = "executing" BY <2>2, OmpParentProp, TL!SMTT("r30")
    <3>2. taskRoot[OmpParentOf(t)] \in Thread /\ OmpParentOf(t) \in pendingTasks[taskRoot[OmpParentOf(t)]]
      BY <3>1, TL!SMTT("r30") DEF OmpTask, OmpT1, LiveTask
    <3>3. ~threadFinished[taskRoot[OmpParentOf(t)]] BY <3>2, TL!SMTT("r30") DEF OmpTask, OmpT2
    <3>. QED BY <2>2, <3>2, <3>3, TL!SMTT("r30") DEF OmpRootOf
  <2>. QED BY <2>1, <2>2, TL!SMTT("r30")
<1>2. ~inSerial[t] => taskTeamSlot[t] = OmpBase /\ ~taskTeamRetired[OmpBase]
  BY OmpSchedSlot, TL!SMTT("r30")
<1>3. OmpTTypes' BY <1>1, TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpPhases, OmpParity, OmpPTypes
<1>4. OmpT1' BY <1>1, TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpT1, LiveTask
<1>5. OmpT2' BY <1>1, TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpT2
<1>6. OmpT5' BY TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpT5, LiveTask
<1>7. OmpT11' BY <1>2, TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpT11, LiveTask
<1>8. OmpT12' BY TL!SMTT("r30") DEF OmpSchedCore, OmpTask, OmpTTypes, OmpT12, ActiveTasksImplyActiveTeam
<1>9. OmpT3' BY TL!SMTT("r30") DEF OmpTask, OmpT3
<1>10. OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10' BY OmpCtrlFrame, TL!SMTT("r30")
<1>. QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskSchedule ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, ScheduleTask(t) PROVE OmpTask'
<1>1. /\ pc[t] \in {"idle", "barrier_tasks"} /\ ~cancelled /\ ~threadFinished[t]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished>>
      /\ \E task \in Task : taskPhase[task] = "free" /\ OmpSchedCore(t, task)
  BY TL!SMTT("r30") DEF ScheduleTask, FreeTasks, CurrentSlot, OmpSchedCore, OmpRootOf, OmpParentOf,
     parityVars, lifecycleVars, serialVars
<1>. QED BY <1>1, OmpTskSchedCore, TL!SMTT("r30")

LEMMA OmpTskScheduleDetach ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, ScheduleDetachTask(t) PROVE OmpTask'
<1>1. /\ pc[t] \in {"idle", "barrier_tasks"} /\ ~cancelled /\ ~threadFinished[t]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished>>
      /\ \E task \in Task : taskPhase[task] = "free" /\ OmpSchedCore(t, task)
  BY TL!SMTT("r30") DEF ScheduleDetachTask, FreeTasks, CurrentSlot, OmpSchedCore, OmpRootOf, OmpParentOf,
     parityVars, lifecycleVars, serialVars
<1>. QED BY <1>1, OmpTskSchedCore, TL!SMTT("r30")

LEMMA OmpTskExecute ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, ExecuteTask(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc[t] = "barrier_tasks" \/ (inSerial[t] /\ pc[t] = "idle")
      /\ threadState[t] = "active"
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished, taskSlot, taskRoot, pendingTasks, serialOwner>>
      /\ \E task \in Task :
           /\ taskPhase[task] = "queued"
           /\ IF inSerial[t] THEN serialOwner[task] = t
              ELSE serialOwner[task] = Nil /\ taskSlot[task] = taskTeamSlot[t]
           /\ taskPhase' = [taskPhase EXCEPT ![task] = "executing"]
           /\ taskOwner' = [taskOwner EXCEPT ![task] = t]
  BY TL!SMTT("r30") DEF ExecuteTask, CurrentSlot, SerialQueuedTasks, QueuedTasks, parityVars, lifecycleVars, serialVars
<1>2. PICK task \in Task :
           /\ taskPhase[task] = "queued"
           /\ IF inSerial[t] THEN serialOwner[task] = t
              ELSE serialOwner[task] = Nil /\ taskSlot[task] = taskTeamSlot[t]
           /\ taskPhase' = [taskPhase EXCEPT ![task] = "executing"]
           /\ taskOwner' = [taskOwner EXCEPT ![task] = t]
  BY <1>1, TL!SMTT("r30")
<1>3. ~threadFinished[t] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT3
<1>4. \A x \in Task : LiveTask(x)' <=> LiveTask(x)
  BY <1>2, TL!SMTT("r30") DEF LiveTask, OmpTask, OmpTTypes
<1>5. OmpTTypes' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpPhases
<1>6. OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11'
  BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT3, OmpT5, OmpT11
<1>7. OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10' BY <1>1, OmpCtrlFrame, TL!SMTT("r30")
<1>8. OmpT12'
  <2>1. CASE inSerial[t]
    BY <1>1, <1>2, <2>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT12, ActiveTasksImplyActiveTeam
  <2>2. CASE ~inSerial[t]
    <3>1. pc[t] = "barrier_tasks" BY <1>1, <2>2, TL!SMTT("r30")
    <3>2. taskTeamSlot[t] = OmpBase /\ taskTeamActive[OmpBase] BY <1>3, <2>2, <3>1, OmpExecSlot, TL!SMTT("r30")
    <3>. QED BY <1>1, <1>2, <2>2, <3>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT12, ActiveTasksImplyActiveTeam
  <2>. QED BY <2>1, <2>2, TL!SMTT("r30")
<1>. QED BY <1>5, <1>6, <1>7, <1>8, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskSteal ==
  ASSUME OmpParity, OmpTask, NEW thief \in Thread, NEW victim \in Thread, StealTask(thief, victim)
  PROVE  OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ ~inSerial[thief] /\ pc[thief] = "barrier_tasks"
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, taskTeamActive, taskTeamRetired,
                     taskSlot, taskRoot, pendingTasks, serialOwner>>
      /\ threadState' = [threadState EXCEPT ![thief] = "active"]
      /\ \E task \in Task :
           /\ taskPhase[task] = "queued" /\ serialOwner[task] = Nil /\ taskSlot[task] = taskTeamSlot[thief]
           /\ taskPhase' = [taskPhase EXCEPT ![task] = "executing"]
           /\ taskOwner' = [taskOwner EXCEPT ![task] = thief]
           /\ IF threadFinished[thief]
              THEN /\ unfinished' = [unfinished EXCEPT ![taskTeamSlot[thief]] = unfinished[taskTeamSlot[thief]] + 1]
                   /\ threadFinished' = [threadFinished EXCEPT ![thief] = FALSE]
              ELSE UNCHANGED <<unfinished, threadFinished>>
  BY TL!SMTT("r30") DEF StealTask, CurrentSlot, QueuedTasks, serialVars
<1>2. PICK task \in Task :
           /\ taskPhase[task] = "queued" /\ serialOwner[task] = Nil /\ taskSlot[task] = taskTeamSlot[thief]
           /\ taskPhase' = [taskPhase EXCEPT ![task] = "executing"]
           /\ taskOwner' = [taskOwner EXCEPT ![task] = thief]
           /\ IF threadFinished[thief]
              THEN /\ unfinished' = [unfinished EXCEPT ![taskTeamSlot[thief]] = unfinished[taskTeamSlot[thief]] + 1]
                   /\ threadFinished' = [threadFinished EXCEPT ![thief] = FALSE]
              ELSE UNCHANGED <<unfinished, threadFinished>>
  BY <1>1, TL!SMTT("r30")
<1>3. /\ taskTeamSlot[thief] = OmpBase
      /\ taskTeamActive[OmpBase]
      /\ pc[Primary] \in {"barrier_gather", "barrier_tasks"} \/ cancelled
  BY <1>1, <1>2, OmpStealSlot, TL!SMTT("r30")
<1>4. /\ threadFinished' \in [Thread -> BOOLEAN]
      /\ threadFinished'[thief] = FALSE
      /\ \A u \in Thread \ {thief} : threadFinished'[u] = threadFinished[u]
      /\ unfinished' \in [{0, 1} -> Int]
  BY <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpParity, OmpPTypes
<1>5. \A x \in Task : LiveTask(x)' <=> LiveTask(x)
  BY <1>2, TL!SMTT("r30") DEF LiveTask, OmpTask, OmpTTypes
<1>6. OmpTTypes' BY <1>1, <1>2, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpPhases, OmpStates
<1>7. OmpT1' /\ OmpT5' /\ OmpT11' BY <1>1, <1>5, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT5, OmpT11
<1>8. OmpT2' /\ OmpT4' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpT2, OmpT4
<1>9. OmpT3' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT3
<1>10. OmpT6'
  <2>1. OmpRealSlot(Primary)' = OmpRealSlot(Primary) BY <1>1, TL!SMTT("r30") DEF OmpRealSlot
  <2>2. CASE pc[Primary] \in {"barrier_gather", "barrier_tasks"}
    <3>1. OmpRealSlot(Primary) = OmpBase BY <2>2, OmpUnflippedSlot, TL!SMTT("r30")
    <3>2. CASE threadFinished[thief]
      <4>1. OmpUnfin' = OmpUnfin \cup {thief} BY <1>4, <3>2, TL!SMTT("r30") DEF OmpUnfin
      <4>2. thief \notin OmpUnfin BY <3>2, TL!SMTT("r30") DEF OmpUnfin
      <4>3. Cardinality(OmpUnfin') = Cardinality(OmpUnfin) + 1
        BY <4>1, <4>2, OmpUnfinFinite, OmpCardAdd, TL!SMTT("r30")
      <4>4. unfinished' = [unfinished EXCEPT ![taskTeamSlot[thief]] = unfinished[taskTeamSlot[thief]] + 1]
        BY <1>2, <3>2, TL!SMTT("r30")
      <4>. QED BY <2>1, <2>2, <3>1, <1>3, <4>3, <4>4, <1>1, TL!SMTT("r30")
               DEF OmpTask, OmpT6, OmpTTypes, OmpParity, OmpPTypes
    <3>3. CASE ~threadFinished[thief]
      <4>1. UNCHANGED <<unfinished, threadFinished>> BY <1>2, <3>3, TL!SMTT("r30")
      <4>2. OmpUnfin' = OmpUnfin BY <4>1, TL!SMTT("r30") DEF OmpUnfin
      <4>. QED BY <2>1, <2>2, <4>1, <4>2, <1>1, TL!SMTT("r30") DEF OmpTask, OmpT6
    <3>. QED BY <3>2, <3>3, TL!SMTT("r30")
  <2>3. CASE pc[Primary] \notin {"barrier_gather", "barrier_tasks"}
    BY <2>3, <1>1, TL!SMTT("r30") DEF OmpT6
  <2>. QED BY <2>2, <2>3, TL!SMTT("r30")
<1>11. OmpT7' /\ OmpT8' /\ OmpT9'
  <2>1. OmpBase' = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpBase, OmpFlipped, OmpRealSlot
  <2>. QED BY <2>1, <1>1, TL!SMTT("r30") DEF OmpTask, OmpT7, OmpT8, OmpT9
<1>12. OmpT10' BY <1>1, <1>3, TL!SMTT("r30") DEF OmpT10, OmpLate
<1>13. OmpT12' BY <1>1, <1>2, <1>3, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT12, ActiveTasksImplyActiveTeam
<1>. QED BY <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, TL!SMTT("r30") DEF OmpTask

\* common core: a live task leaves the live set (CompleteTask, ProxyTaskComplete, CancelQueuedTask)
LEMMA OmpTskRemoveCore ==
  ASSUME OmpParity, OmpTask, NEW task \in Task, LiveTask(task),
         NEW ph \in {"completed", "cancelled"},
         taskPhase' = [taskPhase EXCEPT ![task] = ph],
         pendingTasks' = [pendingTasks EXCEPT ![taskRoot[task]] = pendingTasks[taskRoot[task]] \ {task}],
         taskOwner' \in [Task -> Thread \cup {Nil}],
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskSlot, serialOwner, taskRoot, taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpTask'
<1>1. taskRoot[task] \in Thread BY TL!SMTT("r30") DEF OmpTask, OmpT1
<1>2. \A x \in Task : LiveTask(x)' => LiveTask(x) /\ x # task
  BY TL!SMTT("r30") DEF LiveTask, OmpTask, OmpTTypes
<1>3. \A x \in Task : taskPhase'[x] = "executing" => taskPhase[x] = "executing" /\ x # task
  BY TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>4. OmpTTypes' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpPhases
<1>5. OmpT1' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT1
<1>6. OmpT2' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT2
<1>7. OmpT5' /\ OmpT11' BY <1>2, TL!SMTT("r30") DEF OmpTask, OmpT5, OmpT11
<1>8. OmpT12' BY <1>3, TL!SMTT("r30") DEF OmpTask, OmpT12, ActiveTasksImplyActiveTeam
<1>9. OmpT3' BY TL!SMTT("r30") DEF OmpTask, OmpT3
<1>10. OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10' BY OmpCtrlFrame, TL!SMTT("r30")
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, TL!SMTT("r30") DEF OmpTask

\* common core: a non-executing live-to-live phase change (DetachTask, FulfillEvent)
LEMMA OmpTskMoveCore ==
  ASSUME OmpParity, OmpTask, NEW task \in Task, LiveTask(task),
         NEW ph \in {"detached", "fulfilled"},
         taskPhase' = [taskPhase EXCEPT ![task] = ph],
         taskOwner' \in [Task -> Thread \cup {Nil}],
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskSlot, serialOwner, taskRoot, pendingTasks, taskTeamActive, taskTeamRetired, unfinished>>
  PROVE  OmpTask'
<1>1. \A x \in Task : LiveTask(x)' <=> LiveTask(x)
  BY TL!SMTT("r30") DEF LiveTask, OmpTask, OmpTTypes
<1>2. \A x \in Task : taskPhase'[x] = "executing" => taskPhase[x] = "executing"
  BY TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>3. OmpTTypes' BY TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpPhases
<1>4. OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT3, OmpT5, OmpT11
<1>5. OmpT12' BY <1>2, TL!SMTT("r30") DEF OmpTask, OmpT12, ActiveTasksImplyActiveTeam
<1>6. OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10' BY OmpCtrlFrame, TL!SMTT("r30")
<1>. QED BY <1>3, <1>4, <1>5, <1>6, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskComplete ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, NEW task \in Task, CompleteTask(t, task) PROVE OmpTask'
<1>1. /\ taskPhase[task] = "executing"
      /\ pendingTasks' = [pendingTasks EXCEPT ![taskRoot[task]] = pendingTasks[taskRoot[task]] \ {task}]
      /\ taskPhase' = [taskPhase EXCEPT ![task] = "completed"]
      /\ taskOwner' = [taskOwner EXCEPT ![task] = Nil]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished, taskSlot, taskRoot, serialOwner>>
  BY TL!SMTT("r30") DEF CompleteTask, parityVars, lifecycleVars, serialVars
<1>2. LiveTask(task) BY <1>1, TL!SMTT("r30") DEF LiveTask
<1>3. taskOwner' \in [Task -> Thread \cup {Nil}] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>. QED BY <1>1, <1>2, <1>3, OmpTskRemoveCore, TL!SMTT("r30")

LEMMA OmpTskProxyComplete ==
  ASSUME OmpParity, OmpTask, NEW task \in Task, ProxyTaskComplete(task) PROVE OmpTask'
<1>1. /\ taskPhase[task] = "fulfilled"
      /\ pendingTasks' = [pendingTasks EXCEPT ![taskRoot[task]] = pendingTasks[taskRoot[task]] \ {task}]
      /\ taskPhase' = [taskPhase EXCEPT ![task] = "completed"]
      /\ taskOwner' = [taskOwner EXCEPT ![task] = Nil]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskTeamActive, taskTeamRetired, unfinished, taskSlot, taskRoot, serialOwner>>
  BY TL!SMTT("r30") DEF ProxyTaskComplete, parityVars, lifecycleVars, serialVars
<1>2. LiveTask(task) BY <1>1, TL!SMTT("r30") DEF LiveTask
<1>3. taskOwner' \in [Task -> Thread \cup {Nil}] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>. QED BY <1>1, <1>2, <1>3, OmpTskRemoveCore, TL!SMTT("r30")

LEMMA OmpTskCancelQueued ==
  ASSUME OmpParity, OmpTask, NEW task \in Task, CancelQueuedTask(task) PROVE OmpTask'
<1>1. /\ taskPhase[task] = "queued"
      /\ taskPhase' = [taskPhase EXCEPT ![task] = "cancelled"]
      /\ pendingTasks' = [pendingTasks EXCEPT ![taskRoot[task]] = pendingTasks[taskRoot[task]] \ {task}]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskOwner, taskSlot, serialOwner, taskRoot, taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF CancelQueuedTask, parityVars, lifecycleVars, serialVars
<1>2. LiveTask(task) BY <1>1, TL!SMTT("r30") DEF LiveTask
<1>3. taskOwner' \in [Task -> Thread \cup {Nil}] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>. QED BY <1>1, <1>2, <1>3, OmpTskRemoveCore, TL!SMTT("r30")

LEMMA OmpTskDetach ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, NEW task \in Task, DetachTask(t, task) PROVE OmpTask'
<1>1. /\ taskPhase[task] = "executing"
      /\ taskPhase' = [taskPhase EXCEPT ![task] = "detached"]
      /\ taskOwner' = [taskOwner EXCEPT ![task] = Nil]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskSlot, serialOwner, taskRoot, pendingTasks, taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF DetachTask, parityVars, lifecycleVars, serialVars
<1>2. LiveTask(task) BY <1>1, TL!SMTT("r30") DEF LiveTask
<1>3. taskOwner' \in [Task -> Thread \cup {Nil}] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>. QED BY <1>1, <1>2, <1>3, OmpTskMoveCore, TL!SMTT("r30")

LEMMA OmpTskFulfill ==
  ASSUME OmpParity, OmpTask, NEW task \in Task, FulfillEvent(task) PROVE OmpTask'
<1>1. /\ taskPhase[task] = "detached"
      /\ taskPhase' = [taskPhase EXCEPT ![task] = "fulfilled"]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks, taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF FulfillEvent, parityVars, lifecycleVars, serialVars
<1>2. LiveTask(task) BY <1>1, TL!SMTT("r30") DEF LiveTask
<1>3. taskOwner' \in [Task -> Thread \cup {Nil}] BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>. QED BY <1>1, <1>2, <1>3, OmpTskMoveCore, TL!SMTT("r30")

\* common core of ThreadFinishTasks / ThreadFinishTasksWeak
LEMMA OmpTskFinishCore ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread,
         pc[t] = "barrier_tasks", ~threadFinished[t], pendingTasks[t] = {}, ~inSerial[t],
         unfinished' = [unfinished EXCEPT ![taskTeamSlot[t]] = unfinished[taskTeamSlot[t]] - 1],
         threadFinished' = [threadFinished EXCEPT ![t] = TRUE],
         threadState' = [threadState EXCEPT ![t] = "finished"],
         UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, taskTeamActive, taskTeamRetired,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks>>
  PROVE  OmpTask'
<1> USE OmpPrimaryThread
<1>1. taskTeamSlot[t] \in {0, 1} BY TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>2. OmpTTypes' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>3. OmpT1' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>4. OmpT2' /\ OmpT3' /\ OmpT4'
  BY TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT2, OmpT3, OmpT4, OmpParity, OmpPTypes
<1>5. OmpT6'
  <2>1. OmpRealSlot(Primary)' = OmpRealSlot(Primary) BY TL!SMTT("r30") DEF OmpRealSlot
  <2>2. CASE pc[Primary] \in {"barrier_gather", "barrier_tasks"}
    <3>1. OmpRealSlot(Primary) = OmpBase BY <2>2, OmpUnflippedSlot, TL!SMTT("r30")
    <3>2. OmpRealSlot(t) = OmpBase BY OmpUnflippedSlot, TL!SMTT("r30")
    <3>3. taskTeamSlot[t] = OmpRealSlot(Primary) BY <3>1, <3>2, TL!SMTT("r30") DEF OmpRealSlot
    <3>4. OmpUnfin' = OmpUnfin \ {t} BY TL!SMTT("r30") DEF OmpUnfin, OmpTask, OmpTTypes
    <3>5. t \in OmpUnfin BY TL!SMTT("r30") DEF OmpUnfin
    <3>6. Cardinality(OmpUnfin') = Cardinality(OmpUnfin) - 1
      BY <3>4, <3>5, OmpUnfinFinite, OmpCardRemove, TL!SMTT("r30")
    <3>. QED BY <1>1, <2>1, <2>2, <3>3, <3>6, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpTTypes
  <2>3. CASE pc[Primary] \notin {"barrier_gather", "barrier_tasks"}
    BY <2>3, TL!SMTT("r30") DEF OmpT6
  <2>. QED BY <2>2, <2>3, TL!SMTT("r30")
<1>6. OmpT7' /\ OmpT8' /\ OmpT9'
  <2>1. OmpBase' = OmpBase BY TL!SMTT("r30") DEF OmpBase, OmpFlipped, OmpRealSlot
  <2>. QED BY <2>1, TL!SMTT("r30") DEF OmpTask, OmpT7, OmpT8, OmpT9
<1>7. OmpT10' BY TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT10, OmpParity, OmpPTypes
<1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskFinish ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, ThreadFinishTasks(t) PROVE OmpTask'
<1>1. /\ pc[t] = "barrier_tasks" /\ ~threadFinished[t] /\ pendingTasks[t] = {} /\ ~inSerial[t]
      /\ unfinished' = [unfinished EXCEPT ![taskTeamSlot[t]] = unfinished[taskTeamSlot[t]] - 1]
      /\ threadFinished' = [threadFinished EXCEPT ![t] = TRUE]
      /\ threadState' = [threadState EXCEPT ![t] = "finished"]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, taskTeamActive, taskTeamRetired,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks>>
  BY TL!SMTT("r30") DEF ThreadFinishTasks, CurrentSlot, taskVars, serialVars
<1>. QED BY <1>1, OmpTskFinishCore, TL!SMTT("r30")

LEMMA OmpTskFinishWeak ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, ThreadFinishTasksWeak(t) PROVE OmpTask'
<1>1. /\ pc[t] = "barrier_tasks" /\ ~threadFinished[t] /\ pendingTasks[t] = {} /\ ~inSerial[t]
      /\ unfinished' = [unfinished EXCEPT ![taskTeamSlot[t]] = unfinished[taskTeamSlot[t]] - 1]
      /\ threadFinished' = [threadFinished EXCEPT ![t] = TRUE]
      /\ threadState' = [threadState EXCEPT ![t] = "finished"]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, taskTeamActive, taskTeamRetired,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks>>
  BY TL!SMTT("r30") DEF ThreadFinishTasksWeak, CurrentSlot, taskVars, serialVars
<1>. QED BY <1>1, OmpTskFinishCore, TL!SMTT("r30")

LEMMA OmpTskPrimaryTaskTeamWait ==
  ASSUME OmpParity, OmpTask, PrimaryTaskTeamWait PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc[Primary] = "barrier_tasks" /\ ~cancelled /\ ~inSerial[Primary]
      /\ unfinished[taskTeamSlot[Primary]] = 0
      /\ taskTeamRetired' = [taskTeamRetired EXCEPT ![taskTeamSlot[Primary]] = TRUE]
      /\ taskTeamActive' = [taskTeamActive EXCEPT ![taskTeamSlot[Primary]] = FALSE]
      /\ pc' = [pc EXCEPT ![Primary] = "barrier_task_wait"]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState, unfinished,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks>>
  BY TL!SMTT("r30") DEF PrimaryTaskTeamWait, CurrentSlot, lifecycleVars, taskVars, serialVars
<1>2. /\ taskTeamSlot[Primary] \in {0, 1}
      /\ OmpRealSlot(Primary) = taskTeamSlot[Primary]
      /\ OmpBase' = taskTeamSlot[Primary]
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot, OmpBase, OmpFlipped
<1>3. /\ \A u \in Thread : threadFinished[u]
      /\ \A x \in Task : ~LiveTask(x)
  BY <1>1, <1>2, OmpAllFinished, TL!SMTT("r30")
<1>4. \A x \in Task : ~LiveTask(x)' BY <1>1, <1>3, TL!SMTT("r30") DEF LiveTask
<1>5. OmpTTypes' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes
<1>6. OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT3, OmpT5, LiveTask
<1>7. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>8. OmpT6' /\ OmpT7' /\ OmpT8' BY <1>1, TL!SMTT("r30") DEF OmpT6, OmpT7, OmpT8, OmpParity, OmpPTypes
<1>9. OmpT9' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpT9, OmpLate, OmpTask, OmpTTypes
<1>10. OmpT10' BY <1>1, <1>3, TL!SMTT("r30") DEF OmpT10, OmpTask, OmpT4, OmpParity, OmpPTypes
<1>11. OmpT11' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT11
<1>12. OmpT12' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpT12, ActiveTasksImplyActiveTeam, LiveTask
<1>. QED BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskPrimaryRelease ==
  ASSUME OmpParity, OmpTask, PrimaryRelease PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "barrier_release"]
      /\ pc[Primary] = "barrier_task_wait" /\ ~cancelled
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF PrimaryRelease, parityVars, lifecycleVars, taskVars, serialVars
<1>2. OmpBase' = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpFlipped, OmpRealSlot
<1>3. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>4. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>5. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9, OmpT10, OmpLate, OmpParity, OmpPTypes
<1>. QED BY <1>3, <1>4, <1>5, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskWorkerReceiveRelease ==
  ASSUME OmpParity, OmpTask, NEW t \in Workers, WorkerReceiveRelease(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ t \in Thread /\ t # Primary
      /\ pc' = [pc EXCEPT ![t] = "barrier_release"]
      /\ pc[t] = "barrier_tasks"
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF WorkerReceiveRelease, Workers, parityVars, lifecycleVars, taskVars, serialVars
<1>2. pc'[Primary] = pc[Primary] BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>3. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>4. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' BY <1>1, <1>2, OmpPhaseFrame, TL!SMTT("r30")
<1>5. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>6. OmpT10' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT10, OmpParity, OmpPTypes
<1>. QED BY <1>3, <1>4, <1>5, <1>6, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskTaskTeamSync ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, TaskTeamSync(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![t] = "barrier_sync"]
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = 1 - taskTeamSlot[t]]
      /\ pc[t] = "barrier_release"
      /\ ~inSerial[t]
      /\ UNCHANGED <<cancelled, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF TaskTeamSync, lifecycleVars, taskVars, serialVars
<1>2. ~cancelled /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP2
<1>3. OmpBase' = OmpBase BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpRealSlot, OmpFlipped
<1>4. pc'[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>5. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>6. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>7. OmpT6' /\ OmpT7' /\ OmpT8' BY <1>1, <1>2, <1>4, TL!SMTT("r30") DEF OmpT6, OmpT7, OmpT8
<1>8. OmpT9' /\ OmpT10'
  BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r30") DEF OmpTask, OmpT9, OmpT10, OmpLate, OmpParity, OmpPTypes
<1>. QED BY <1>5, <1>6, <1>7, <1>8, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskBarrierDone ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, BarrierDone(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![t] = "done"]
      /\ pc[t] = "barrier_sync"
      /\ threadState' = [threadState EXCEPT ![t] = "active"]
      /\ threadFinished' = [threadFinished EXCEPT ![t] = FALSE]
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF BarrierDone, parityVars, taskVars, serialVars
<1>2. ~cancelled /\ pc[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpP2
<1>3. OmpBase' = OmpBase BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpRealSlot, OmpFlipped
<1>4. pc'[Primary] \in {"barrier_release", "barrier_sync", "done"}
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>5. OmpTTypes' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>6. OmpT1' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>7. OmpT2' /\ OmpT3' /\ OmpT4'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT2, OmpT3, OmpT4, OmpParity, OmpPTypes
<1>8. OmpT6' /\ OmpT7' /\ OmpT8' BY <1>1, <1>2, <1>4, TL!SMTT("r30") DEF OmpT6, OmpT7, OmpT8
<1>9. OmpT9' BY <1>1, <1>2, <1>3, <1>4, TL!SMTT("r30") DEF OmpTask, OmpT9, OmpLate
<1>10. OmpT10' BY <1>1, <1>2, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT10, OmpLate, OmpParity, OmpPTypes
<1>. QED BY <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskStartNextRound ==
  ASSUME OmpParity, OmpTask, StartNextRound PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ \A u \in Thread : pc[u] = "done"
      /\ pc' = [u \in Thread |-> "idle"]
      /\ cancelled' = FALSE
      /\ threadFinished' = [u \in Thread |-> FALSE]
      /\ threadState' = [u \in Thread |-> "active"]
      /\ taskTeamRetired' = [taskTeamRetired EXCEPT ![taskTeamSlot[Primary]] = FALSE]
      /\ UNCHANGED <<taskTeamSlot, inSerial, savedSlot, taskPhase, taskOwner, taskSlot, serialOwner,
                     taskRoot, pendingTasks, taskTeamActive, unfinished>>
  BY TL!SMTT("r30") DEF StartNextRound, parityVars, taskVars, serialVars
<1>2. ~inSerial[Primary] /\ taskTeamSlot[Primary] \in {0, 1}
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1
<1>3. OmpBase' = taskTeamSlot[Primary]
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpBase, OmpRealSlot, OmpFlipped
<1>4. OmpTTypes' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>5. OmpT1' /\ OmpT5' /\ OmpT12'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT5, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>6. OmpT2' /\ OmpT3' /\ OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpT2, OmpT3, OmpT4
<1>7. OmpT6' /\ OmpT7' /\ OmpT9' /\ OmpT10' BY <1>1, TL!SMTT("r30") DEF OmpT6, OmpT7, OmpT9, OmpT10, OmpLate
<1>8. OmpT8' BY <1>1, <1>2, <1>3, TL!SMTT("r30") DEF OmpT8, OmpTask, OmpTTypes
<1>9. OmpT11' BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT11, LiveTask
<1>. QED BY <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskCancelBarrier ==
  ASSUME OmpParity, OmpTask, CancelBarrier PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ ~cancelled
      /\ pc[Primary] \in {"barrier_gather", "barrier_tasks"}
      /\ cancelled' = TRUE
      /\ UNCHANGED <<pc, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF CancelBarrier, parityVars, lifecycleVars, taskVars, serialVars
<1>2. OmpBase' = OmpBase /\ OmpRealSlot(Primary)' = OmpRealSlot(Primary)
  BY <1>1, TL!SMTT("r30") DEF OmpBase, OmpRealSlot, OmpFlipped
<1>3. OmpUnfin' = OmpUnfin BY <1>1, TL!SMTT("r30") DEF OmpUnfin
<1>4. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>5. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4
<1>6. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
  BY <1>1, <1>2, <1>3, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9, OmpT10
<1>. QED BY <1>4, <1>5, <1>6, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskPrimaryCancelledBarrier ==
  ASSUME OmpParity, OmpTask, PrimaryCancelledBarrier PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ pc' = [pc EXCEPT ![Primary] = "done"]
      /\ cancelled
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF PrimaryCancelledBarrier, parityVars, lifecycleVars, taskVars, serialVars
<1>2. OmpBase' = OmpBase BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpBase, OmpRealSlot, OmpFlipped
<1>3. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>4. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>5. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10'
  BY <1>1, <1>2, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9, OmpT10, OmpParity, OmpPTypes
<1>. QED BY <1>3, <1>4, <1>5, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskWorkerCancelledBarrier ==
  ASSUME OmpParity, OmpTask, NEW t \in Workers, WorkerCancelledBarrier(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ t \in Thread /\ t # Primary
      /\ pc' = [pc EXCEPT ![t] = "done"]
      /\ cancelled
      /\ UNCHANGED <<cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF WorkerCancelledBarrier, Workers, parityVars, lifecycleVars, taskVars, serialVars
<1>2. pc'[Primary] = pc[Primary] BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>3. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT5' /\ OmpT11' /\ OmpT12' BY <1>1, OmpDataFrame, TL!SMTT("r30")
<1>4. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' BY <1>1, <1>2, OmpPhaseFrame, TL!SMTT("r30")
<1>5. OmpT4' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT4, OmpParity, OmpPTypes
<1>6. OmpT10' BY <1>1, TL!SMTT("r30") DEF OmpT10
<1>. QED BY <1>3, <1>4, <1>5, <1>6, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskReapThread ==
  ASSUME OmpParity, OmpTask, NEW t \in Workers, ReapThread(t) PROVE OmpTask'
<1>1. /\ t \in Thread
      /\ threadState' = [threadState EXCEPT ![t] = "reaped"]
      /\ UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF ReapThread, Workers, parityVars, taskVars, serialVars
<1>2. OmpTTypes' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpStates
<1>3. OmpT1' /\ OmpT2' /\ OmpT5' /\ OmpT11' /\ OmpT12'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpT1, OmpT2, OmpT5, OmpT11, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>4. OmpT3' BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT3
<1>5. OmpT4' /\ OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9' /\ OmpT10' BY <1>1, OmpCtrlFrame, TL!SMTT("r30")
<1>. QED BY <1>2, <1>3, <1>4, <1>5, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskSerialEntry ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, SerializedParallelEntry(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ ~inSerial[t]
      /\ savedSlot' = [savedSlot EXCEPT ![t] = taskTeamSlot[t]]
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = 0]
      /\ inSerial' = [inSerial EXCEPT ![t] = TRUE]
      /\ UNCHANGED <<pc, cancelled, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF SerializedParallelEntry, lifecycleVars, taskVars
<1>2. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot
<1>3. OmpBase' = OmpBase BY <1>1, <1>2, TL!SMTT("r30") DEF OmpBase, OmpFlipped
<1>4. \A u \in Thread : inSerial[u] => inSerial'[u]
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>5. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT4' /\ OmpT10' /\ OmpT11'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT1, OmpT2, OmpT3, OmpT4, OmpT10, OmpT11, LiveTask
<1>6. OmpT5' /\ OmpT12'
  BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT5, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>7. OmpUnfin' = OmpUnfin BY <1>1, TL!SMTT("r30") DEF OmpUnfin
<1>8. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9'
  BY <1>1, <1>2, <1>3, <1>7, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9
<1>. QED BY <1>5, <1>6, <1>8, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTskSerialExit ==
  ASSUME OmpParity, OmpTask, NEW t \in Thread, SerializedParallelExit(t) PROVE OmpTask'
<1> USE OmpPrimaryThread
<1>1. /\ inSerial[t]
      /\ \A task \in Task : serialOwner[task] = t => ~LiveTask(task)
      /\ taskTeamSlot' = [taskTeamSlot EXCEPT ![t] = savedSlot[t]]
      /\ savedSlot' = [savedSlot EXCEPT ![t] = Nil]
      /\ inSerial' = [inSerial EXCEPT ![t] = FALSE]
      /\ UNCHANGED <<pc, cancelled, threadFinished, threadState,
                     taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                     taskTeamActive, taskTeamRetired, unfinished>>
  BY TL!SMTT("r30") DEF SerializedParallelExit, lifecycleVars, taskVars
<1>2. \A u \in Thread : OmpRealSlot(u)' = OmpRealSlot(u)
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpRealSlot
<1>3. OmpBase' = OmpBase BY <1>1, <1>2, TL!SMTT("r30") DEF OmpBase, OmpFlipped
<1>4. \A u \in Thread \ {t} : inSerial'[u] = inSerial[u]
  BY <1>1, TL!SMTT("r30") DEF OmpParity, OmpPTypes
<1>5. OmpTTypes' /\ OmpT1' /\ OmpT2' /\ OmpT3' /\ OmpT4' /\ OmpT10' /\ OmpT11'
  BY <1>1, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT1, OmpT2, OmpT3, OmpT4, OmpT10, OmpT11, LiveTask
<1>6. OmpT5' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT5, LiveTask
<1>7. OmpT12' BY <1>1, <1>4, TL!SMTT("r30") DEF OmpTask, OmpTTypes, OmpT5, OmpT12, LiveTask, ActiveTasksImplyActiveTeam
<1>8. OmpUnfin' = OmpUnfin BY <1>1, TL!SMTT("r30") DEF OmpUnfin
<1>9. OmpT6' /\ OmpT7' /\ OmpT8' /\ OmpT9'
  BY <1>1, <1>2, <1>3, <1>8, TL!SMTT("r30") DEF OmpTask, OmpT6, OmpT7, OmpT8, OmpT9
<1>. QED BY <1>5, <1>6, <1>7, <1>9, TL!SMTT("r30") DEF OmpTask

LEMMA OmpTaskStep ==
  ASSUME OmpParity, OmpTask, [Next]_allVars PROVE OmpTask'
<1>1. CASE PrimaryEnterBarrier
  BY <1>1, OmpTskPrimaryEnterBarrier, TL!SMTT("r30")
<1>2. CASE \E t \in Workers : WorkerEnterBarrier(t)
  BY <1>2, OmpTskWorkerEnterBarrier, TL!SMTT("r30")
<1>3. CASE \E t \in Workers : WorkerStartTasks(t)
  BY <1>3, OmpTskWorkerStartTasks, TL!SMTT("r30")
<1>4. CASE PrimaryStartTaskWait
  BY <1>4, OmpTskPrimaryStartTaskWait, TL!SMTT("r30")
<1>5. CASE \E t \in Thread : ScheduleTask(t)
  BY <1>5, OmpTskSchedule, TL!SMTT("r30")
<1>6. CASE \E t \in Thread : ScheduleDetachTask(t)
  BY <1>6, OmpTskScheduleDetach, TL!SMTT("r30")
<1>7. CASE \E t \in Thread : ExecuteTask(t)
  BY <1>7, OmpTskExecute, TL!SMTT("r30")
<1>8. CASE \E thief, victim \in Thread : StealTask(thief, victim)
  BY <1>8, OmpTskSteal, TL!SMTT("r30")
<1>9. CASE \E t \in Thread, task \in Task : CompleteTask(t, task)
  BY <1>9, OmpTskComplete, TL!SMTT("r30")
<1>10. CASE \E t \in Thread, task \in Task : DetachTask(t, task)
  BY <1>10, OmpTskDetach, TL!SMTT("r30")
<1>11. CASE \E task \in Task : FulfillEvent(task)
  BY <1>11, OmpTskFulfill, TL!SMTT("r30")
<1>12. CASE \E task \in Task : EarlyFulfillEvent(task)
  <2>1. UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                    taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                    taskTeamActive, taskTeamRetired, unfinished>>
    BY <1>12, TL!SMTT("r30") DEF EarlyFulfillEvent, parityVars, lifecycleVars, serialVars
  <2>. QED BY <2>1, OmpTaskFullFrame, TL!SMTT("r30")
<1>13. CASE \E task \in Task : ProxyTaskComplete(task)
  BY <1>13, OmpTskProxyComplete, TL!SMTT("r30")
<1>14. CASE \E t \in Thread : ThreadFinishTasks(t)
  BY <1>14, OmpTskFinish, TL!SMTT("r30")
<1>15. CASE \E t \in Thread : ThreadFinishTasksWeak(t)
  BY <1>15, OmpTskFinishWeak, TL!SMTT("r30")
<1>16. CASE PrimaryTaskTeamWait
  BY <1>16, OmpTskPrimaryTaskTeamWait, TL!SMTT("r30")
<1>17. CASE PrimaryRelease
  BY <1>17, OmpTskPrimaryRelease, TL!SMTT("r30")
<1>18. CASE \E t \in Workers : WorkerReceiveRelease(t)
  BY <1>18, OmpTskWorkerReceiveRelease, TL!SMTT("r30")
<1>19. CASE \E t \in Thread : TaskTeamSync(t)
  BY <1>19, OmpTskTaskTeamSync, TL!SMTT("r30")
<1>20. CASE \E t \in Thread : BarrierDone(t)
  BY <1>20, OmpTskBarrierDone, TL!SMTT("r30")
<1>21. CASE StartNextRound
  BY <1>21, OmpTskStartNextRound, TL!SMTT("r30")
<1>22. CASE \E task \in Task : CancelQueuedTask(task)
  BY <1>22, OmpTskCancelQueued, TL!SMTT("r30")
<1>23. CASE CancelBarrier
  BY <1>23, OmpTskCancelBarrier, TL!SMTT("r30")
<1>24. CASE PrimaryCancelledBarrier
  BY <1>24, OmpTskPrimaryCancelledBarrier, TL!SMTT("r30")
<1>25. CASE \E t \in Workers : WorkerCancelledBarrier(t)
  BY <1>25, OmpTskWorkerCancelledBarrier, TL!SMTT("r30")
<1>26. CASE ReapTeam
  <2>1. UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                    taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                    taskTeamActive, taskTeamRetired, unfinished>>
    BY <1>26, TL!SMTT("r30") DEF ReapTeam, parityVars, taskVars, serialVars
  <2>. QED BY <2>1, OmpTaskFullFrame, TL!SMTT("r30")
<1>27. CASE \E t \in Workers : ReapThread(t)
  BY <1>27, OmpTskReapThread, TL!SMTT("r30")
<1>28. CASE \E t \in Thread : SerializedParallelEntry(t)
  BY <1>28, OmpTskSerialEntry, TL!SMTT("r30")
<1>29. CASE \E t \in Thread : SerializedParallelExit(t)
  BY <1>29, OmpTskSerialExit, TL!SMTT("r30")
<1>30. CASE UNCHANGED allVars
  <2>1. UNCHANGED <<pc, cancelled, taskTeamSlot, inSerial, savedSlot, threadFinished, threadState,
                    taskPhase, taskOwner, taskSlot, serialOwner, taskRoot, pendingTasks,
                    taskTeamActive, taskTeamRetired, unfinished>>
    BY <1>30, TL!SMTT("r30") DEF allVars, barrierVars, parityVars, lifecycleVars, taskVars, taskCountVars,
       serialVars, workVars
  <2>. QED BY <2>1, OmpTaskFullFrame, TL!SMTT("r30")
<1>. QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15,
     <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30,
     TL!SMTT("r30") DEF Next

LEMMA OmpInvSpec == Spec => [](OmpParity /\ OmpTask)
<1>1. Init => OmpParity /\ OmpTask BY OmpParityInit, OmpTaskInit, TL!SMTT("r30")
<1>2. OmpParity /\ OmpTask /\ [Next]_allVars => OmpParity' /\ OmpTask'
  BY OmpParityStep, OmpTaskStep, TL!SMTT("r30")
<1>. QED BY <1>1, <1>2, TL!PTL DEF Spec
\* END AGENT HELPERS

THEOREM ActiveTasksImplyActiveTeamCorrect == Spec => []ActiveTasksImplyActiveTeam
\* BEGIN AGENT PROOF libomp/libomp_ActiveTasksImplyActiveTeamCorrect.tla
<1>1. OmpParity /\ OmpTask => ActiveTasksImplyActiveTeam
  BY TL!SMTT("r30") DEF OmpTask, OmpT12
<1>. QED BY <1>1, OmpInvSpec, TL!PTL
\* END AGENT PROOF libomp/libomp_ActiveTasksImplyActiveTeamCorrect.tla

THEOREM NoQueuedTasksAfterDeactivationCorrect == Spec => []NoQueuedTasksAfterDeactivation
\* BEGIN AGENT PROOF libomp/libomp_NoQueuedTasksAfterDeactivationCorrect.tla
<1>1. OmpParity /\ OmpTask => NoQueuedTasksAfterDeactivation
  BY TL!SMTT("r30") DEF OmpTask, OmpT11, NoQueuedTasksAfterDeactivation, QueuedTasks, PendingProxyTasks, LiveTask
<1>. QED BY <1>1, OmpInvSpec, TL!PTL
\* END AGENT PROOF libomp/libomp_NoQueuedTasksAfterDeactivationCorrect.tla

THEOREM ParityConsistencyCorrect == Spec => []ParityConsistency
\* BEGIN AGENT PROOF libomp/libomp_ParityConsistencyCorrect.tla
<1>1. OmpParity => ParityConsistency
  BY TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP5, OmpRealSlot, OmpFlipped, ParityConsistency, ActiveInBarrier
<1>. QED BY <1>1, OmpParitySpec, TL!PTL
\* END AGENT PROOF libomp/libomp_ParityConsistencyCorrect.tla

THEOREM ParityRestoredAfterCancelCorrect == Spec => []ParityRestoredAfterCancel
\* BEGIN AGENT PROOF libomp/libomp_ParityRestoredAfterCancelCorrect.tla
<1>1. OmpParity => ParityRestoredAfterCancel
  BY TL!SMTT("r30") DEF OmpParity, OmpPTypes, OmpP1, OmpP5, OmpRealSlot, OmpFlipped, ParityRestoredAfterCancel
<1>. QED BY <1>1, OmpParitySpec, TL!PTL
\* END AGENT PROOF libomp/libomp_ParityRestoredAfterCancelCorrect.tla
====
