---- MODULE DiskStateQueueProof ----
EXTENDS DiskStateQueueProofDefs

\* pc values in which a client owns monitor "q", "w", "r" respectively.
DQQStates == {"call", "filledReturn", "announce", "announced", "offerEnter",
              "offer", "offerFlushed", "offered", "awaitEnter", "await", "waitW",
              "fillReady", "takeEnter", "take", "filled", "finish", "finishMu",
              "finishEnd", "suspend"}
DQWStates == {"offer", "offerFlushed", "await"}
DQRStates == {"take", "finishReaderEnd"}
DQGetPcs == {"idle", "call", "filledReturn", "announce", "announced", "waitQ",
             "awaitEnter", "await", "waitW", "fillReady", "takeEnter", "take",
             "filled"}
DQOfferPcs == {"offerEnter", "offer", "offerFlushed", "offered", "call"}
DQFinishPcs == {"idle", "finish", "finishMu", "finishEnd", "finishWriter",
                "finishReader", "finishReaderEnd", "finishCleaner"}
DQSuspPcs == {"suspend", "barrier", "barrierMu", "waitMu", "recheck",
              "barrierDone"}
DQInitStages == {"initialStates", "append", "putReturn"}

DQTypeOK ==
  /\ pc \in [Threads -> STRING]
  /\ op \in [Threads -> STRING]
  /\ kind \in [Threads -> STRING]
  /\ result \in [Threads -> BOOLEAN]
  /\ owner \in [Monitors -> Threads \cup {None}]
  /\ waiters \in [Monitors -> SUBSET Threads]
  /\ stage \in [Clients -> STRING]
  /\ counted \subseteq Workers
  /\ finish \in BOOLEAN
  /\ stop \in BOOLEAN
  /\ balance \in Int
  /\ writer \in [file: Int, done: BOOLEAN]
  /\ reader \in [file: Int, cache: Int, canRead: BOOLEAN, done: BOOLEAN]
  /\ queue \in [enq: Int, deq: Int, lo: Int, hi: Int]

DQOwnerInv ==
  /\ owner["q"] \in Clients \cup {None}
  /\ \A p \in Clients: owner["q"] = p <=> pc[p] \in DQQStates
  /\ owner["w"] \in Clients \cup {Writer, None}
  /\ \A p \in Clients: owner["w"] = p <=> pc[p] \in DQWStates
  /\ owner["w"] = Writer <=> pc[Writer] \in {"run", "published"}
  /\ owner["r"] \in Clients \cup {Reader, None}
  /\ \A p \in Clients: owner["r"] = p <=> pc[p] \in DQRStates
  /\ owner["r"] = Reader <=> pc[Reader] \in {"run", "exit"}
  /\ owner["mu"] \in Clients \cup {None}
  /\ \A p \in Clients: owner["mu"] = p <=> pc[p] = "barrierMu"

DQBgInv ==
  /\ pc[Writer] \in {"new", "run", "wait", "published", "exited"}
  /\ pc[Reader] \in {"new", "run", "wait", "exit", "exited"}
  /\ pc[Cleaner] \in {"idle", "exited"}

DQMainInv ==
  /\ stage[Main] \in {"initialStates", "append", "putReturn", "suspend",
                      "suspending", "checkpoint", "resume", "done"}
  /\ stage[Main] = "initialStates" =>
       pc[Main] \in {"idle", "call"} /\ (pc[Main] = "call" => op[Main] = "put")
  /\ stage[Main] = "append" => pc[Main] \in DQOfferPcs /\ op[Main] = "put"
  /\ stage[Main] = "putReturn" => pc[Main] = "call" /\ op[Main] = "put"
  /\ stage[Main] = "suspend" => pc[Main] = "idle"
  /\ stage[Main] = "suspending" => pc[Main] \in DQSuspPcs
  /\ stage[Main] = "checkpoint" => pc[Main] \in {"idle", "checkpoint", "commit"}
  /\ stage[Main] = "resume" => pc[Main] = "idle"
  /\ stage[Main] = "done" => pc[Main] = "idle"

DQWorkerInv(p) ==
  /\ stage[p] \in {"get", "got", "empty", "put", "append", "putReturn",
                   "finish", "done"}
  /\ stage[p] = "get" =>
       /\ pc[p] \in DQGetPcs
       /\ pc[p] # "idle" => op[p] = "get"
       /\ result[p] = FALSE
  /\ stage[p] = "got" => pc[p] = "call" /\ op[p] = "get"
  /\ stage[p] = "empty" => pc[p] \in {"call", "filledReturn"} /\ op[p] = "get"
  /\ stage[p] = "put" =>
       pc[p] \in {"idle", "call"} /\ (pc[p] = "call" => op[p] = "put")
  /\ stage[p] = "append" => pc[p] \in DQOfferPcs /\ op[p] = "put"
  /\ stage[p] = "putReturn" => pc[p] = "call" /\ op[p] = "put"
  /\ stage[p] = "finish" => pc[p] \in DQFinishPcs
  /\ stage[p] = "done" => pc[p] = "idle"

DQWaitersInv ==
  /\ \A p \in waiters["q"]: p \in Workers /\ pc[p] = "waitQ"
  /\ \A p \in waiters["w"]:
       \/ p = Writer /\ pc[Writer] = "wait" /\ writer.file = -1 /\ ~writer.done
       \/ p \in Clients /\ pc[p] = "waitW" /\ writer.file # -1
  /\ \A p \in waiters["r"]: p = Reader /\ pc[Reader] = "wait"
  /\ \A p \in waiters["mu"]: p = Main /\ pc[Main] = "waitMu"
  /\ \A p \in Workers: p \in counted <=> pc[p] \in {"waitQ", "announce", "announced"}

DQAnnounceExists == \E w \in Workers: pc[w] = "announce"
DQFinishMuExists == \E w \in Workers: pc[w] = "finishMu"

DQProtoInv ==
  /\ finish => waiters["q"] = {}
  /\ ~stop => \E w \in Workers: w \notin waiters["q"]
  /\ \A w \in Workers: pc[w] \in {"announce", "announced"} =>
                         stop /\ ~finish /\ counted = Workers
  /\ Main \in waiters["mu"] =>
       /\ ~finish => (NeedWorkers \/ DQAnnounceExists)
       /\ finish => DQFinishMuExists
  /\ pc[Main] = "barrierMu" =>
       /\ kind[Main] \in {"finished", "wait", "done"}
       /\ kind[Main] = "finished" => finish
       /\ (kind[Main] = "wait" /\ ~finish) => (NeedWorkers \/ DQAnnounceExists)
       /\ (kind[Main] # "finished" /\ finish) => DQFinishMuExists
  /\ stage[Main] = "done" => ~stop \/ finish
  /\ \A w \in Workers: stage[w] = "done" => finish /\ writer.done
  /\ \A p \in Clients: pc[p] \in {"awaitEnter", "await", "waitW"} => ~finish
  /\ pc[Writer] = "exited" => writer.done
  /\ writer.done => finish
  /\ \A p \in Clients: pc[p] \in {"finishMu", "finishEnd", "finishWriter",
                                  "finishReader", "finishReaderEnd",
                                  "finishCleaner"} => finish
  /\ \A p \in Clients: pc[p] \in {"finishReader", "finishReaderEnd",
                                  "finishCleaner"} => writer.done
  /\ stage[Main] \in DQInitStages =>
       \A w \in Workers: stage[w] = "get" /\ pc[w] = "idle"

DQInv ==
  /\ DQTypeOK
  /\ DQOwnerInv
  /\ DQBgInv
  /\ DQMainInv
  /\ \A p \in Workers: DQWorkerInv(p)
  /\ DQWaitersInv
  /\ DQProtoInv

GivenInvariant == DQInv

\* BEGIN AGENT HELPERS
LOCAL TP == INSTANCE TLAPS
LOCAL FST == INSTANCE FiniteSetTheorems

DQConst ==
  /\ Writer # Reader /\ Writer # Cleaner /\ Reader # Cleaner
  /\ Main \in Clients /\ Main \notin Workers /\ Workers \subseteq Clients
  /\ Clients = Workers \cup {Main}
  /\ Writer \in Threads /\ Reader \in Threads /\ Cleaner \in Threads
  /\ Writer \notin Clients /\ Reader \notin Clients /\ Cleaner \notin Clients
  /\ None \notin Threads /\ None \notin Clients
  /\ Clients \subseteq Threads
  /\ Threads = Clients \cup {Writer, Reader, Cleaner}
  /\ Workers # {}
  /\ IsFiniteSet(Workers)
  /\ SpuriousWakeups \in BOOLEAN
  /\ Capacity \in Nat \ {0}

LEMMA DQCardBridge == \A S : FST!Cardinality(S) = Cardinality(S)
  BY TP!Zenon DEF FST!Cardinality, Cardinality

LEMMA DQFiniteBridge == \A S : FST!IsFiniteSet(S) <=> IsFiniteSet(S)
  BY TP!SMTT("r10") DEF FST!IsFiniteSet, IsFiniteSet

LEMMA DQConstLemma == DQConst
<1>1. Writer # Reader /\ Writer # Cleaner /\ Reader # Cleaner
  <2>1. Cardinality({Writer, Reader, Cleaner}) = 3
    BY TP!SMTT("r10"), ThreadAssumption
  <2>2. SUFFICES ASSUME Writer = Reader \/ Writer = Cleaner \/ Reader = Cleaner PROVE FALSE
    BY TP!SMTT("r10")
  <2>3. \E a, b : {Writer, Reader, Cleaner} = {a, b}
    BY TP!SMTT("r10"), <2>2
  <2>4. PICK a, b : {Writer, Reader, Cleaner} = {a, b}
    BY TP!SMTT("r10"), <2>3
  <2>5. Cardinality({a, b}) <= 2
    <3>1. IsFiniteSet({a}) /\ Cardinality({a}) = 1
      BY TP!SMTT("r10"), FST!FS_Singleton, DQCardBridge, DQFiniteBridge
    <3>2. {a, b} = {a} \cup {b}
      BY TP!SMTT("r10")
    <3>3. Cardinality({a} \cup {b}) = IF b \in {a} THEN 1 ELSE 2
      BY TP!SMTT("r10"), <3>1, FST!FS_AddElement, DQCardBridge, DQFiniteBridge
    <3>q. QED BY TP!SMTT("r10"), <3>2, <3>3
  <2>q. QED BY TP!SMTT("r10"), <2>1, <2>4, <2>5
<1>2. IsFiniteSet(Workers)
  BY TP!SMTT("r10"), ThreadAssumption, WorkloadAssumption, FST!FS_Subset, DQCardBridge, DQFiniteBridge DEF Clients
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, ThreadAssumption, WorkloadAssumption, SwitchAssumption,
             CapacityAssumption DEF DQConst, Clients

LEMMA DQCardSub ==
  ASSUME NEW S, S \subseteq Workers
  PROVE  /\ IsFiniteSet(S)
         /\ Cardinality(S) \in Nat
         /\ Cardinality(Workers) \in Nat
         /\ Cardinality(S) <= Cardinality(Workers)
         /\ Cardinality(S) = Cardinality(Workers) => S = Workers
<1>1. IsFiniteSet(Workers)
  BY TP!SMTT("r10"), DQConstLemma DEF DQConst
<1>2. IsFiniteSet(S) /\ Cardinality(S) <= Cardinality(Workers)
      /\ (Cardinality(Workers) = Cardinality(S) => Workers = S)
  BY TP!SMTT("r10"), <1>1, FST!FS_Subset, DQCardBridge, DQFiniteBridge
<1>3. Cardinality(S) \in Nat /\ Cardinality(Workers) \in Nat
  BY TP!SMTT("r10"), <1>1, <1>2, FST!FS_CardinalityType, DQCardBridge, DQFiniteBridge
<1>q. QED BY TP!SMTT("r10"), <1>2, <1>3

LEMMA DQCardMissing ==
  ASSUME NEW S, S \subseteq Workers, NEW x \in Workers, x \notin S
  PROVE  Cardinality(S) < Cardinality(Workers)
BY TP!SMTT("r10"), DQCardSub

LEMMA DQCardFull ==
  ASSUME NEW S, S \subseteq Workers, NEW x \in Workers, x \notin S,
         Cardinality(S) + 1 = Cardinality(Workers)
  PROVE  S \cup {x} = Workers
<1>1. Cardinality(S \cup {x}) = Cardinality(S) + 1
  BY TP!SMTT("r10"), DQCardSub, FST!FS_AddElement, DQCardBridge, DQFiniteBridge
<1>q. QED BY TP!SMTT("r10"), <1>1, DQCardSub

LEMMA DQCardAddLt ==
  ASSUME NEW S, S \subseteq Workers, NEW x \in Workers,
         Cardinality(S) + 1 < Cardinality(Workers)
  PROVE  /\ Cardinality(S \cup {x}) < Cardinality(Workers)
         /\ \E w \in Workers : w \notin S \cup {x}
<1>1. Cardinality(S \cup {x}) <= Cardinality(S) + 1
  BY TP!SMTT("r10"), DQCardSub, FST!FS_AddElement, DQCardBridge, DQFiniteBridge
<1>2. Cardinality(S \cup {x}) < Cardinality(Workers)
  BY TP!SMTT("r10"), <1>1, DQCardSub
<1>3. \E w \in Workers : w \notin S \cup {x}
  <2>1. SUFFICES ASSUME \A w \in Workers : w \in S \cup {x} PROVE FALSE
    BY TP!SMTT("r10")
  <2>2. S \cup {x} = Workers
    BY TP!SMTT("r10"), <2>1
  <2>3. Cardinality(S \cup {x}) = Cardinality(Workers)
    BY TP!SMTT("r10"), <2>2
  <2>4. Cardinality(Workers) \in Nat
    BY TP!SMTT("r10"), DQCardSub
  <2>q. QED BY TP!SMTT("r10"), <1>2, <2>3, <2>4
<1>q. QED BY TP!SMTT("r10"), <1>2, <1>3

LEMMA DQCardExists ==
  ASSUME NEW S, S \subseteq Workers, Cardinality(S) < Cardinality(Workers)
  PROVE  \E w \in Workers : w \notin S
<1>1. SUFFICES ASSUME \A w \in Workers : w \in S PROVE FALSE
  BY TP!SMTT("r10")
<1>2. S = Workers
  BY TP!SMTT("r10"), <1>1
<1>3. Cardinality(S) = Cardinality(Workers)
  BY TP!SMTT("r10"), <1>2
<1>4. Cardinality(Workers) \in Nat
  BY TP!SMTT("r10"), DQCardSub
<1>q. QED BY TP!SMTT("r10"), <1>3, <1>4

LEMMA DQCardEq ==
  ASSUME NEW S, S = Workers
  PROVE  ~(Cardinality(S) < Cardinality(Workers))
BY TP!SMTT("r10"), DQCardSub

LEMMA DQ_Init == WorkloadInit => DQInv
BY DQConstLemma, TP!SMTT("r30") DEF WorkloadInit, Init, EmptyQueue, DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers

LEMMA DQ_M_Call ==
  ASSUME DQInv,
         stage[Main] = "initialStates",
         pc[Main] = "idle",
         Call(Main, "put"),
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Call

LEMMA DQ_M_Batch ==
  ASSUME DQInv,
         stage[Main] \in {"initialStates", "append"},
         pc[Main] # "idle",
         BatchAppend(Main)
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, BatchAppend, EnqueueStep, AppendEntry, StartOffer, EnterWriter, FlushOld, Offer, Advance

LEMMA DQ_M_PutReturn ==
  ASSUME DQInv,
         stage[Main] \in {"initialStates", "putReturn"},
         PutReturn(Main)
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, PutReturn, NotifyWorkers, Return

LEMMA DQ_M_SuspendBegin ==
  ASSUME DQInv,
         stage[Main] = "suspend",
         SuspendBegin(Main),
         stage' = [stage EXCEPT ![Main] = "suspending"]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, SuspendBegin

LEMMA DQ_M_Suspending ==
  ASSUME DQInv,
         stage[Main] = "suspending",
         SuspendStep(Main),
         stage' = [stage EXCEPT ![Main] = IF pc'[Main] # "idle" THEN @ ELSE IF finish THEN "done" ELSE "checkpoint"]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, SuspendStep, StopWorkers, EnterBarrier, WaitBarrier, WakeBarrier, Recheck, Suspended, CanCountLast, SuspendFinished

LEMMA DQ_M_Checkpoint ==
  ASSUME DQInv,
         stage[Main] = "checkpoint",
         StartCheckpoint(Main) \/ Snapshot(Main) \/ Commit(Main),
         stage' = [stage EXCEPT ![Main] = IF pc'[Main] = "idle" THEN "resume" ELSE @]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, StartCheckpoint, Snapshot, Commit

LEMMA DQ_M_Resume ==
  ASSUME DQInv,
         stage[Main] = "resume",
         Resume(Main),
         stage' = [stage EXCEPT ![Main] = "done"]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Resume

LEMMA DQ_W_Get ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] = "get",
         Call(p, "get") \/ DequeueStep(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
<1>1. counted \subseteq Workers
  BY TP!SMTT("r10") DEF DQInv, DQTypeOK
<1>2. p \notin counted /\ Cardinality(counted) + 1 = Cardinality(Workers)
      => counted \cup {p} = Workers
  BY TP!SMTT("r10"), <1>1, DQCardFull
<1>3. Cardinality(counted) + 1 < Cardinality(Workers)
      => /\ Cardinality(counted \cup {p}) < Cardinality(Workers)
         /\ \E w \in Workers : w \notin counted \cup {p}
  BY TP!SMTT("r10"), <1>1, DQCardAddLt
<1>4. Cardinality(counted \ {p}) < Cardinality(Workers)
  BY TP!SMTT("r10"), <1>1, DQCardMissing
<1>5. counted = Workers => ~(Cardinality(counted) < Cardinality(Workers))
  BY TP!SMTT("r10"), DQCardEq
<1>6. p \in counted => counted \cup {p} = counted
  BY TP!SMTT("r10")
<1>7. CASE Call(p, "get") \/ Remove(p, FALSE) \/ EmptyReturn(p, FALSE) \/ EmptyReturn(p, TRUE)
        \/ CountLast(p) \/ AnnounceLast(p) \/ WaitWorker(p) \/ WakeWorker(p)
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Call, Remove, EmptyReturn, CountLast, CanCountLast, AnnounceLast, WaitWorker, WakeWorker
<1>8. CASE StartAwait(p) \/ EnterWriter(p, FALSE) \/ WaitWriter(p) \/ WakeWriterCaller(p)
        \/ AwaitDone(p) \/ (\E k \in { "load", "cache" } : StartTake(p, k))
        \/ EnterReader(p)
        \/ (\E source \in { "cache", "file", "direct", "empty" } : Take(p, source))
        \/ Advance(p, "filled", "filledReturn")
  BY <1>8, DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, StartAwait, EnterWriter, WaitWriter, WakeWriterCaller, AwaitDone, StartTake, EnterReader, Take, Advance
<1>q. QED BY TP!SMTT("r10"), <1>7, <1>8 DEF DequeueStep

LEMMA DQ_W_Return ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] \in { "got", "empty" },
         Return(p),
         stage' = [stage EXCEPT ![p] = IF @ = "got" THEN "put" ELSE "finish"]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Return

LEMMA DQ_W_PutCall ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] = "put",
         pc[p] = "idle",
         Call(p, "put"),
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Call

LEMMA DQ_W_Batch ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] \in {"put", "append"},
         pc[p] # "idle",
         BatchAppend(p)
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, BatchAppend, EnqueueStep, AppendEntry, StartOffer, EnterWriter, FlushOld, Offer, Advance

LEMMA DQ_W_PutReturn ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] \in {"put", "putReturn"},
         PutReturn(p)
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, PutReturn, NotifyWorkers, Return

LEMMA DQ_W_Finish ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin { "initialStates", "append", "putReturn" },
         stage[p] = "finish",
         FinishStep(p),
         stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @]
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, FinishStep, FinishBegin, FinishSignal, FinishNotify, FinishQueue, FinishWriter, FinishReaderBegin, FinishReader, FinishCleaner

LEMMA DQ_Writer ==
  ASSUME DQInv,
         WriterStep,
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, WriterStep, Boot, BackgroundWait, BackgroundWake, Publish, Advance, BackgroundExit

LEMMA DQ_Reader ==
  ASSUME DQInv,
         ReaderStep,
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, ReaderStep, Boot, BackgroundWait, BackgroundWake, Prefetch, BackgroundExit

LEMMA DQ_Cleaner ==
  ASSUME DQInv,
         Clean \/ CleanerExit,
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, Clean, CleanerExit

LEMMA DQ_Spurious ==
  ASSUME DQInv,
         NEW p \in Threads,
         SpuriousWakeup(p),
         UNCHANGED stage
  PROVE  DQInv'
BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, Free, Own, CanAcquire, CanWake, Signals, CanUse, NeedWorkers, SpuriousWakeup

LEMMA DQ_Next ==
  ASSUME DQInv, Next
  PROVE  DQInv'
<1>1. CASE MainStep
  <2>1. CASE stage[Main] = "initialStates" /\ PutStep(Main)
    <3>1. CASE pc[Main] = "idle" /\ Call(Main, "put") /\ UNCHANGED stage
      BY TP!SMTT("r10"), <2>1, <3>1, DQ_M_Call
    <3>2. CASE pc[Main] # "idle" /\ (Main \in Workers \/ Size(queue) < Capacity + 1)
               /\ BatchAppend(Main)
      BY TP!SMTT("r10"), <2>1, <3>2, DQ_M_Batch
    <3>3. CASE (Main \in Workers \/ Size(queue) = Capacity + 1) /\ PutReturn(Main)
      BY TP!SMTT("r10"), <2>1, <3>3, DQ_M_PutReturn
    <3>q. QED BY TP!SMTT("r10"), <2>1, <3>1, <3>2, <3>3 DEF PutStep
  <2>2. CASE stage[Main] = "append" /\ BatchAppend(Main)
    <3>1. pc[Main] # "idle"
      BY TP!SMTT("r10"), <2>2 DEF DQInv, DQMainInv, DQOfferPcs
    <3>q. QED BY TP!SMTT("r10"), <2>2, <3>1, DQ_M_Batch
  <2>3. CASE stage[Main] = "putReturn" /\ PutReturn(Main)
    BY TP!SMTT("r10"), <2>3, DQ_M_PutReturn
  <2>4. CASE /\ stage[Main] = "suspend"
             /\ SuspendBegin(Main)
             /\ stage' = [stage EXCEPT ![Main] = "suspending"]
    BY TP!SMTT("r10"), <2>4, DQ_M_SuspendBegin
  <2>5. CASE /\ stage[Main] = "suspending"
             /\ SuspendStep(Main)
             /\ stage' = [stage EXCEPT ![Main] = IF pc'[Main] # "idle" THEN @ ELSE IF finish THEN "done" ELSE "checkpoint"]
    BY TP!SMTT("r10"), <2>5, DQ_M_Suspending
  <2>6. CASE /\ stage[Main] = "checkpoint"
             /\ StartCheckpoint(Main) \/ Snapshot(Main) \/ Commit(Main)
             /\ stage' = [stage EXCEPT ![Main] = IF pc'[Main] = "idle" THEN "resume" ELSE @]
    BY TP!SMTT("r10"), <2>6, DQ_M_Checkpoint
  <2>7. CASE /\ stage[Main] = "resume"
             /\ Resume(Main)
             /\ stage' = [stage EXCEPT ![Main] = "done"]
    BY TP!SMTT("r10"), <2>7, DQ_M_Resume
  <2>q. QED BY TP!SMTT("r10"), <1>1, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF MainStep
<1>2. CASE \E p \in Workers : WorkerStep(p)
  <2>1. PICK p \in Workers : WorkerStep(p)
    BY TP!SMTT("r10"), <1>2
  <2>2. stage[Main] \notin { "initialStates", "append", "putReturn" }
    BY TP!SMTT("r10"), <2>1 DEF WorkerStep
  <2>3. CASE /\ stage[p] = "get"
             /\ Call(p, "get") \/ DequeueStep(p)
             /\ stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
    BY TP!SMTT("r10"), <2>2, <2>3, DQ_W_Get
  <2>4. CASE /\ stage[p] \in { "got", "empty" }
             /\ Return(p)
             /\ stage' = [stage EXCEPT ![p] = IF @ = "got" THEN "put" ELSE "finish"]
    BY TP!SMTT("r10"), <2>2, <2>4, DQ_W_Return
  <2>5. CASE stage[p] = "put" /\ PutStep(p)
    <3>1. CASE pc[p] = "idle" /\ Call(p, "put") /\ UNCHANGED stage
      BY TP!SMTT("r10"), <2>2, <2>5, <3>1, DQ_W_PutCall
    <3>2. CASE pc[p] # "idle" /\ (p \in Workers \/ Size(queue) < Capacity + 1)
               /\ BatchAppend(p)
      BY TP!SMTT("r10"), <2>2, <2>5, <3>2, DQ_W_Batch
    <3>3. CASE (p \in Workers \/ Size(queue) = Capacity + 1) /\ PutReturn(p)
      BY TP!SMTT("r10"), <2>2, <2>5, <3>3, DQ_W_PutReturn
    <3>q. QED BY TP!SMTT("r10"), <2>5, <3>1, <3>2, <3>3 DEF PutStep
  <2>6. CASE stage[p] = "append" /\ BatchAppend(p)
    <3>1. pc[p] # "idle"
      BY TP!SMTT("r10"), <2>6 DEF DQInv, DQWorkerInv, DQOfferPcs
    <3>q. QED BY TP!SMTT("r10"), <2>2, <2>6, <3>1, DQ_W_Batch
  <2>7. CASE stage[p] = "putReturn" /\ PutReturn(p)
    BY TP!SMTT("r10"), <2>2, <2>7, DQ_W_PutReturn
  <2>8. CASE /\ stage[p] = "finish"
             /\ FinishStep(p)
             /\ stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @]
    BY TP!SMTT("r10"), <2>2, <2>8, DQ_W_Finish
  <2>q. QED BY TP!SMTT("r10"), <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF WorkerStep
<1>3. CASE \E p \in { Writer, Reader, Cleaner } : BackgroundStep(p)
  <2>1. PICK p \in { Writer, Reader, Cleaner } : BackgroundStep(p)
    BY TP!SMTT("r10"), <1>3
  <2>2. CASE p = Writer /\ WriterStep /\ UNCHANGED stage
    BY TP!SMTT("r10"), <2>2, DQ_Writer
  <2>3. CASE p = Reader /\ ReaderStep /\ UNCHANGED stage
    BY TP!SMTT("r10"), <2>3, DQ_Reader
  <2>4. CASE p = Cleaner /\ (Clean \/ CleanerExit) /\ UNCHANGED stage
    BY TP!SMTT("r10"), <2>4, DQ_Cleaner
  <2>q. QED BY TP!SMTT("r10"), <2>1, <2>2, <2>3, <2>4 DEF BackgroundStep
<1>4. CASE (\E p \in Threads : SpuriousWakeup(p)) /\ UNCHANGED stage
  BY TP!SMTT("r10"), <1>4, DQ_Spurious
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, <1>4 DEF Next

DQOk(t) == t \in ActiveThreads /\ t \notin Blocked

DQNoWait(t) ==
  /\ t \notin waiters["q"]
  /\ t \notin waiters["w"]
  /\ t \notin waiters["r"]
  /\ t \notin waiters["mu"]

DQReqOK(t) ==
  /\ RequiredMonitor(t, "q") => CanAcquire(t, "q")
  /\ RequiredMonitor(t, "w") => CanAcquire(t, "w")
  /\ RequiredMonitor(t, "r") => CanAcquire(t, "r")
  /\ RequiredMonitor(t, "mu") => CanAcquire(t, "mu")

LEMMA DQNotBlocked ==
  ASSUME NEW t, DQNoWait(t), DQReqOK(t), t # Cleaner
  PROVE  t \notin Blocked
BY TP!SMTT("r10") DEF DQNoWait, DQReqOK, Blocked, Monitors

LEMMA DQOkI ==
  ASSUME NEW t, t \in ActiveThreads, DQNoWait(t), DQReqOK(t), t # Cleaner
  PROVE  DQOk(t)
BY TP!SMTT("r10"), DQNotBlocked DEF DQOk

LEMMA DQ_DF_Reader ==
  ASSUME DQInv, pc[Reader] \in {"run", "exit"}
  PROVE  DQOk(Reader)
<1>1. Reader \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads
<1>2. DQNoWait(Reader)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>3. DQReqOK(Reader)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_RClient ==
  ASSUME DQInv, NEW c \in Clients, pc[c] \in {"take", "finishReaderEnd"}
  PROVE  DQOk(c)
<1>1. c \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads, DQInv, DQMainInv,
     DQWorkerInv, DQProtoInv, DQInitStages
<1>2. DQNoWait(c)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>3. DQReqOK(c)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_Writer ==
  ASSUME DQInv, owner["r"] = None, pc[Writer] \in {"run", "published"}
  PROVE  DQOk(Writer)
<1>1. Writer \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads
<1>2. DQNoWait(Writer)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>3. DQReqOK(Writer)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_MainMu ==
  ASSUME DQInv, owner["mu"] # None
  PROVE  DQOk(Main)
<1>1. pc[Main] = "barrierMu" /\ stage[Main] = "suspending"
  BY DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv, DQMainInv,
     DQWorkerInv, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs
<1>2. Main \in ActiveThreads
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads
<1>3. DQNoWait(Main)
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>4. DQReqOK(Main)
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>2, <1>3, <1>4, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_QOwnerC ==
  ASSUME DQInv, NEW c \in Clients, owner["q"] = c, owner["r"] = None,
         owner["mu"] = None, owner["w"] # Writer, c \notin waiters["w"]
  PROVE  DQOk(c)
<1>1. pc[c] \in DQQStates
  BY TP!SMTT("r10") DEF DQInv, DQOwnerInv
<1>2. c \in ActiveThreads
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads, DQInv, DQMainInv,
     DQWorkerInv, DQProtoInv, DQInitStages, DQQStates
<1>3. DQNoWait(c)
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv,
     DQQStates
<1>4. DQReqOK(c)
  BY <1>1, DQConstLemma, TP!SMTT("r30") DEF DQConst, DQReqOK, RequiredMonitor,
     CanAcquire, DQInv, DQTypeOK, DQOwnerInv, DQQStates, DQWStates, None
<1>q. QED BY TP!SMTT("r10"), <1>2, <1>3, <1>4, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_QOwnerW ==
  ASSUME DQInv, NEW c \in Clients, owner["q"] = c, owner["w"] # Writer,
         c \in waiters["w"]
  PROVE  DQOk(Writer)
<1>1. pc[c] = "waitW" /\ writer.file # -1
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQWaitersInv
<1>2. pc[Writer] \in {"new", "wait"}
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQProtoInv, DQOwnerInv,
     DQBgInv
<1>3. owner["w"] = None
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQOwnerInv, DQWStates,
     DQQStates
<1>4. Writer \in ActiveThreads
  BY <1>2, DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads
<1>5. DQNoWait(Writer)
  BY <1>1, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>6. DQReqOK(Writer)
  BY <1>2, <1>3, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor,
     CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>4, <1>5, <1>6, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_FreeMain ==
  ASSUME DQInv, owner["q"] = None, owner["w"] = None, owner["r"] = None,
         owner["mu"] = None, stage[Main] # "done", Main \notin waiters["mu"]
  PROVE  DQOk(Main)
<1>1. Main \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads, DQInv, DQMainInv,
     DQSuspPcs, DQOfferPcs
<1>2. DQNoWait(Main)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv,
     DQOwnerInv, DQQStates
<1>3. DQReqOK(Main)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_FreeWorker ==
  ASSUME DQInv, owner["q"] = None, owner["w"] = None, owner["r"] = None,
         owner["mu"] = None, NEW w \in Workers, w \notin waiters["q"],
         stage[w] # "done",
         stage[Main] \notin { "initialStates", "append", "putReturn" }
  PROVE  DQOk(w)
<1>1. w \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads, DQInv, DQWorkerInv,
     DQGetPcs, DQOfferPcs, DQFinishPcs
<1>2. DQNoWait(w)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv,
     DQOwnerInv, DQQStates
<1>3. DQReqOK(w)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_FreeWriter ==
  ASSUME DQInv, owner["q"] = None, owner["w"] = None, owner["r"] = None,
         owner["mu"] = None, writer.done, pc[Writer] # "exited"
  PROVE  DQOk(Writer)
<1>1. Writer \in ActiveThreads
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, ActiveThreads
<1>2. DQNoWait(Writer)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQNoWait, DQInv, DQWaitersInv
<1>3. DQReqOK(Writer)
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQReqOK, RequiredMonitor, CanAcquire
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, DQOkI, DQConstLemma DEF DQConst

LEMMA DQ_DF_Free ==
  ASSUME DQInv, owner["q"] = None, owner["r"] = None, owner["mu"] = None,
         owner["w"] # Writer
  PROVE  Terminated \/ \E t : DQOk(t)
<1>0. owner["w"] = None
  BY DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQOwnerInv, DQWStates, DQQStates
<1>1. CASE stage[Main] # "done" /\ Main \notin waiters["mu"]
  BY TP!SMTT("r10"), <1>0, <1>1, DQ_DF_FreeMain
<1>2. CASE Main \in waiters["mu"]
  <2>1. stage[Main] = "suspending"
    BY <1>2, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQWaitersInv, DQMainInv,
       DQSuspPcs, DQOfferPcs
  <2>2. ~finish /\ NeedWorkers
    BY <1>2, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQProtoInv, DQOwnerInv,
       DQAnnounceExists, DQFinishMuExists, DQQStates
  <2>3. counted \subseteq Workers
    BY TP!SMTT("r10") DEF DQInv, DQTypeOK
  <2>4. PICK w \in Workers : w \notin counted
    BY TP!SMTT("r10"), <2>2, <2>3, DQCardExists DEF NeedWorkers
  <2>5. w \notin waiters["q"] /\ stage[w] # "done"
    BY <2>2, <2>4, DQConstLemma, TP!SMTT("r20") DEF DQConst, DQInv, DQWaitersInv,
       DQProtoInv
  <2>q. QED BY TP!SMTT("r10"), <1>0, <2>1, <2>5, DQ_DF_FreeWorker
<1>3. CASE stage[Main] = "done" /\ \E w \in Workers : stage[w] # "done" /\ w \notin waiters["q"]
  <2>1. PICK w \in Workers : stage[w] # "done" /\ w \notin waiters["q"]
    BY TP!SMTT("r10"), <1>3
  <2>q. QED BY TP!SMTT("r10"), <1>0, <1>3, <2>1, DQ_DF_FreeWorker
<1>4. CASE stage[Main] = "done" /\ \A w \in Workers : stage[w] # "done" => w \in waiters["q"]
  <2>1. \A w \in Workers : stage[w] = "done"
    <3>1. SUFFICES ASSUME NEW w0 \in Workers, stage[w0] # "done" PROVE FALSE
      BY TP!SMTT("r10")
    <3>2. w0 \in waiters["q"]
      BY TP!SMTT("r10"), <1>4, <3>1
    <3>3. ~finish /\ ~stop
      BY TP!SMTT("r10"), <1>4, <3>2 DEF DQInv, DQProtoInv
    <3>4. PICK w1 \in Workers : w1 \notin waiters["q"]
      BY TP!SMTT("r10"), <3>3 DEF DQInv, DQProtoInv
    <3>5. stage[w1] = "done"
      BY TP!SMTT("r10"), <1>4, <3>4
    <3>q. QED BY TP!SMTT("r10"), <3>3, <3>5 DEF DQInv, DQProtoInv
  <2>2. finish /\ writer.done
    BY TP!SMTT("r10"), <2>1, DQConstLemma DEF DQConst, DQInv, DQProtoInv
  <2>3. CASE pc[Writer] = "exited"
    <3>1. \A p \in Clients : stage[p] = "done"
      BY TP!SMTT("r10"), <1>4, <2>1, DQConstLemma DEF DQConst
    <3>q. QED BY TP!SMTT("r10"), <2>3, <3>1 DEF Terminated
  <2>4. CASE pc[Writer] # "exited"
    BY TP!SMTT("r10"), <1>0, <2>2, <2>4, DQ_DF_FreeWriter
  <2>q. QED BY TP!SMTT("r10"), <2>3, <2>4
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, <1>4

LEMMA DQ_DF ==
  ASSUME DQInv
  PROVE  DeadlockFree
<1>0. SUFFICES Terminated \/ \E t : DQOk(t)
  BY TP!SMTT("r10") DEF DQOk, DeadlockFree
<1>1. CASE owner["r"] # None
  <2>1. CASE owner["r"] = Reader
    <3>1. pc[Reader] \in {"run", "exit"}
      BY TP!SMTT("r10"), <2>1 DEF DQInv, DQOwnerInv
    <3>q. QED BY TP!SMTT("r10"), <3>1, DQ_DF_Reader
  <2>2. CASE owner["r"] # Reader
    <3>1. owner["r"] \in Clients /\ pc[owner["r"]] \in {"take", "finishReaderEnd"}
      BY TP!SMTT("r10"), <1>1, <2>2 DEF DQInv, DQOwnerInv, DQRStates
    <3>q. QED BY TP!SMTT("r10"), <3>1, DQ_DF_RClient
  <2>q. QED BY TP!SMTT("r10"), <2>1, <2>2
<1>2. CASE owner["r"] = None /\ owner["w"] = Writer
  <2>1. pc[Writer] \in {"run", "published"}
    BY TP!SMTT("r10"), <1>2 DEF DQInv, DQOwnerInv
  <2>q. QED BY TP!SMTT("r10"), <1>2, <2>1, DQ_DF_Writer
<1>3. CASE owner["mu"] # None
  BY TP!SMTT("r10"), <1>3, DQ_DF_MainMu
<1>4. CASE owner["r"] = None /\ owner["w"] # Writer /\ owner["mu"] = None /\ owner["q"] # None
  <2>1. owner["q"] \in Clients
    BY TP!SMTT("r10"), <1>4 DEF DQInv, DQOwnerInv
  <2>2. CASE owner["q"] \in waiters["w"]
    BY TP!SMTT("r10"), <1>4, <2>1, <2>2, DQ_DF_QOwnerW
  <2>3. CASE owner["q"] \notin waiters["w"]
    BY TP!SMTT("r10"), <1>4, <2>1, <2>3, DQ_DF_QOwnerC
  <2>q. QED BY TP!SMTT("r10"), <2>2, <2>3
<1>5. CASE owner["r"] = None /\ owner["w"] # Writer /\ owner["mu"] = None /\ owner["q"] = None
  BY TP!SMTT("r10"), <1>5, DQ_DF_Free
<1>q. QED BY TP!SMTT("r10"), <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA DQ_Stutter ==
  ASSUME DQInv, UNCHANGED workloadVars
  PROVE  DQInv'
<1>1. /\ queue' = queue /\ balance' = balance /\ disk' = disk /\ deleted' = deleted
      /\ writer' = writer /\ reader' = reader /\ cleaner' = cleaner
      /\ finish' = finish /\ stop' = stop /\ counted' = counted
      /\ owner' = owner /\ waiters' = waiters /\ pc' = pc /\ op' = op
      /\ kind' = kind /\ result' = result /\ snapshot' = snapshot
      /\ checkpointTo' = checkpointTo /\ stage' = stage
  BY TP!SMTT("r10") DEF workloadVars, vars
<1>q. QED BY <1>1, DQConstLemma, TP!SMTT("r30") DEF DQConst, DQInv, DQTypeOK, DQOwnerInv,
         DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists,
         DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs,
         DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, None, NeedWorkers
\* END AGENT HELPERS

THEOREM DeadlockFreedom == /\ (Spec => []DeadlockFree)
    /\ (GivenInvariant => DeadlockFree)
    /\ (WorkloadInit => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_workloadVars)
\* BEGIN AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
<1>1. WorkloadInit => GivenInvariant
  BY TP!SMTT("r10"), DQ_Init DEF GivenInvariant
<1>2. GivenInvariant /\ Next => GivenInvariant'
  BY TP!SMTT("r10"), DQ_Next DEF GivenInvariant
<1>3. GivenInvariant => DeadlockFree
  BY TP!SMTT("r10"), DQ_DF DEF GivenInvariant
<1>4. GivenInvariant /\ [Next]_workloadVars => GivenInvariant'
  BY TP!SMTT("r10"), DQ_Next, DQ_Stutter DEF GivenInvariant
<1>5. Spec => []GivenInvariant
  BY <1>1, <1>4, TP!PTL DEF Spec
<1>6. Spec => []DeadlockFree
  BY <1>3, <1>5, TP!PTL
<1>7. [][GivenInvariant /\ Next => GivenInvariant']_workloadVars
  BY <1>2, TP!PTL
<1>q. QED BY <1>1, <1>3, <1>6, <1>7, TP!PTL
\* END AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
====
