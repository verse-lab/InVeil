---- MODULE DiskStateQueueProof ----
EXTENDS DiskStateQueueProofDefs

\* BEGIN AGENT HELPERS
LOCAL DQTP == INSTANCE TLAPS
LOCAL DQFS == INSTANCE FiniteSetTheorems

(***************************************************************************)
(* Proof plan.  DQInv is an inductive invariant of Spec that implies       *)
(* DeadlockFree.  It records the types (DQTypeOK), which pc values hold    *)
(* each monitor (DQOwnerInv), the pc/op shape of every client stage        *)
(* (DQMainInv, DQWorkerInv), who may sit in each waiters set               *)
(* (DQWaitersInv), and the finish/stop/counted facts that rule out lost    *)
(* wake-ups (DQProtoInv).                                                   *)
(*                                                                         *)
(* DQSafe: an owned monitor leads, along the lock order q -> w -> r and    *)
(* q -> mu, to an active unblocked owner; when all monitors are free, the  *)
(* protocol facts give an active thread outside every waiters set.         *)
(*                                                                         *)
(* Preservation: DQL_* handle actions needing cardinality or Signals       *)
(* reasoning, DQG_* handle groups of simple actions in one SMT call each,  *)
(* and DQNextLemma dispatches Next to them.  Heavy steps expand only the   *)
(* invariant components, never DQInv itself, which keeps tlapm fast.       *)
(***************************************************************************)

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

LEMMA DQCardBridge == \A s : DQFS!Cardinality(s) = Cardinality(s)
  BY DQTP!Zenon DEF DQFS!Cardinality, Cardinality

LEMMA DQFinBridge == \A s : DQFS!IsFiniteSet(s) <=> IsFiniteSet(s)
  BY DQTP!Zenon DEF DQFS!IsFiniteSet, IsFiniteSet

LEMMA DQDistinct ==
  /\ Writer # Reader
  /\ Writer # Cleaner
  /\ Reader # Cleaner
  <1>1. \A a, b : Cardinality({a, b}) <= 2
    <2> SUFFICES ASSUME NEW a, NEW b PROVE Cardinality({a, b}) <= 2
      BY DQTP!Zenon
    <2>1. DQFS!IsFiniteSet({a}) /\ DQFS!Cardinality({a}) = 1
      BY DQFS!FS_Singleton, DQTP!SMTT("r10")
    <2>2. DQFS!Cardinality({a} \cup {b}) =
            IF b \in {a} THEN DQFS!Cardinality({a}) ELSE DQFS!Cardinality({a}) + 1
      BY <2>1, DQFS!FS_AddElement, DQTP!SMTT("r10")
    <2>3. {a, b} = {a} \cup {b}
      BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, <2>2, <2>3, DQCardBridge, DQTP!SMTT("r5")
  <1>2. Writer # Reader
    <2> SUFFICES ASSUME Writer = Reader PROVE FALSE
      BY DQTP!Zenon
    <2>1. {Writer, Reader, Cleaner} = {Reader, Cleaner}
      BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, <1>1, ThreadAssumption, DQTP!SMTT("r5")
  <1>3. Writer # Cleaner
    <2> SUFFICES ASSUME Writer = Cleaner PROVE FALSE
      BY DQTP!Zenon
    <2>1. {Writer, Reader, Cleaner} = {Reader, Cleaner}
      BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, <1>1, ThreadAssumption, DQTP!SMTT("r5")
  <1>4. Reader # Cleaner
    <2> SUFFICES ASSUME Reader = Cleaner PROVE FALSE
      BY DQTP!Zenon
    <2>1. {Writer, Reader, Cleaner} = {Writer, Cleaner}
      BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, <1>1, ThreadAssumption, DQTP!SMTT("r5")
  <1>. QED BY <1>2, <1>3, <1>4, DQTP!Zenon

LEMMA DQConst ==
  /\ Writer # Reader /\ Writer # Cleaner /\ Reader # Cleaner
  /\ Writer \in Threads /\ Reader \in Threads /\ Cleaner \in Threads
  /\ Writer \notin Clients /\ Reader \notin Clients /\ Cleaner \notin Clients
  /\ Main \in Clients /\ Main \notin Workers /\ Workers \subseteq Clients
  /\ Clients = Workers \cup {Main} /\ Clients \subseteq Threads
  /\ Workers # {}
  /\ None \notin Threads
  /\ Threads = Clients \cup {Writer, Reader, Cleaner}
  /\ Capacity \in Nat
  /\ IsFiniteSet(Workers)
  <1>1. IsFiniteSet(Workers)
    <2>1. DQFS!IsFiniteSet(Threads) BY ThreadAssumption, DQFinBridge, DQTP!SMTT("r10")
    <2>2. Workers \in SUBSET Threads BY ThreadAssumption, DQTP!SMTT("r5") DEF Clients
    <2>. QED BY <2>1, <2>2, DQFS!FS_Subset, DQFinBridge, DQTP!SMTT("r10")
  <1>. QED BY <1>1, DQDistinct, ThreadAssumption, WorkloadAssumption,
              CapacityAssumption, DQTP!SMTT("r10") DEF Clients

LEMMA DQCardType == \A S \in SUBSET Workers: IsFiniteSet(S) /\ Cardinality(S) \in Nat
  <1> SUFFICES ASSUME NEW S \in SUBSET Workers PROVE IsFiniteSet(S) /\ Cardinality(S) \in Nat
    BY DQTP!Zenon
  <1>1. DQFS!IsFiniteSet(Workers) BY DQConst, DQFinBridge, DQTP!SMTT("r10")
  <1>2. DQFS!IsFiniteSet(S) BY <1>1, DQFS!FS_Subset, DQTP!SMTT("r10")
  <1>3. DQFS!Cardinality(S) \in Nat BY <1>2, DQFS!FS_CardinalityType, DQTP!SMTT("r10")
  <1>. QED BY <1>2, <1>3, DQFinBridge, DQCardBridge, DQTP!Zenon

LEMMA DQCardAdd ==
  ASSUME NEW S \in SUBSET Workers, NEW x \in Workers,
         Cardinality(S) + 1 < Cardinality(Workers)
  PROVE  /\ Cardinality(S \cup {x}) < Cardinality(Workers)
         /\ \E w \in Workers: w \notin S \cup {x}
  <1>1. IsFiniteSet(S) /\ Cardinality(S) \in Nat BY DQCardType, DQTP!SMTT("r10")
  <1>2. Cardinality(Workers) \in Nat BY DQCardType, DQTP!Zenon
  <1>3. Cardinality(S \cup {x}) = IF x \in S THEN Cardinality(S) ELSE Cardinality(S) + 1
    BY <1>1, DQFS!FS_AddElement, DQFinBridge, DQCardBridge, DQTP!SMTT("r10")
  <1>4. Cardinality(S \cup {x}) < Cardinality(Workers)
    BY <1>1, <1>2, <1>3, DQTP!SMTT("r5")
  <1>5. \E w \in Workers: w \notin S \cup {x}
    <2> SUFFICES ASSUME \A w \in Workers: w \in S \cup {x} PROVE FALSE
      BY DQTP!Zenon
    <2>1. S \cup {x} = Workers BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, <1>4, <1>2, DQTP!SMTT("r5")
  <1>. QED BY <1>4, <1>5, DQTP!Zenon

LEMMA DQCardFull ==
  ASSUME NEW S \in SUBSET Workers, NEW x \in Workers, x \notin S,
         Cardinality(S) + 1 = Cardinality(Workers)
  PROVE  S \cup {x} = Workers
  <1>1. IsFiniteSet(S) /\ Cardinality(S) \in Nat BY DQCardType, DQTP!SMTT("r10")
  <1>2. Cardinality(S \cup {x}) = Cardinality(S) + 1
    BY <1>1, DQFS!FS_AddElement, DQFinBridge, DQCardBridge, DQTP!SMTT("r10")
  <1>3. S \cup {x} \in SUBSET Workers BY DQTP!SMTT("r5")
  <1>4. DQFS!IsFiniteSet(Workers) BY DQConst, DQFinBridge, DQTP!SMTT("r10")
  <1>5. DQFS!Cardinality(Workers) = DQFS!Cardinality(S \cup {x}) => Workers = S \cup {x}
    BY <1>3, <1>4, DQFS!FS_Subset, DQTP!SMTT("r10")
  <1>. QED BY <1>2, <1>5, DQCardBridge, DQTP!SMTT("r5")

LEMMA DQCardRemove ==
  ASSUME NEW S \in SUBSET Workers, NEW x,
         Cardinality(S) < Cardinality(Workers)
  PROVE  Cardinality(S \ {x}) < Cardinality(Workers)
  <1>1. IsFiniteSet(S) /\ Cardinality(S) \in Nat BY DQCardType, DQTP!SMTT("r10")
  <1>2. Cardinality(S \ {x}) \in Nat /\ Cardinality(Workers) \in Nat
    <2>1. S \ {x} \in SUBSET Workers BY DQTP!SMTT("r5")
    <2>. QED BY <2>1, DQCardType, DQTP!Zenon
  <1>3. DQFS!Cardinality(S \ {x}) <= DQFS!Cardinality(S)
    <2>1. S \ {x} \in SUBSET S BY DQTP!SMTT("r5")
    <2>2. DQFS!IsFiniteSet(S) BY <1>1, DQFinBridge, DQTP!SMTT("r10")
    <2>. QED BY <2>1, <2>2, DQFS!FS_Subset, DQTP!SMTT("r10")
  <1>. QED BY <1>1, <1>2, <1>3, DQCardBridge, DQTP!SMTT("r5")

LEMMA DQSignalsOne ==
  ASSUME NEW m, NEW x, \A y \in waiters[m]: y = x, NEW r \in Signals(m)
  PROVE  r = {}
  <1>1. CASE waiters[m] = {}
    BY <1>1, DQTP!SMTT("r5") DEF Signals
  <1>2. CASE waiters[m] # {}
    <2>1. PICK y \in waiters[m]: r = waiters[m] \ {y}
      BY <1>2, DQTP!SMTT("r5") DEF Signals
    <2>. QED BY <2>1, DQTP!SMTT("r5")
  <1>. QED BY <1>1, <1>2, DQTP!Zenon

LEMMA DQCardNeed ==
  ASSUME NEW S \in SUBSET Workers, Cardinality(S) < Cardinality(Workers)
  PROVE  \E w \in Workers: w \notin S
  <1>1. Cardinality(Workers) \in Nat BY DQCardType, DQTP!Zenon
  <1> SUFFICES ASSUME \A w \in Workers: w \in S PROVE FALSE
    BY DQTP!Zenon
  <1>2. S = Workers BY DQTP!SMTT("r5")
  <1>. QED BY <1>1, <1>2, DQTP!SMTT("r5")

DQOK(p) == p \in Threads /\ p \in ActiveThreads /\ p \notin Blocked

LEMMA DQNotBlocked ==
  ASSUME NEW p \in Threads, p # Cleaner,
         p \notin waiters["q"], p \notin waiters["w"],
         p \notin waiters["r"], p \notin waiters["mu"],
         RequiredMonitor(p, "q") => CanAcquire(p, "q"),
         RequiredMonitor(p, "w") => CanAcquire(p, "w"),
         RequiredMonitor(p, "r") => CanAcquire(p, "r"),
         RequiredMonitor(p, "mu") => CanAcquire(p, "mu")
  PROVE  p \notin Blocked
  <1>1. p \notin UNION { waiters[m]: m \in Monitors }
    BY DQTP!SMTT("r10") DEF Monitors
  <1>2. ~(\E m \in Monitors: RequiredMonitor(p, m) /\ ~CanAcquire(p, m))
    BY DQTP!SMTT("r10") DEF Monitors
  <1>. QED BY <1>1, <1>2, DQTP!SMTT("r10") DEF Blocked

LEMMA DQClientActive ==
  ASSUME DQInv, NEW c \in Clients, pc[c] # "idle"
  PROVE  c \in ActiveThreads
  BY DQConst, DQTP!SMTT("r30")
  DEF DQInv, DQTypeOK, DQMainInv, DQWorkerInv, DQProtoInv, DQInitStages,
      DQOfferPcs, DQSuspPcs, DQFinishPcs, DQGetPcs, ActiveThreads

LEMMA DQClientNoWait ==
  ASSUME DQInv, NEW c \in Clients, pc[c] \notin {"waitQ", "waitW", "waitMu"}
  PROVE  /\ c \notin waiters["q"] /\ c \notin waiters["w"]
         /\ c \notin waiters["r"] /\ c \notin waiters["mu"]
  BY DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv

LEMMA DQClientOK ==
  ASSUME DQInv, NEW c \in Clients, pc[c] # "idle",
         c \notin waiters["q"], c \notin waiters["w"],
         c \notin waiters["r"], c \notin waiters["mu"],
         RequiredMonitor(c, "q") => CanAcquire(c, "q"),
         RequiredMonitor(c, "w") => CanAcquire(c, "w"),
         RequiredMonitor(c, "r") => CanAcquire(c, "r"),
         RequiredMonitor(c, "mu") => CanAcquire(c, "mu")
  PROVE  DQOK(c)
  <1>1. c \in ActiveThreads BY DQClientActive, DQTP!SMTT("r10")
  <1>2. c \in Threads /\ c # Cleaner BY DQConst, DQTP!SMTT("r5")
  <1>3. c \notin Blocked BY <1>2, DQNotBlocked, DQTP!SMTT("r10")
  <1>. QED BY <1>1, <1>2, <1>3, DQTP!Zenon DEF DQOK

\* A client whose pc needs no monitor and is not a waiting pc is a witness.
LEMMA DQClientPlain ==
  ASSUME DQInv, NEW c \in Clients,
         pc[c] \in {"call", "filledReturn", "announced", "offer", "offerFlushed",
                    "offered", "await", "fillReady", "take", "filled", "finish",
                    "finishEnd", "suspend", "finishReaderEnd", "finishCleaner",
                    "barrierMu", "barrierDone", "checkpoint", "commit"}
  PROVE  DQOK(c)
  <1>1. /\ c \notin waiters["q"] /\ c \notin waiters["w"]
        /\ c \notin waiters["r"] /\ c \notin waiters["mu"]
    BY DQClientNoWait, DQTP!SMTT("r5")
  <1>2. /\ ~RequiredMonitor(c, "q") /\ ~RequiredMonitor(c, "w")
        /\ ~RequiredMonitor(c, "r") /\ ~RequiredMonitor(c, "mu")
    BY DQConst, DQTP!SMTT("r10") DEF RequiredMonitor
  <1>. QED BY <1>1, <1>2, DQClientOK, DQTP!SMTT("r5")

LEMMA DQSafeR ==
  ASSUME DQInv, owner["r"] # None
  PROVE  \E p \in Threads: DQOK(p)
  <1>1. CASE owner["r"] = Reader
    <2>1. pc[Reader] \in {"run", "exit"}
      BY <1>1, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
    <2>2. Reader \in ActiveThreads
      BY <2>1, DQConst, DQTP!SMTT("r10") DEF ActiveThreads
    <2>3. /\ Reader \notin waiters["q"] /\ Reader \notin waiters["w"]
          /\ Reader \notin waiters["r"] /\ Reader \notin waiters["mu"]
      BY <2>1, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
    <2>4. /\ ~RequiredMonitor(Reader, "q") /\ ~RequiredMonitor(Reader, "w")
          /\ ~RequiredMonitor(Reader, "r") /\ ~RequiredMonitor(Reader, "mu")
      BY <2>1, DQConst, DQTP!SMTT("r10") DEF RequiredMonitor
    <2>5. Reader \notin Blocked
      BY <2>3, <2>4, DQConst, DQNotBlocked, DQTP!SMTT("r10")
    <2>. QED BY <2>2, <2>5, DQConst, DQTP!SMTT("r5") DEF DQOK
  <1>2. CASE owner["r"] # Reader
    <2>1. PICK c \in Clients: owner["r"] = c /\ pc[c] \in DQRStates
      BY <1>2, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
    <2>2. DQOK(c)
      BY <2>1, DQClientPlain, DQTP!SMTT("r5") DEF DQRStates
    <2>. QED BY <2>2, DQConst, DQTP!SMTT("r5")
  <1>. QED BY <1>1, <1>2, DQTP!Zenon

LEMMA DQSafeW ==
  ASSUME DQInv, owner["w"] # None
  PROVE  \E p \in Threads: DQOK(p)
  <1>1. CASE owner["w"] = Writer
    <2>1. pc[Writer] \in {"run", "published"}
      BY <1>1, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
    <2>2. CASE pc[Writer] = "run" /\ writer.file # -1 /\ ~CanAcquire(Writer, "r")
      <3>1. owner["r"] # None BY <2>2, DQTP!SMTT("r5") DEF CanAcquire
      <3>. QED BY <3>1, DQSafeR, DQTP!SMTT("r10")
    <2>3. CASE ~(pc[Writer] = "run" /\ writer.file # -1 /\ ~CanAcquire(Writer, "r"))
      <3>1. Writer \in ActiveThreads
        BY <2>1, DQConst, DQTP!SMTT("r10") DEF ActiveThreads
      <3>2. /\ Writer \notin waiters["q"] /\ Writer \notin waiters["w"]
            /\ Writer \notin waiters["r"] /\ Writer \notin waiters["mu"]
        BY <2>1, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
      <3>3. /\ ~RequiredMonitor(Writer, "q") /\ ~RequiredMonitor(Writer, "w")
            /\ ~RequiredMonitor(Writer, "mu")
            /\ RequiredMonitor(Writer, "r") => CanAcquire(Writer, "r")
        BY <2>1, <2>3, DQConst, DQTP!SMTT("r10") DEF RequiredMonitor
      <3>4. Writer \notin Blocked
        BY <3>2, <3>3, DQConst, DQNotBlocked, DQTP!SMTT("r10")
      <3>. QED BY <3>1, <3>4, DQConst, DQTP!SMTT("r5") DEF DQOK
    <2>. QED BY <2>2, <2>3, DQTP!Zenon
  <1>2. CASE owner["w"] # Writer
    <2>1. PICK c \in Clients: owner["w"] = c /\ pc[c] \in DQWStates
      BY <1>2, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
    <2>2. DQOK(c)
      BY <2>1, DQClientPlain, DQTP!SMTT("r5") DEF DQWStates
    <2>. QED BY <2>2, DQConst, DQTP!SMTT("r5")
  <1>. QED BY <1>1, <1>2, DQTP!Zenon

LEMMA DQSafeMu ==
  ASSUME DQInv, owner["mu"] # None
  PROVE  \E p \in Threads: DQOK(p)
  <1>1. PICK c \in Clients: owner["mu"] = c /\ pc[c] = "barrierMu"
    BY DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
  <1>2. DQOK(c)
    BY <1>1, DQClientPlain, DQTP!SMTT("r5")
  <1>. QED BY <1>2, DQConst, DQTP!SMTT("r5")

\* A client in a monitor-entry pc whose monitor is free is a witness.
LEMMA DQClientEntry ==
  ASSUME DQInv, NEW c \in Clients, NEW m \in Monitors,
         \/ pc[c] \in {"announce", "finishMu"} /\ m = "mu"
         \/ pc[c] \in {"offerEnter", "awaitEnter"} /\ m = "w"
         \/ pc[c] = "waitW" /\ m = "w" /\ c \notin waiters["w"]
         \/ pc[c] = "takeEnter" /\ m = "r",
         owner[m] = None
  PROVE  DQOK(c)
  <1>1. /\ c \notin waiters["q"] /\ c \notin waiters["w"]
        /\ c \notin waiters["r"] /\ c \notin waiters["mu"]
    BY DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
  <1>2. /\ RequiredMonitor(c, "q") => CanAcquire(c, "q")
        /\ RequiredMonitor(c, "w") => CanAcquire(c, "w")
        /\ RequiredMonitor(c, "r") => CanAcquire(c, "r")
        /\ RequiredMonitor(c, "mu") => CanAcquire(c, "mu")
    BY DQConst, DQTP!SMTT("r20") DEF RequiredMonitor, CanAcquire, Monitors
  <1>3. pc[c] # "idle" BY DQTP!SMTT("r5")
  <1>. QED BY <1>1, <1>2, <1>3, DQClientOK, DQTP!SMTT("r10")

LEMMA DQSafeQ ==
  ASSUME DQInv, owner["q"] # None
  PROVE  \E p \in Threads: DQOK(p)
  <1>1. PICK c \in Clients: owner["q"] = c /\ pc[c] \in DQQStates
    BY DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
  <1>2. CASE pc[c] \in {"announce", "finishMu"}
    <2>1. CASE owner["mu"] = None
      BY <1>2, <2>1, DQClientEntry, DQConst, DQTP!SMTT("r10") DEF Monitors
    <2>2. CASE owner["mu"] # None
      BY <2>2, DQSafeMu, DQTP!SMTT("r10")
    <2>. QED BY <2>1, <2>2, DQTP!Zenon
  <1>3. CASE pc[c] \in {"offerEnter", "awaitEnter"}
    <2>1. CASE owner["w"] = None
      BY <1>3, <2>1, DQClientEntry, DQConst, DQTP!SMTT("r10") DEF Monitors
    <2>2. CASE owner["w"] # None
      BY <2>2, DQSafeW, DQTP!SMTT("r10")
    <2>. QED BY <2>1, <2>2, DQTP!Zenon
  <1>4. CASE pc[c] = "takeEnter"
    <2>1. CASE owner["r"] = None
      BY <1>4, <2>1, DQClientEntry, DQConst, DQTP!SMTT("r10") DEF Monitors
    <2>2. CASE owner["r"] # None
      BY <2>2, DQSafeR, DQTP!SMTT("r10")
    <2>. QED BY <2>1, <2>2, DQTP!Zenon
  <1>5. CASE pc[c] = "waitW" /\ c \notin waiters["w"]
    <2>1. CASE owner["w"] = None
      BY <1>5, <2>1, DQClientEntry, DQConst, DQTP!SMTT("r10") DEF Monitors
    <2>2. CASE owner["w"] # None
      BY <2>2, DQSafeW, DQTP!SMTT("r10")
    <2>. QED BY <2>1, <2>2, DQTP!Zenon
  <1>6. CASE pc[c] = "waitW" /\ c \in waiters["w"]
    <2>1. writer.file # -1 /\ ~finish /\ ~writer.done /\ pc[Writer] # "exited"
      BY <1>1, <1>6, DQConst, DQTP!SMTT("r20")
      DEF DQInv, DQTypeOK, DQWaitersInv, DQProtoInv
    <2>2. Writer \notin waiters["w"]
      BY <2>1, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
    <2>3. CASE pc[Writer] \in {"run", "published"}
      <3>1. owner["w"] # None
        BY <2>3, DQConst, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv
      <3>. QED BY <3>1, DQSafeW, DQTP!SMTT("r10")
    <2>4. CASE pc[Writer] \notin {"run", "published"}
      <3>1. pc[Writer] \in {"new", "wait"}
        BY <2>1, <2>4, DQTP!SMTT("r10") DEF DQInv, DQBgInv
      <3>2. owner["w"] = None
        BY <1>1, <1>6, <3>1, DQConst, DQTP!SMTT("r30")
        DEF DQInv, DQOwnerInv, DQQStates, DQWStates
      <3>3. Writer \in ActiveThreads
        BY <3>1, DQConst, DQTP!SMTT("r10") DEF ActiveThreads
      <3>4. /\ Writer \notin waiters["q"] /\ Writer \notin waiters["r"]
            /\ Writer \notin waiters["mu"]
        BY DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
      <3>5. /\ ~RequiredMonitor(Writer, "q") /\ ~RequiredMonitor(Writer, "r")
            /\ ~RequiredMonitor(Writer, "mu")
            /\ RequiredMonitor(Writer, "w") => CanAcquire(Writer, "w")
        BY <3>1, <3>2, DQConst, DQTP!SMTT("r10") DEF RequiredMonitor, CanAcquire
      <3>6. Writer \notin Blocked
        BY <2>2, <3>4, <3>5, DQConst, DQNotBlocked, DQTP!SMTT("r10")
      <3>. QED BY <3>3, <3>6, DQConst, DQTP!SMTT("r5") DEF DQOK
    <2>. QED BY <2>3, <2>4, DQTP!Zenon
  <1>7. CASE pc[c] \notin {"announce", "finishMu", "offerEnter", "awaitEnter",
                           "takeEnter", "waitW"}
    <2>1. DQOK(c)
      BY <1>1, <1>7, DQClientPlain, DQTP!SMTT("r10") DEF DQQStates
    <2>. QED BY <2>1, DQConst, DQTP!SMTT("r5")
  <1>. QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, DQTP!Zenon

\* All monitors free.
LEMMA DQSafeFree ==
  ASSUME DQInv, ~Terminated,
         owner["q"] = None, owner["w"] = None, owner["r"] = None,
         owner["mu"] = None
  PROVE  \E p \in Threads: DQOK(p)
  <1>0. \A t \in Threads, m \in Monitors: CanAcquire(t, m)
    BY DQTP!SMTT("r10") DEF CanAcquire, Monitors
  <1>1. CASE stage[Main] \in DQInitStages
    <2>1. pc[Main] = "idle"
      BY <1>1, DQConst, DQTP!SMTT("r20")
      DEF DQInv, DQMainInv, DQOwnerInv, DQInitStages, DQOfferPcs, DQQStates
    <2>2. Main \in ActiveThreads
      BY <1>1, <2>1, DQConst, DQTP!SMTT("r10") DEF ActiveThreads, DQInitStages
    <2>3. /\ Main \notin waiters["q"] /\ Main \notin waiters["w"]
          /\ Main \notin waiters["r"] /\ Main \notin waiters["mu"]
      BY <2>1, DQClientNoWait, DQConst, DQTP!SMTT("r5")
    <2>4. Main \notin Blocked
      BY <1>0, <2>3, DQConst, DQNotBlocked, DQTP!SMTT("r10") DEF Monitors
    <2>. QED BY <2>2, <2>4, DQConst, DQTP!SMTT("r5") DEF DQOK
  <1>2. CASE stage[Main] \notin DQInitStages /\
             \E w \in Workers: stage[w] # "done" /\ w \notin waiters["q"]
    <2>1. PICK w \in Workers: stage[w] # "done" /\ w \notin waiters["q"]
      BY <1>2, DQTP!Zenon
    <2>2. pc[w] \notin {"waitW", "exited"}
      BY <2>1, DQConst, DQTP!SMTT("r30")
      DEF DQInv, DQWorkerInv, DQOwnerInv, DQQStates, DQGetPcs, DQOfferPcs, DQFinishPcs
    <2>3. w \in ActiveThreads
      BY <1>2, <2>1, <2>2, DQConst, DQTP!SMTT("r10") DEF ActiveThreads, DQInitStages
    <2>4. /\ w \notin waiters["w"] /\ w \notin waiters["r"] /\ w \notin waiters["mu"]
      BY <2>2, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
    <2>5. w \notin Blocked
      BY <1>0, <2>1, <2>4, DQConst, DQNotBlocked, DQTP!SMTT("r10") DEF Monitors
    <2>. QED BY <2>3, <2>5, DQConst, DQTP!SMTT("r5") DEF DQOK
  <1>3. CASE stage[Main] \notin DQInitStages /\
             \A w \in Workers: stage[w] = "done" \/ w \in waiters["q"]
    <2>1. CASE stage[Main] # "done" /\ Main \notin waiters["mu"]
      <3>1. pc[Main] \notin {"waitW", "exited", "waitQ"}
        BY <1>3, DQConst, DQTP!SMTT("r20")
        DEF DQInv, DQMainInv, DQSuspPcs, DQInitStages
      <3>2. Main \in ActiveThreads
        BY <2>1, <3>1, DQConst, DQTP!SMTT("r10") DEF ActiveThreads
      <3>3. /\ Main \notin waiters["q"] /\ Main \notin waiters["w"]
            /\ Main \notin waiters["r"]
        BY <3>1, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
      <3>4. Main \notin Blocked
        BY <1>0, <2>1, <3>3, DQConst, DQNotBlocked, DQTP!SMTT("r10") DEF Monitors
      <3>. QED BY <3>2, <3>4, DQConst, DQTP!SMTT("r5") DEF DQOK
    <2>2. CASE Main \in waiters["mu"]
      <3>1. CASE finish
        <4>1. PICK w \in Workers: pc[w] = "finishMu"
          BY <2>2, <3>1, DQTP!SMTT("r10") DEF DQInv, DQProtoInv, DQFinishMuExists
        <4>2. owner["q"] = w
          BY <4>1, DQConst, DQTP!SMTT("r10") DEF DQInv, DQOwnerInv, DQQStates
        <4>. QED BY <4>2, DQConst, DQTP!SMTT("r5")
      <3>2. CASE ~finish
        <4>1. NeedWorkers \/ DQAnnounceExists
          BY <2>2, <3>2, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
        <4>2. ~DQAnnounceExists
          BY DQConst, DQTP!SMTT("r20") DEF DQInv, DQOwnerInv, DQQStates, DQAnnounceExists
        <4>3. counted \in SUBSET Workers
          BY DQTP!SMTT("r10") DEF DQInv, DQTypeOK
        <4>4. PICK w \in Workers: w \notin counted
          BY <4>1, <4>2, <4>3, DQCardNeed, DQTP!SMTT("r10") DEF NeedWorkers
        <4>5. w \notin waiters["q"]
          BY <4>4, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
        <4>6. stage[w] = "done"
          BY <1>3, <4>5, DQTP!Zenon
        <4>. QED BY <3>2, <4>6, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
      <3>. QED BY <3>1, <3>2, DQTP!Zenon
    <2>3. CASE stage[Main] = "done"
      <3>1. CASE finish
        <4>1. \A w \in Workers: stage[w] = "done"
          BY <1>3, <3>1, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
        <4>2. writer.done
          BY <4>1, DQConst, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
        <4>3. pc[Writer] # "exited"
          BY <2>3, <4>1, DQConst, DQTP!SMTT("r10") DEF Terminated
        <4>4. Writer \notin waiters["w"] /\ Writer \notin waiters["q"]
              /\ Writer \notin waiters["r"] /\ Writer \notin waiters["mu"]
          BY <4>2, DQConst, DQTP!SMTT("r20") DEF DQInv, DQWaitersInv
        <4>5. Writer \in ActiveThreads
          BY <4>3, DQConst, DQTP!SMTT("r10") DEF ActiveThreads
        <4>6. Writer \notin Blocked
          BY <1>0, <4>4, DQConst, DQNotBlocked, DQTP!SMTT("r10") DEF Monitors
        <4>. QED BY <4>5, <4>6, DQConst, DQTP!SMTT("r5") DEF DQOK
      <3>2. CASE ~finish
        <4>1. \A w \in Workers: w \in waiters["q"]
          BY <1>3, <3>2, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
        <4>2. stop
          BY <4>1, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
        <4>. QED BY <2>3, <3>2, <4>2, DQTP!SMTT("r10") DEF DQInv, DQProtoInv
      <3>. QED BY <3>1, <3>2, DQTP!Zenon
    <2>. QED BY <2>1, <2>2, <2>3, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, DQTP!Zenon

LEMMA DQSafe == DQInv => DeadlockFree
  <1> SUFFICES ASSUME DQInv PROVE DeadlockFree
    BY DQTP!Zenon
  <1>1. CASE Terminated
    BY <1>1, DQTP!Zenon DEF DeadlockFree
  <1>2. CASE ~Terminated
    <2>1. \E p \in Threads: DQOK(p)
      <3>1. CASE owner["q"] # None BY <3>1, DQSafeQ, DQTP!SMTT("r10")
      <3>2. CASE owner["w"] # None BY <3>2, DQSafeW, DQTP!SMTT("r10")
      <3>3. CASE owner["r"] # None BY <3>3, DQSafeR, DQTP!SMTT("r10")
      <3>4. CASE owner["mu"] # None BY <3>4, DQSafeMu, DQTP!SMTT("r10")
      <3>5. CASE /\ owner["q"] = None /\ owner["w"] = None
                 /\ owner["r"] = None /\ owner["mu"] = None
        BY <1>2, <3>5, DQSafeFree, DQTP!SMTT("r10")
      <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5, DQTP!Zenon
    <2>2. ActiveThreads \ Blocked # {}
      BY <2>1, DQTP!SMTT("r10") DEF DQOK
    <2>. QED BY <2>2, DQTP!Zenon DEF DeadlockFree
  <1>. QED BY <1>1, <1>2, DQTP!Zenon

LEMMA DQL_W_CountLast ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         CountLast(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. counted \cup {p} = Workers
    BY <1>0, DQConst, DQCardFull, DQTP!SMTT("r10") DEF DQTypeOK, CountLast, CanCountLast
  <1>2. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>1, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, CountLast, CanCountLast, CanUse, Own
  <1>. QED BY <1>2, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_W_AnnounceLast ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         AnnounceLast(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. PICK r \in Signals("mu"):
           /\ waiters' = [waiters EXCEPT !["mu"] = r]
           /\ pc' = [pc EXCEPT ![p] = "announced"]
           /\ UNCHANGED << queue, balance, disk, deleted, writer, reader, cleaner,
                           finish, stop, counted, owner, op, kind, result, snapshot,
                           checkpointTo >>
    BY DQTP!SMTT("r10") DEF AnnounceLast
  <1>2. \A y \in waiters["mu"]: y = Main
    BY <1>0, DQTP!SMTT("r10") DEF DQWaitersInv
  <1>3. r = {}
    BY <1>2, DQSignalsOne, DQTP!Zenon
  <1>4. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>1, <1>3, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, AnnounceLast, Own, Free
  <1>. QED BY <1>4, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_W_WaitWorker ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         WaitWorker(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    <2>1. CASE pc[p] = "announced"
      <3>1. counted = Workers /\ ~finish /\ stop
        BY <1>0, <2>1, DQTP!SMTT("r10") DEF DQProtoInv
      <3>2. ~NeedWorkers
        BY <3>1, DQConst, DQCardType, DQTP!SMTT("r10") DEF NeedWorkers
      <3>. QED BY <1>0, <2>1, <3>1, <3>2, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, WaitWorker, Own
    <2>2. CASE pc[p] # "announced"
      <3>1. Cardinality(counted) + 1 < Cardinality(Workers)
        BY <2>2, DQTP!SMTT("r10") DEF WaitWorker, Own
      <3>2. counted \in SUBSET Workers
        BY <1>0, DQTP!SMTT("r10") DEF DQTypeOK
      <3>3. Cardinality(counted \cup {p}) < Cardinality(Workers)
            /\ \E w \in Workers: w \notin counted \cup {p}
        BY <3>1, <3>2, DQCardAdd, DQTP!SMTT("r10")
      <3>. QED BY <1>0, <2>2, <3>1, <3>3, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, WaitWorker, Own
    <2>. QED BY <2>1, <2>2, DQTP!Zenon
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_W_WakeWorker ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         WakeWorker(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. counted \in SUBSET Workers
    BY <1>0, DQTP!SMTT("r10") DEF DQTypeOK
  <1>2. NeedWorkers => Cardinality(counted \ {p}) < Cardinality(Workers)
    BY <1>1, DQCardRemove, DQTP!SMTT("r10") DEF NeedWorkers
  <1>3. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>2, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, WakeWorker, CanWake, Free
  <1>. QED BY <1>3, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_W_FinishNotify ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "finish",
         FinishNotify(p),
         stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. PICK r \in Signals("mu"):
           /\ waiters' = [waiters EXCEPT !["mu"] = r]
           /\ pc' = [pc EXCEPT ![p] = "finishEnd"]
           /\ UNCHANGED << queue, balance, disk, deleted, writer, reader, cleaner,
                           finish, stop, counted, owner, op, kind, result, snapshot,
                           checkpointTo >>
    BY DQTP!SMTT("r10") DEF FinishNotify
  <1>2. \A y \in waiters["mu"]: y = Main
    BY <1>0, DQTP!SMTT("r10") DEF DQWaitersInv
  <1>3. r = {}
    BY <1>2, DQSignalsOne, DQTP!Zenon
  <1>4. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>1, <1>3, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, FinishNotify, Own, Free
  <1>. QED BY <1>4, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_C_Offer ==
  ASSUME DQInv,
         NEW p \in Clients,
         p = Main \/ stage[Main] \notin DQInitStages,
         stage[p] \in {"initialStates", "put", "append"},
         pc[p] # "idle",
         Offer(p),
         stage' = [stage EXCEPT ![p] = IF balance' > balance THEN IF p = Main THEN "initialStates" ELSE "put" ELSE "append"]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. PICK r \in Signals("w"):
           /\ writer' = [writer EXCEPT !.file = queue.hi]
           /\ queue' = [queue EXCEPT !.hi = @ + 1, !.enq = 0]
           /\ owner' = [owner EXCEPT !["w"] = None]
           /\ waiters' = [waiters EXCEPT !["w"] = r]
           /\ pc' = [pc EXCEPT ![p] = "offered"]
           /\ UNCHANGED << balance, disk, deleted, reader, cleaner, finish, stop,
                           counted, op, kind, result, snapshot, checkpointTo >>
    BY DQTP!SMTT("r10") DEF Offer
  <1>2. \A y \in waiters["w"]: y = Writer
    BY <1>0, DQConst, DQTP!SMTT("r10") DEF DQWaitersInv, DQOwnerInv, DQQStates, Offer, Own
  <1>3. r = {}
    BY <1>2, DQSignalsOne, DQTP!Zenon
  <1>4. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>1, <1>3, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Offer, Own
  <1>. QED BY <1>4, DQTP!SMTT("r5") DEF DQInv

LEMMA DQL_B_Publish ==
  ASSUME DQInv,
         Publish,
         UNCHANGED stage
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. PICK r \in Signals("w"):
           /\ disk' = disk + 1
           /\ writer' = [writer EXCEPT !.file = -1]
           /\ reader' = [reader EXCEPT !.canRead = TRUE]
           /\ waiters' = [waiters EXCEPT !["w"] = r, !["r"] = {}]
           /\ pc' = [pc EXCEPT ![Writer] = "published"]
           /\ UNCHANGED << queue, balance, deleted, cleaner, finish, stop, counted,
                           owner, op, kind, result, snapshot, checkpointTo >>
    BY DQTP!SMTT("r10") DEF Publish
  <1>2. \A y \in waiters["w"]: y = owner["q"]
    BY <1>0, DQConst, DQTP!SMTT("r10") DEF DQWaitersInv, DQOwnerInv, DQQStates, DQBgInv, Publish, Own
  <1>3. r = {}
    BY <1>2, DQSignalsOne, DQTP!Zenon
  <1>4. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, <1>1, <1>3, DQConst, DQTP!SMTT("r30") DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Publish, Own, Free
  <1>. QED BY <1>4, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_Bg ==
  ASSUME DQInv,
         UNCHANGED stage,
         \/ Boot(Writer, "w")
         \/ BackgroundWait(Writer, "w")
         \/ BackgroundWake(Writer, "w")
         \/ Advance(Writer, "published", "run")
         \/ BackgroundExit(Writer, "w")
         \/ Boot(Reader, "r")
         \/ BackgroundWait(Reader, "r")
         \/ BackgroundWake(Reader, "r")
         \/ Prefetch
         \/ BackgroundExit(Reader, "r")
         \/ Clean
         \/ CleanerExit
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Boot, BackgroundWait, BackgroundWake, Advance, BackgroundExit, Prefetch, Clean, CleanerExit, Free, Own, CanWake
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_WGet1 ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @],
         \/ Call(p, "get")
         \/ Remove(p, FALSE)
         \/ EmptyReturn(p, FALSE)
         \/ EmptyReturn(p, TRUE)
         \/ StartAwait(p)
         \/ EnterWriter(p, FALSE)
         \/ WaitWriter(p)
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Call, Remove, EmptyReturn, StartAwait, EnterWriter, WaitWriter, CanUse, Own, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_WGet2 ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "get",
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @],
         \/ WakeWriterCaller(p)
         \/ AwaitDone(p)
         \/ \E k \in {"load", "cache"}: StartTake(p, k)
         \/ EnterReader(p)
         \/ \E s \in {"cache", "file", "direct", "empty"}: Take(p, s)
         \/ Advance(p, "filled", "filledReturn")
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, WakeWriterCaller, AwaitDone, StartTake, EnterReader, Take, Advance, CanWake, Own, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_WFin ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         stage[p] = "finish",
         stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @],
         \/ FinishBegin(p)
         \/ FinishSignal(p)
         \/ FinishQueue(p)
         \/ FinishWriter(p)
         \/ FinishReaderBegin(p)
         \/ FinishReader(p)
         \/ FinishCleaner(p)
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, FinishBegin, FinishSignal, FinishQueue, FinishWriter, FinishReaderBegin, FinishReader, FinishCleaner, Own, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_WOther ==
  ASSUME DQInv,
         NEW p \in Workers,
         stage[Main] \notin DQInitStages,
         \/ stage[p] \in {"got", "empty"} /\ Return(p) /\ stage' = [stage EXCEPT ![p] = IF @ = "got" THEN "put" ELSE "finish"]
         \/ stage[p] = "put" /\ pc[p] = "idle" /\ Call(p, "put") /\ UNCHANGED stage
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Return, Call, CanUse, Own, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_CBA ==
  ASSUME DQInv,
         NEW p \in Clients,
         p = Main \/ stage[Main] \notin DQInitStages,
         stage[p] \in {"initialStates", "put", "append"},
         pc[p] # "idle",
         stage' = [stage EXCEPT ![p] = IF balance' > balance THEN IF p = Main THEN "initialStates" ELSE "put" ELSE "append"],
         \/ AppendEntry(p)
         \/ StartOffer(p)
         \/ EnterWriter(p, TRUE)
         \/ FlushOld(p)
         \/ Advance(p, "offered", "call")
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, AppendEntry, StartOffer, EnterWriter, FlushOld, Advance, CanUse, Own, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_CPR ==
  ASSUME DQInv,
         NEW p \in Clients,
         p = Main \/ stage[Main] \notin DQInitStages,
         stage[p] \in {"initialStates", "put", "putReturn"},
         PutReturn(p)
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, PutReturn, NotifyWorkers, Return, CanUse, Own
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_MSusp ==
  ASSUME DQInv,
         stage[Main] = "suspending",
         stage' = [stage EXCEPT ![Main] = IF pc'[Main] # "idle" THEN @ ELSE IF finish THEN "done" ELSE "checkpoint"],
         \/ StopWorkers(Main)
         \/ EnterBarrier(Main)
         \/ WaitBarrier(Main)
         \/ WakeBarrier(Main)
         \/ Recheck(Main)
         \/ Suspended(Main)
         \/ SuspendFinished(Main, "queue")
         \/ SuspendFinished(Main, "mu")
         \/ SuspendFinished(Main, "recheck")
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, StopWorkers, EnterBarrier, WaitBarrier, WakeBarrier, Recheck, Suspended, SuspendFinished, Own, Free, CanWake, CanCountLast, CanUse
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_MOther ==
  ASSUME DQInv,
         \/ stage[Main] = "initialStates" /\ pc[Main] = "idle" /\ Call(Main, "put") /\ UNCHANGED stage
         \/ stage[Main] = "suspend" /\ SuspendBegin(Main) /\ stage' = [stage EXCEPT ![Main] = "suspending"]
         \/ stage[Main] = "checkpoint" /\ (StartCheckpoint(Main) \/ Snapshot(Main) \/ Commit(Main)) /\ stage' = [stage EXCEPT ![Main] = IF pc'[Main] = "idle" THEN "resume" ELSE @]
         \/ stage[Main] = "resume" /\ Resume(Main) /\ stage' = [stage EXCEPT ![Main] = "done"]
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, Call, SuspendBegin, StartCheckpoint, Snapshot, Commit, Resume, Free
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQG_Misc ==
  ASSUME DQInv,
         \/ (\E t \in Threads: SpuriousWakeup(t)) /\ UNCHANGED stage
         \/ UNCHANGED workloadVars
  PROVE  DQInv'
  <1>0. /\ DQTypeOK /\ DQOwnerInv /\ DQBgInv /\ DQMainInv
        /\ (\A pp \in Workers: DQWorkerInv(pp))
        /\ DQWaitersInv /\ DQProtoInv
    BY DQTP!SMTT("r5") DEF DQInv
  <1>1. /\ DQTypeOK' /\ DQOwnerInv' /\ DQBgInv' /\ DQMainInv'
        /\ (\A pp \in Workers: DQWorkerInv(pp)')
        /\ DQWaitersInv' /\ DQProtoInv'
    BY <1>0, DQConst, DQTP!SMTT("r30")
    DEF DQTypeOK, DQOwnerInv, DQBgInv, DQMainInv, DQWorkerInv, DQWaitersInv, DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQQStates, DQWStates, DQRStates, DQGetPcs, DQOfferPcs, DQFinishPcs, DQSuspPcs, DQInitStages, Monitors, NeedWorkers, SpuriousWakeup, workloadVars, vars
  <1>. QED BY <1>1, DQTP!SMTT("r5") DEF DQInv

LEMMA DQInitLemma == WorkloadInit => DQInv
  <1> SUFFICES ASSUME WorkloadInit PROVE DQInv
    BY DQTP!Zenon
  <1>0. /\ queue = EmptyQueue /\ balance = 0 /\ disk = 0 /\ deleted = 0
        /\ writer = [ file |-> -1, done |-> FALSE ]
        /\ reader = [ file |-> 0, cache |-> -1, canRead |-> FALSE, done |-> FALSE ]
        /\ cleaner = [ done |-> FALSE, limit |-> 0, ready |-> FALSE ]
        /\ finish = FALSE /\ stop = FALSE /\ counted = {}
        /\ owner = [m \in Monitors |-> None]
        /\ waiters = [m \in Monitors |-> {}]
        /\ pc = [p \in Threads |-> IF p \in { Writer, Reader } THEN "new" ELSE "idle"]
        /\ op = [p \in Threads |-> "none"] /\ kind = [p \in Threads |-> "none"]
        /\ result = [p \in Threads |-> FALSE]
        /\ stage = [p \in Clients |-> IF p = Main THEN "initialStates" ELSE "get"]
    BY DQTP!Zenon DEF WorkloadInit, Init
  <1>1. DQTypeOK
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQTypeOK, EmptyQueue, Monitors
  <1>2. DQOwnerInv
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQOwnerInv, DQQStates, DQWStates, DQRStates, Monitors
  <1>3. DQBgInv
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQBgInv
  <1>4. DQMainInv
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQMainInv
  <1>5. \A p \in Workers: DQWorkerInv(p)
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQWorkerInv, DQGetPcs
  <1>6. DQWaitersInv
    BY <1>0, DQConst, DQTP!SMTT("r20") DEF DQWaitersInv, Monitors
  <1>7. DQProtoInv
    BY <1>0, DQConst, DQTP!SMTT("r20")
    DEF DQProtoInv, DQAnnounceExists, DQFinishMuExists, DQInitStages, Monitors
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, DQTP!Zenon DEF DQInv

LEMMA DQBatchAppend ==
  ASSUME DQInv, NEW p \in Clients, p = Main \/ stage[Main] \notin DQInitStages,
         stage[p] \in {"initialStates", "put", "append"}, pc[p] # "idle",
         BatchAppend(p)
  PROVE  DQInv'
  <1>1. /\ EnqueueStep(p)
        /\ stage' = [stage EXCEPT ![p] = IF balance' > balance
                                         THEN IF p = Main THEN "initialStates" ELSE "put"
                                         ELSE "append"]
    BY DQTP!Zenon DEF BatchAppend
  <1>2. CASE Offer(p)
    BY <1>1, <1>2, DQL_C_Offer, DQTP!Zenon
  <1>3. CASE \/ AppendEntry(p) \/ StartOffer(p) \/ EnterWriter(p, TRUE)
             \/ FlushOld(p) \/ Advance(p, "offered", "call")
    BY <1>1, <1>3, DQG_CBA, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, DQTP!Zenon DEF EnqueueStep

LEMMA DQPutReturn ==
  ASSUME DQInv, NEW p \in Clients, p = Main \/ stage[Main] \notin DQInitStages,
         stage[p] \in {"initialStates", "put", "putReturn"},
         PutReturn(p)
  PROVE  DQInv'
  BY DQG_CPR, DQTP!Zenon

LEMMA DQMainStep ==
  ASSUME DQInv, MainStep
  PROVE  DQInv'
  <1>0. Main \in Clients BY DQConst, DQTP!SMTT("r10")
  <1>1. CASE stage[Main] = "initialStates" /\ PutStep(Main)
    <2>1. CASE pc[Main] = "idle" /\ Call(Main, "put") /\ UNCHANGED stage
      BY <1>1, <2>1, DQG_MOther, DQTP!Zenon
    <2>2. CASE /\ pc[Main] # "idle"
               /\ Main \in Workers \/ Size(queue) < Capacity + 1
               /\ BatchAppend(Main)
      BY <1>0, <1>1, <2>2, DQBatchAppend, DQTP!Zenon
    <2>3. CASE /\ Main \in Workers \/ Size(queue) = Capacity + 1
               /\ PutReturn(Main)
      BY <1>0, <1>1, <2>3, DQPutReturn, DQTP!Zenon
    <2>. QED BY <1>1, <2>1, <2>2, <2>3, DQTP!Zenon DEF PutStep
  <1>2. CASE stage[Main] = "append" /\ BatchAppend(Main)
    <2>0. DQMainInv
      BY DQTP!SMTT("r5") DEF DQInv
    <2>1. pc[Main] # "idle"
      BY <1>2, <2>0, DQTP!SMTT("r10") DEF DQMainInv, DQOfferPcs
    <2>. QED BY <1>0, <1>2, <2>1, DQBatchAppend, DQTP!Zenon
  <1>3. CASE stage[Main] = "putReturn" /\ PutReturn(Main)
    BY <1>0, <1>3, DQPutReturn, DQTP!Zenon
  <1>4. CASE /\ stage[Main] = "suspend"
             /\ SuspendBegin(Main)
             /\ stage' = [stage EXCEPT ![Main] = "suspending"]
    BY <1>4, DQG_MOther, DQTP!Zenon
  <1>5. CASE /\ stage[Main] = "suspending"
             /\ SuspendStep(Main)
             /\ stage' = [stage EXCEPT ![Main] = IF pc'[Main] # "idle" THEN @ ELSE IF finish THEN "done" ELSE "checkpoint"]
    <2>1. \E at \in {"queue", "mu", "recheck"}: SuspendFinished(Main, at)
             => SuspendFinished(Main, "queue") \/ SuspendFinished(Main, "mu")
                \/ SuspendFinished(Main, "recheck")
      BY DQTP!Zenon
    <2>2. \/ StopWorkers(Main) \/ EnterBarrier(Main) \/ WaitBarrier(Main)
          \/ WakeBarrier(Main) \/ Recheck(Main) \/ Suspended(Main)
          \/ SuspendFinished(Main, "queue") \/ SuspendFinished(Main, "mu")
          \/ SuspendFinished(Main, "recheck")
      BY <1>5, <2>1, DQTP!Zenon DEF SuspendStep
    <2>. QED BY <1>5, <2>2, DQG_MSusp, DQTP!Zenon
  <1>6. CASE /\ stage[Main] = "checkpoint"
             /\ StartCheckpoint(Main) \/ Snapshot(Main) \/ Commit(Main)
             /\ stage' = [stage EXCEPT ![Main] = IF pc'[Main] = "idle" THEN "resume" ELSE @]
    BY <1>6, DQG_MOther, DQTP!Zenon
  <1>7. CASE /\ stage[Main] = "resume"
             /\ Resume(Main)
             /\ stage' = [stage EXCEPT ![Main] = "done"]
    BY <1>7, DQG_MOther, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, DQTP!Zenon DEF MainStep

LEMMA DQWorkerGet ==
  ASSUME DQInv, NEW p \in Workers, stage[Main] \notin DQInitStages,
         stage[p] = "get",
         Call(p, "get") \/ DequeueStep(p),
         stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
  PROVE  DQInv'
  <1>1. CASE \/ Call(p, "get") \/ Remove(p, FALSE) \/ EmptyReturn(p, FALSE)
             \/ EmptyReturn(p, TRUE) \/ StartAwait(p) \/ EnterWriter(p, FALSE)
             \/ WaitWriter(p)
    BY <1>1, DQG_WGet1, DQTP!Zenon
  <1>2. CASE \/ WakeWriterCaller(p) \/ AwaitDone(p)
             \/ \E k \in {"load", "cache"}: StartTake(p, k)
             \/ EnterReader(p)
             \/ \E s \in {"cache", "file", "direct", "empty"}: Take(p, s)
             \/ Advance(p, "filled", "filledReturn")
    BY <1>2, DQG_WGet2, DQTP!Zenon
  <1>3. CASE CountLast(p)
    BY <1>3, DQL_W_CountLast, DQTP!Zenon
  <1>4. CASE AnnounceLast(p)
    BY <1>4, DQL_W_AnnounceLast, DQTP!Zenon
  <1>5. CASE WaitWorker(p)
    BY <1>5, DQL_W_WaitWorker, DQTP!Zenon
  <1>6. CASE WakeWorker(p)
    BY <1>6, DQL_W_WakeWorker, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, DQTP!Zenon DEF DequeueStep

LEMMA DQWorkerFinish ==
  ASSUME DQInv, NEW p \in Workers, stage[Main] \notin DQInitStages,
         stage[p] = "finish",
         FinishStep(p),
         stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @]
  PROVE  DQInv'
  <1>1. CASE FinishNotify(p)
    BY <1>1, DQL_W_FinishNotify, DQTP!Zenon
  <1>2. CASE \/ FinishBegin(p) \/ FinishSignal(p) \/ FinishQueue(p)
             \/ FinishWriter(p) \/ FinishReaderBegin(p) \/ FinishReader(p)
             \/ FinishCleaner(p)
    BY <1>2, DQG_WFin, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, DQTP!Zenon DEF FinishStep

LEMMA DQWorkerStep ==
  ASSUME DQInv, NEW p \in Workers, WorkerStep(p)
  PROVE  DQInv'
  <1>0. /\ stage[Main] \notin DQInitStages
        /\ p \in Clients
        /\ p = Main \/ stage[Main] \notin DQInitStages
    BY DQConst, DQTP!Zenon DEF WorkerStep, DQInitStages
  <1>1. CASE /\ stage[p] = "get"
             /\ Call(p, "get") \/ DequeueStep(p)
             /\ stage' = [stage EXCEPT ![p] = IF balance' < balance THEN "got" ELSE IF result'[p] THEN "empty" ELSE @]
    BY <1>0, <1>1, DQWorkerGet, DQTP!Zenon
  <1>2. CASE /\ stage[p] \in {"got", "empty"}
             /\ Return(p)
             /\ stage' = [stage EXCEPT ![p] = IF @ = "got" THEN "put" ELSE "finish"]
    BY <1>0, <1>2, DQG_WOther, DQTP!Zenon
  <1>3. CASE stage[p] = "put" /\ PutStep(p)
    <2>1. CASE pc[p] = "idle" /\ Call(p, "put") /\ UNCHANGED stage
      BY <1>0, <1>3, <2>1, DQG_WOther, DQTP!Zenon
    <2>2. CASE /\ pc[p] # "idle"
               /\ p \in Workers \/ Size(queue) < Capacity + 1
               /\ BatchAppend(p)
      BY <1>0, <1>3, <2>2, DQBatchAppend, DQTP!Zenon
    <2>3. CASE /\ p \in Workers \/ Size(queue) = Capacity + 1
               /\ PutReturn(p)
      BY <1>0, <1>3, <2>3, DQPutReturn, DQTP!Zenon
    <2>. QED BY <1>3, <2>1, <2>2, <2>3, DQTP!Zenon DEF PutStep
  <1>4. CASE stage[p] = "append" /\ BatchAppend(p)
    <2>0. \A pp \in Workers: DQWorkerInv(pp)
      BY DQTP!SMTT("r5") DEF DQInv
    <2>1. pc[p] # "idle"
      BY <1>4, <2>0, DQTP!SMTT("r10") DEF DQWorkerInv, DQOfferPcs
    <2>. QED BY <1>0, <1>4, <2>1, DQBatchAppend, DQTP!Zenon
  <1>5. CASE stage[p] = "putReturn" /\ PutReturn(p)
    BY <1>0, <1>5, DQPutReturn, DQTP!Zenon
  <1>6. CASE /\ stage[p] = "finish"
             /\ FinishStep(p)
             /\ stage' = [stage EXCEPT ![p] = IF pc'[p] = "idle" THEN "done" ELSE @]
    BY <1>0, <1>6, DQWorkerFinish, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, DQTP!Zenon DEF WorkerStep

LEMMA DQBackgroundStep ==
  ASSUME DQInv, NEW p \in {Writer, Reader, Cleaner}, BackgroundStep(p)
  PROVE  DQInv'
  <1>0. UNCHANGED stage
    BY DQTP!Zenon DEF BackgroundStep
  <1>1. CASE Publish
    BY <1>0, <1>1, DQL_B_Publish, DQTP!Zenon
  <1>2. CASE ~Publish
    <2>1. \/ Boot(Writer, "w") \/ BackgroundWait(Writer, "w") \/ BackgroundWake(Writer, "w")
          \/ Advance(Writer, "published", "run") \/ BackgroundExit(Writer, "w")
          \/ Boot(Reader, "r") \/ BackgroundWait(Reader, "r") \/ BackgroundWake(Reader, "r")
          \/ Prefetch \/ BackgroundExit(Reader, "r") \/ Clean \/ CleanerExit
      BY <1>2, DQTP!Zenon DEF BackgroundStep, WriterStep, ReaderStep
    <2>. QED BY <1>0, <2>1, DQG_Bg, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, DQTP!Zenon

LEMMA DQNextLemma == DQInv /\ [Next]_workloadVars => DQInv'
  <1> SUFFICES ASSUME DQInv, [Next]_workloadVars PROVE DQInv'
    BY DQTP!Zenon
  <1>1. CASE MainStep
    BY <1>1, DQMainStep, DQTP!Zenon
  <1>2. CASE \E p \in Workers: WorkerStep(p)
    BY <1>2, DQWorkerStep, DQTP!Zenon
  <1>3. CASE \E p \in {Writer, Reader, Cleaner}: BackgroundStep(p)
    BY <1>3, DQBackgroundStep, DQTP!Zenon
  <1>4. CASE \/ (\E p \in Threads: SpuriousWakeup(p)) /\ UNCHANGED stage
             \/ UNCHANGED workloadVars
    BY <1>4, DQG_Misc, DQTP!Zenon
  <1>. QED BY <1>1, <1>2, <1>3, <1>4, DQTP!Zenon DEF Next
\* END AGENT HELPERS

THEOREM DeadlockFreedom == Spec => []DeadlockFree
\* BEGIN AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
<1>1. WorkloadInit => DQInv
  BY DQInitLemma, DQTP!Zenon
<1>2. DQInv /\ [Next]_workloadVars => DQInv'
  BY DQNextLemma, DQTP!Zenon
<1>3. DQInv => DeadlockFree
  BY DQSafe, DQTP!Zenon
<1>. QED BY <1>1, <1>2, <1>3, DQTP!PTL DEF Spec
\* END AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
====
