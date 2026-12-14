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
\* END AGENT HELPERS

THEOREM DeadlockFreedom == /\ (Spec => []DeadlockFree)
    /\ (GivenInvariant => DeadlockFree)
    /\ (WorkloadInit => GivenInvariant)
    /\ ([][GivenInvariant /\ Next => GivenInvariant']_workloadVars)
\* BEGIN AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
PROOF OMITTED
\* END AGENT PROOF DiskStateQueue/DiskStateQueueProof_DeadlockFreedom.tla
====
