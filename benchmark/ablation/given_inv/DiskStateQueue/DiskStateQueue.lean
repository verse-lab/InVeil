import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetOfTSet

/-! Revised symbolic port of DiskStateQueue and its workload.
All arithmetic, including cardinality, is Int. Sets have membership,
extensional equality, insertion, and integer cardinality laws, with a concrete
joint witness tested against the generated Assumptions. No toList/cardinality
bridge or finite execution cap occurs in the symbolic specification.
The original action partition, simultaneous updates, and -1 sentinels remain. -/
veil module DiskStateQueue

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

type thread
type threadSet
instantiate ts : TLA.FinSet thread threadSet
open TLA

-- Canonical finite sets, interpreted by membership and integer cardinality.
immutable individual threadSize : Int
immutable function threadIdx : thread → Int

enum monitorT = {Mq, Mw, Mr, Mmu}

enum pcT = {PcNew, PcIdle, PcCall, PcFilledReturn, PcUnsafeEnd, PcAnnounce,
            PcAnnounced, PcWaitQ, PcOfferEnter, PcOffer, PcOfferFlushed,
            PcOffered, PcAwaitEnter, PcAwait, PcWaitW, PcFillReady,
            PcTakeEnter, PcTake, PcFilled, PcRun, PcWait, PcExit, PcExited,
            PcPublished, PcFinish, PcFinishMu, PcFinishEnd, PcFinishWriter,
            PcFinishReader, PcFinishReaderEnd, PcFinishCleaner, PcSuspend,
            PcBarrier, PcBarrierDone, PcBarrierMu, PcWaitMu, PcRecheck,
            PcCheckpoint, PcCommit}

enum opT = {OpNone, OpPut, OpGet, OpPeek, OpUnsafePut}

enum kindT = {KNone, KLoad, KCache, KLoadDone, KCacheHit, KCacheMiss,
              KFinished, KWait, KDone}

enum stageT = {SInitialStates, SGet, SGot, SEmpty, SPut, SAppend, SPutReturn,
               SFinish, SSuspend, SSuspending, SCheckpoint, SResume, SDone}

-- Selectors for the inner disjunctions of `Next` (one constructor per
-- disjunct, in source order).
enum enqT = {EAppendEntry, EStartOffer, EEnterWriter, EFlushOld, EOffer,
             EAdvanceOffered}
enum deqT = {DRemove, DEmptyReturnLive, DEmptyReturnFinished, DCountLast,
             DAnnounceLast, DWaitWorker, DWakeWorker, DStartAwait,
             DEnterWriter, DWaitWriter, DWakeWriterCaller, DAwaitDone,
             DStartTakeLoad, DStartTakeCache, DEnterReader, DTakeCache,
             DTakeFile, DTakeDirect, DTakeEmpty, DAdvanceFilled}
enum suspT = {SStopWorkers, SEnterBarrier, SWaitBarrier, SWakeBarrier,
              SRecheck, SSuspended, SFinishedQueue, SFinishedMu,
              SFinishedRecheck}
enum finT = {FBegin, FSignal, FNotify, FQueue, FWriter, FReaderBegin,
             FReader, FCleaner}
enum ckptT = {CStartCheckpoint, CSnapshot, CCommit}
enum writerStepT = {WBoot, WWait, WWake, WPublish, WAdvancePublished, WExit}
enum readerStepT = {RBoot, RWait, RWake, RPrefetch, RExit}
-- `PutStep`'s three disjuncts, with `PutReturn`'s two disjuncts unfolded.
enum putT = {PCall, PBatchAppend, PReturnNotify, PReturnReturn}
-- `PutReturn`'s two disjuncts.
enum retT = {RNotify, RReturn}

-- CONSTANTS
immutable individual spuriousWakeups : Bool
immutable individual workers : threadSet
immutable individual capacity : Int
immutable individual writerT : thread
immutable individual readerT : thread
immutable individual cleanerT : thread
immutable individual mainT : thread
-- `RestoreQueue`, a `QueueType` record; declared upstream, unused by `Spec`.
immutable individual rqEnq : Int
immutable individual rqDeq : Int
immutable individual rqLo : Int
immutable individual rqHi : Int

-- `queue`
individual qEnq : Int
individual qDeq : Int
individual qLo : Int
individual qHi : Int
individual balance : Int
individual disk : Int
individual deleted : Int
-- `writer`
individual writerFile : Int
individual writerDone : Bool
-- `reader`
individual readerFile : Int
individual readerCache : Int
individual readerCanRead : Bool
individual readerDone : Bool
-- `cleaner`
individual cleanerDone : Bool
individual cleanerLimit : Int
individual cleanerReady : Bool
individual finish : Bool
individual stop : Bool
individual counted : threadSet
function owner : monitorT → thread
relation ownerSet : monitorT → Bool
relation waiters : monitorT → thread → Bool
function pc : thread → pcT
function op : thread → opT
function kind : thread → kindT
relation result : thread → Bool
-- `snapshot`
individual snapEnq : Int
individual snapDeq : Int
individual snapLo : Int
individual snapHi : Int
individual checkpointTo : Int
-- `DiskStateQueueWorkload`'s `stage`, a function on `Clients`
function stage : thread → stageT

#gen_state
prove_on_instantiation { threadSet := Finset thread }

-- ThreadAssumption: Threads is finite (a Skolemized finite injection).
assumption [threads_finite_range] ∀ p : thread, 0 ≤ threadIdx p ∧ threadIdx p < threadSize
assumption [threads_finite_injective] ∀ p q : thread, threadIdx p = threadIdx q → p = q

-- Integer cardinality laws characterize finite membership sets directly.
assumption [set_empty_mem] ∀ p : thread, ¬ FinSet.mem p (FinSet.empty : threadSet)
assumption [set_insert_mem] ∀ p q : thread, ∀ s : threadSet,
  FinSet.mem p (FinSet.insert q s) ↔ p = q ∨ FinSet.mem p s
assumption [set_remove_mem] ∀ p q : thread, ∀ s : threadSet,
  FinSet.mem p (FinSet.remove q s) ↔ p ≠ q ∧ FinSet.mem p s
assumption [set_extensional] ∀ s t : threadSet,
  (∀ p : thread, FinSet.mem p s = FinSet.mem p t) → s = t
assumption [set_empty_card] FinSet.card (FinSet.empty : threadSet) = 0
assumption [set_insert_card] ∀ p : thread, ∀ s : threadSet,
  FinSet.card (FinSet.insert p s) = FinSet.card s + (if FinSet.mem p s then 0 else 1)
assumption [set_card_nonneg] ∀ s : threadSet, 0 ≤ FinSet.card s


-- ThreadAssumption. `IsFiniteSet(Threads)` is what makes `Cardinality`
-- meaningful; the finite injection above covers every thread.
-- `None \notin Threads \cup {...}` is the `ownerSet` encoding.
assumption [workers_in_clients]
  ∀ p, FinSet.mem p workers → p ≠ writerT ∧ p ≠ readerT ∧ p ≠ cleanerT
assumption [background_distinct]
  writerT ≠ readerT ∧ writerT ≠ cleanerT ∧ readerT ≠ cleanerT
-- CapacityAssumption: `Capacity \in Int \ {0}`.
assumption [capacity_positive] capacity ≥ 1
-- RestoreAssumption: `RestoreQueue \in QueueType /\ lo <= hi + 1`.
assumption [restore_queue_type]
  0 ≤ rqEnq ∧ rqEnq ≤ capacity ∧ 0 ≤ rqDeq ∧ rqDeq ≤ capacity ∧
  rqLo ≥ 1 ∧ rqHi ≥ 0 ∧ rqLo ≤ rqHi + 1
-- WorkloadAssumption.
assumption [main_client_not_worker]
  mainT ≠ writerT ∧ mainT ≠ readerT ∧ mainT ≠ cleanerT ∧
  ¬ FinSet.mem mainT workers
assumption [clients_are_workers_and_main]
  ∀ p, (p ≠ writerT ∧ p ≠ readerT ∧ p ≠ cleanerT) ↔
       (FinSet.mem p workers ∨ p = mainT)
assumption [workers_nonempty] ∃ p, FinSet.mem p workers

-- `p \in Clients`, `Clients == Threads \ {Writer, Reader, Cleaner}`.
ghost relation isClient (p : thread) :=
  p ≠ writerT ∧ p ≠ readerT ∧ p ≠ cleanerT

after_init {
  qEnq := (0 : Int)
  qDeq := (0 : Int)
  qLo := (1 : Int)
  qHi := (0 : Int)
  balance := (0 : Int)
  disk := (0 : Int)
  deleted := (0 : Int)
  writerFile := (-1 : Int)
  writerDone := false
  readerFile := (0 : Int)
  readerCache := (-1 : Int)
  readerCanRead := false
  readerDone := false
  cleanerDone := false
  cleanerLimit := (0 : Int)
  cleanerReady := false
  finish := false
  stop := false
  counted := FinSet.empty
  -- `owner[m] = None`: the thread beside a cleared `ownerSet` bit is `mainT`,
  -- here and wherever a monitor is released, so that a state is one TLA+ state.
  ownerSet M := false
  owner M := mainT
  waiters M P := false
  pc P := if P = writerT ∨ P = readerT then PcNew else PcIdle
  op P := OpNone
  kind P := KNone
  result P := false
  snapEnq := (0 : Int)
  snapDeq := (0 : Int)
  snapLo := (1 : Int)
  snapHi := (0 : Int)
  checkpointTo := (0 : Int)
  -- `stage` is defined on `Clients` only; elsewhere it holds a fixed value.
  stage P := if P ≠ writerT ∧ P ≠ readerT ∧ P ≠ cleanerT then
               (if P = mainT then SInitialStates else SGet)
             else SInitialStates
}

/-! ### Primitive steps of `DiskStateQueue.tla`

Each is a `procedure`; its enabling conditions are `assume`s so that a
caller whose disjunct is disabled simply has no execution (a `require`
inside a called procedure would be an assertion). -/

/-! `Size(queue)`. -/
procedure sizeQ {
  return qEnq + qDeq + capacity * (qHi - qLo + (1 : Int))
}

/-! `\E remaining \in Signals(m) : waiters'[m] = remaining`:
remove one chosen waiter, or none if `waiters[m] = {}`. -/
procedure signal (m : monitorT) {
  let w ← pick thread
  if waiters m w then
    waiters m w := false
  else
    assume (∀ x, ¬ waiters m x)
}

procedure callOp (p : thread) (operation : opT) {
  assume isClient p ∧ pc p = PcIdle ∧ ¬ ownerSet Mq
  assume operation = OpPut ∨ operation = OpGet ∨ operation = OpPeek
  owner Mq := p
  ownerSet Mq := true
  pc p := PcCall
  op p := operation
  result p := false
}

procedure returnOp (p : thread) {
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume op p = OpPut ∨ result p
  ownerSet Mq := false
  owner Mq := mainT
  pc p := PcIdle
  op p := OpNone
}

procedure appendEntry (p : thread) {
  assume qEnq < capacity
  if ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn) ∧ op p = OpPut then
    qEnq := qEnq + (1 : Int)
    balance := balance + (1 : Int)
    result p := true
  else
    assume isClient p ∧ ¬ FinSet.mem p workers ∧ pc p = PcIdle ∧ ¬ ownerSet Mq
    qEnq := qEnq + (1 : Int)
    balance := balance + (1 : Int)
    pc p := PcUnsafeEnd
}

procedure removeOp (p : thread) {
  -- `Remove(p, FALSE)`, the only instance used by `DequeueStep`.
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume op p = OpGet
  assume ¬ finish ∧ ¬ stop ∧ qDeq > 0
  qDeq := qDeq - (1 : Int)
  balance := balance - (1 : Int)
  pc p := PcCall
  result p := true
}

procedure emptyReturn (p : thread) (finished : Bool) {
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume op p = OpGet ∨ op p = OpPeek
  let sz ← sizeQ
  if finished then
    assume finish
  else
    assume ¬ finish ∧ sz = 0 ∧ FinSet.card counted + 1 ≥ FinSet.card workers
  result p := true
}

procedure countLast (p : thread) {
  -- `CanCountLast(p)`
  let sz ← sizeQ
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume FinSet.mem p workers ∧ (op p = OpGet ∨ op p = OpPeek)
  assume ¬ finish ∧ stop ∧ sz > 0 ∧ ¬ FinSet.mem p counted
  assume FinSet.card counted + 1 = FinSet.card workers
  counted := FinSet.insert p counted
  pc p := PcAnnounce
}

procedure announceLast (p : thread) {
  assume pc p = PcAnnounce ∧ ownerSet Mq ∧ owner Mq = p ∧ ¬ ownerSet Mmu
  signal Mmu
  pc p := PcAnnounced
}

procedure waitWorker (p : thread) {
  let sz ← sizeQ
  assume ownerSet Mq ∧ owner Mq = p ∧ FinSet.mem p workers
  assume pc p = PcAnnounced ∨
    (pc p = PcCall ∧ ¬ finish ∧ (stop ∨ sz = 0) ∧
     FinSet.card counted + 1 < FinSet.card workers)
  ownerSet Mq := false
  owner Mq := mainT
  waiters Mq p := true
  counted := FinSet.insert p counted
  pc p := PcWaitQ
}

procedure wakeWorker (p : thread) {
  assume pc p = PcWaitQ ∧ ¬ ownerSet Mq ∧ ¬ waiters Mq p
  owner Mq := p
  ownerSet Mq := true
  waiters Mq p := false
  counted := FinSet.remove p counted
  pc p := PcCall
}

procedure notifyWorkers (p : thread) {
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume op p = OpPut ∧ (∃ t, FinSet.mem t counted) ∧ ¬ stop
  waiters Mq P := false
}

procedure startOffer (p : thread) {
  assume qEnq = capacity
  assume (ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn) ∧ op p = OpPut) ∨
         (isClient p ∧ ¬ FinSet.mem p workers ∧ pc p = PcIdle ∧ ¬ ownerSet Mq)
  let ownsQ := (if ownerSet Mq ∧ owner Mq = p then true else false)
  pc p := PcOfferEnter
  op p := if ownsQ then OpPut else OpUnsafePut
}

procedure enterWriter (p : thread) (offer : Bool) {
  assume pc p = (if offer then PcOfferEnter else PcAwaitEnter)
  assume ¬ ownerSet Mw
  owner Mw := p
  ownerSet Mw := true
  pc p := if offer then PcOffer else PcAwait
}

procedure flushOld (p : thread) {
  assume ownerSet Mw ∧ owner Mw = p ∧ pc p = PcOffer ∧ writerFile = disk
  disk := disk + (1 : Int)
  pc p := PcOfferFlushed
}

procedure offerOp (p : thread) {
  assume ownerSet Mw ∧ owner Mw = p ∧ (pc p = PcOffer ∨ pc p = PcOfferFlushed)
  assume writerFile = -1 ∨ pc p = PcOfferFlushed
  signal Mw
  writerFile := qHi
  qHi := qHi + (1 : Int)
  qEnq := (0 : Int)
  ownerSet Mw := false
  owner Mw := mainT
  pc p := PcOffered
}

procedure startAwait (p : thread) {
  let sz ← sizeQ
  assume ownerSet Mq ∧ owner Mq = p ∧ (pc p = PcCall ∨ pc p = PcFilledReturn)
  assume (op p = OpGet ∨ op p = OpPeek) ∧ qDeq = 0
  assume ¬ finish ∧ ¬ stop ∧ sz > 0 ∧ qLo + 1 ≥ qHi
  pc p := PcAwaitEnter
}

procedure waitWriter (p : thread) {
  assume ownerSet Mw ∧ owner Mw = p ∧ pc p = PcAwait ∧ writerFile ≠ -1
  ownerSet Mw := false
  owner Mw := mainT
  waiters Mw p := true
  pc p := PcWaitW
}

procedure wakeWriterCaller (p : thread) {
  assume pc p = PcWaitW ∧ ¬ ownerSet Mw ∧ ¬ waiters Mw p
  owner Mw := p
  ownerSet Mw := true
  waiters Mw p := false
  pc p := PcAwait
}

procedure awaitDone (p : thread) {
  assume ownerSet Mw ∧ owner Mw = p ∧ pc p = PcAwait ∧ writerFile = -1
  ownerSet Mw := false
  owner Mw := mainT
  pc p := PcFillReady
}

/-! `StartTake(p, sourceKind)`, `sourceKind \in {"load", "cache"}`. -/
procedure startTake (p : thread) (sourceKind : kindT) {
  let sz ← sizeQ
  assume ownerSet Mq ∧ owner Mq = p ∧ (op p = OpGet ∨ op p = OpPeek) ∧ qDeq = 0
  assume ¬ finish ∧ ¬ stop ∧ sz > 0
  if sourceKind = KLoad then
    assume qLo + 1 ≤ qHi
    assume pc p = PcFillReady ∨ (pc p = PcCall ∧ qLo + 1 < qHi)
  else
    assume pc p = PcFillReady ∧ qLo + 1 > qHi
  pc p := PcTakeEnter
  kind p := sourceKind
}

procedure enterReader (p : thread) {
  assume pc p = PcTakeEnter ∧ ¬ ownerSet Mr
  owner Mr := p
  ownerSet Mr := true
  pc p := PcTake
}

/-! `Take(p, source)`. `src` is `0 = "cache"`, `1 = "file"`, `2 = "direct"`,
`3 = "empty"`; the four values are the four `CASE` arms. -/
procedure takeOp (p : thread) (src : Int) {
  assume ownerSet Mr ∧ owner Mr = p ∧ pc p = PcTake
  if src = 0 then
    assume readerCache ≠ -1
  else if src = 1 then
    assume readerCache = -1 ∧ readerFile ≠ -1 ∧ (kind p = KLoad ∨ readerCanRead) ∧
      deleted ≤ readerFile ∧ readerFile ≤ disk - 1
  else if src = 2 then
    assume kind p = KLoad ∧ readerCache = -1 ∧ readerFile = -1 ∧
      deleted ≤ qLo ∧ qLo ≤ disk - 1
  else
    assume kind p = KCache ∧ readerCache = -1 ∧ (readerFile = -1 ∨ ¬ readerCanRead)
  let full := (if src ≠ 3 then true else false)
  let exchange := (if src = 0 ∨ src = 1 then true else false)
  let oldEnq := qEnq
  let oldLo := qLo
  let isLoad := (if kind p = KLoad then true else false)
  qDeq := if full then capacity else oldEnq
  qEnq := if full then oldEnq else (0 : Int)
  qLo := oldLo + (if full then (1 : Int) else (0 : Int))
  if exchange then
    readerCache := (-1 : Int)
    readerFile := oldLo
    readerCanRead := isLoad
  if exchange ∧ isLoad then
    waiters Mr P := false
  ownerSet Mr := false
  owner Mr := mainT
  pc p := PcFilled
  kind p := if isLoad then KLoadDone else if full then KCacheHit else KCacheMiss
}

procedure boot (p : thread) (m : monitorT) {
  assume pc p = PcNew ∧ ¬ ownerSet m
  pc p := PcRun
  owner m := p
  ownerSet m := true
}

procedure backgroundWait (p : thread) (m : monitorT) {
  assume ownerSet m ∧ owner m = p ∧ pc p = PcRun
  if p = writerT then
    assume writerFile = -1 ∧ ¬ writerDone
  else
    assume readerFile = -1 ∨ readerCache ≠ -1 ∨ ¬ readerCanRead
  ownerSet m := false
  owner m := mainT
  waiters m p := true
  pc p := PcWait
}

procedure backgroundWake (p : thread) (m : monitorT) {
  assume pc p = PcWait ∧ ¬ ownerSet m ∧ ¬ waiters m p
  owner m := p
  ownerSet m := true
  waiters m p := false
  pc p := if p = readerT ∧ readerDone then PcExit else PcRun
}

procedure publish {
  assume ownerSet Mw ∧ owner Mw = writerT ∧ pc writerT = PcRun ∧ writerFile = disk
  assume ¬ ownerSet Mr
  signal Mw
  disk := disk + (1 : Int)
  writerFile := (-1 : Int)
  readerCanRead := true
  waiters Mr P := false
  pc writerT := PcPublished
}

procedure prefetch {
  assume ownerSet Mr ∧ owner Mr = readerT ∧ pc readerT = PcRun
  assume readerCache = -1 ∧ readerCanRead ∧ deleted ≤ readerFile ∧ readerFile ≤ disk - 1
  readerCache := readerFile
  readerFile := (-1 : Int)
}

procedure backgroundExit (p : thread) (m : monitorT) {
  assume ownerSet m ∧ owner m = p
  if p = writerT then
    assume pc p = PcRun ∧ writerDone ∧ writerFile = -1
  else
    assume pc p = PcExit ∧ readerDone
  ownerSet m := false
  owner m := mainT
  pc p := PcExited
}

procedure clean {
  assume ¬ cleanerDone ∧ cleanerReady
  assume cleanerLimit ≤ qLo - 1
  deleted := cleanerLimit
  cleanerReady := false
}

procedure cleanerExit {
  assume cleanerDone ∧ pc cleanerT ≠ PcExited
  pc cleanerT := PcExited
}

procedure finishBegin (p : thread) {
  assume isClient p ∧ pc p = PcIdle ∧ ¬ ownerSet Mq
  owner Mq := p
  ownerSet Mq := true
  pc p := PcFinish
}

procedure finishSignal (p : thread) {
  assume pc p = PcFinish ∧ ownerSet Mq ∧ owner Mq = p
  finish := true
  waiters Mq P := false
  pc p := PcFinishMu
}

procedure finishNotify (p : thread) {
  assume pc p = PcFinishMu ∧ ownerSet Mq ∧ owner Mq = p ∧ ¬ ownerSet Mmu
  signal Mmu
  pc p := PcFinishEnd
}

procedure finishQueue (p : thread) {
  assume pc p = PcFinishEnd ∧ ownerSet Mq ∧ owner Mq = p
  ownerSet Mq := false
  owner Mq := mainT
  pc p := PcFinishWriter
}

procedure finishWriter (p : thread) {
  assume pc p = PcFinishWriter ∧ ¬ ownerSet Mw
  writerDone := true
  waiters Mw P := false
  pc p := PcFinishReader
}

procedure finishReaderBegin (p : thread) {
  assume pc p = PcFinishReader ∧ ¬ ownerSet Mr
  readerDone := true
  owner Mr := p
  ownerSet Mr := true
  pc p := PcFinishReaderEnd
}

procedure finishReader (p : thread) {
  assume pc p = PcFinishReaderEnd ∧ ownerSet Mr ∧ owner Mr = p
  waiters Mr P := false
  ownerSet Mr := false
  owner Mr := mainT
  pc p := PcFinishCleaner
}

procedure finishCleaner (p : thread) {
  assume pc p = PcFinishCleaner
  cleanerDone := true
  pc p := PcIdle
}

procedure suspendBegin (p : thread) {
  assume isClient p ∧ pc p = PcIdle ∧ ¬ ownerSet Mq
  owner Mq := p
  ownerSet Mq := true
  pc p := PcSuspend
}

procedure stopWorkers (p : thread) {
  assume pc p = PcSuspend ∧ ownerSet Mq ∧ owner Mq = p ∧ ¬ finish
  -- `NeedWorkers` reads the unprimed `counted`, which this step leaves alone.
  let needWorkers := (if FinSet.card counted < FinSet.card workers then true else false)
  stop := true
  ownerSet Mq := false
  owner Mq := mainT
  pc p := if needWorkers then PcBarrier else PcBarrierDone
}

procedure enterBarrier (p : thread) {
  assume pc p = PcBarrier ∧ ¬ ownerSet Mmu
  let needWorkers := (if FinSet.card counted < FinSet.card workers then true else false)
  owner Mmu := p
  ownerSet Mmu := true
  pc p := PcBarrierMu
  kind p := if finish then KFinished else if needWorkers then KWait else KDone
}

procedure waitBarrier (p : thread) {
  assume pc p = PcBarrierMu ∧ ownerSet Mmu ∧ owner Mmu = p ∧ kind p ≠ KFinished
  assume kind p = KWait ∨ FinSet.card counted < FinSet.card workers ∨
    (∃ w, FinSet.mem w workers ∧ pc w = PcAnnounce)
  ownerSet Mmu := false
  owner Mmu := mainT
  waiters Mmu p := true
  pc p := PcWaitMu
}

procedure wakeBarrier (p : thread) {
  assume pc p = PcWaitMu ∧ ¬ ownerSet Mmu ∧ ¬ waiters Mmu p
  waiters Mmu p := false
  pc p := PcRecheck
}

procedure recheck (p : thread) {
  assume pc p = PcRecheck ∧ ¬ ownerSet Mq ∧ ¬ finish
  let needWorkers := (if FinSet.card counted < FinSet.card workers then true else false)
  pc p := if needWorkers then PcBarrier else PcBarrierDone
}

procedure suspended (p : thread) {
  let sz ← sizeQ
  -- `\E w \in Workers : CanCountLast(w)`, with `CanCountLast` unfolded.
  assume pc p = PcBarrierDone ∨
    (pc p = PcBarrierMu ∧ ownerSet Mmu ∧ owner Mmu = p ∧ kind p ≠ KFinished ∧
      (kind p = KDone ∨ ¬ (FinSet.card counted < FinSet.card workers) ∨
        (∃ w, FinSet.mem w workers ∧
          ownerSet Mq ∧ owner Mq = w ∧ (pc w = PcCall ∨ pc w = PcFilledReturn) ∧
          FinSet.mem w workers ∧ (op w = OpGet ∨ op w = OpPeek) ∧
          ¬ finish ∧ stop ∧ sz > 0 ∧ ¬ FinSet.mem w counted ∧
          FinSet.card counted + 1 = FinSet.card workers)))
  if ownerSet Mmu ∧ owner Mmu = p then
    ownerSet Mmu := false
    owner Mmu := mainT
  pc p := PcIdle
}

/-! `SuspendFinished(p, at)`; `at` is `0 = "queue"`, `1 = "mu"`,
`2 = "recheck"`. -/
procedure suspendFinished (p : thread) (atv : Int) {
  assume finish
  if atv = 0 then
    assume pc p = PcSuspend ∧ ownerSet Mq ∧ owner Mq = p
  else if atv = 1 then
    assume pc p = PcBarrierMu ∧ ownerSet Mmu ∧ owner Mmu = p
  else
    assume pc p = PcRecheck ∧ ¬ ownerSet Mq
  if ownerSet Mq ∧ owner Mq = p then
    ownerSet Mq := false
    owner Mq := mainT
  if ownerSet Mmu ∧ owner Mmu = p then
    ownerSet Mmu := false
    owner Mmu := mainT
  pc p := PcIdle
}

procedure resume (p : thread) {
  assume isClient p ∧ (pc p = PcIdle ∨ pc p = PcCommit) ∧ ¬ ownerSet Mq
  stop := false
  waiters Mq P := false
}

procedure startCheckpoint (p : thread) {
  assume isClient p ∧ pc p = PcIdle ∧ ¬ ownerSet Mq
  assume stop ∨ finish
  cleanerDone := true
  pc p := PcCheckpoint
}

procedure snapshotOp (p : thread) {
  assume pc p = PcCheckpoint
  snapEnq := qEnq
  snapDeq := qDeq
  snapLo := qLo
  snapHi := qHi
  checkpointTo := qLo - (1 : Int)
  pc p := PcCommit
}

procedure commitOp (p : thread) {
  assume pc p = PcCommit
  deleted := checkpointTo
  pc p := PcIdle
}

procedure advance (p : thread) (fromPc toPc : pcT) {
  assume pc p = fromPc
  pc p := toPc
}

/-! ### Composite steps -/

procedure enqueueStep (p : thread) (e : enqT) {
  if e = EAppendEntry then appendEntry p
  else if e = EStartOffer then startOffer p
  else if e = EEnterWriter then enterWriter p true
  else if e = EFlushOld then flushOld p
  else if e = EOffer then offerOp p
  else advance p PcOffered PcCall
}

procedure dequeueStep (p : thread) (d : deqT) {
  if d = DRemove then removeOp p
  else if d = DEmptyReturnLive then emptyReturn p false
  else if d = DEmptyReturnFinished then emptyReturn p true
  else if d = DCountLast then countLast p
  else if d = DAnnounceLast then announceLast p
  else if d = DWaitWorker then waitWorker p
  else if d = DWakeWorker then wakeWorker p
  else if d = DStartAwait then startAwait p
  else if d = DEnterWriter then enterWriter p false
  else if d = DWaitWriter then waitWriter p
  else if d = DWakeWriterCaller then wakeWriterCaller p
  else if d = DAwaitDone then awaitDone p
  else if d = DStartTakeLoad then startTake p KLoad
  else if d = DStartTakeCache then startTake p KCache
  else if d = DEnterReader then enterReader p
  else if d = DTakeCache then takeOp p 0
  else if d = DTakeFile then takeOp p 1
  else if d = DTakeDirect then takeOp p 2
  else if d = DTakeEmpty then takeOp p 3
  else advance p PcFilled PcFilledReturn
}

procedure suspendStep (p : thread) (s : suspT) {
  if s = SStopWorkers then stopWorkers p
  else if s = SEnterBarrier then enterBarrier p
  else if s = SWaitBarrier then waitBarrier p
  else if s = SWakeBarrier then wakeBarrier p
  else if s = SRecheck then recheck p
  else if s = SSuspended then suspended p
  else if s = SFinishedQueue then suspendFinished p 0
  else if s = SFinishedMu then suspendFinished p 1
  else suspendFinished p 2
}

procedure finishStep (p : thread) (f : finT) {
  if f = FBegin then finishBegin p
  else if f = FSignal then finishSignal p
  else if f = FNotify then finishNotify p
  else if f = FQueue then finishQueue p
  else if f = FWriter then finishWriter p
  else if f = FReaderBegin then finishReaderBegin p
  else if f = FReader then finishReader p
  else finishCleaner p
}

/-! `BatchAppend(p)`: `EnqueueStep(p)` and the `stage` update, which compares
`balance'` with `balance`. -/
procedure batchAppend (p : thread) (e : enqT) {
  let oldBalance := balance
  enqueueStep p e
  stage p := if balance > oldBalance then
               (if p = mainT then SInitialStates else SPut)
             else SAppend
}

/-! `PutReturn(p)`. -/
procedure putReturn (p : thread) (r : retT) {
  if r = RNotify then
    assume ¬ stop ∧ (∃ t, waiters Mq t)
    notifyWorkers p
    stage p := SPutReturn
  else
    assume stop ∨ (∀ t, ¬ waiters Mq t)
    returnOp p
    stage p := if p = mainT then SSuspend else SFinish
}

/-! `PutStep(p)`. -/
procedure putStep (p : thread) (c : putT) (e : enqT) {
  let sz ← sizeQ
  if c = PCall then
    assume pc p = PcIdle
    callOp p OpPut
  else if c = PBatchAppend then
    assume pc p ≠ PcIdle
    assume FinSet.mem p workers ∨ sz < capacity + 1
    batchAppend p e
  else if c = PReturnNotify then
    assume FinSet.mem p workers ∨ sz = capacity + 1
    putReturn p RNotify
  else
    assume FinSet.mem p workers ∨ sz = capacity + 1
    putReturn p RReturn
}

/-! ### `Next` of `DiskStateQueueWorkload.tla` -/

-- MainStep, `stage[Main] = "initialStates" /\ PutStep(Main)`.
action MainInitialStates (c : putT) (e : enqT) {
  require stage mainT = SInitialStates
  putStep mainT c e
}

-- MainStep, `stage[Main] = "append" /\ BatchAppend(Main)`.
action MainAppend (e : enqT) {
  require stage mainT = SAppend
  batchAppend mainT e
}

-- MainStep, `stage[Main] = "putReturn" /\ PutReturn(Main)`.
action MainPutReturn (r : retT) {
  require stage mainT = SPutReturn
  putReturn mainT r
}

action MainSuspend {
  require stage mainT = SSuspend
  suspendBegin mainT
  stage mainT := SSuspending
}

action MainSuspending (s : suspT) {
  require stage mainT = SSuspending
  let oldFinish := finish
  suspendStep mainT s
  stage mainT := if pc mainT ≠ PcIdle then stage mainT
                 else if oldFinish then SDone else SCheckpoint
}

action MainCheckpoint (k : ckptT) {
  require stage mainT = SCheckpoint
  if k = CStartCheckpoint then startCheckpoint mainT
  else if k = CSnapshot then snapshotOp mainT
  else commitOp mainT
  stage mainT := if pc mainT = PcIdle then SResume else stage mainT
}

action MainResume {
  require stage mainT = SResume
  resume mainT
  stage mainT := SDone
}

-- WorkerStep(p), `stage[p] = "get"`, first operand `Call(p, "get")`.
action WorkerGetCall (p : thread) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SGet
  let oldBalance := balance
  callOp p OpGet
  stage p := if balance < oldBalance then SGot
             else if result p then SEmpty else stage p
}

-- WorkerStep(p), `stage[p] = "get"`, second operand `DequeueStep(p)`.
action WorkerGetDequeue (p : thread) (d : deqT) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SGet
  let oldBalance := balance
  dequeueStep p d
  stage p := if balance < oldBalance then SGot
             else if result p then SEmpty else stage p
}

action WorkerReturn (p : thread) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SGot ∨ stage p = SEmpty
  returnOp p
  stage p := if stage p = SGot then SPut else SFinish
}

action WorkerPut (p : thread) (c : putT) (e : enqT) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SPut
  putStep p c e
}

action WorkerAppend (p : thread) (e : enqT) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SAppend
  batchAppend p e
}

action WorkerPutReturn (p : thread) (r : retT) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SPutReturn
  putReturn p r
}

action WorkerFinish (p : thread) (f : finT) {
  require FinSet.mem p workers
  require stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn
  require stage p = SFinish
  finishStep p f
  stage p := if pc p = PcIdle then SDone else stage p
}

-- BackgroundStep(Writer).
action WriterStep (w : writerStepT) {
  if w = WBoot then boot writerT Mw
  else if w = WWait then backgroundWait writerT Mw
  else if w = WWake then backgroundWake writerT Mw
  else if w = WPublish then publish
  else if w = WAdvancePublished then advance writerT PcPublished PcRun
  else backgroundExit writerT Mw
}

-- BackgroundStep(Reader).
action ReaderStep (r : readerStepT) {
  if r = RBoot then boot readerT Mr
  else if r = RWait then backgroundWait readerT Mr
  else if r = RWake then backgroundWake readerT Mr
  else if r = RPrefetch then prefetch
  else backgroundExit readerT Mr
}

-- BackgroundStep(Cleaner), `Clean \/ CleanerExit`.
action CleanerClean {
  clean
}

action CleanerExit {
  cleanerExit
}

-- `\E p \in Threads : SpuriousWakeup(p)`, first disjunct.
action SpuriousWakeupMonitor (p : thread) (m : monitorT) {
  require spuriousWakeups
  require waiters m p
  waiters m p := false
}

-- `\E p \in Threads : SpuriousWakeup(p)`, second disjunct.
action SpuriousWakeupCleaner (p : thread) {
  require spuriousWakeups
  require p = cleanerT ∧ ¬ cleanerDone ∧ ¬ cleanerReady
  cleanerReady := true
}

/-! ### The property -/

-- `RequiredMonitor(p, m)`.
ghost relation requiredMonitor (p : thread) (m : monitorT) :=
  (m = Mq ∧ isClient p ∧ (pc p = PcIdle ∨ pc p = PcWaitQ ∨ pc p = PcRecheck)) ∨
  (m = Mw ∧ (pc p = PcOfferEnter ∨ pc p = PcAwaitEnter ∨ pc p = PcWaitW ∨
             pc p = PcFinishWriter)) ∨
  (m = Mr ∧ (pc p = PcTakeEnter ∨ pc p = PcFinishReader)) ∨
  (m = Mmu ∧ (pc p = PcAnnounce ∨ pc p = PcFinishMu ∨ pc p = PcBarrier ∨
              pc p = PcWaitMu)) ∨
  (m = Mw ∧ p = writerT ∧ (pc p = PcNew ∨ pc p = PcWait)) ∨
  (m = Mr ∧ p = readerT ∧ (pc p = PcNew ∨ pc p = PcWait)) ∨
  (m = Mr ∧ p = writerT ∧ pc p = PcRun ∧ writerFile ≠ -1)

-- `p \in Blocked`; `CanAcquire(p, m) == owner[m] \in {None, p}`.
ghost relation blocked (p : thread) :=
  (∃ m, waiters m p) ∨
  (∃ m, requiredMonitor p m ∧ ¬ (¬ ownerSet m ∨ owner m = p)) ∨
  (p = cleanerT ∧ ¬ cleanerDone ∧ ¬ cleanerReady)

-- `p \in ActiveThreads`.
ghost relation activeThread (p : thread) :=
  pc p ≠ PcExited ∧
  (isClient p → stage p ≠ SDone) ∧
  (FinSet.mem p workers →
    stage mainT ≠ SInitialStates ∧ stage mainT ≠ SAppend ∧ stage mainT ≠ SPutReturn)

-- `Terminated`.
ghost relation terminated :=
  (∀ p, isClient p → stage p = SDone) ∧ pc writerT = PcExited

-- `DeadlockFree == Terminated \/ ActiveThreads \ Blocked # {}`.
safety [DeadlockFree]
  terminated ∨ ∃ p, activeThread p ∧ ¬ blocked p

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DiskStateQueue
