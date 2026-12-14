import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetOfTSet
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilChain
import ShrinkVCPremises

/-! Revised symbolic port of DiskStateQueue and its workload.
All arithmetic, including cardinality, is Int. Sets have membership,
extensional equality, insertion, and integer cardinality laws, with a concrete
joint witness tested against the generated Assumptions. No toList/cardinality
bridge or finite execution cap occurs in the symbolic specification.
The original action partition, simultaneous updates, and -1 sentinels remain. -/
veil module DiskStateQueue

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

invariant [DQTypeOK_owner]
  ∀ m : monitorT, ¬ ownerSet m → owner m = mainT

invariant [DQTypeOK_stage]
  ∀ p : thread, ¬ isClient p → stage p = SInitialStates

invariant [DQTypeOK_counted]
  ∀ p : thread, FinSet.mem p counted → FinSet.mem p workers

invariant [DQOwner_q_type]
  ownerSet Mq → isClient (owner Mq)

invariant [DQOwner_q]
  ∀ p : thread, isClient p → ((ownerSet Mq ∧ owner Mq = p) ↔ (pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled ∨ pc p = PcFinish ∨ pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcSuspend))

invariant [DQOwner_w_type]
  ownerSet Mw → isClient (owner Mw) ∨ owner Mw = writerT

invariant [DQOwner_w]
  ∀ p : thread, isClient p → ((ownerSet Mw ∧ owner Mw = p) ↔ (pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcAwait))

invariant [DQOwner_w_writer]
  (ownerSet Mw ∧ owner Mw = writerT) ↔ (pc writerT = PcRun ∨ pc writerT = PcPublished)

invariant [DQOwner_r_type]
  ownerSet Mr → isClient (owner Mr) ∨ owner Mr = readerT

invariant [DQOwner_r]
  ∀ p : thread, isClient p → ((ownerSet Mr ∧ owner Mr = p) ↔ (pc p = PcTake ∨ pc p = PcFinishReaderEnd))

invariant [DQOwner_r_reader]
  (ownerSet Mr ∧ owner Mr = readerT) ↔ (pc readerT = PcRun ∨ pc readerT = PcExit)

invariant [DQOwner_mu_type]
  ownerSet Mmu → isClient (owner Mmu)

invariant [DQOwner_mu]
  ∀ p : thread, isClient p → ((ownerSet Mmu ∧ owner Mmu = p) ↔ pc p = PcBarrierMu)

invariant [DQBg_writer]
  (pc writerT = PcNew ∨ pc writerT = PcRun ∨ pc writerT = PcWait ∨ pc writerT = PcPublished ∨ pc writerT = PcExited)

invariant [DQBg_reader]
  (pc readerT = PcNew ∨ pc readerT = PcRun ∨ pc readerT = PcWait ∨ pc readerT = PcExit ∨ pc readerT = PcExited)

invariant [DQBg_cleaner]
  (pc cleanerT = PcIdle ∨ pc cleanerT = PcExited)

invariant [DQMain_stage]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn ∨ stage mainT = SSuspend ∨ stage mainT = SSuspending ∨ stage mainT = SCheckpoint ∨ stage mainT = SResume ∨ stage mainT = SDone)

-- DQMain_initialStates, split: each clause below is one conjunct of the source clause.
invariant [DQMain_initialStates_pc]
  stage mainT = SInitialStates → (pc mainT = PcIdle ∨ pc mainT = PcCall)

invariant [DQMain_initialStates_op]
  stage mainT = SInitialStates → pc mainT = PcCall → op mainT = OpPut

-- DQMain_append, split: each clause below is one conjunct of the source clause.
invariant [DQMain_append_pc]
  stage mainT = SAppend → (pc mainT = PcOfferEnter ∨ pc mainT = PcOffer ∨ pc mainT = PcOfferFlushed ∨ pc mainT = PcOffered ∨ pc mainT = PcCall)

invariant [DQMain_append_op]
  stage mainT = SAppend → op mainT = OpPut

-- DQMain_putReturn, split: each clause below is one conjunct of the source clause.
invariant [DQMain_putReturn_pc]
  stage mainT = SPutReturn → pc mainT = PcCall

invariant [DQMain_putReturn_op]
  stage mainT = SPutReturn → op mainT = OpPut

invariant [DQMain_suspend]
  stage mainT = SSuspend → pc mainT = PcIdle

invariant [DQMain_suspending]
  stage mainT = SSuspending → (pc mainT = PcSuspend ∨ pc mainT = PcBarrier ∨ pc mainT = PcBarrierMu ∨ pc mainT = PcWaitMu ∨ pc mainT = PcRecheck ∨ pc mainT = PcBarrierDone)

invariant [DQMain_checkpoint]
  stage mainT = SCheckpoint → (pc mainT = PcIdle ∨ pc mainT = PcCheckpoint ∨ pc mainT = PcCommit)

invariant [DQMain_resume]
  stage mainT = SResume → pc mainT = PcIdle

invariant [DQMain_done]
  stage mainT = SDone → pc mainT = PcIdle

invariant [DQWorker_stage]
  ∀ p : thread, FinSet.mem p workers → (stage p = SGet ∨ stage p = SGot ∨ stage p = SEmpty ∨ stage p = SPut ∨ stage p = SAppend ∨ stage p = SPutReturn ∨ stage p = SFinish ∨ stage p = SDone)

-- DQWorker_get, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_get_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → (pc p = PcIdle ∨ pc p = PcCall ∨ pc p = PcFilledReturn ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced ∨ pc p = PcWaitQ ∨ pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW ∨ pc p = PcFillReady ∨ pc p = PcTakeEnter ∨ pc p = PcTake ∨ pc p = PcFilled)

invariant [DQWorker_get_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → pc p ≠ PcIdle → op p = OpGet

invariant [DQWorker_get_result]
  ∀ p : thread, FinSet.mem p workers → stage p = SGet → ¬ result p

-- DQWorker_got, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_got_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SGot → pc p = PcCall

invariant [DQWorker_got_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SGot → op p = OpGet

-- DQWorker_empty, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_empty_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SEmpty → (pc p = PcCall ∨ pc p = PcFilledReturn)

invariant [DQWorker_empty_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SEmpty → op p = OpGet

-- DQWorker_put, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_put_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SPut → (pc p = PcIdle ∨ pc p = PcCall)

invariant [DQWorker_put_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SPut → pc p = PcCall → op p = OpPut

-- DQWorker_append, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_append_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SAppend → (pc p = PcOfferEnter ∨ pc p = PcOffer ∨ pc p = PcOfferFlushed ∨ pc p = PcOffered ∨ pc p = PcCall)

invariant [DQWorker_append_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SAppend → op p = OpPut

-- DQWorker_putReturn, split: each clause below is one conjunct of the source clause.
invariant [DQWorker_putReturn_pc]
  ∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → pc p = PcCall

invariant [DQWorker_putReturn_op]
  ∀ p : thread, FinSet.mem p workers → stage p = SPutReturn → op p = OpPut

invariant [DQWorker_finish]
  ∀ p : thread, FinSet.mem p workers → stage p = SFinish → (pc p = PcIdle ∨ pc p = PcFinish ∨ pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcFinishWriter ∨ pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner)

invariant [DQWorker_done]
  ∀ p : thread, FinSet.mem p workers → stage p = SDone → pc p = PcIdle

-- DQWaiters_q, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_q_worker]
  ∀ p : thread, waiters Mq p → FinSet.mem p workers

invariant [DQWaiters_q_pc]
  ∀ p : thread, waiters Mq p → pc p = PcWaitQ

invariant [DQWaiters_w]
  ∀ p : thread, waiters Mw p →
    (p = writerT ∧ pc writerT = PcWait ∧ writerFile = -1 ∧ ¬ writerDone) ∨
    (isClient p ∧ pc p = PcWaitW ∧ writerFile ≠ -1)

-- DQWaiters_r, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_r_reader]
  ∀ p : thread, waiters Mr p → p = readerT

invariant [DQWaiters_r_pc]
  ∀ p : thread, waiters Mr p → pc readerT = PcWait

-- DQWaiters_mu, split: each clause below is one conjunct of the source clause.
invariant [DQWaiters_mu_main]
  ∀ p : thread, waiters Mmu p → p = mainT

invariant [DQWaiters_mu_pc]
  ∀ p : thread, waiters Mmu p → pc mainT = PcWaitMu

invariant [DQWaiters_counted]
  ∀ p : thread, FinSet.mem p workers → (FinSet.mem p counted ↔ (pc p = PcWaitQ ∨ pc p = PcAnnounce ∨ pc p = PcAnnounced))

invariant [DQProto_finish_q]
  finish → ∀ p : thread, ¬ waiters Mq p

invariant [DQProto_stop_free]
  ¬ stop → ∃ w : thread, FinSet.mem w workers ∧ ¬ waiters Mq w

-- DQProto_announce, split: each clause below is one conjunct of the source clause.
invariant [DQProto_announce_stop]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → stop

invariant [DQProto_announce_finish]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → ¬ finish

invariant [DQProto_announce_counted]
  ∀ w : thread, FinSet.mem w workers → (pc w = PcAnnounce ∨ pc w = PcAnnounced) → counted = workers

-- DQProto_mu_waiter, split: each clause below is one conjunct of the source clause.
invariant [DQProto_mu_waiter_live]
  waiters Mmu mainT → ¬ finish → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))

invariant [DQProto_mu_waiter_finished]
  waiters Mmu mainT → finish → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu)

-- DQProto_barrierMu, split: each clause below is one conjunct of the source clause.
invariant [DQProto_barrierMu_kind]
  pc mainT = PcBarrierMu → (kind mainT = KFinished ∨ kind mainT = KWait ∨ kind mainT = KDone)

invariant [DQProto_barrierMu_finished]
  pc mainT = PcBarrierMu → kind mainT = KFinished → finish

invariant [DQProto_barrierMu_wait]
  pc mainT = PcBarrierMu → (kind mainT = KWait ∧ ¬ finish) → (FinSet.card counted < FinSet.card workers ∨ (∃ w : thread, FinSet.mem w workers ∧ pc w = PcAnnounce))

invariant [DQProto_barrierMu_finishMu]
  pc mainT = PcBarrierMu → (kind mainT ≠ KFinished ∧ finish) → (∃ w : thread, FinSet.mem w workers ∧ pc w = PcFinishMu)

invariant [DQProto_main_done]
  stage mainT = SDone → ¬ stop ∨ finish

-- DQProto_worker_done, split: each clause below is one conjunct of the source clause.
invariant [DQProto_worker_done_finish]
  ∀ w : thread, FinSet.mem w workers → stage w = SDone → finish

invariant [DQProto_worker_done_writer]
  ∀ w : thread, FinSet.mem w workers → stage w = SDone → writerDone

invariant [DQProto_await]
  ∀ p : thread, isClient p → (pc p = PcAwaitEnter ∨ pc p = PcAwait ∨ pc p = PcWaitW) → ¬ finish

invariant [DQProto_writer_exited]
  pc writerT = PcExited → writerDone

invariant [DQProto_writer_done]
  writerDone → finish

invariant [DQProto_finishing]
  ∀ p : thread, isClient p → (pc p = PcFinishMu ∨ pc p = PcFinishEnd ∨ pc p = PcFinishWriter ∨ pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner) → finish

invariant [DQProto_finishing_writer]
  ∀ p : thread, isClient p → (pc p = PcFinishReader ∨ pc p = PcFinishReaderEnd ∨ pc p = PcFinishCleaner) → writerDone

-- DQProto_init_workers, split: each clause below is one conjunct of the source clause.
invariant [DQProto_init_workers_stage]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → stage w = SGet

invariant [DQProto_init_workers_pc]
  (stage mainT = SInitialStates ∨ stage mainT = SAppend ∨ stage mainT = SPutReturn) → ∀ w : thread, FinSet.mem w workers → pc w = PcIdle

-- DeadlockFree in one state: the Mq holder (a client at a holding pc) is active; if it is
-- blocked, the monitor it needs (Mmu, Mw, Mr) is held by main at PcBarrierMu, the writer or a
-- client at PcOffer/PcAwait/PcFinishReaderEnd, or the reader, and the writer needs only Mr.
-- With Mq free: main is unblocked unless it waits on Mmu (then a worker outside `counted` is
-- at PcIdle), and with main done, `finish` or `¬ stop` gives a worker at PcIdle/PcWaitQ, else
-- every worker is done and the writer (writerDone) is exited or unblocked.
derive [DeadlockFree] from [DQTypeOK_counted, DQOwner_q_type, DQOwner_q, DQOwner_w_type, DQOwner_w, DQOwner_w_writer, DQOwner_r_type, DQOwner_r, DQOwner_r_reader, DQOwner_mu_type, DQOwner_mu, DQBg_writer, DQMain_stage, DQMain_initialStates_pc, DQMain_append_pc, DQMain_putReturn_pc, DQMain_suspend, DQMain_suspending, DQMain_checkpoint, DQMain_resume, DQMain_done, DQWorker_stage, DQWorker_get_pc, DQWorker_got_pc, DQWorker_empty_pc, DQWorker_put_pc, DQWorker_append_pc, DQWorker_putReturn_pc, DQWorker_finish, DQWorker_done, DQWaiters_q_worker, DQWaiters_q_pc, DQWaiters_w, DQWaiters_r_reader, DQWaiters_r_pc, DQWaiters_mu_main, DQWaiters_mu_pc, DQWaiters_counted, DQProto_finish_q, DQProto_stop_free, DQProto_mu_waiter_live, DQProto_mu_waiter_finished, DQProto_main_done, DQProto_worker_done_finish, DQProto_worker_done_writer, DQProto_await, DQProto_writer_exited, DQProto_writer_done, DQProto_finishing, DQProto_init_workers_pc]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem DeadlockFree_derived (ρ : Type) (σ : Type) (thread : Type) [thread_dec_eq : DecidableEq.{1} thread]
    [thread_inhabited : Inhabited.{1} thread] (monitorT : Type) [monitorT_dec_eq : DecidableEq.{1} monitorT]
    [monitorT_inhabited : Inhabited.{1} monitorT] [monitorT_Enum : @monitorT_EnumClass monitorT] (pcT : Type)
    [pcT_dec_eq : DecidableEq.{1} pcT] [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (opT : Type)
    [opT_dec_eq : DecidableEq.{1} opT] [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT]
    (kindT : Type) [kindT_dec_eq : DecidableEq.{1} kindT] [kindT_inhabited : Inhabited.{1} kindT]
    [kindT_Enum : @kindT_EnumClass kindT] (stageT : Type) [stageT_dec_eq : DecidableEq.{1} stageT]
    [stageT_inhabited : Inhabited.{1} stageT] [stageT_Enum : @stageT_EnumClass stageT] (enqT : Type)
    [enqT_dec_eq : DecidableEq.{1} enqT] [enqT_inhabited : Inhabited.{1} enqT] [enqT_Enum : @enqT_EnumClass enqT]
    (deqT : Type) [deqT_dec_eq : DecidableEq.{1} deqT] [deqT_inhabited : Inhabited.{1} deqT]
    [deqT_Enum : @deqT_EnumClass deqT] (suspT : Type) [suspT_dec_eq : DecidableEq.{1} suspT]
    [suspT_inhabited : Inhabited.{1} suspT] [suspT_Enum : @suspT_EnumClass suspT] (finT : Type)
    [finT_dec_eq : DecidableEq.{1} finT] [finT_inhabited : Inhabited.{1} finT] [finT_Enum : @finT_EnumClass finT]
    (ckptT : Type) [ckptT_dec_eq : DecidableEq.{1} ckptT] [ckptT_inhabited : Inhabited.{1} ckptT]
    [ckptT_Enum : @ckptT_EnumClass ckptT] (writerStepT : Type) [writerStepT_dec_eq : DecidableEq.{1} writerStepT]
    [writerStepT_inhabited : Inhabited.{1} writerStepT] [writerStepT_Enum : @writerStepT_EnumClass writerStepT]
    (readerStepT : Type) [readerStepT_dec_eq : DecidableEq.{1} readerStepT]
    [readerStepT_inhabited : Inhabited.{1} readerStepT] [readerStepT_Enum : @readerStepT_EnumClass readerStepT]
    (putT : Type) [putT_dec_eq : DecidableEq.{1} putT] [putT_inhabited : Inhabited.{1} putT]
    [putT_Enum : @putT_EnumClass putT] (retT : Type) [retT_dec_eq : DecidableEq.{1} retT]
    [retT_inhabited : Inhabited.{1} retT] [retT_Enum : @retT_EnumClass retT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT
          putT retT)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum ρ_sub
          th) →
        (@DQTypeOK_counted ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
            (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
            monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
            kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
            enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
            finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
            writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
            readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
            retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@DQOwner_q_type ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
              (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
              monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
              kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq
              enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited
              suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum
              writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
              readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
              retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@DQOwner_q ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
                monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT
                enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited
                ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT
                readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT
                retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@DQOwner_w_type ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                  (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                  monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited
                  opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited
                  stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT
                  suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq
                  ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum
                  readerStepT readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited
                  putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@DQOwner_w ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                    (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                    monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited
                    opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited
                    stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum
                    suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT
                    ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited
                    writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                    putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful
                    σ_sub ρ_sub th st) →
                  (@DQOwner_w_writer ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                      (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                      monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                      opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                      stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                      deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                      finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                      writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                      readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
                      retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@DQOwner_r_type ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                        (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                        monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                        opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                        stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                        deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                        finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                        writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                        readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT
                        retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@DQOwner_r ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                          monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                          opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                          stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                          deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                          finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                          readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT
                          retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@DQOwner_r_reader ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                            (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                            monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                            opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                            stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                            deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                            finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                            writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                            readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT
                            retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@DQOwner_mu_type ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                              (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                              monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                              opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                              stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                              deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                              finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                              writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                              readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT
                              retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@DQOwner_mu ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                                monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                                opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum
                                deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum
                                finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT
                                readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT putT_dec_eq
                                putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful
                                σ_sub ρ_sub th st) →
                              (@DQBg_writer ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                  (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                                  monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                                  opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                  stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum
                                  deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited
                                  suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq
                                  ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited
                                  writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum
                                  putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@DQMain_stage ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                    (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq
                                    monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT
                                    opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum
                                    stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
                                    enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                    suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT
                                    ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                    writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                                    readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum
                                    retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@DQMain_initialStates_pc ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                      (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                      monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                      pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited
                                      kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq
                                      enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT
                                      suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum
                                      ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                      writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                                      readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum
                                      retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                      st) →
                                    (@DQMain_append_pc ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                        (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                        monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
                                        kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum
                                        enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                        deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                                        finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                        writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum
                                        readerStepT readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                        putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ
                                        χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@DQMain_putReturn_pc ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                          monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                          pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
                                          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum
                                          enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                          deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                                          finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                          writerStepT writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum
                                          readerStepT readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                          putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum
                                          χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                        (@DQMain_suspend ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                            (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                            monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq
                                            pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                                            kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                            stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT
                                            deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited
                                            suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq
                                            ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                            writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                                            readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited
                                            putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful
                                            σ_sub ρ_sub th st) →
                                          (@DQMain_suspending ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                              (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                              monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq
                                              pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                                              kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                              stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum
                                              deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                              suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT
                                              ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                              writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq
                                              readerStepT_inhabited readerStepT_Enum putT putT_dec_eq putT_inhabited
                                              putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep χ_rep_lawful
                                              σ_sub ρ_sub th st) →
                                            (@DQMain_checkpoint ρ σ thread thread_dec_eq thread_inhabited
                                                (Finset thread)
                                                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                  thread_dec_eq)
                                                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                                monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq
                                                pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                                                kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                                stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum
                                                deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                                suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum
                                                ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                                                writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT
                                                readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                                putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited
                                                retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                              (@DQMain_resume ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                    thread_dec_eq)
                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                  (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                                  monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq
                                                  pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                                                  kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                                  stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum
                                                  deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                                  suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum
                                                  ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                                                  writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT
                                                  readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                                  putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited
                                                  retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                (@DQMain_done ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                      thread_dec_eq)
                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                    (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT
                                                    monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT pcT_dec_eq
                                                    pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT
                                                    kindT_dec_eq kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                                    stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
                                                    enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT
                                                    suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                                                    finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited
                                                    ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited
                                                    writerStepT_Enum readerStepT readerStepT_dec_eq
                                                    readerStepT_inhabited readerStepT_Enum putT putT_dec_eq
                                                    putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ
                                                    χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                  (@DQWorker_stage ρ σ thread thread_dec_eq thread_inhabited
                                                      (Finset thread)
                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                        thread_dec_eq)
                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                      (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq)
                                                      monitorT monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT
                                                      pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited
                                                      opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                                      stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq
                                                      enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum
                                                      suspT suspT_dec_eq suspT_inhabited suspT_Enum finT finT_dec_eq
                                                      finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited
                                                      ckptT_Enum writerStepT writerStepT_dec_eq writerStepT_inhabited
                                                      writerStepT_Enum readerStepT readerStepT_dec_eq
                                                      readerStepT_inhabited readerStepT_Enum putT putT_dec_eq
                                                      putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum
                                                      χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                    (@DQWorker_get_pc ρ σ thread thread_dec_eq thread_inhabited
                                                        (Finset thread)
                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                          thread_dec_eq)
                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                        (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq)
                                                        monitorT monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT
                                                        pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited
                                                        opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                                        stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq
                                                        enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                                        deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
                                                        finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq
                                                        ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                                        writerStepT_inhabited writerStepT_Enum readerStepT
                                                        readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                                        putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
                                                        retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                                        st) →
                                                      (@DQWorker_got_pc ρ σ thread thread_dec_eq thread_inhabited
                                                          (Finset thread)
                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                            thread_dec_eq)
                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
                                                          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq)
                                                          monitorT monitorT_dec_eq monitorT_inhabited monitorT_Enum pcT
                                                          pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited
                                                          opT_Enum kindT kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                                          stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq
                                                          enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                                          deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
                                                          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq
                                                          ckptT_inhabited ckptT_Enum writerStepT writerStepT_dec_eq
                                                          writerStepT_inhabited writerStepT_Enum readerStepT
                                                          readerStepT_dec_eq readerStepT_inhabited readerStepT_Enum putT
                                                          putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
                                                          retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                                          st) →
                                                        (@DQWorker_empty_pc ρ σ thread thread_dec_eq thread_inhabited
                                                            (Finset thread)
                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                              thread_dec_eq)
                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                              thread)
                                                            (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq)
                                                            monitorT monitorT_dec_eq monitorT_inhabited monitorT_Enum
                                                            pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                                                            opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited
                                                            kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum
                                                            enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                                                            deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited
                                                            suspT_Enum finT finT_dec_eq finT_inhabited finT_Enum ckptT
                                                            ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                                                            writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum
                                                            readerStepT readerStepT_dec_eq readerStepT_inhabited
                                                            readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum
                                                            retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
                                                            χ_rep_lawful σ_sub ρ_sub th st) →
                                                          (@DQWorker_put_pc ρ σ thread thread_dec_eq thread_inhabited
                                                              (Finset thread)
                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread
                                                                thread_dec_eq)
                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                thread)
                                                              (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                thread_dec_eq)
                                                              monitorT monitorT_dec_eq monitorT_inhabited monitorT_Enum
                                                              pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq
                                                              opT_inhabited opT_Enum kindT kindT_dec_eq kindT_inhabited
                                                              kindT_Enum stageT stageT_dec_eq stageT_inhabited
                                                              stageT_Enum enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT
                                                              deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                                              suspT_inhabited suspT_Enum finT finT_dec_eq finT_inhabited
                                                              finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                                              writerStepT writerStepT_dec_eq writerStepT_inhabited
                                                              writerStepT_Enum readerStepT readerStepT_dec_eq
                                                              readerStepT_inhabited readerStepT_Enum putT putT_dec_eq
                                                              putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited
                                                              retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                            (@DQWorker_append_pc ρ σ thread thread_dec_eq
                                                                thread_inhabited (Finset thread)
                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                  thread thread_dec_eq)
                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                  thread)
                                                                (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                  thread_dec_eq)
                                                                monitorT monitorT_dec_eq monitorT_inhabited
                                                                monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT
                                                                opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
                                                                kindT_inhabited kindT_Enum stageT stageT_dec_eq
                                                                stageT_inhabited stageT_Enum enqT enqT_dec_eq
                                                                enqT_inhabited enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                                                deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum
                                                                finT finT_dec_eq finT_inhabited finT_Enum ckptT
                                                                ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                                                                writerStepT_dec_eq writerStepT_inhabited
                                                                writerStepT_Enum readerStepT readerStepT_dec_eq
                                                                readerStepT_inhabited readerStepT_Enum putT putT_dec_eq
                                                                putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited
                                                                retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                              (@DQWorker_putReturn_pc ρ σ thread thread_dec_eq
                                                                  thread_inhabited (Finset thread)
                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                    thread thread_dec_eq)
                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                    thread)
                                                                  (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                    thread_dec_eq)
                                                                  monitorT monitorT_dec_eq monitorT_inhabited
                                                                  monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum
                                                                  opT opT_dec_eq opT_inhabited opT_Enum kindT
                                                                  kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                                                  stageT_dec_eq stageT_inhabited stageT_Enum enqT
                                                                  enqT_dec_eq enqT_inhabited enqT_Enum deqT deqT_dec_eq
                                                                  deqT_inhabited deqT_Enum suspT suspT_dec_eq
                                                                  suspT_inhabited suspT_Enum finT finT_dec_eq
                                                                  finT_inhabited finT_Enum ckptT ckptT_dec_eq
                                                                  ckptT_inhabited ckptT_Enum writerStepT
                                                                  writerStepT_dec_eq writerStepT_inhabited
                                                                  writerStepT_Enum readerStepT readerStepT_dec_eq
                                                                  readerStepT_inhabited readerStepT_Enum putT
                                                                  putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq
                                                                  retT_inhabited retT_Enum χ χ_rep χ_rep_lawful σ_sub
                                                                  ρ_sub th st) →
                                                                (@DQWorker_finish ρ σ thread thread_dec_eq
                                                                    thread_inhabited (Finset thread)
                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                      thread thread_dec_eq)
                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                      thread)
                                                                    (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                      thread_dec_eq)
                                                                    monitorT monitorT_dec_eq monitorT_inhabited
                                                                    monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum
                                                                    opT opT_dec_eq opT_inhabited opT_Enum kindT
                                                                    kindT_dec_eq kindT_inhabited kindT_Enum stageT
                                                                    stageT_dec_eq stageT_inhabited stageT_Enum enqT
                                                                    enqT_dec_eq enqT_inhabited enqT_Enum deqT
                                                                    deqT_dec_eq deqT_inhabited deqT_Enum suspT
                                                                    suspT_dec_eq suspT_inhabited suspT_Enum finT
                                                                    finT_dec_eq finT_inhabited finT_Enum ckptT
                                                                    ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
                                                                    writerStepT_dec_eq writerStepT_inhabited
                                                                    writerStepT_Enum readerStepT readerStepT_dec_eq
                                                                    readerStepT_inhabited readerStepT_Enum putT
                                                                    putT_dec_eq putT_inhabited putT_Enum retT
                                                                    retT_dec_eq retT_inhabited retT_Enum χ χ_rep
                                                                    χ_rep_lawful σ_sub ρ_sub th st) →
                                                                  (@DQWorker_done ρ σ thread thread_dec_eq
                                                                      thread_inhabited (Finset thread)
                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                        thread thread_dec_eq)
                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                        thread)
                                                                      (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                        thread_dec_eq)
                                                                      monitorT monitorT_dec_eq monitorT_inhabited
                                                                      monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                                                      pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum
                                                                      kindT kindT_dec_eq kindT_inhabited kindT_Enum
                                                                      stageT stageT_dec_eq stageT_inhabited stageT_Enum
                                                                      enqT enqT_dec_eq enqT_inhabited enqT_Enum deqT
                                                                      deqT_dec_eq deqT_inhabited deqT_Enum suspT
                                                                      suspT_dec_eq suspT_inhabited suspT_Enum finT
                                                                      finT_dec_eq finT_inhabited finT_Enum ckptT
                                                                      ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                                                      writerStepT writerStepT_dec_eq
                                                                      writerStepT_inhabited writerStepT_Enum readerStepT
                                                                      readerStepT_dec_eq readerStepT_inhabited
                                                                      readerStepT_Enum putT putT_dec_eq putT_inhabited
                                                                      putT_Enum retT retT_dec_eq retT_inhabited
                                                                      retT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                                                      st) →
                                                                    (@DQWaiters_q_worker ρ σ thread thread_dec_eq
                                                                        thread_inhabited (Finset thread)
                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                          thread thread_dec_eq)
                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                          thread)
                                                                        (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                          thread_dec_eq)
                                                                        monitorT monitorT_dec_eq monitorT_inhabited
                                                                        monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                                                        pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum
                                                                        kindT kindT_dec_eq kindT_inhabited kindT_Enum
                                                                        stageT stageT_dec_eq stageT_inhabited
                                                                        stageT_Enum enqT enqT_dec_eq enqT_inhabited
                                                                        enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                                                        deqT_Enum suspT suspT_dec_eq suspT_inhabited
                                                                        suspT_Enum finT finT_dec_eq finT_inhabited
                                                                        finT_Enum ckptT ckptT_dec_eq ckptT_inhabited
                                                                        ckptT_Enum writerStepT writerStepT_dec_eq
                                                                        writerStepT_inhabited writerStepT_Enum
                                                                        readerStepT readerStepT_dec_eq
                                                                        readerStepT_inhabited readerStepT_Enum putT
                                                                        putT_dec_eq putT_inhabited putT_Enum retT
                                                                        retT_dec_eq retT_inhabited retT_Enum χ χ_rep
                                                                        χ_rep_lawful σ_sub ρ_sub th st) →
                                                                      (@DQWaiters_q_pc ρ σ thread thread_dec_eq
                                                                          thread_inhabited (Finset thread)
                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                            thread thread_dec_eq)
                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                            thread)
                                                                          (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                            thread_dec_eq)
                                                                          monitorT monitorT_dec_eq monitorT_inhabited
                                                                          monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                                                          pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum
                                                                          kindT kindT_dec_eq kindT_inhabited kindT_Enum
                                                                          stageT stageT_dec_eq stageT_inhabited
                                                                          stageT_Enum enqT enqT_dec_eq enqT_inhabited
                                                                          enqT_Enum deqT deqT_dec_eq deqT_inhabited
                                                                          deqT_Enum suspT suspT_dec_eq suspT_inhabited
                                                                          suspT_Enum finT finT_dec_eq finT_inhabited
                                                                          finT_Enum ckptT ckptT_dec_eq ckptT_inhabited
                                                                          ckptT_Enum writerStepT writerStepT_dec_eq
                                                                          writerStepT_inhabited writerStepT_Enum
                                                                          readerStepT readerStepT_dec_eq
                                                                          readerStepT_inhabited readerStepT_Enum putT
                                                                          putT_dec_eq putT_inhabited putT_Enum retT
                                                                          retT_dec_eq retT_inhabited retT_Enum χ χ_rep
                                                                          χ_rep_lawful σ_sub ρ_sub th st) →
                                                                        (@DQWaiters_w ρ σ thread thread_dec_eq
                                                                            thread_inhabited (Finset thread)
                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                              thread thread_dec_eq)
                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                              thread)
                                                                            (@_root_.DiskStateQueue.proof_inst.ts thread
                                                                              thread_dec_eq)
                                                                            monitorT monitorT_dec_eq monitorT_inhabited
                                                                            monitorT_Enum pcT pcT_dec_eq pcT_inhabited
                                                                            pcT_Enum opT opT_dec_eq opT_inhabited
                                                                            opT_Enum kindT kindT_dec_eq kindT_inhabited
                                                                            kindT_Enum stageT stageT_dec_eq
                                                                            stageT_inhabited stageT_Enum enqT
                                                                            enqT_dec_eq enqT_inhabited enqT_Enum deqT
                                                                            deqT_dec_eq deqT_inhabited deqT_Enum suspT
                                                                            suspT_dec_eq suspT_inhabited suspT_Enum finT
                                                                            finT_dec_eq finT_inhabited finT_Enum ckptT
                                                                            ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                                                            writerStepT writerStepT_dec_eq
                                                                            writerStepT_inhabited writerStepT_Enum
                                                                            readerStepT readerStepT_dec_eq
                                                                            readerStepT_inhabited readerStepT_Enum putT
                                                                            putT_dec_eq putT_inhabited putT_Enum retT
                                                                            retT_dec_eq retT_inhabited retT_Enum χ χ_rep
                                                                            χ_rep_lawful σ_sub ρ_sub th st) →
                                                                          (@DQWaiters_r_reader ρ σ thread thread_dec_eq
                                                                              thread_inhabited (Finset thread)
                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                thread thread_dec_eq)
                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                thread)
                                                                              (@_root_.DiskStateQueue.proof_inst.ts
                                                                                thread thread_dec_eq)
                                                                              monitorT monitorT_dec_eq
                                                                              monitorT_inhabited monitorT_Enum pcT
                                                                              pcT_dec_eq pcT_inhabited pcT_Enum opT
                                                                              opT_dec_eq opT_inhabited opT_Enum kindT
                                                                              kindT_dec_eq kindT_inhabited kindT_Enum
                                                                              stageT stageT_dec_eq stageT_inhabited
                                                                              stageT_Enum enqT enqT_dec_eq
                                                                              enqT_inhabited enqT_Enum deqT deqT_dec_eq
                                                                              deqT_inhabited deqT_Enum suspT
                                                                              suspT_dec_eq suspT_inhabited suspT_Enum
                                                                              finT finT_dec_eq finT_inhabited finT_Enum
                                                                              ckptT ckptT_dec_eq ckptT_inhabited
                                                                              ckptT_Enum writerStepT writerStepT_dec_eq
                                                                              writerStepT_inhabited writerStepT_Enum
                                                                              readerStepT readerStepT_dec_eq
                                                                              readerStepT_inhabited readerStepT_Enum
                                                                              putT putT_dec_eq putT_inhabited putT_Enum
                                                                              retT retT_dec_eq retT_inhabited retT_Enum
                                                                              χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                                                            (@DQWaiters_r_pc ρ σ thread thread_dec_eq
                                                                                thread_inhabited (Finset thread)
                                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                  thread thread_dec_eq)
                                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                  thread)
                                                                                (@_root_.DiskStateQueue.proof_inst.ts
                                                                                  thread thread_dec_eq)
                                                                                monitorT monitorT_dec_eq
                                                                                monitorT_inhabited monitorT_Enum pcT
                                                                                pcT_dec_eq pcT_inhabited pcT_Enum opT
                                                                                opT_dec_eq opT_inhabited opT_Enum kindT
                                                                                kindT_dec_eq kindT_inhabited kindT_Enum
                                                                                stageT stageT_dec_eq stageT_inhabited
                                                                                stageT_Enum enqT enqT_dec_eq
                                                                                enqT_inhabited enqT_Enum deqT
                                                                                deqT_dec_eq deqT_inhabited deqT_Enum
                                                                                suspT suspT_dec_eq suspT_inhabited
                                                                                suspT_Enum finT finT_dec_eq
                                                                                finT_inhabited finT_Enum ckptT
                                                                                ckptT_dec_eq ckptT_inhabited ckptT_Enum
                                                                                writerStepT writerStepT_dec_eq
                                                                                writerStepT_inhabited writerStepT_Enum
                                                                                readerStepT readerStepT_dec_eq
                                                                                readerStepT_inhabited readerStepT_Enum
                                                                                putT putT_dec_eq putT_inhabited
                                                                                putT_Enum retT retT_dec_eq
                                                                                retT_inhabited retT_Enum χ χ_rep
                                                                                χ_rep_lawful σ_sub ρ_sub th st) →
                                                                              (@DQWaiters_mu_main ρ σ thread
                                                                                  thread_dec_eq thread_inhabited
                                                                                  (Finset thread)
                                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                    thread thread_dec_eq)
                                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                    thread)
                                                                                  (@_root_.DiskStateQueue.proof_inst.ts
                                                                                    thread thread_dec_eq)
                                                                                  monitorT monitorT_dec_eq
                                                                                  monitorT_inhabited monitorT_Enum pcT
                                                                                  pcT_dec_eq pcT_inhabited pcT_Enum opT
                                                                                  opT_dec_eq opT_inhabited opT_Enum
                                                                                  kindT kindT_dec_eq kindT_inhabited
                                                                                  kindT_Enum stageT stageT_dec_eq
                                                                                  stageT_inhabited stageT_Enum enqT
                                                                                  enqT_dec_eq enqT_inhabited enqT_Enum
                                                                                  deqT deqT_dec_eq deqT_inhabited
                                                                                  deqT_Enum suspT suspT_dec_eq
                                                                                  suspT_inhabited suspT_Enum finT
                                                                                  finT_dec_eq finT_inhabited finT_Enum
                                                                                  ckptT ckptT_dec_eq ckptT_inhabited
                                                                                  ckptT_Enum writerStepT
                                                                                  writerStepT_dec_eq
                                                                                  writerStepT_inhabited writerStepT_Enum
                                                                                  readerStepT readerStepT_dec_eq
                                                                                  readerStepT_inhabited readerStepT_Enum
                                                                                  putT putT_dec_eq putT_inhabited
                                                                                  putT_Enum retT retT_dec_eq
                                                                                  retT_inhabited retT_Enum χ χ_rep
                                                                                  χ_rep_lawful σ_sub ρ_sub th st) →
                                                                                (@DQWaiters_mu_pc ρ σ thread
                                                                                    thread_dec_eq thread_inhabited
                                                                                    (Finset thread)
                                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                      thread thread_dec_eq)
                                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                      thread)
                                                                                    (@_root_.DiskStateQueue.proof_inst.ts
                                                                                      thread thread_dec_eq)
                                                                                    monitorT monitorT_dec_eq
                                                                                    monitorT_inhabited monitorT_Enum pcT
                                                                                    pcT_dec_eq pcT_inhabited pcT_Enum
                                                                                    opT opT_dec_eq opT_inhabited
                                                                                    opT_Enum kindT kindT_dec_eq
                                                                                    kindT_inhabited kindT_Enum stageT
                                                                                    stageT_dec_eq stageT_inhabited
                                                                                    stageT_Enum enqT enqT_dec_eq
                                                                                    enqT_inhabited enqT_Enum deqT
                                                                                    deqT_dec_eq deqT_inhabited deqT_Enum
                                                                                    suspT suspT_dec_eq suspT_inhabited
                                                                                    suspT_Enum finT finT_dec_eq
                                                                                    finT_inhabited finT_Enum ckptT
                                                                                    ckptT_dec_eq ckptT_inhabited
                                                                                    ckptT_Enum writerStepT
                                                                                    writerStepT_dec_eq
                                                                                    writerStepT_inhabited
                                                                                    writerStepT_Enum readerStepT
                                                                                    readerStepT_dec_eq
                                                                                    readerStepT_inhabited
                                                                                    readerStepT_Enum putT putT_dec_eq
                                                                                    putT_inhabited putT_Enum retT
                                                                                    retT_dec_eq retT_inhabited retT_Enum
                                                                                    χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                                                                                    st) →
                                                                                  (@DQWaiters_counted ρ σ thread
                                                                                      thread_dec_eq thread_inhabited
                                                                                      (Finset thread)
                                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                        thread thread_dec_eq)
                                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                        thread)
                                                                                      (@_root_.DiskStateQueue.proof_inst.ts
                                                                                        thread thread_dec_eq)
                                                                                      monitorT monitorT_dec_eq
                                                                                      monitorT_inhabited monitorT_Enum
                                                                                      pcT pcT_dec_eq pcT_inhabited
                                                                                      pcT_Enum opT opT_dec_eq
                                                                                      opT_inhabited opT_Enum kindT
                                                                                      kindT_dec_eq kindT_inhabited
                                                                                      kindT_Enum stageT stageT_dec_eq
                                                                                      stageT_inhabited stageT_Enum enqT
                                                                                      enqT_dec_eq enqT_inhabited
                                                                                      enqT_Enum deqT deqT_dec_eq
                                                                                      deqT_inhabited deqT_Enum suspT
                                                                                      suspT_dec_eq suspT_inhabited
                                                                                      suspT_Enum finT finT_dec_eq
                                                                                      finT_inhabited finT_Enum ckptT
                                                                                      ckptT_dec_eq ckptT_inhabited
                                                                                      ckptT_Enum writerStepT
                                                                                      writerStepT_dec_eq
                                                                                      writerStepT_inhabited
                                                                                      writerStepT_Enum readerStepT
                                                                                      readerStepT_dec_eq
                                                                                      readerStepT_inhabited
                                                                                      readerStepT_Enum putT putT_dec_eq
                                                                                      putT_inhabited putT_Enum retT
                                                                                      retT_dec_eq retT_inhabited
                                                                                      retT_Enum χ χ_rep χ_rep_lawful
                                                                                      σ_sub ρ_sub th st) →
                                                                                    (@DQProto_finish_q ρ σ thread
                                                                                        thread_dec_eq thread_inhabited
                                                                                        (Finset thread)
                                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                          thread thread_dec_eq)
                                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                          thread)
                                                                                        (@_root_.DiskStateQueue.proof_inst.ts
                                                                                          thread thread_dec_eq)
                                                                                        monitorT monitorT_dec_eq
                                                                                        monitorT_inhabited monitorT_Enum
                                                                                        pcT pcT_dec_eq pcT_inhabited
                                                                                        pcT_Enum opT opT_dec_eq
                                                                                        opT_inhabited opT_Enum kindT
                                                                                        kindT_dec_eq kindT_inhabited
                                                                                        kindT_Enum stageT stageT_dec_eq
                                                                                        stageT_inhabited stageT_Enum
                                                                                        enqT enqT_dec_eq enqT_inhabited
                                                                                        enqT_Enum deqT deqT_dec_eq
                                                                                        deqT_inhabited deqT_Enum suspT
                                                                                        suspT_dec_eq suspT_inhabited
                                                                                        suspT_Enum finT finT_dec_eq
                                                                                        finT_inhabited finT_Enum ckptT
                                                                                        ckptT_dec_eq ckptT_inhabited
                                                                                        ckptT_Enum writerStepT
                                                                                        writerStepT_dec_eq
                                                                                        writerStepT_inhabited
                                                                                        writerStepT_Enum readerStepT
                                                                                        readerStepT_dec_eq
                                                                                        readerStepT_inhabited
                                                                                        readerStepT_Enum putT
                                                                                        putT_dec_eq putT_inhabited
                                                                                        putT_Enum retT retT_dec_eq
                                                                                        retT_inhabited retT_Enum χ χ_rep
                                                                                        χ_rep_lawful σ_sub ρ_sub th
                                                                                        st) →
                                                                                      (@DQProto_stop_free ρ σ thread
                                                                                          thread_dec_eq thread_inhabited
                                                                                          (Finset thread)
                                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                            thread thread_dec_eq)
                                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                            thread)
                                                                                          (@_root_.DiskStateQueue.proof_inst.ts
                                                                                            thread thread_dec_eq)
                                                                                          monitorT monitorT_dec_eq
                                                                                          monitorT_inhabited
                                                                                          monitorT_Enum pcT pcT_dec_eq
                                                                                          pcT_inhabited pcT_Enum opT
                                                                                          opT_dec_eq opT_inhabited
                                                                                          opT_Enum kindT kindT_dec_eq
                                                                                          kindT_inhabited kindT_Enum
                                                                                          stageT stageT_dec_eq
                                                                                          stageT_inhabited stageT_Enum
                                                                                          enqT enqT_dec_eq
                                                                                          enqT_inhabited enqT_Enum deqT
                                                                                          deqT_dec_eq deqT_inhabited
                                                                                          deqT_Enum suspT suspT_dec_eq
                                                                                          suspT_inhabited suspT_Enum
                                                                                          finT finT_dec_eq
                                                                                          finT_inhabited finT_Enum ckptT
                                                                                          ckptT_dec_eq ckptT_inhabited
                                                                                          ckptT_Enum writerStepT
                                                                                          writerStepT_dec_eq
                                                                                          writerStepT_inhabited
                                                                                          writerStepT_Enum readerStepT
                                                                                          readerStepT_dec_eq
                                                                                          readerStepT_inhabited
                                                                                          readerStepT_Enum putT
                                                                                          putT_dec_eq putT_inhabited
                                                                                          putT_Enum retT retT_dec_eq
                                                                                          retT_inhabited retT_Enum χ
                                                                                          χ_rep χ_rep_lawful σ_sub ρ_sub
                                                                                          th st) →
                                                                                        (@DQProto_mu_waiter_live ρ σ
                                                                                            thread thread_dec_eq
                                                                                            thread_inhabited
                                                                                            (Finset thread)
                                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                              thread thread_dec_eq)
                                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                              thread)
                                                                                            (@_root_.DiskStateQueue.proof_inst.ts
                                                                                              thread thread_dec_eq)
                                                                                            monitorT monitorT_dec_eq
                                                                                            monitorT_inhabited
                                                                                            monitorT_Enum pcT pcT_dec_eq
                                                                                            pcT_inhabited pcT_Enum opT
                                                                                            opT_dec_eq opT_inhabited
                                                                                            opT_Enum kindT kindT_dec_eq
                                                                                            kindT_inhabited kindT_Enum
                                                                                            stageT stageT_dec_eq
                                                                                            stageT_inhabited stageT_Enum
                                                                                            enqT enqT_dec_eq
                                                                                            enqT_inhabited enqT_Enum
                                                                                            deqT deqT_dec_eq
                                                                                            deqT_inhabited deqT_Enum
                                                                                            suspT suspT_dec_eq
                                                                                            suspT_inhabited suspT_Enum
                                                                                            finT finT_dec_eq
                                                                                            finT_inhabited finT_Enum
                                                                                            ckptT ckptT_dec_eq
                                                                                            ckptT_inhabited ckptT_Enum
                                                                                            writerStepT
                                                                                            writerStepT_dec_eq
                                                                                            writerStepT_inhabited
                                                                                            writerStepT_Enum readerStepT
                                                                                            readerStepT_dec_eq
                                                                                            readerStepT_inhabited
                                                                                            readerStepT_Enum putT
                                                                                            putT_dec_eq putT_inhabited
                                                                                            putT_Enum retT retT_dec_eq
                                                                                            retT_inhabited retT_Enum χ
                                                                                            χ_rep χ_rep_lawful σ_sub
                                                                                            ρ_sub th st) →
                                                                                          (@DQProto_mu_waiter_finished ρ
                                                                                              σ thread thread_dec_eq
                                                                                              thread_inhabited
                                                                                              (Finset thread)
                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                thread thread_dec_eq)
                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                thread)
                                                                                              (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                thread thread_dec_eq)
                                                                                              monitorT monitorT_dec_eq
                                                                                              monitorT_inhabited
                                                                                              monitorT_Enum pcT
                                                                                              pcT_dec_eq pcT_inhabited
                                                                                              pcT_Enum opT opT_dec_eq
                                                                                              opT_inhabited opT_Enum
                                                                                              kindT kindT_dec_eq
                                                                                              kindT_inhabited kindT_Enum
                                                                                              stageT stageT_dec_eq
                                                                                              stageT_inhabited
                                                                                              stageT_Enum enqT
                                                                                              enqT_dec_eq enqT_inhabited
                                                                                              enqT_Enum deqT deqT_dec_eq
                                                                                              deqT_inhabited deqT_Enum
                                                                                              suspT suspT_dec_eq
                                                                                              suspT_inhabited suspT_Enum
                                                                                              finT finT_dec_eq
                                                                                              finT_inhabited finT_Enum
                                                                                              ckptT ckptT_dec_eq
                                                                                              ckptT_inhabited ckptT_Enum
                                                                                              writerStepT
                                                                                              writerStepT_dec_eq
                                                                                              writerStepT_inhabited
                                                                                              writerStepT_Enum
                                                                                              readerStepT
                                                                                              readerStepT_dec_eq
                                                                                              readerStepT_inhabited
                                                                                              readerStepT_Enum putT
                                                                                              putT_dec_eq putT_inhabited
                                                                                              putT_Enum retT retT_dec_eq
                                                                                              retT_inhabited retT_Enum χ
                                                                                              χ_rep χ_rep_lawful σ_sub
                                                                                              ρ_sub th st) →
                                                                                            (@DQProto_main_done ρ σ
                                                                                                thread thread_dec_eq
                                                                                                thread_inhabited
                                                                                                (Finset thread)
                                                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                  thread thread_dec_eq)
                                                                                                (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                  thread)
                                                                                                (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                  thread thread_dec_eq)
                                                                                                monitorT monitorT_dec_eq
                                                                                                monitorT_inhabited
                                                                                                monitorT_Enum pcT
                                                                                                pcT_dec_eq pcT_inhabited
                                                                                                pcT_Enum opT opT_dec_eq
                                                                                                opT_inhabited opT_Enum
                                                                                                kindT kindT_dec_eq
                                                                                                kindT_inhabited
                                                                                                kindT_Enum stageT
                                                                                                stageT_dec_eq
                                                                                                stageT_inhabited
                                                                                                stageT_Enum enqT
                                                                                                enqT_dec_eq
                                                                                                enqT_inhabited enqT_Enum
                                                                                                deqT deqT_dec_eq
                                                                                                deqT_inhabited deqT_Enum
                                                                                                suspT suspT_dec_eq
                                                                                                suspT_inhabited
                                                                                                suspT_Enum finT
                                                                                                finT_dec_eq
                                                                                                finT_inhabited finT_Enum
                                                                                                ckptT ckptT_dec_eq
                                                                                                ckptT_inhabited
                                                                                                ckptT_Enum writerStepT
                                                                                                writerStepT_dec_eq
                                                                                                writerStepT_inhabited
                                                                                                writerStepT_Enum
                                                                                                readerStepT
                                                                                                readerStepT_dec_eq
                                                                                                readerStepT_inhabited
                                                                                                readerStepT_Enum putT
                                                                                                putT_dec_eq
                                                                                                putT_inhabited putT_Enum
                                                                                                retT retT_dec_eq
                                                                                                retT_inhabited retT_Enum
                                                                                                χ χ_rep χ_rep_lawful
                                                                                                σ_sub ρ_sub th st) →
                                                                                              (@DQProto_worker_done_finish
                                                                                                  ρ σ thread
                                                                                                  thread_dec_eq
                                                                                                  thread_inhabited
                                                                                                  (Finset thread)
                                                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                    thread
                                                                                                    thread_dec_eq)
                                                                                                  (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                    thread)
                                                                                                  (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                    thread
                                                                                                    thread_dec_eq)
                                                                                                  monitorT
                                                                                                  monitorT_dec_eq
                                                                                                  monitorT_inhabited
                                                                                                  monitorT_Enum pcT
                                                                                                  pcT_dec_eq
                                                                                                  pcT_inhabited pcT_Enum
                                                                                                  opT opT_dec_eq
                                                                                                  opT_inhabited opT_Enum
                                                                                                  kindT kindT_dec_eq
                                                                                                  kindT_inhabited
                                                                                                  kindT_Enum stageT
                                                                                                  stageT_dec_eq
                                                                                                  stageT_inhabited
                                                                                                  stageT_Enum enqT
                                                                                                  enqT_dec_eq
                                                                                                  enqT_inhabited
                                                                                                  enqT_Enum deqT
                                                                                                  deqT_dec_eq
                                                                                                  deqT_inhabited
                                                                                                  deqT_Enum suspT
                                                                                                  suspT_dec_eq
                                                                                                  suspT_inhabited
                                                                                                  suspT_Enum finT
                                                                                                  finT_dec_eq
                                                                                                  finT_inhabited
                                                                                                  finT_Enum ckptT
                                                                                                  ckptT_dec_eq
                                                                                                  ckptT_inhabited
                                                                                                  ckptT_Enum writerStepT
                                                                                                  writerStepT_dec_eq
                                                                                                  writerStepT_inhabited
                                                                                                  writerStepT_Enum
                                                                                                  readerStepT
                                                                                                  readerStepT_dec_eq
                                                                                                  readerStepT_inhabited
                                                                                                  readerStepT_Enum putT
                                                                                                  putT_dec_eq
                                                                                                  putT_inhabited
                                                                                                  putT_Enum retT
                                                                                                  retT_dec_eq
                                                                                                  retT_inhabited
                                                                                                  retT_Enum χ χ_rep
                                                                                                  χ_rep_lawful σ_sub
                                                                                                  ρ_sub th st) →
                                                                                                (@DQProto_worker_done_writer
                                                                                                    ρ σ thread
                                                                                                    thread_dec_eq
                                                                                                    thread_inhabited
                                                                                                    (Finset thread)
                                                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                      thread
                                                                                                      thread_dec_eq)
                                                                                                    (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                      thread)
                                                                                                    (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                      thread
                                                                                                      thread_dec_eq)
                                                                                                    monitorT
                                                                                                    monitorT_dec_eq
                                                                                                    monitorT_inhabited
                                                                                                    monitorT_Enum pcT
                                                                                                    pcT_dec_eq
                                                                                                    pcT_inhabited
                                                                                                    pcT_Enum opT
                                                                                                    opT_dec_eq
                                                                                                    opT_inhabited
                                                                                                    opT_Enum kindT
                                                                                                    kindT_dec_eq
                                                                                                    kindT_inhabited
                                                                                                    kindT_Enum stageT
                                                                                                    stageT_dec_eq
                                                                                                    stageT_inhabited
                                                                                                    stageT_Enum enqT
                                                                                                    enqT_dec_eq
                                                                                                    enqT_inhabited
                                                                                                    enqT_Enum deqT
                                                                                                    deqT_dec_eq
                                                                                                    deqT_inhabited
                                                                                                    deqT_Enum suspT
                                                                                                    suspT_dec_eq
                                                                                                    suspT_inhabited
                                                                                                    suspT_Enum finT
                                                                                                    finT_dec_eq
                                                                                                    finT_inhabited
                                                                                                    finT_Enum ckptT
                                                                                                    ckptT_dec_eq
                                                                                                    ckptT_inhabited
                                                                                                    ckptT_Enum
                                                                                                    writerStepT
                                                                                                    writerStepT_dec_eq
                                                                                                    writerStepT_inhabited
                                                                                                    writerStepT_Enum
                                                                                                    readerStepT
                                                                                                    readerStepT_dec_eq
                                                                                                    readerStepT_inhabited
                                                                                                    readerStepT_Enum
                                                                                                    putT putT_dec_eq
                                                                                                    putT_inhabited
                                                                                                    putT_Enum retT
                                                                                                    retT_dec_eq
                                                                                                    retT_inhabited
                                                                                                    retT_Enum χ χ_rep
                                                                                                    χ_rep_lawful σ_sub
                                                                                                    ρ_sub th st) →
                                                                                                  (@DQProto_await ρ σ
                                                                                                      thread
                                                                                                      thread_dec_eq
                                                                                                      thread_inhabited
                                                                                                      (Finset thread)
                                                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                        thread
                                                                                                        thread_dec_eq)
                                                                                                      (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                        thread)
                                                                                                      (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                        thread
                                                                                                        thread_dec_eq)
                                                                                                      monitorT
                                                                                                      monitorT_dec_eq
                                                                                                      monitorT_inhabited
                                                                                                      monitorT_Enum pcT
                                                                                                      pcT_dec_eq
                                                                                                      pcT_inhabited
                                                                                                      pcT_Enum opT
                                                                                                      opT_dec_eq
                                                                                                      opT_inhabited
                                                                                                      opT_Enum kindT
                                                                                                      kindT_dec_eq
                                                                                                      kindT_inhabited
                                                                                                      kindT_Enum stageT
                                                                                                      stageT_dec_eq
                                                                                                      stageT_inhabited
                                                                                                      stageT_Enum enqT
                                                                                                      enqT_dec_eq
                                                                                                      enqT_inhabited
                                                                                                      enqT_Enum deqT
                                                                                                      deqT_dec_eq
                                                                                                      deqT_inhabited
                                                                                                      deqT_Enum suspT
                                                                                                      suspT_dec_eq
                                                                                                      suspT_inhabited
                                                                                                      suspT_Enum finT
                                                                                                      finT_dec_eq
                                                                                                      finT_inhabited
                                                                                                      finT_Enum ckptT
                                                                                                      ckptT_dec_eq
                                                                                                      ckptT_inhabited
                                                                                                      ckptT_Enum
                                                                                                      writerStepT
                                                                                                      writerStepT_dec_eq
                                                                                                      writerStepT_inhabited
                                                                                                      writerStepT_Enum
                                                                                                      readerStepT
                                                                                                      readerStepT_dec_eq
                                                                                                      readerStepT_inhabited
                                                                                                      readerStepT_Enum
                                                                                                      putT putT_dec_eq
                                                                                                      putT_inhabited
                                                                                                      putT_Enum retT
                                                                                                      retT_dec_eq
                                                                                                      retT_inhabited
                                                                                                      retT_Enum χ χ_rep
                                                                                                      χ_rep_lawful σ_sub
                                                                                                      ρ_sub th st) →
                                                                                                    (@DQProto_writer_exited
                                                                                                        ρ σ thread
                                                                                                        thread_dec_eq
                                                                                                        thread_inhabited
                                                                                                        (Finset thread)
                                                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                          thread
                                                                                                          thread_dec_eq)
                                                                                                        (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                          thread)
                                                                                                        (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                          thread
                                                                                                          thread_dec_eq)
                                                                                                        monitorT
                                                                                                        monitorT_dec_eq
                                                                                                        monitorT_inhabited
                                                                                                        monitorT_Enum
                                                                                                        pcT pcT_dec_eq
                                                                                                        pcT_inhabited
                                                                                                        pcT_Enum opT
                                                                                                        opT_dec_eq
                                                                                                        opT_inhabited
                                                                                                        opT_Enum kindT
                                                                                                        kindT_dec_eq
                                                                                                        kindT_inhabited
                                                                                                        kindT_Enum
                                                                                                        stageT
                                                                                                        stageT_dec_eq
                                                                                                        stageT_inhabited
                                                                                                        stageT_Enum enqT
                                                                                                        enqT_dec_eq
                                                                                                        enqT_inhabited
                                                                                                        enqT_Enum deqT
                                                                                                        deqT_dec_eq
                                                                                                        deqT_inhabited
                                                                                                        deqT_Enum suspT
                                                                                                        suspT_dec_eq
                                                                                                        suspT_inhabited
                                                                                                        suspT_Enum finT
                                                                                                        finT_dec_eq
                                                                                                        finT_inhabited
                                                                                                        finT_Enum ckptT
                                                                                                        ckptT_dec_eq
                                                                                                        ckptT_inhabited
                                                                                                        ckptT_Enum
                                                                                                        writerStepT
                                                                                                        writerStepT_dec_eq
                                                                                                        writerStepT_inhabited
                                                                                                        writerStepT_Enum
                                                                                                        readerStepT
                                                                                                        readerStepT_dec_eq
                                                                                                        readerStepT_inhabited
                                                                                                        readerStepT_Enum
                                                                                                        putT putT_dec_eq
                                                                                                        putT_inhabited
                                                                                                        putT_Enum retT
                                                                                                        retT_dec_eq
                                                                                                        retT_inhabited
                                                                                                        retT_Enum χ
                                                                                                        χ_rep
                                                                                                        χ_rep_lawful
                                                                                                        σ_sub ρ_sub th
                                                                                                        st) →
                                                                                                      (@DQProto_writer_done
                                                                                                          ρ σ thread
                                                                                                          thread_dec_eq
                                                                                                          thread_inhabited
                                                                                                          (Finset
                                                                                                            thread)
                                                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                            thread
                                                                                                            thread_dec_eq)
                                                                                                          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                            thread)
                                                                                                          (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                            thread
                                                                                                            thread_dec_eq)
                                                                                                          monitorT
                                                                                                          monitorT_dec_eq
                                                                                                          monitorT_inhabited
                                                                                                          monitorT_Enum
                                                                                                          pcT pcT_dec_eq
                                                                                                          pcT_inhabited
                                                                                                          pcT_Enum opT
                                                                                                          opT_dec_eq
                                                                                                          opT_inhabited
                                                                                                          opT_Enum kindT
                                                                                                          kindT_dec_eq
                                                                                                          kindT_inhabited
                                                                                                          kindT_Enum
                                                                                                          stageT
                                                                                                          stageT_dec_eq
                                                                                                          stageT_inhabited
                                                                                                          stageT_Enum
                                                                                                          enqT
                                                                                                          enqT_dec_eq
                                                                                                          enqT_inhabited
                                                                                                          enqT_Enum deqT
                                                                                                          deqT_dec_eq
                                                                                                          deqT_inhabited
                                                                                                          deqT_Enum
                                                                                                          suspT
                                                                                                          suspT_dec_eq
                                                                                                          suspT_inhabited
                                                                                                          suspT_Enum
                                                                                                          finT
                                                                                                          finT_dec_eq
                                                                                                          finT_inhabited
                                                                                                          finT_Enum
                                                                                                          ckptT
                                                                                                          ckptT_dec_eq
                                                                                                          ckptT_inhabited
                                                                                                          ckptT_Enum
                                                                                                          writerStepT
                                                                                                          writerStepT_dec_eq
                                                                                                          writerStepT_inhabited
                                                                                                          writerStepT_Enum
                                                                                                          readerStepT
                                                                                                          readerStepT_dec_eq
                                                                                                          readerStepT_inhabited
                                                                                                          readerStepT_Enum
                                                                                                          putT
                                                                                                          putT_dec_eq
                                                                                                          putT_inhabited
                                                                                                          putT_Enum retT
                                                                                                          retT_dec_eq
                                                                                                          retT_inhabited
                                                                                                          retT_Enum χ
                                                                                                          χ_rep
                                                                                                          χ_rep_lawful
                                                                                                          σ_sub ρ_sub th
                                                                                                          st) →
                                                                                                        (@DQProto_finishing
                                                                                                            ρ σ thread
                                                                                                            thread_dec_eq
                                                                                                            thread_inhabited
                                                                                                            (Finset
                                                                                                              thread)
                                                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                              thread
                                                                                                              thread_dec_eq)
                                                                                                            (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                              thread)
                                                                                                            (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                              thread
                                                                                                              thread_dec_eq)
                                                                                                            monitorT
                                                                                                            monitorT_dec_eq
                                                                                                            monitorT_inhabited
                                                                                                            monitorT_Enum
                                                                                                            pcT
                                                                                                            pcT_dec_eq
                                                                                                            pcT_inhabited
                                                                                                            pcT_Enum opT
                                                                                                            opT_dec_eq
                                                                                                            opT_inhabited
                                                                                                            opT_Enum
                                                                                                            kindT
                                                                                                            kindT_dec_eq
                                                                                                            kindT_inhabited
                                                                                                            kindT_Enum
                                                                                                            stageT
                                                                                                            stageT_dec_eq
                                                                                                            stageT_inhabited
                                                                                                            stageT_Enum
                                                                                                            enqT
                                                                                                            enqT_dec_eq
                                                                                                            enqT_inhabited
                                                                                                            enqT_Enum
                                                                                                            deqT
                                                                                                            deqT_dec_eq
                                                                                                            deqT_inhabited
                                                                                                            deqT_Enum
                                                                                                            suspT
                                                                                                            suspT_dec_eq
                                                                                                            suspT_inhabited
                                                                                                            suspT_Enum
                                                                                                            finT
                                                                                                            finT_dec_eq
                                                                                                            finT_inhabited
                                                                                                            finT_Enum
                                                                                                            ckptT
                                                                                                            ckptT_dec_eq
                                                                                                            ckptT_inhabited
                                                                                                            ckptT_Enum
                                                                                                            writerStepT
                                                                                                            writerStepT_dec_eq
                                                                                                            writerStepT_inhabited
                                                                                                            writerStepT_Enum
                                                                                                            readerStepT
                                                                                                            readerStepT_dec_eq
                                                                                                            readerStepT_inhabited
                                                                                                            readerStepT_Enum
                                                                                                            putT
                                                                                                            putT_dec_eq
                                                                                                            putT_inhabited
                                                                                                            putT_Enum
                                                                                                            retT
                                                                                                            retT_dec_eq
                                                                                                            retT_inhabited
                                                                                                            retT_Enum χ
                                                                                                            χ_rep
                                                                                                            χ_rep_lawful
                                                                                                            σ_sub ρ_sub
                                                                                                            th st) →
                                                                                                          (@DQProto_init_workers_pc
                                                                                                              ρ σ thread
                                                                                                              thread_dec_eq
                                                                                                              thread_inhabited
                                                                                                              (Finset
                                                                                                                thread)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                                thread
                                                                                                                thread_dec_eq)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                                thread)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                                thread
                                                                                                                thread_dec_eq)
                                                                                                              monitorT
                                                                                                              monitorT_dec_eq
                                                                                                              monitorT_inhabited
                                                                                                              monitorT_Enum
                                                                                                              pcT
                                                                                                              pcT_dec_eq
                                                                                                              pcT_inhabited
                                                                                                              pcT_Enum
                                                                                                              opT
                                                                                                              opT_dec_eq
                                                                                                              opT_inhabited
                                                                                                              opT_Enum
                                                                                                              kindT
                                                                                                              kindT_dec_eq
                                                                                                              kindT_inhabited
                                                                                                              kindT_Enum
                                                                                                              stageT
                                                                                                              stageT_dec_eq
                                                                                                              stageT_inhabited
                                                                                                              stageT_Enum
                                                                                                              enqT
                                                                                                              enqT_dec_eq
                                                                                                              enqT_inhabited
                                                                                                              enqT_Enum
                                                                                                              deqT
                                                                                                              deqT_dec_eq
                                                                                                              deqT_inhabited
                                                                                                              deqT_Enum
                                                                                                              suspT
                                                                                                              suspT_dec_eq
                                                                                                              suspT_inhabited
                                                                                                              suspT_Enum
                                                                                                              finT
                                                                                                              finT_dec_eq
                                                                                                              finT_inhabited
                                                                                                              finT_Enum
                                                                                                              ckptT
                                                                                                              ckptT_dec_eq
                                                                                                              ckptT_inhabited
                                                                                                              ckptT_Enum
                                                                                                              writerStepT
                                                                                                              writerStepT_dec_eq
                                                                                                              writerStepT_inhabited
                                                                                                              writerStepT_Enum
                                                                                                              readerStepT
                                                                                                              readerStepT_dec_eq
                                                                                                              readerStepT_inhabited
                                                                                                              readerStepT_Enum
                                                                                                              putT
                                                                                                              putT_dec_eq
                                                                                                              putT_inhabited
                                                                                                              putT_Enum
                                                                                                              retT
                                                                                                              retT_dec_eq
                                                                                                              retT_inhabited
                                                                                                              retT_Enum
                                                                                                              χ χ_rep
                                                                                                              χ_rep_lawful
                                                                                                              σ_sub
                                                                                                              ρ_sub th
                                                                                                              st) →
                                                                                                            (@DeadlockFree
                                                                                                              ρ σ thread
                                                                                                              thread_dec_eq
                                                                                                              thread_inhabited
                                                                                                              (Finset
                                                                                                                thread)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq
                                                                                                                thread
                                                                                                                thread_dec_eq)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited
                                                                                                                thread)
                                                                                                              (@_root_.DiskStateQueue.proof_inst.ts
                                                                                                                thread
                                                                                                                thread_dec_eq)
                                                                                                              monitorT
                                                                                                              monitorT_dec_eq
                                                                                                              monitorT_inhabited
                                                                                                              monitorT_Enum
                                                                                                              pcT
                                                                                                              pcT_dec_eq
                                                                                                              pcT_inhabited
                                                                                                              pcT_Enum
                                                                                                              opT
                                                                                                              opT_dec_eq
                                                                                                              opT_inhabited
                                                                                                              opT_Enum
                                                                                                              kindT
                                                                                                              kindT_dec_eq
                                                                                                              kindT_inhabited
                                                                                                              kindT_Enum
                                                                                                              stageT
                                                                                                              stageT_dec_eq
                                                                                                              stageT_inhabited
                                                                                                              stageT_Enum
                                                                                                              enqT
                                                                                                              enqT_dec_eq
                                                                                                              enqT_inhabited
                                                                                                              enqT_Enum
                                                                                                              deqT
                                                                                                              deqT_dec_eq
                                                                                                              deqT_inhabited
                                                                                                              deqT_Enum
                                                                                                              suspT
                                                                                                              suspT_dec_eq
                                                                                                              suspT_inhabited
                                                                                                              suspT_Enum
                                                                                                              finT
                                                                                                              finT_dec_eq
                                                                                                              finT_inhabited
                                                                                                              finT_Enum
                                                                                                              ckptT
                                                                                                              ckptT_dec_eq
                                                                                                              ckptT_inhabited
                                                                                                              ckptT_Enum
                                                                                                              writerStepT
                                                                                                              writerStepT_dec_eq
                                                                                                              writerStepT_inhabited
                                                                                                              writerStepT_Enum
                                                                                                              readerStepT
                                                                                                              readerStepT_dec_eq
                                                                                                              readerStepT_inhabited
                                                                                                              readerStepT_Enum
                                                                                                              putT
                                                                                                              putT_dec_eq
                                                                                                              putT_inhabited
                                                                                                              putT_Enum
                                                                                                              retT
                                                                                                              retT_dec_eq
                                                                                                              retT_inhabited
                                                                                                              retT_Enum
                                                                                                              χ χ_rep
                                                                                                              χ_rep_lawful
                                                                                                              σ_sub
                                                                                                              ρ_sub th
                                                                                                              st) := by
  unveil_named [DQTypeOK_counted, DQOwner_q_type, DQOwner_q, DQOwner_w_type, DQOwner_w, DQOwner_w_writer, DQOwner_r_type, DQOwner_r, DQOwner_r_reader, DQOwner_mu_type, DQOwner_mu, DQBg_writer, DQMain_stage, DQMain_initialStates_pc, DQMain_append_pc, DQMain_putReturn_pc, DQMain_suspend, DQMain_suspending, DQMain_checkpoint, DQMain_resume, DQMain_done, DQWorker_stage, DQWorker_get_pc, DQWorker_got_pc, DQWorker_empty_pc, DQWorker_put_pc, DQWorker_append_pc, DQWorker_putReturn_pc, DQWorker_finish, DQWorker_done, DQWaiters_q_worker, DQWaiters_q_pc, DQWaiters_w, DQWaiters_r_reader, DQWaiters_r_pc, DQWaiters_mu_main, DQWaiters_mu_pc, DQWaiters_counted, DQProto_finish_q, DQProto_stop_free, DQProto_mu_waiter_live, DQProto_mu_waiter_finished, DQProto_main_done, DQProto_worker_done_finish, DQProto_worker_done_writer, DQProto_await, DQProto_writer_exited, DQProto_writer_done, DQProto_finishing, DQProto_init_workers_pc] (assumptions := [workers_in_clients, background_distinct, main_client_not_worker, clients_are_workers_and_main, workers_nonempty])
  by_contra hne
  obtain ⟨hWR, hWC, hRC⟩ := h_background_distinct
  obtain ⟨hMW, hMR, hMC, hMws⟩ := h_main_client_not_worker
  have hMcl : ¬th.mainT = th.writerT ∧ ¬th.mainT = th.readerT ∧ ¬th.mainT = th.cleanerT := ⟨hMW, hMR, hMC⟩
  have hcl : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) → q ∈ th.workers ∨ q = th.mainT :=
    fun q h => (h_clients_are_workers_and_main q).mp h
  -- a client witness
  have wit_client : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      ¬st.pc q = PcExited →
      st.waiters Mq q = false → st.waiters Mw q = false → st.waiters Mmu q = false →
      (st.pc q = PcIdle ∨ st.pc q = PcWaitQ ∨ st.pc q = PcRecheck → st.ownerSet Mq = true → st.owner Mq = q) →
      (st.pc q = PcOfferEnter ∨ st.pc q = PcAwaitEnter ∨ st.pc q = PcWaitW ∨ st.pc q = PcFinishWriter → st.ownerSet Mw = true → st.owner Mw = q) →
      (st.pc q = PcTakeEnter ∨ st.pc q = PcFinishReader → st.ownerSet Mr = true → st.owner Mr = q) →
      (st.pc q = PcAnnounce ∨ st.pc q = PcFinishMu ∨ st.pc q = PcBarrier ∨ st.pc q = PcWaitMu → st.ownerSet Mmu = true → st.owner Mmu = q) →
      False := by
    intro q hc hact hex hwq hww hwmu rq rw' rr rmu
    apply hne
    refine Or.inr ⟨q, ⟨hex, fun _ _ _ => hact.1, hact.2⟩, ?_, ?_, fun hcq => absurd hcq hc.2.2⟩
    · intro x
      rcases monitorT_EnumClass.complete x with rfl | rfl | rfl | rfl
      · exact hwq
      · exact hww
      · cases h : st.waiters Mr q
        · rfl
        · exact absurd (h_DQWaiters_r_reader q h) hc.2.1
      · exact hwmu
    · intro x hx
      rcases hx with ⟨rfl, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩
      · exact rq h
      · exact rw' h
      · exact rr h
      · exact rmu h
      · exact absurd h1 hc.1
      · exact absurd h1 hc.2.1
      · exact absurd h1 hc.1
  have mfree : st.ownerSet Mq = false → ¬st.stage th.mainT = SDone → (st.pc th.mainT = PcIdle ∨ st.pc th.mainT = PcBarrier ∨ st.pc th.mainT = PcBarrierMu ∨ st.pc th.mainT = PcWaitMu ∨ st.pc th.mainT = PcRecheck ∨ st.pc th.mainT = PcBarrierDone ∨ st.pc th.mainT = PcCheckpoint ∨ st.pc th.mainT = PcCommit) := by
    intro hfree hnd
    have hqM := h_DQOwner_q th.mainT hMW hMR hMC
    clear * - hfree hnd hqM h_DQMain_stage h_DQMain_initialStates_pc h_DQMain_append_pc h_DQMain_putReturn_pc h_DQMain_suspend h_DQMain_suspending h_DQMain_checkpoint h_DQMain_resume
    grind
  have wfree : ∀ w ∈ th.workers, st.ownerSet Mq = false → ¬st.stage w = SDone → (st.pc w = PcIdle ∨ st.pc w = PcWaitQ ∨ st.pc w = PcFinishWriter ∨ st.pc w = PcFinishReader ∨ st.pc w = PcFinishReaderEnd ∨ st.pc w = PcFinishCleaner) := by
    intro w hw hfree hnd
    have hc := h_workers_in_clients w hw
    have hq := h_DQOwner_q w hc.1 hc.2.1 hc.2.2
    have h1 := h_DQWorker_stage w hw
    have h2 := h_DQWorker_get_pc w hw
    have h3 := h_DQWorker_got_pc w hw
    have h4 := h_DQWorker_empty_pc w hw
    have h5 := h_DQWorker_put_pc w hw
    have h6 := h_DQWorker_append_pc w hw
    have h7 := h_DQWorker_putReturn_pc w hw
    have h8 := h_DQWorker_finish w hw
    clear * - hfree hnd hq h1 h2 h3 h4 h5 h6 h7 h8
    grind
  -- activity of a client not at PcIdle
  have actNI : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) → ¬st.pc q = PcIdle →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) := by
    intro q hc hni
    rcases hcl q hc with hw | rfl
    · exact ⟨fun hs => hni (h_DQWorker_done q hw hs), fun _ =>
        ⟨fun hs => hni (h_DQProto_init_workers_pc (Or.inl hs) q hw),
         fun hs => hni (h_DQProto_init_workers_pc (Or.inr (Or.inl hs)) q hw),
         fun hs => hni (h_DQProto_init_workers_pc (Or.inr (Or.inr hs)) q hw)⟩⟩
    · exact ⟨fun hs => hni (h_DQMain_done hs), fun hw => absurd hw hMws⟩
  -- witness classes
  have wU : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      (st.pc q = PcCall ∨ st.pc q = PcFilledReturn ∨ st.pc q = PcAnnounced ∨ st.pc q = PcOffer ∨ st.pc q = PcOfferFlushed ∨ st.pc q = PcOffered ∨ st.pc q = PcAwait ∨ st.pc q = PcFillReady ∨ st.pc q = PcTake ∨ st.pc q = PcFilled ∨ st.pc q = PcFinish ∨ st.pc q = PcFinishEnd ∨ st.pc q = PcSuspend ∨ st.pc q = PcBarrierMu ∨ st.pc q = PcBarrierDone ∨ st.pc q = PcCheckpoint ∨ st.pc q = PcCommit ∨ st.pc q = PcFinishReaderEnd ∨ st.pc q = PcFinishCleaner) → False := by
    intro q hc hact hU
    apply wit_client q hc hact
    · intro h; clear * - hU h; grind (splits := 40)
    · cases h : st.waiters Mq q
      · rfl
      · have h1 := h_DQWaiters_q_pc q h; clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mw q
      · rfl
      · rcases h_DQWaiters_w q h with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 hc.1
        · clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mmu q
      · rfl
      · have h1 := h_DQWaiters_mu_main q h
        have h2 := h_DQWaiters_mu_pc q h
        rw [h1] at hU; clear * - hU h2; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
  have wIdleQ : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      (st.pc q = PcIdle ∨ st.pc q = PcWaitQ ∨ st.pc q = PcRecheck) → st.ownerSet Mq = false → st.waiters Mq q = false → False := by
    intro q hc hact hU hfree hwq
    apply wit_client q hc hact
    · intro h; clear * - hU h; grind (splits := 40)
    · exact hwq
    · cases h : st.waiters Mw q
      · rfl
      · rcases h_DQWaiters_w q h with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 hc.1
        · clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mmu q
      · rfl
      · have h1 := h_DQWaiters_mu_main q h
        have h2 := h_DQWaiters_mu_pc q h
        rw [h1] at hU; clear * - hU h2; grind (splits := 40)
    · intro _ h; rw [hfree] at h; exact absurd h (by simp)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
  have wMw : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      (st.pc q = PcOfferEnter ∨ st.pc q = PcAwaitEnter ∨ st.pc q = PcWaitW ∨ st.pc q = PcFinishWriter) → st.ownerSet Mw = false → st.waiters Mw q = false → False := by
    intro q hc hact hU hfree hww
    apply wit_client q hc hact
    · intro h; clear * - hU h; grind (splits := 40)
    · cases h : st.waiters Mq q
      · rfl
      · have h1 := h_DQWaiters_q_pc q h; clear * - hU h1; grind (splits := 40)
    · exact hww
    · cases h : st.waiters Mmu q
      · rfl
      · have h1 := h_DQWaiters_mu_main q h
        have h2 := h_DQWaiters_mu_pc q h
        rw [h1] at hU; clear * - hU h2; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro _ h; rw [hfree] at h; exact absurd h (by simp)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
  have wMr : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      (st.pc q = PcTakeEnter ∨ st.pc q = PcFinishReader) → st.ownerSet Mr = false → False := by
    intro q hc hact hU hfree
    apply wit_client q hc hact
    · intro h; clear * - hU h; grind (splits := 40)
    · cases h : st.waiters Mq q
      · rfl
      · have h1 := h_DQWaiters_q_pc q h; clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mw q
      · rfl
      · rcases h_DQWaiters_w q h with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 hc.1
        · clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mmu q
      · rfl
      · have h1 := h_DQWaiters_mu_main q h
        have h2 := h_DQWaiters_mu_pc q h
        rw [h1] at hU; clear * - hU h2; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro _ h; rw [hfree] at h; exact absurd h (by simp)
    · intro h; clear * - hU h; grind (splits := 40)
  have wMmu : ∀ q, (¬q = th.writerT ∧ ¬q = th.readerT ∧ ¬q = th.cleanerT) →
      (¬st.stage q = SDone ∧ (q ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn)) →
      (st.pc q = PcAnnounce ∨ st.pc q = PcFinishMu ∨ st.pc q = PcBarrier ∨ st.pc q = PcWaitMu) → st.ownerSet Mmu = false → st.waiters Mmu q = false → False := by
    intro q hc hact hU hfree hwmu
    apply wit_client q hc hact
    · intro h; clear * - hU h; grind (splits := 40)
    · cases h : st.waiters Mq q
      · rfl
      · have h1 := h_DQWaiters_q_pc q h; clear * - hU h1; grind (splits := 40)
    · cases h : st.waiters Mw q
      · rfl
      · rcases h_DQWaiters_w q h with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 hc.1
        · clear * - hU h1; grind (splits := 40)
    · exact hwmu
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro h; clear * - hU h; grind (splits := 40)
    · intro _ h; rw [hfree] at h; exact absurd h (by simp)
  -- the writer as witness
  have wW : ¬st.pc th.writerT = PcExited → st.waiters Mw th.writerT = false →
      (st.pc th.writerT = PcNew ∨ st.pc th.writerT = PcWait → st.ownerSet Mw = true → st.owner Mw = th.writerT) →
      (st.pc th.writerT = PcRun ∧ ¬st.writerFile = -1 → st.ownerSet Mr = true → st.owner Mr = th.writerT) → False := by
    intro hex hww rW rR
    apply hne
    refine Or.inr ⟨th.writerT, ⟨hex, fun h => absurd rfl h, fun hw => absurd rfl (h_workers_in_clients _ hw).1⟩, ?_, ?_, fun hc => absurd hc hWC⟩
    · intro x
      rcases monitorT_EnumClass.complete x with rfl | rfl | rfl | rfl
      · cases h : st.waiters Mq th.writerT
        · rfl
        · exact absurd rfl (h_workers_in_clients _ (h_DQWaiters_q_worker _ h)).1
      · exact hww
      · cases h : st.waiters Mr th.writerT
        · rfl
        · exact absurd (h_DQWaiters_r_reader _ h) hWR
      · cases h : st.waiters Mmu th.writerT
        · rfl
        · exact absurd (h_DQWaiters_mu_main _ h).symm hMW
    · intro x hx
      rcases hx with ⟨rfl, hc, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -, h⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, -, h⟩
      · exact absurd rfl hc.1
      · have hb := h_DQBg_writer; clear * - hb h; grind (splits := 40)
      · have hb := h_DQBg_writer; clear * - hb h; grind (splits := 40)
      · have hb := h_DQBg_writer; clear * - hb h; grind (splits := 40)
      · exact rW h
      · exact absurd h1 hWR
      · exact rR h
  -- the reader, holding Mr, as witness
  have wR : st.ownerSet Mr = true → st.owner Mr = th.readerT → False := by
    intro ho hr
    have hpcR := h_DQOwner_r_reader.mp ⟨ho, hr⟩
    apply hne
    refine Or.inr ⟨th.readerT, ⟨?_, fun _ h => absurd rfl h, fun hw => absurd rfl (h_workers_in_clients _ hw).2.1⟩, ?_, ?_, fun hc => absurd hc hRC⟩
    · intro h; clear * - hpcR h; grind (splits := 40)
    · intro x
      rcases monitorT_EnumClass.complete x with rfl | rfl | rfl | rfl
      · cases h : st.waiters Mq th.readerT
        · rfl
        · exact absurd rfl (h_workers_in_clients _ (h_DQWaiters_q_worker _ h)).2.1
      · cases h : st.waiters Mw th.readerT
        · rfl
        · rcases h_DQWaiters_w _ h with ⟨h1, -⟩ | ⟨hc, -⟩
          · exact absurd h1.symm hWR
          · exact absurd rfl hc.2.1
      · cases h : st.waiters Mr th.readerT
        · rfl
        · have h1 := h_DQWaiters_r_pc _ h; clear * - hpcR h1; grind (splits := 40)
      · cases h : st.waiters Mmu th.readerT
        · rfl
        · exact absurd (h_DQWaiters_mu_main _ h).symm hMR
    · intro x hx
      rcases hx with ⟨rfl, hc, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, -, h⟩ | ⟨rfl, h1, _⟩
      · exact absurd rfl hc.2.1
      · clear * - hpcR h; grind (splits := 40)
      · exact fun _ => hr
      · clear * - hpcR h; grind (splits := 40)
      · exact absurd h1.symm hWR
      · exact fun _ => hr
      · exact absurd h1.symm hWR
  -- a held monitor other than Mq gives a witness
  have mrHeld : st.ownerSet Mr = true → False := by
    intro ho
    rcases h_DQOwner_r_type ho with hc | hr
    · have hpc := (h_DQOwner_r _ hc.1 hc.2.1 hc.2.2).mp ⟨ho, rfl⟩
      have hni : ¬st.pc (st.owner Mr) = PcIdle := by intro h; clear * - hpc h; grind (splits := 40)
      exact wU _ hc (actNI _ hc hni) (by rcases hpc with h | h <;> simp [h])
    · exact wR ho hr
  have wWhold : st.pc th.writerT = PcRun ∨ st.pc th.writerT = PcPublished → False := by
    intro hpcW
    by_cases hmr : st.ownerSet Mr = true
    · exact mrHeld hmr
    · apply wW
      · intro h; clear * - hpcW h; grind (splits := 40)
      · cases h : st.waiters Mw th.writerT
        · rfl
        · rcases h_DQWaiters_w _ h with ⟨-, h1, -⟩ | ⟨hc, -⟩
          · clear * - hpcW h1; grind (splits := 40)
          · exact absurd rfl hc.1
      · intro h; clear * - hpcW h; grind (splits := 40)
      · intro _ h; exact absurd h hmr
  have mwHeld : st.ownerSet Mw = true → False := by
    intro ho
    rcases h_DQOwner_w_type ho with hc | hw
    · have hpc := (h_DQOwner_w _ hc.1 hc.2.1 hc.2.2).mp ⟨ho, rfl⟩
      have hni : ¬st.pc (st.owner Mw) = PcIdle := by intro h; clear * - hpc h; grind (splits := 40)
      exact wU _ hc (actNI _ hc hni) (by rcases hpc with h | h | h <;> simp [h])
    · exact wWhold (h_DQOwner_w_writer.mp ⟨ho, hw⟩)
  have mmuHeld : st.ownerSet Mmu = true → False := by
    intro ho
    have hc := h_DQOwner_mu_type ho
    have hpc := (h_DQOwner_mu _ hc.1 hc.2.1 hc.2.2).mp ⟨ho, rfl⟩
    have hni : ¬st.pc (st.owner Mmu) = PcIdle := by intro h; clear * - hpc h; grind (splits := 40)
    exact wU _ hc (actNI _ hc hni) (by simp [hpc])
  -- the writer when Mw is free and the writer does not hold it
  have wWfree : (st.pc th.writerT = PcNew ∨ st.pc th.writerT = PcWait) → st.ownerSet Mw = false → st.waiters Mw th.writerT = false → False := by
    intro hpcW hmw hww
    apply wW
    · intro h; clear * - hpcW h; grind (splits := 40)
    · exact hww
    · intro _ h; rw [hmw] at h; exact absurd h (by simp)
    · intro h; clear * - hpcW h; grind (splits := 40)
  by_cases hq : st.ownerSet Mq = true
  · -- Mq is held by a client H at a holding pc
    have hHc := h_DQOwner_q_type hq
    have hHpc := (h_DQOwner_q _ hHc.1 hHc.2.1 hHc.2.2).mp ⟨hq, rfl⟩
    have hHni : ¬st.pc (st.owner Mq) = PcIdle := by intro h; clear * - hHpc h; grind (splits := 40)
    have hHact := actNI _ hHc hHni
    have hwmuH : st.pc (st.owner Mq) ≠ PcWaitMu → st.waiters Mmu (st.owner Mq) = false := by
      intro hne'
      cases h : st.waiters Mmu (st.owner Mq)
      · rfl
      · have h1 := h_DQWaiters_mu_main _ h
        have h2 := h_DQWaiters_mu_pc _ h
        rw [← h1] at h2; exact absurd h2 hne'
    have hwwH : st.pc (st.owner Mq) ≠ PcWaitW → st.waiters Mw (st.owner Mq) = false := by
      intro hne'
      cases h : st.waiters Mw (st.owner Mq)
      · rfl
      · rcases h_DQWaiters_w _ h with ⟨h1, -⟩ | ⟨-, h1, -⟩
        · exact absurd h1 hHc.1
        · exact absurd h1 hne'
    rcases hHpc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
    · -- PcAnnounce
      by_cases hmu : st.ownerSet Mmu = true
      · exact mmuHeld hmu
      · exact wMmu _ hHc hHact (by simp [h]) (by simpa using hmu) (hwmuH (by rw [h]; clear * -; grind))
    · exact wU _ hHc hHact (by simp [h])
    · -- PcOfferEnter
      by_cases hmw : st.ownerSet Mw = true
      · exact mwHeld hmw
      · exact wMw _ hHc hHact (by simp [h]) (by simpa using hmw) (hwwH (by rw [h]; clear * -; grind))
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
    · -- PcAwaitEnter
      by_cases hmw : st.ownerSet Mw = true
      · exact mwHeld hmw
      · exact wMw _ hHc hHact (by simp [h]) (by simpa using hmw) (hwwH (by rw [h]; clear * -; grind))
    · exact wU _ hHc hHact (by simp [h])
    · -- PcWaitW
      by_cases hmw : st.ownerSet Mw = true
      · exact mwHeld hmw
      · have hmw' : st.ownerSet Mw = false := by simpa using hmw
        cases hwt : st.waiters Mw (st.owner Mq)
        · exact wMw _ hHc hHact (by simp [h]) hmw' hwt
        · have hwf : ¬st.writerFile = -1 := by
            rcases h_DQWaiters_w _ hwt with ⟨h1, -⟩ | ⟨-, -, h1⟩
            · exact absurd h1 hHc.1
            · exact h1
          have hfin : st.finish = false := h_DQProto_await _ hHc.1 hHc.2.1 hHc.2.2 (Or.inr (Or.inr h))
          have hwwW : st.waiters Mw th.writerT = false := by
            cases h2 : st.waiters Mw th.writerT
            · rfl
            · rcases h_DQWaiters_w _ h2 with ⟨-, -, h3, -⟩ | ⟨hc, -⟩
              · exact absurd h3 hwf
              · exact absurd rfl hc.1
          rcases h_DQBg_writer with hW|hW|hW|hW|hW
          · exact wWfree (Or.inl hW) hmw' hwwW
          · exact wWhold (Or.inl hW)
          · exact wWfree (Or.inr hW) hmw' hwwW
          · exact wWhold (Or.inr hW)
          · have h3 := h_DQProto_writer_done (h_DQProto_writer_exited hW)
            rw [hfin] at h3; exact absurd h3 (by simp)
    · exact wU _ hHc hHact (by simp [h])
    · -- PcTakeEnter
      by_cases hmr : st.ownerSet Mr = true
      · exact mrHeld hmr
      · exact wMr _ hHc hHact (by simp [h]) (by simpa using hmr)
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
    · -- PcFinishMu
      by_cases hmu : st.ownerSet Mmu = true
      · exact mmuHeld hmu
      · exact wMmu _ hHc hHact (by simp [h]) (by simpa using hmu) (hwmuH (by rw [h]; clear * -; grind))
    · exact wU _ hHc hHact (by simp [h])
    · exact wU _ hHc hHact (by simp [h])
  · -- Mq is free
    have hfree : st.ownerSet Mq = false := by simpa using hq
    have hnoq : ∀ w ∈ th.workers, (st.pc w = PcCall ∨ st.pc w = PcFilledReturn ∨ st.pc w = PcAnnounce ∨ st.pc w = PcAnnounced ∨ st.pc w = PcOfferEnter ∨ st.pc w = PcOffer ∨ st.pc w = PcOfferFlushed ∨ st.pc w = PcOffered ∨ st.pc w = PcAwaitEnter ∨ st.pc w = PcAwait ∨ st.pc w = PcWaitW ∨ st.pc w = PcFillReady ∨ st.pc w = PcTakeEnter ∨ st.pc w = PcTake ∨ st.pc w = PcFilled ∨ st.pc w = PcFinish ∨ st.pc w = PcFinishMu ∨ st.pc w = PcFinishEnd ∨ st.pc w = PcSuspend) → False := by
      intro w hw hp
      have hc := h_workers_in_clients w hw
      have h1 := ((h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr hp).1
      rw [hfree] at h1; exact absurd h1 (by simp)
    by_cases hMd : st.stage th.mainT = SDone
    · -- main is done
      have hMni : ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn := by
        rw [hMd]; clear * -; grind (splits := 40)
      by_cases hfin : st.finish = true
      · by_cases hall : ∀ w ∈ th.workers, st.stage w = SDone
        · obtain ⟨w0, hw0⟩ := h_workers_nonempty
          have hwd := h_DQProto_worker_done_writer w0 hw0 (hall w0 hw0)
          have hwwW : st.waiters Mw th.writerT = false := by
            cases h2 : st.waiters Mw th.writerT
            · rfl
            · rcases h_DQWaiters_w _ h2 with ⟨-, -, -, h3⟩ | ⟨hc, -⟩
              · rw [hwd] at h3; exact absurd h3 (by simp)
              · exact absurd rfl hc.1
          rcases h_DQBg_writer with hW|hW|hW|hW|hW
          · by_cases hmw : st.ownerSet Mw = true
            · exact mwHeld hmw
            · exact wWfree (Or.inl hW) (by simpa using hmw) hwwW
          · exact wWhold (Or.inl hW)
          · by_cases hmw : st.ownerSet Mw = true
            · exact mwHeld hmw
            · exact wWfree (Or.inr hW) (by simpa using hmw) hwwW
          · exact wWhold (Or.inr hW)
          · apply hne
            refine Or.inl ⟨fun p h1 h2 h3 => ?_, hW⟩
            rcases hcl p ⟨h1, h2, h3⟩ with hw | rfl
            · exact hall p hw
            · exact hMd
        · push_neg at hall
          obtain ⟨w, hw, hwnd⟩ := hall
          have hc := h_workers_in_clients w hw
          have hwq : st.waiters Mq w = false := h_DQProto_finish_q hfin w
          rcases wfree w hw hfree hwnd with h1|h1|h1|h1|h1|h1
          · exact wIdleQ w hc ⟨hwnd, fun _ => hMni⟩ (Or.inl h1) hfree hwq
          · exact wIdleQ w hc ⟨hwnd, fun _ => hMni⟩ (Or.inr (Or.inl h1)) hfree hwq
          · by_cases hmw : st.ownerSet Mw = true
            · exact mwHeld hmw
            · have hww : st.waiters Mw w = false := by
                cases h2 : st.waiters Mw w
                · rfl
                · rcases h_DQWaiters_w _ h2 with ⟨h3, -⟩ | ⟨-, h3, -⟩
                  · exact absurd h3 hc.1
                  · rw [h1] at h3; clear * - h3; grind (splits := 40)
              exact wMw w hc ⟨hwnd, fun _ => hMni⟩ (by simp [h1]) (by simpa using hmw) hww
          · by_cases hmr : st.ownerSet Mr = true
            · exact mrHeld hmr
            · exact wMr w hc ⟨hwnd, fun _ => hMni⟩ (by simp [h1]) (by simpa using hmr)
          · exact wU w hc ⟨hwnd, fun _ => hMni⟩ (by simp [h1])
          · exact wU w hc ⟨hwnd, fun _ => hMni⟩ (by simp [h1])
      · have hfin' : st.finish = false := by simpa using hfin
        have hstop : st.stop = false := by
          rcases h_DQProto_main_done hMd with h1 | h1
          · exact h1
          · exact absurd h1 hfin
        obtain ⟨w, hw, hwq⟩ := h_DQProto_stop_free hstop
        have hc := h_workers_in_clients w hw
        have hwnd : ¬st.stage w = SDone := fun hs => hfin (h_DQProto_worker_done_finish w hw hs)
        rcases wfree w hw hfree hwnd with h1|h1|h1|h1|h1|h1
        · exact wIdleQ w hc ⟨hwnd, fun _ => hMni⟩ (Or.inl h1) hfree hwq
        · exact wIdleQ w hc ⟨hwnd, fun _ => hMni⟩ (Or.inr (Or.inl h1)) hfree hwq
        · exact hfin (h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]))
        · exact hfin (h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]))
        · exact hfin (h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]))
        · exact hfin (h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]))
    · -- main is active
      have hMact : ¬st.stage th.mainT = SDone ∧ (th.mainT ∈ th.workers → ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn) :=
        ⟨hMd, fun hw => absurd hw hMws⟩
      have hwqM : st.waiters Mq th.mainT = false := by
        cases h : st.waiters Mq th.mainT
        · rfl
        · exact absurd (h_DQWaiters_q_worker _ h) hMws
      rcases mfree hfree hMd with h|h|h|h|h|h|h|h
      · exact wIdleQ _ hMcl hMact (Or.inl h) hfree hwqM
      · -- PcBarrier
        by_cases hmu : st.ownerSet Mmu = true
        · exact mmuHeld hmu
        · have hwm : st.waiters Mmu th.mainT = false := by
            cases h2 : st.waiters Mmu th.mainT
            · rfl
            · have h3 := h_DQWaiters_mu_pc _ h2; rw [h] at h3; clear * - h3; grind (splits := 40)
          exact wMmu _ hMcl hMact (by simp [h]) (by simpa using hmu) hwm
      · exact wU _ hMcl hMact (by simp [h])
      · -- PcWaitMu
        by_cases hmu : st.ownerSet Mmu = true
        · exact mmuHeld hmu
        · cases hwm : st.waiters Mmu th.mainT
          · exact wMmu _ hMcl hMact (by simp [h]) (by simpa using hmu) hwm
          · -- main waits on Mmu with Mq free: a worker outside `counted` is at PcIdle
            have hfin : st.finish = false := by
              cases hf : st.finish
              · rfl
              · obtain ⟨w, hw, hpw⟩ := h_DQProto_mu_waiter_finished hwm hf
                exact (hnoq w hw (by simp [hpw])).elim
            have hcard : st.counted.card < th.workers.card := by
              rcases h_DQProto_mu_waiter_live hwm hfin with h1 | ⟨w, hw, hpw⟩
              · exact h1
              · exact (hnoq w hw (by simp [hpw])).elim
            obtain ⟨w, hw, hwc⟩ : ∃ w ∈ th.workers, w ∉ st.counted := by
              by_contra hcon
              push_neg at hcon
              have h1 := Finset.card_le_card (show th.workers ⊆ st.counted from fun x hx => hcon x hx)
              omega
            have hc := h_workers_in_clients w hw
            have hwnd : ¬st.stage w = SDone := fun hs => by
              have h1 := h_DQProto_worker_done_finish w hw hs
              rw [hfin] at h1; exact absurd h1 (by simp)
            have hMni : ¬st.stage th.mainT = SInitialStates ∧ ¬st.stage th.mainT = SAppend ∧ ¬st.stage th.mainT = SPutReturn := by
              refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
              · have h1 := h_DQMain_initialStates_pc hs; clear * - h1 h; grind (splits := 40)
              · have h1 := h_DQMain_append_pc hs; clear * - h1 h; grind (splits := 40)
              · have h1 := h_DQMain_putReturn_pc hs; clear * - h1 h; grind (splits := 40)
            have hcnt := (h_DQWaiters_counted w hw).not.mp hwc
            have hwq : st.waiters Mq w = false := by
              cases h2 : st.waiters Mq w
              · rfl
              · exact absurd (Or.inl (h_DQWaiters_q_pc w h2)) hcnt
            rcases wfree w hw hfree hwnd with h1|h1|h1|h1|h1|h1
            · exact wIdleQ w hc ⟨hwnd, fun _ => hMni⟩ (Or.inl h1) hfree hwq
            · exact absurd (Or.inl h1) hcnt
            · have h2 := h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]); rw [hfin] at h2; exact absurd h2 (by simp)
            · have h2 := h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]); rw [hfin] at h2; exact absurd h2 (by simp)
            · have h2 := h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]); rw [hfin] at h2; exact absurd h2 (by simp)
            · have h2 := h_DQProto_finishing w hc.1 hc.2.1 hc.2.2 (by simp [h1]); rw [hfin] at h2; exact absurd h2 (by simp)
      · exact wIdleQ _ hMcl hMact (Or.inr (Or.inr h)) hfree hwqM
      · exact wU _ hMcl hMact (by simp [h])
      · exact wU _ hMcl hMact (by simp [h])
      · exact wU _ hMcl hMact (by simp [h])

@[veil]
theorem WorkerGetDequeue_DQProto_stop_free (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (monitorT : Type)
    [monitorT_dec_eq : DecidableEq.{1} monitorT] [monitorT_inhabited : Inhabited.{1} monitorT]
    [monitorT_Enum : @monitorT_EnumClass monitorT] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (opT : Type) [opT_dec_eq : DecidableEq.{1} opT]
    [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT] (kindT : Type)
    [kindT_dec_eq : DecidableEq.{1} kindT] [kindT_inhabited : Inhabited.{1} kindT] [kindT_Enum : @kindT_EnumClass kindT]
    (stageT : Type) [stageT_dec_eq : DecidableEq.{1} stageT] [stageT_inhabited : Inhabited.{1} stageT]
    [stageT_Enum : @stageT_EnumClass stageT] (enqT : Type) [enqT_dec_eq : DecidableEq.{1} enqT]
    [enqT_inhabited : Inhabited.{1} enqT] [enqT_Enum : @enqT_EnumClass enqT] (deqT : Type)
    [deqT_dec_eq : DecidableEq.{1} deqT] [deqT_inhabited : Inhabited.{1} deqT] [deqT_Enum : @deqT_EnumClass deqT]
    (suspT : Type) [suspT_dec_eq : DecidableEq.{1} suspT] [suspT_inhabited : Inhabited.{1} suspT]
    [suspT_Enum : @suspT_EnumClass suspT] (finT : Type) [finT_dec_eq : DecidableEq.{1} finT]
    [finT_inhabited : Inhabited.{1} finT] [finT_Enum : @finT_EnumClass finT] (ckptT : Type)
    [ckptT_dec_eq : DecidableEq.{1} ckptT] [ckptT_inhabited : Inhabited.{1} ckptT] [ckptT_Enum : @ckptT_EnumClass ckptT]
    (writerStepT : Type) [writerStepT_dec_eq : DecidableEq.{1} writerStepT]
    [writerStepT_inhabited : Inhabited.{1} writerStepT] [writerStepT_Enum : @writerStepT_EnumClass writerStepT]
    (readerStepT : Type) [readerStepT_dec_eq : DecidableEq.{1} readerStepT]
    [readerStepT_inhabited : Inhabited.{1} readerStepT] [readerStepT_Enum : @readerStepT_EnumClass readerStepT]
    (putT : Type) [putT_dec_eq : DecidableEq.{1} putT] [putT_inhabited : Inhabited.{1} putT]
    [putT_Enum : @putT_EnumClass putT] (retT : Type) [retT_dec_eq : DecidableEq.{1} retT]
    [retT_inhabited : Inhabited.{1} retT] [retT_Enum : @retT_EnumClass retT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT
          putT retT)
        ρ]
    [signal_dec_0 :
      veil_delta%
        @DiskStateQueue.signal._veil_dec_type_0 monitorT χ thread (Finset thread) pcT opT kindT stageT enqT deqT suspT
          finT ckptT writerStepT readerStepT putT retT χ_rep] :
    ∀ (p : thread) (d : deqT),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WorkerGetDequeue.ext ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub signal_dec_0 p d)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@DQProto_stop_free ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [DQProto_stop_free, DQProto_announce_stop, DQWaiters_counted, DQWaiters_q_pc] (assumptions := [main_client_not_worker])
  have iteI : ∀ {c : Prop} {inst : Decidable c} {A B : Prop}, (c → A) → (¬c → B) → (@ite Prop c inst A B) := by
    intro c inst A B h1 h2
    by_cases hc : c
    · rw [if_pos hc]; exact h1 hc
    · rw [if_neg hc]; exact h2 hc
  intro hpw _ _ _ _
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DRemove
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnLive
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnFinished
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DCountLast
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAnnounceLast
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWorker
    intro _ _ _ hpre hs
    rcases hpre with hpa | ⟨_, _, _, hcard⟩
    · have h1 := h_DQProto_announce_stop p hpw (Or.inr hpa)
      rw [hs] at h1; exact absurd h1 (by simp)
    · by_contra hcon
      have hsub : th.workers ⊆ insert p st.counted := by
        intro w hw
        by_cases hpw' : p = w
        · rw [hpw']; exact Finset.mem_insert_self w _
        · apply Finset.mem_insert_of_mem
          have hwt : st.waiters Mq w = true := by
            cases h : st.waiters Mq w
            · exact (hcon ⟨w, hw, hpw', h⟩).elim
            · rfl
          exact (h_DQWaiters_counted w hw).mpr (Or.inl (h_DQWaiters_q_pc w hwt))
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le p st.counted
      omega
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWorker
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartAwait
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWriterCaller
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAwaitDone
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeLoad
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterReader
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeFile
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeDirect
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeEmpty
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))
  -- DAdvanceFilled
  intros
  try (refine iteI (fun _ => ?_) (fun _ => ?_))
  all_goals (intros; first | exact h_DQProto_stop_free ‹_› | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun _ => hw1'⟩) | (obtain ⟨w1, hw1, hw1'⟩ := h_DQProto_stop_free ‹_›; exact ⟨w1, hw1, fun h => absurd h (by clear * -; grind), hw1'⟩))

@[veil]
theorem WorkerGetDequeue_DQProto_announce_counted (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (monitorT : Type)
    [monitorT_dec_eq : DecidableEq.{1} monitorT] [monitorT_inhabited : Inhabited.{1} monitorT]
    [monitorT_Enum : @monitorT_EnumClass monitorT] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (opT : Type) [opT_dec_eq : DecidableEq.{1} opT]
    [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT] (kindT : Type)
    [kindT_dec_eq : DecidableEq.{1} kindT] [kindT_inhabited : Inhabited.{1} kindT] [kindT_Enum : @kindT_EnumClass kindT]
    (stageT : Type) [stageT_dec_eq : DecidableEq.{1} stageT] [stageT_inhabited : Inhabited.{1} stageT]
    [stageT_Enum : @stageT_EnumClass stageT] (enqT : Type) [enqT_dec_eq : DecidableEq.{1} enqT]
    [enqT_inhabited : Inhabited.{1} enqT] [enqT_Enum : @enqT_EnumClass enqT] (deqT : Type)
    [deqT_dec_eq : DecidableEq.{1} deqT] [deqT_inhabited : Inhabited.{1} deqT] [deqT_Enum : @deqT_EnumClass deqT]
    (suspT : Type) [suspT_dec_eq : DecidableEq.{1} suspT] [suspT_inhabited : Inhabited.{1} suspT]
    [suspT_Enum : @suspT_EnumClass suspT] (finT : Type) [finT_dec_eq : DecidableEq.{1} finT]
    [finT_inhabited : Inhabited.{1} finT] [finT_Enum : @finT_EnumClass finT] (ckptT : Type)
    [ckptT_dec_eq : DecidableEq.{1} ckptT] [ckptT_inhabited : Inhabited.{1} ckptT] [ckptT_Enum : @ckptT_EnumClass ckptT]
    (writerStepT : Type) [writerStepT_dec_eq : DecidableEq.{1} writerStepT]
    [writerStepT_inhabited : Inhabited.{1} writerStepT] [writerStepT_Enum : @writerStepT_EnumClass writerStepT]
    (readerStepT : Type) [readerStepT_dec_eq : DecidableEq.{1} readerStepT]
    [readerStepT_inhabited : Inhabited.{1} readerStepT] [readerStepT_Enum : @readerStepT_EnumClass readerStepT]
    (putT : Type) [putT_dec_eq : DecidableEq.{1} putT] [putT_inhabited : Inhabited.{1} putT]
    [putT_Enum : @putT_EnumClass putT] (retT : Type) [retT_dec_eq : DecidableEq.{1} retT]
    [retT_inhabited : Inhabited.{1} retT] [retT_Enum : @retT_EnumClass retT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT
          putT retT)
        ρ]
    [signal_dec_0 :
      veil_delta%
        @DiskStateQueue.signal._veil_dec_type_0 monitorT χ thread (Finset thread) pcT opT kindT stageT enqT deqT suspT
          finT ckptT writerStepT readerStepT putT retT χ_rep] :
    ∀ (p : thread) (d : deqT),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WorkerGetDequeue.ext ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub signal_dec_0 p d)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@DQProto_announce_counted ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [DQProto_announce_counted, DQOwner_q, DQTypeOK_counted] (assumptions := [workers_in_clients])
  have iteI : ∀ {c : Prop} {inst : Decidable c} {A B : Prop}, (c → A) → (¬c → B) → (@ite Prop c inst A B) := by
    intro c inst A B h1 h2
    by_cases hc : c
    · rw [if_pos hc]; exact h1 hc
    · rw [if_neg hc]; exact h2 hc
  intro hpw _ _ _ _
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DRemove
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnLive
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnFinished
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DCountLast
    intro _ _ _ _ _ _ _ _ hpc hcard w hw h
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact hpw
      · exact h_DQTypeOK_counted x hx
    · rw [Finset.card_insert_of_notMem hpc]; omega
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAnnounceLast
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWorker
    intro hown hownp _ _ w hw h
    by_cases hpw' : p = w
    · rw [if_pos hpw'] at h; clear * - h; grind (splits := 40)
    · rw [if_neg hpw'] at h
      have hc := h_workers_in_clients w hw
      have h2 := (h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by rcases h with h | h <;> simp [h])
      exact absurd (hownp.symm.trans h2.2) hpw'
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWorker
    intro _ hfree _ w hw h
    by_cases hpw' : p = w
    · rw [if_pos hpw'] at h; clear * - h; grind (splits := 40)
    · rw [if_neg hpw'] at h
      have hc := h_workers_in_clients w hw
      have h2 := (h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by rcases h with h | h <;> simp [h])
      have h3 := h2.1
      rw [hfree] at h3; exact absurd h3 (by simp)
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartAwait
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWriterCaller
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAwaitDone
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeLoad
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterReader
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeFile
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeDirect
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeEmpty
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))
  -- DAdvanceFilled
  intros
  try (refine iteI (fun _ => ?_) (fun _ => ?_))
  all_goals (intros; clear h_DQOwner_q h_DQTypeOK_counted h_workers_in_clients; grind (splits := 40))

@[veil]
theorem WorkerGetDequeue_DQProto_barrierMu_wait (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (monitorT : Type)
    [monitorT_dec_eq : DecidableEq.{1} monitorT] [monitorT_inhabited : Inhabited.{1} monitorT]
    [monitorT_Enum : @monitorT_EnumClass monitorT] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (opT : Type) [opT_dec_eq : DecidableEq.{1} opT]
    [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT] (kindT : Type)
    [kindT_dec_eq : DecidableEq.{1} kindT] [kindT_inhabited : Inhabited.{1} kindT] [kindT_Enum : @kindT_EnumClass kindT]
    (stageT : Type) [stageT_dec_eq : DecidableEq.{1} stageT] [stageT_inhabited : Inhabited.{1} stageT]
    [stageT_Enum : @stageT_EnumClass stageT] (enqT : Type) [enqT_dec_eq : DecidableEq.{1} enqT]
    [enqT_inhabited : Inhabited.{1} enqT] [enqT_Enum : @enqT_EnumClass enqT] (deqT : Type)
    [deqT_dec_eq : DecidableEq.{1} deqT] [deqT_inhabited : Inhabited.{1} deqT] [deqT_Enum : @deqT_EnumClass deqT]
    (suspT : Type) [suspT_dec_eq : DecidableEq.{1} suspT] [suspT_inhabited : Inhabited.{1} suspT]
    [suspT_Enum : @suspT_EnumClass suspT] (finT : Type) [finT_dec_eq : DecidableEq.{1} finT]
    [finT_inhabited : Inhabited.{1} finT] [finT_Enum : @finT_EnumClass finT] (ckptT : Type)
    [ckptT_dec_eq : DecidableEq.{1} ckptT] [ckptT_inhabited : Inhabited.{1} ckptT] [ckptT_Enum : @ckptT_EnumClass ckptT]
    (writerStepT : Type) [writerStepT_dec_eq : DecidableEq.{1} writerStepT]
    [writerStepT_inhabited : Inhabited.{1} writerStepT] [writerStepT_Enum : @writerStepT_EnumClass writerStepT]
    (readerStepT : Type) [readerStepT_dec_eq : DecidableEq.{1} readerStepT]
    [readerStepT_inhabited : Inhabited.{1} readerStepT] [readerStepT_Enum : @readerStepT_EnumClass readerStepT]
    (putT : Type) [putT_dec_eq : DecidableEq.{1} putT] [putT_inhabited : Inhabited.{1} putT]
    [putT_Enum : @putT_EnumClass putT] (retT : Type) [retT_dec_eq : DecidableEq.{1} retT]
    [retT_inhabited : Inhabited.{1} retT] [retT_Enum : @retT_EnumClass retT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT
          putT retT)
        ρ]
    [signal_dec_0 :
      veil_delta%
        @DiskStateQueue.signal._veil_dec_type_0 monitorT χ thread (Finset thread) pcT opT kindT stageT enqT deqT suspT
          finT ckptT writerStepT readerStepT putT retT χ_rep] :
    ∀ (p : thread) (d : deqT),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WorkerGetDequeue.ext ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub signal_dec_0 p d)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@DQProto_barrierMu_wait ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [DQProto_barrierMu_wait, DQOwner_mu, DQProto_announce_counted, DQOwner_q] (assumptions := [workers_in_clients, main_client_not_worker])
  have iteI : ∀ {c : Prop} {inst : Decidable c} {A B : Prop}, (c → A) → (¬c → B) → (@ite Prop c inst A B) := by
    intro c inst A B h1 h2
    by_cases hc : c
    · rw [if_pos hc]; exact h1 hc
    · rw [if_neg hc]; exact h2 hc
  intro hpw _ _ _ _
  have hpM : ¬p = th.mainT := fun h => h_main_client_not_worker.2.2.2 (h ▸ hpw)
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DRemove
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnLive
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnFinished
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DCountLast
    intros
    right
    exact ⟨p, hpw, fun h => absurd rfl h⟩
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAnnounceLast
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWorker
    intro hown hownp _ hpre hbm hk hf
    rw [if_neg hpM] at hbm
    rcases hpre with hpa | ⟨_, _, _, hcard⟩
    · exfalso
      have hcw := h_DQProto_announce_counted p hpw (Or.inr hpa)
      rcases h_DQProto_barrierMu_wait hbm hk hf with h1 | ⟨w, hw, hpw'⟩
      · rw [hcw] at h1; exact absurd h1 (lt_irrefl _)
      · have hc := h_workers_in_clients w hw
        have h2 := ((h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by simp [hpw'])).2
        rw [hownp] at h2
        rw [← h2, hpa] at hpw'
        clear * - hpw'; grind
    · left
      have h1 := Finset.card_insert_le p st.counted
      omega
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWorker
    intro hpq hfree _ hbm hk hf
    rw [if_neg hpM] at hbm
    left
    rcases h_DQProto_barrierMu_wait hbm hk hf with h1 | ⟨w, hw, hpw'⟩
    · have h2 : (st.counted.erase p).card ≤ st.counted.card := Finset.card_erase_le
      omega
    · exfalso
      have hc := h_workers_in_clients w hw
      have h2 := ((h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by simp [hpw'])).1
      rw [hfree] at h2; exact absurd h2 (by simp)
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartAwait
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWriterCaller
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAwaitDone
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeLoad
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterReader
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeFile
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeDirect
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeEmpty
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  -- DAdvanceFilled
  intros
  try (refine iteI (fun _ => ?_) (fun _ => ?_))
  all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))

@[veil]
theorem WorkerGetDequeue_DQProto_mu_waiter_live (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (monitorT : Type)
    [monitorT_dec_eq : DecidableEq.{1} monitorT] [monitorT_inhabited : Inhabited.{1} monitorT]
    [monitorT_Enum : @monitorT_EnumClass monitorT] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (opT : Type) [opT_dec_eq : DecidableEq.{1} opT]
    [opT_inhabited : Inhabited.{1} opT] [opT_Enum : @opT_EnumClass opT] (kindT : Type)
    [kindT_dec_eq : DecidableEq.{1} kindT] [kindT_inhabited : Inhabited.{1} kindT] [kindT_Enum : @kindT_EnumClass kindT]
    (stageT : Type) [stageT_dec_eq : DecidableEq.{1} stageT] [stageT_inhabited : Inhabited.{1} stageT]
    [stageT_Enum : @stageT_EnumClass stageT] (enqT : Type) [enqT_dec_eq : DecidableEq.{1} enqT]
    [enqT_inhabited : Inhabited.{1} enqT] [enqT_Enum : @enqT_EnumClass enqT] (deqT : Type)
    [deqT_dec_eq : DecidableEq.{1} deqT] [deqT_inhabited : Inhabited.{1} deqT] [deqT_Enum : @deqT_EnumClass deqT]
    (suspT : Type) [suspT_dec_eq : DecidableEq.{1} suspT] [suspT_inhabited : Inhabited.{1} suspT]
    [suspT_Enum : @suspT_EnumClass suspT] (finT : Type) [finT_dec_eq : DecidableEq.{1} finT]
    [finT_inhabited : Inhabited.{1} finT] [finT_Enum : @finT_EnumClass finT] (ckptT : Type)
    [ckptT_dec_eq : DecidableEq.{1} ckptT] [ckptT_inhabited : Inhabited.{1} ckptT] [ckptT_Enum : @ckptT_EnumClass ckptT]
    (writerStepT : Type) [writerStepT_dec_eq : DecidableEq.{1} writerStepT]
    [writerStepT_inhabited : Inhabited.{1} writerStepT] [writerStepT_Enum : @writerStepT_EnumClass writerStepT]
    (readerStepT : Type) [readerStepT_dec_eq : DecidableEq.{1} readerStepT]
    [readerStepT_inhabited : Inhabited.{1} readerStepT] [readerStepT_Enum : @readerStepT_EnumClass readerStepT]
    (putT : Type) [putT_dec_eq : DecidableEq.{1} putT] [putT_inhabited : Inhabited.{1} putT]
    [putT_Enum : @putT_EnumClass putT] (retT : Type) [retT_dec_eq : DecidableEq.{1} retT]
    [retT_inhabited : Inhabited.{1} retT] [retT_Enum : @retT_EnumClass retT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (State.Label.toCodomain thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT
            writerStepT readerStepT putT retT __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory thread (Finset thread) monitorT pcT opT kindT stageT enqT deqT suspT finT ckptT writerStepT readerStepT
          putT retT)
        ρ]
    [signal_dec_0 :
      veil_delta%
        @DiskStateQueue.signal._veil_dec_type_0 monitorT χ thread (Finset thread) pcT opT kindT stageT enqT deqT suspT
          finT ckptT writerStepT readerStepT putT retT χ_rep] :
    ∀ (p : thread) (d : deqT),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@WorkerGetDequeue.ext ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub signal_dec_0 p d)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@DQProto_mu_waiter_live ρ σ thread thread_dec_eq thread_inhabited (Finset thread)
          (@_root_.DiskStateQueue.proof_inst.threadSet_dec_eq thread thread_dec_eq)
          (@_root_.DiskStateQueue.proof_inst.threadSet_inhabited thread)
          (@_root_.DiskStateQueue.proof_inst.ts thread thread_dec_eq) monitorT monitorT_dec_eq monitorT_inhabited
          monitorT_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum opT opT_dec_eq opT_inhabited opT_Enum kindT kindT_dec_eq
          kindT_inhabited kindT_Enum stageT stageT_dec_eq stageT_inhabited stageT_Enum enqT enqT_dec_eq enqT_inhabited
          enqT_Enum deqT deqT_dec_eq deqT_inhabited deqT_Enum suspT suspT_dec_eq suspT_inhabited suspT_Enum finT
          finT_dec_eq finT_inhabited finT_Enum ckptT ckptT_dec_eq ckptT_inhabited ckptT_Enum writerStepT
          writerStepT_dec_eq writerStepT_inhabited writerStepT_Enum readerStepT readerStepT_dec_eq readerStepT_inhabited
          readerStepT_Enum putT putT_dec_eq putT_inhabited putT_Enum retT retT_dec_eq retT_inhabited retT_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [DQProto_mu_waiter_live, DQWaiters_mu_main, DQProto_announce_counted, DQOwner_q] (assumptions := [workers_in_clients])
  have iteI : ∀ {c : Prop} {inst : Decidable c} {A B : Prop}, (c → A) → (¬c → B) → (@ite Prop c inst A B) := by
    intro c inst A B h1 h2
    by_cases hc : c
    · rw [if_pos hc]; exact h1 hc
    · rw [if_neg hc]; exact h2 hc
  intro hpw _ _ _ _
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DRemove
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnLive
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEmptyReturnFinished
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DCountLast
    intros
    right
    exact ⟨p, hpw, fun h => absurd rfl h⟩
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAnnounceLast
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWorker
    intro hown hownp _ hpre hm hf
    rcases hpre with hpa | ⟨_, _, _, hcard⟩
    · exfalso
      have hcw := h_DQProto_announce_counted p hpw (Or.inr hpa)
      have hm' : st.waiters Mmu th.mainT = true := hm (fun h => absurd h (by clear * -; grind))
      rcases h_DQProto_mu_waiter_live hm' hf with h1 | ⟨w, hw, hpw'⟩
      · rw [hcw] at h1; exact absurd h1 (lt_irrefl _)
      · have hc := h_workers_in_clients w hw
        have h2 := ((h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by simp [hpw'])).2
        rw [hownp] at h2
        rw [← h2, hpa] at hpw'
        clear * - hpw'; grind
    · left
      have h1 := Finset.card_insert_le p st.counted
      omega
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWorker
    intro hpq hfree _ _ hm hf
    left
    rcases h_DQProto_mu_waiter_live hm hf with h1 | ⟨w, hw, hpw'⟩
    · have h2 : (st.counted.erase p).card ≤ st.counted.card := Finset.card_erase_le
      omega
    · exfalso
      have hc := h_workers_in_clients w hw
      have h2 := ((h_DQOwner_q w hc.1 hc.2.1 hc.2.2).mpr (by simp [hpw'])).1
      rw [hfree] at h2; exact absurd h2 (by simp)
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartAwait
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterWriter
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWaitWriter
    intro _ _ hpa _ hm hf
    have hm' : st.waiters Mmu th.mainT = true := hm (fun h => absurd h (by clear * -; grind))
    rcases h_DQProto_mu_waiter_live hm' hf with h1 | ⟨w, hw, hpw'⟩
    · exact Or.inl h1
    · refine Or.inr ⟨w, hw, ?_⟩
      by_cases hpw2 : p = w
      · rw [← hpw2, hpa] at hpw'; clear * - hpw'; grind
      · rw [if_neg hpw2]; exact hpw'
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DWakeWriterCaller
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DAwaitDone
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeLoad
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DStartTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DEnterReader
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeCache
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeFile
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeDirect
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  refine iteI (fun _ => ?_) (fun _ => ?_)
  · -- DTakeEmpty
    intros
    try (refine iteI (fun _ => ?_) (fun _ => ?_))
    all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
  -- DAdvanceFilled
  intros
  try (refine iteI (fun _ => ?_) (fun _ => ?_))
  all_goals (intros; clear h_DQOwner_q h_DQProto_announce_counted h_workers_in_clients; grind (splits := 40))
end InVeilProofs

#shrink_vc_premises "results/ablation/given-invariant/proofs/tlc-diskstatequeue-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end DiskStateQueue
