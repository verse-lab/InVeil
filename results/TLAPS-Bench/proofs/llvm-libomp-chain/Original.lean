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
import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetOfTSet
import VeilChain
import ShrinkVCPremises

/-! Translation of `libomp/libompRuntime.tla` (re-exported by
    `libompDefs.tla`), which defines the four state safety properties whose
    theorems `libomp/libomp.tla` states.

    Sentinel encoding: for the thread- and task-valued partial functions,
    TLA+'s `Nil` (outside `Thread \cup Task` by `SentinelDistinct`) is a
    companion `…Set` bit, following the `ptrValid` convention of the
    GermanData translation; when the bit is false the stored value is
    ignored, and is kept at one canonical value (`primary` for a thread, the
    task itself for `taskParent`) so that a TLA+ state is one model state. Slot-valued variables range over the sort `sval` of TLA+ values
    they can hold: `0`, `1`, `Nil` (which upstream allows to be `1`) and
    whatever `1 - x` yields; `taskTeamActive`, `unfinished`, `taskCount` and
    `taskTeamRetired` have domain `{0, 1}` (`inSlots`).
    `Cardinality(Thread)` is the constant `numThreads`, tied to the `thread`
    sort by the bijection `threadIdx : thread → [0, numThreads)`, and
    `IsFiniteSet(Task)` is the injection `taskIdx : task → [0, numTasks)`. -/

veil module libomp

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option harness.handSmgmtSeconds 15

-- Veil lowers `maxRecDepth` to 1024 inside a module; these actions are long.
set_option maxRecDepth 100000

type thread
type task
-- TLA+ values a slot-valued variable can hold (see `slot0`, `slot1`,
-- `nilSlot`, `oneMinus` below).
type sval
-- Finite sets of tasks: `TLA.FinSet` (`ts`) below.
type taskSet

enum pcT = {PcIdle, PcGather, PcTasks, PcTaskWait, PcRelease, PcSync, PcDone}

enum threadStateT = {TsActive, TsStealing, TsFinished, TsReaped}

enum taskPhaseT = {TpFree, TpQueued, TpExecuting, TpDetached, TpFulfilled,
                   TpCompleted, TpCancelled}

immutable individual primary : thread
immutable individual maxBarriers : Int
immutable individual numThreads : Int
-- `NumThreads == Cardinality(Thread)`: a bijection onto `0..numThreads-1`
immutable function threadIdx : thread → Int
-- `ASSUME TaskDomain == IsFiniteSet(Task)`: an injection into `0..numTasks-1`
immutable individual numTasks : Int
immutable function taskIdx : task → Int
-- The slot values `0` and `1`, the sentinel `Nil` as a slot value, and TLA+'s
-- `1 - x` on slot values.
immutable individual slot0 : sval
immutable individual slot1 : sval
immutable individual nilSlot : sval
immutable function oneMinus : sval → sval
/-! Sets of tasks are TLA+ finite sets, `TLA.FinSet`
(`VeilRefinement/TLA/FinSet.lean`): the operations membership, `{}` and
`S \cup {x}`; their laws are the `task_set_*` assumptions below. Hand proofs see
`taskSet` as `Finset task` (`prove_on_instantiation` below); SMT sees the sort,
the operations and the assumptions. -/
instantiate ts : TLA.FinSet task taskSet
open TLA
-- TLA+ CHOOSE is fixed for equal predicates; it is not a fresh nondeterministic parent.
immutable function parentChoice : taskSet → task
-- Out-of-domain reads are fixed for the same source function value and key.
-- Only the two entries in the source domain contribute to function identity.
immutable function unfinishedZeroOutside : Int → Int → sval → Bool
immutable function activeOutside : Bool → Bool → sval → Bool

-- barrierVars
function pcOf : thread → pcT
individual barrierRound : Int
individual cancelled : Bool

-- parityVars
function taskTeamSlot : thread → sval
relation taskTeamActive : sval → Bool
function unfinished : sval → Int

-- lifecycleVars
function threadState : thread → threadStateT
individual teamValid : Bool
relation threadFinished : thread → Bool

-- taskVars
function taskPhase : task → taskPhaseT
function taskOwner : task → thread
relation taskOwnerSet : task → Bool
function taskParent : task → task
relation taskParentSet : task → Bool
function childCount : task → Int
relation taskDetachable : task → Bool
relation eventFulfilled : task → Bool
function taskSlot : task → sval

-- taskCountVars
function taskCount : sval → Int

-- serialVars
relation inSerial : thread → Bool
function savedSlot : thread → sval

-- workVars
function taskRoot : task → thread
relation taskRootSet : task → Bool
relation pendingTasks : thread → task → Bool
function serialOwner : task → thread
relation serialOwnerSet : task → Bool
relation taskTeamRetired : sval → Bool

#gen_state

prove_on_instantiation { taskSet := Finset task }

-- `0 \in Thread` makes the primary a genuine thread; `Cardinality(Thread) >= 1`
-- follows. `MaxBarriers \in Nat` is a data assumption over integers.
assumption [max_barriers_nonnegative] 0 ≤ maxBarriers
assumption [num_threads_positive] numThreads ≥ 1
-- `threadIdx` is a bijection from `thread` onto `0..numThreads-1`, so
-- `numThreads = Cardinality(Thread)` (and `Thread` is finite).
assumption [thread_idx_range] ∀ t, 0 ≤ threadIdx t ∧ threadIdx t < numThreads
assumption [thread_idx_injective] ∀ t u, threadIdx t = threadIdx u → t = u
-- Integer domain: exactly 0..numThreads-1.
assumption [thread_idx_onto] ∀ k : Int, 0 ≤ k → k < numThreads → ∃ t, threadIdx t = k
-- `ASSUME TaskDomain == IsFiniteSet(Task)`: `taskIdx` injects `Task` into
-- `0..numTasks-1`. A set is finite iff such an injection exists, and both are
-- theory constants, so this is `IsFiniteSet(Task)` with its existentials
-- Skolemized.
assumption [task_finite_range] ∀ tk : task, 0 ≤ taskIdx tk ∧ taskIdx tk < numTasks
assumption [task_finite_injective] ∀ tk1 tk2 : task, taskIdx tk1 = taskIdx tk2 → tk1 = tk2
-- Slot values: `0 # 1`, and `Nil # 0` because `0 \in Thread` and
-- `Nil \notin Thread`. Upstream allows `Nil = 1` (when `1 \notin Thread`),
-- so `nilSlot = slot1` is not excluded.
assumption [slot_values_distinct] slot0 ≠ slot1
assumption [nil_not_slot0] nilSlot ≠ slot0
-- `1 - 0 = 1` and `1 - 1 = 0`. On any other value (`Nil`, or what `1 - Nil`
-- yields) `oneMinus` is unconstrained: such a value need not be a number,
-- and TLA+'s `1 - x` is then unspecified.
assumption [one_minus_slots] oneMinus slot0 = slot1 ∧ oneMinus slot1 = slot0
-- The laws of the task-set operations (`instantiate ts` above).
assumption [task_set_empty] ∀ x : task, ¬ FinSet.mem x (FinSet.empty : taskSet)
assumption [task_set_insert] ∀ (x y : task) (S : taskSet), FinSet.mem x (FinSet.insert y S) ↔ x = y ∨ FinSet.mem x S
assumption [task_set_extensional] ∀ (S T : taskSet), (∀ x : task, FinSet.mem x S ↔ FinSet.mem x T) → S = T
assumption [parent_choice_member] ∀ S, (∃ p, FinSet.mem p S) → FinSet.mem (parentChoice S) S

-- `slot \in {0, 1}`, the domain of `taskTeamActive`, `unfinished`,
-- `taskCount` and `taskTeamRetired`. An `EXCEPT` at an index outside the
-- domain leaves the function unchanged, so every such update is guarded by
-- `inSlots`.
ghost relation inSlots (s : sval) := s = slot0 ∨ s = slot1

theory ghost relation unfinishedZeroFor (left right : Int) (s : sval) :=
  if s = slot0 then left = 0 else if s = slot1 then right = 0
  else unfinishedZeroOutside left right s

theory ghost relation taskTeamActiveFor (left right : Bool) (s : sval) :=
  if s = slot0 then left else if s = slot1 then right
  else activeOutside left right s

ghost relation unfinishedZeroAt (s : sval) :=
  unfinishedZeroFor (unfinished slot0) (unfinished slot1) s

ghost relation taskTeamActiveAt (s : sval) :=
  taskTeamActiveFor (taskTeamActive slot0) (taskTeamActive slot1) s

-- QueuedTasks(slot)
ghost relation queuedTask (s : sval) (tk : task) :=
  taskPhase tk = TpQueued ∧ ¬ serialOwnerSet tk ∧ taskSlot tk = s

-- SerialQueuedTasks(t)
ghost relation serialQueuedTask (t : thread) (tk : task) :=
  taskPhase tk = TpQueued ∧ serialOwnerSet tk ∧ serialOwner tk = t

-- PendingProxyTasks(slot)
ghost relation pendingProxyTask (s : sval) (tk : task) :=
  taskPhase tk = TpFulfilled ∧ ¬ serialOwnerSet tk ∧ taskSlot tk = s

-- LiveTask(task)
ghost relation liveTask (tk : task) :=
  taskPhase tk = TpQueued ∨ taskPhase tk = TpExecuting ∨
  taskPhase tk = TpDetached ∨ taskPhase tk = TpFulfilled

-- InBarrier(t)
ghost relation inBarrier (t : thread) :=
  pcOf t = PcGather ∨ pcOf t = PcTasks ∨ pcOf t = PcTaskWait ∨
  pcOf t = PcRelease ∨ pcOf t = PcSync

-- the per-thread disjunct of AllGathered
ghost relation gathered (t : thread) :=
  pcOf t = PcGather ∨ pcOf t = PcTasks ∨ pcOf t = PcTaskWait ∨
  pcOf t = PcRelease ∨ pcOf t = PcSync ∨ pcOf t = PcDone

-- ActiveInBarrier(t)
ghost relation activeInBarrier (t : thread) :=
  pcOf t = PcGather ∨ pcOf t = PcTasks ∨ pcOf t = PcTaskWait

-- `\E task : taskOwner[task] = t /\ taskPhase[task] = "executing"`
ghost relation executingFor (t : thread) (tk : task) :=
  taskOwnerSet tk ∧ taskOwner tk = t ∧ taskPhase tk = TpExecuting

-- A thread- or task-valued field whose `…Set` bit is false (TLA+ `Nil`) holds
-- a canonical value: `primary` for threads, the task itself for `taskParent`.
-- The value is never read while the bit is false; fixing it makes each TLA+
-- state one model state. Every action that clears a bit restores it.
after_init {
  pcOf T := PcIdle
  barrierRound := (0 : Int)
  cancelled := false

  taskTeamSlot T := slot0
  taskTeamActive S := false
  unfinished S := (0 : Int)

  threadState T := TsActive
  teamValid := true
  threadFinished T := false

  taskPhase TK := TpFree
  taskOwner TK := primary
  taskOwnerSet TK := false
  taskParent TK := TK
  taskParentSet TK := false
  childCount TK := (0 : Int)
  taskDetachable TK := false
  eventFulfilled TK := false
  taskSlot TK := nilSlot

  taskCount S := (0 : Int)

  inSerial T := false
  savedSlot T := nilSlot

  taskRoot TK := primary
  taskRootSet TK := false
  pendingTasks T TK := false
  serialOwner TK := primary
  serialOwnerSet TK := false
  taskTeamRetired S := false
}

action PrimaryEnterBarrier {
  require pcOf primary = PcIdle
  require barrierRound < maxBarriers
  require ¬ inSerial primary
  let s := taskTeamSlot primary
  if inSlots s then
    taskTeamRetired s := false
    taskTeamActive s := true
    unfinished s := numThreads
  pcOf primary := PcGather
}

action WorkerEnterBarrier (t : thread) {
  require t ≠ primary
  require pcOf t = PcIdle
  require barrierRound < maxBarriers
  require ¬ inSerial t
  pcOf t := PcGather
}

action WorkerStartTasks (t : thread) {
  require t ≠ primary
  require pcOf t = PcGather
  require ∀ z, gathered z
  pcOf t := PcTasks
  threadState t := TsActive
  threadFinished t := false
}

action PrimaryStartTaskWait {
  require pcOf primary = PcGather
  require ∀ z, gathered z
  require ¬ cancelled
  pcOf primary := PcTasks
  threadState primary := TsActive
  threadFinished primary := false
}

-- ScheduleTask, case `theParent = Nil`.
action ScheduleTaskTop (t : thread) (tk : task) {
  require pcOf t = PcIdle ∨ pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ cancelled
  require ¬ threadFinished t
  require taskPhase tk = TpFree
  require ∀ pt, ¬ executingFor t pt
  let s := taskTeamSlot t
  taskRoot tk := t
  taskRootSet tk := true
  pendingTasks t tk := true
  serialOwner tk := if inSerial t then t else primary
  serialOwnerSet tk := inSerial t
  taskPhase tk := TpQueued
  taskOwnerSet tk := false
  taskParentSet tk := false
  taskDetachable tk := false
  eventFulfilled tk := false
  taskSlot tk := s
  if ¬ inSerial t ∧ inSlots s then
    taskCount s := (taskCount s + 1 : Int)
}

-- ScheduleTask, case `theParent # Nil`. TLA+ picks the parent with CHOOSE;
-- The same predicate always selects the same parent, as required by CHOOSE.
action ScheduleTaskNested (t : thread) (tk : task) {
  require pcOf t = PcIdle ∨ pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ cancelled
  require ¬ threadFinished t
  require taskPhase tk = TpFree
  require ∃ p, executingFor t p
  -- Task is finite. Empty and insert construct the set for this predicate.
  let parents : taskSet :|
    ∀ x, FinSet.mem x parents ↔ taskOwnerSet x ∧ taskOwner x = t ∧ taskPhase x = TpExecuting
  let p := parentChoice parents
  let s := taskTeamSlot t
  taskRoot tk := taskRoot p
  taskRootSet tk := taskRootSet p
  if taskRootSet p then
    pendingTasks (taskRoot p) tk := true
  serialOwner tk := if inSerial t then t else primary
  serialOwnerSet tk := inSerial t
  taskPhase tk := TpQueued
  taskOwnerSet tk := false
  taskParent tk := p
  taskParentSet tk := true
  childCount p := (childCount p + 1 : Int)
  taskDetachable tk := false
  eventFulfilled tk := false
  taskSlot tk := s
  if ¬ inSerial t ∧ inSlots s then
    taskCount s := (taskCount s + 1 : Int)
}

-- ScheduleDetachTask, case `theParent = Nil`.
action ScheduleDetachTaskTop (t : thread) (tk : task) {
  require pcOf t = PcIdle ∨ pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ cancelled
  require ¬ threadFinished t
  require taskPhase tk = TpFree
  require ∀ pt, ¬ executingFor t pt
  let s := taskTeamSlot t
  taskRoot tk := t
  taskRootSet tk := true
  pendingTasks t tk := true
  serialOwner tk := if inSerial t then t else primary
  serialOwnerSet tk := inSerial t
  taskPhase tk := TpQueued
  taskOwnerSet tk := false
  taskParentSet tk := false
  taskDetachable tk := true
  eventFulfilled tk := false
  taskSlot tk := s
  if ¬ inSerial t ∧ inSlots s then
    taskCount s := (taskCount s + 1 : Int)
}

-- ScheduleDetachTask, case `theParent # Nil`.
action ScheduleDetachTaskNested (t : thread) (tk : task) {
  require pcOf t = PcIdle ∨ pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ cancelled
  require ¬ threadFinished t
  require taskPhase tk = TpFree
  require ∃ p, executingFor t p
  -- Task is finite. Empty and insert construct the set for this predicate.
  let parents : taskSet :|
    ∀ x, FinSet.mem x parents ↔ taskOwnerSet x ∧ taskOwner x = t ∧ taskPhase x = TpExecuting
  let p := parentChoice parents
  let s := taskTeamSlot t
  taskRoot tk := taskRoot p
  taskRootSet tk := taskRootSet p
  if taskRootSet p then
    pendingTasks (taskRoot p) tk := true
  serialOwner tk := if inSerial t then t else primary
  serialOwnerSet tk := inSerial t
  taskPhase tk := TpQueued
  taskOwnerSet tk := false
  taskParent tk := p
  taskParentSet tk := true
  childCount p := (childCount p + 1 : Int)
  taskDetachable tk := true
  eventFulfilled tk := false
  taskSlot tk := s
  if ¬ inSerial t ∧ inSlots s then
    taskCount s := (taskCount s + 1 : Int)
}

action ExecuteTask (t : thread) (tk : task) {
  require pcOf t = PcTasks ∨ (inSerial t ∧ pcOf t = PcIdle)
  require threadState t = TsActive
  require (inSerial t ∧ serialQueuedTask t tk) ∨
          (¬ inSerial t ∧ queuedTask (taskTeamSlot t) tk)
  let s := taskTeamSlot t
  taskPhase tk := TpExecuting
  taskOwner tk := t
  taskOwnerSet tk := true
  if ¬ inSerial t ∧ inSlots s then
    taskCount s := (taskCount s - 1 : Int)
}

action StealTask (thief : thread) (victim : thread) (tk : task) {
  require thief ≠ victim
  require ¬ inSerial thief
  require pcOf thief = PcTasks
  require threadState thief = TsActive ∨ threadState thief = TsStealing ∨
          threadState thief = TsFinished
  require teamValid
  require threadState victim ≠ TsReaped
  require queuedTask (taskTeamSlot thief) tk
  let s := taskTeamSlot thief
  if threadFinished thief then
    if inSlots s then
      unfinished s := (unfinished s + 1 : Int)
    threadFinished thief := false
  taskPhase tk := TpExecuting
  taskOwner tk := thief
  taskOwnerSet tk := true
  if inSlots s then
    taskCount s := (taskCount s - 1 : Int)
  threadState thief := TsActive
}

action CompleteTask (t : thread) (tk : task) {
  require pcOf t = PcTasks ∨ pcOf t = PcIdle
  require taskPhase tk = TpExecuting
  require taskOwnerSet tk ∧ taskOwner tk = t
  require ¬ taskDetachable tk ∨ eventFulfilled tk
  if taskRootSet tk then
    pendingTasks (taskRoot tk) tk := false
  taskPhase tk := TpCompleted
  taskOwner tk := primary
  taskOwnerSet tk := false
  if taskParentSet tk then
    childCount (taskParent tk) := (childCount (taskParent tk) - 1 : Int)
}

action DetachTask (t : thread) (tk : task) {
  require pcOf t = PcTasks ∨ pcOf t = PcIdle
  require taskPhase tk = TpExecuting
  require taskOwnerSet tk ∧ taskOwner tk = t
  require taskDetachable tk
  require ¬ eventFulfilled tk
  taskPhase tk := TpDetached
  taskOwner tk := primary
  taskOwnerSet tk := false
}

action FulfillEvent (tk : task) {
  require taskDetachable tk
  require taskPhase tk = TpDetached
  require ¬ eventFulfilled tk
  eventFulfilled tk := true
  taskPhase tk := TpFulfilled
  if taskParentSet tk then
    childCount (taskParent tk) := (childCount (taskParent tk) - 1 : Int)
}

action EarlyFulfillEvent (tk : task) {
  require taskDetachable tk
  require taskPhase tk = TpExecuting
  require ¬ eventFulfilled tk
  eventFulfilled tk := true
}

action ProxyTaskComplete (tk : task) {
  require taskPhase tk = TpFulfilled
  require eventFulfilled tk
  if taskRootSet tk then
    pendingTasks (taskRoot tk) tk := false
  taskPhase tk := TpCompleted
  taskOwner tk := primary
  taskOwnerSet tk := false
}

action ThreadFinishTasks (t : thread) {
  require pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ threadFinished t
  require ∀ tk, ¬ pendingTasks t tk
  require ¬ inSerial t
  require ∀ tk, ¬ queuedTask (taskTeamSlot t) tk
  require ∀ tk, ¬ executingFor t tk
  let s := taskTeamSlot t
  if inSlots s then
    unfinished s := (unfinished s - 1 : Int)
  threadFinished t := true
  threadState t := TsFinished
}

-- ThreadFinishTasksWeak omits the `QueuedTasks(slot) = {}` conjunct.
action ThreadFinishTasksWeak (t : thread) {
  require pcOf t = PcTasks
  require threadState t = TsActive
  require ¬ threadFinished t
  require ∀ tk, ¬ pendingTasks t tk
  require ¬ inSerial t
  require ∀ tk, ¬ executingFor t tk
  let s := taskTeamSlot t
  if inSlots s then
    unfinished s := (unfinished s - 1 : Int)
  threadFinished t := true
  threadState t := TsFinished
}

action PrimaryTaskTeamWait {
  require pcOf primary = PcTasks
  require ¬ cancelled
  require threadFinished primary
  require ¬ inSerial primary
  -- Preserve the fixed, unconstrained truth of an out-of-domain equality.
  require unfinishedZeroAt (taskTeamSlot primary)
  let s := taskTeamSlot primary
  if inSlots s then
    taskTeamRetired s := true
    taskTeamActive s := false
  pcOf primary := PcTaskWait
}

action PrimaryRelease {
  require pcOf primary = PcTaskWait
  require ¬ cancelled
  pcOf primary := PcRelease
}

action WorkerReceiveRelease (t : thread) {
  require t ≠ primary
  require pcOf t = PcTasks
  require threadFinished t
  require ¬ inSerial t
  require ¬ cancelled
  require pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨ pcOf primary = PcDone
  pcOf t := PcRelease
}

action TaskTeamSync (t : thread) {
  require pcOf t = PcRelease
  require ¬ inSerial t
  taskTeamSlot t := oneMinus (taskTeamSlot t)
  pcOf t := PcSync
}

action BarrierDone (t : thread) {
  require pcOf t = PcSync
  pcOf t := PcDone
  threadState t := TsActive
  threadFinished t := false
}

action StartNextRound {
  require ∀ z, pcOf z = PcDone
  barrierRound := (barrierRound + 1 : Int)
  if inSlots (taskTeamSlot primary) then
    taskTeamRetired (taskTeamSlot primary) := false
  pcOf T := PcIdle
  cancelled := false
  threadFinished T := false
  threadState T := TsActive
  teamValid := true
}

action CancelQueuedTask (tk : task) {
  require cancelled
  require taskPhase tk = TpQueued
  taskPhase tk := TpCancelled
  if taskRootSet tk then
    pendingTasks (taskRoot tk) tk := false
  if taskParentSet tk then
    childCount (taskParent tk) := (childCount (taskParent tk) - 1 : Int)
  if ¬ serialOwnerSet tk ∧ inSlots (taskSlot tk) then
    taskCount (taskSlot tk) := (taskCount (taskSlot tk) - 1 : Int)
}

action CancelBarrier (w : thread) {
  require ¬ cancelled
  require pcOf primary = PcGather ∨ pcOf primary = PcTasks
  require w ≠ primary
  require inBarrier w
  cancelled := true
}

action PrimaryCancelledBarrier {
  require pcOf primary = PcGather ∨ pcOf primary = PcTasks ∨ pcOf primary = PcTaskWait
  require cancelled
  require ∀ tk, ¬ pendingTasks primary tk
  require ∀ tk, ¬ executingFor primary tk
  require ¬ inSerial primary
  pcOf primary := PcDone
}

action WorkerCancelledBarrier (t : thread) {
  require t ≠ primary
  require pcOf t = PcGather ∨ pcOf t = PcTasks
  require cancelled
  require ∀ tk, ¬ pendingTasks t tk
  require ∀ tk, ¬ executingFor t tk
  require ¬ inSerial t
  pcOf t := PcDone
}

action ReapTeam {
  require pcOf primary = PcDone
  require teamValid
  teamValid := false
}

action ReapThread (t : thread) {
  require t ≠ primary
  require ¬ teamValid
  require threadState t = TsFinished ∨ threadState t = TsActive
  threadState t := TsReaped
}

action SerializedParallelEntry (t : thread) {
  require pcOf t = PcIdle ∨ pcOf t = PcTasks
  require ¬ inSerial t
  require threadState t = TsActive
  savedSlot t := taskTeamSlot t
  taskTeamSlot t := slot0
  inSerial t := true
}

action SerializedParallelExit (t : thread) {
  require inSerial t
  require ∀ tk, ¬ (serialOwnerSet tk ∧ serialOwner tk = t ∧ liveTask tk)
  require ∀ tk, ¬ executingFor t tk
  taskTeamSlot t := savedSlot t
  savedSlot t := nilSlot
  inSerial t := false
}

-- Integer arithmetic retains the source natural-number domain as a property.
invariant [NumericDomains] 0 ≤ barrierRound

safety [ParityConsistency]
  (activeInBarrier T1 ∧ activeInBarrier T2 ∧ ¬ inSerial T1 ∧ ¬ inSerial T2) →
    taskTeamSlot T1 = taskTeamSlot T2

safety [ParityRestoredAfterCancel]
  ((∀ z, pcOf z = PcDone) ∧ cancelled) → taskTeamSlot T1 = taskTeamSlot T2

-- Domain-external source reads retain an unconstrained, correlated outcome.
safety [ActiveTasksImplyActiveTeam]
  (taskPhase TK = TpExecuting ∧ taskSlot TK ≠ nilSlot) →
    ((¬ serialOwnerSet TK → taskTeamActiveAt (taskSlot TK)) ∧
     (serialOwnerSet TK → inSerial (serialOwner TK)))

safety [NoQueuedTasksAfterDeactivation]
  inSlots S → taskTeamRetired S → ¬ (queuedTask S TK ∨ pendingProxyTask S TK)

-- lemma module AllThreads
section
theorem exists_finset_all_threads {thread : Type} (numThreads : Int) (threadIdx : thread → Int)
    (hn : 0 ≤ numThreads)
    (hr : ∀ t, 0 ≤ threadIdx t ∧ threadIdx t < numThreads)
    (hi : ∀ t u, threadIdx t = threadIdx u → t = u)
    (ho : ∀ k : Int, 0 ≤ k → k < numThreads → ∃ t, threadIdx t = k) :
    ∃ U : Finset thread, (∀ v, v ∈ U) ∧ (U.card : Int) = numThreads := by
  have hfin : Finite thread := by
    refine Finite.of_injective (β := Set.Ico (0:Int) numThreads)
      (fun t => ⟨threadIdx t, (hr t).1, (hr t).2⟩) ?_
    intro t u h
    exact hi t u (by simpa using congrArg Subtype.val h)
  haveI : Fintype thread := Fintype.ofFinite thread
  refine ⟨Finset.univ, fun v => Finset.mem_univ v, ?_⟩
  have hc : (Finset.univ : Finset thread).card = (Finset.Ico (0:Int) numThreads).card := by
    refine Finset.card_bij (fun t _ => threadIdx t) ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_Ico]
      exact hr t
    · intro t _ u _ h
      exact hi t u h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      obtain ⟨t, ht⟩ := ho k hk.1 hk.2
      exact ⟨t, Finset.mem_univ _, ht⟩
  rw [hc, Int.card_Ico]
  omega
end

-- The build's draft invariant
-- Draft invariant for libomp (version 0).
-- Notation used in comments:
--   realSlot t  := if inSerial t then savedSlot t else taskTeamSlot t
--   flipped t   := (pcOf t = PcSync ∨ pcOf t = PcDone) ∧ ¬ cancelled
--   P_idle      := pcOf primary = PcIdle
--   P_active    := pcOf primary ∈ {PcGather, PcTasks}
--   P_post      := pcOf primary ∈ {PcTaskWait, PcRelease, PcSync} ∨ (PcDone ∧ ¬ cancelled)
--   P_cdone     := pcOf primary = PcDone ∧ cancelled

-- ===== Slot domains [repr] =====
invariant [SlotDomain] taskTeamSlot T = slot0 ∨ taskTeamSlot T = slot1
invariant [SavedSlotDomain] inSerial T → (savedSlot T = slot0 ∨ savedSlot T = slot1)
invariant [SerialSlotZero] inSerial T → taskTeamSlot T = slot0
invariant [TaskSlotDomain] taskPhase TK ≠ TpFree → (taskSlot TK = slot0 ∨ taskSlot TK = slot1)

-- ===== Serial threads [repr] =====
invariant [SerialPc] inSerial T → (pcOf T = PcIdle ∨ pcOf T = PcTasks)
invariant [SerialUnfinished] inSerial T → ¬ threadFinished T
invariant [ActiveStateUnfinished] threadState T = TsActive → ¬ threadFinished T

-- ===== Barrier phases [proto] =====
invariant [CancelledPrimaryPc]
  cancelled → (pcOf primary = PcGather ∨ pcOf primary = PcTasks ∨ pcOf primary = PcDone)
invariant [CancelledNoRelease] cancelled → (pcOf T ≠ PcRelease ∧ pcOf T ≠ PcSync)
invariant [LateImpliesPrimaryLate]
  (pcOf T = PcRelease ∨ pcOf T = PcSync ∨ (pcOf T = PcDone ∧ ¬ cancelled)) →
    (pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨ pcOf primary = PcDone)
invariant [TaskWaitIsPrimary] pcOf T = PcTaskWait → T = primary
invariant [PrimaryIdleAllEarly] pcOf primary = PcIdle → (pcOf T = PcIdle ∨ pcOf T = PcGather)
invariant [PrimaryLateAllGathered]
  (pcOf primary = PcTasks ∨ pcOf primary = PcTaskWait ∨ pcOf primary = PcRelease ∨
   pcOf primary = PcSync ∨ (pcOf primary = PcDone ∧ ¬ cancelled)) → pcOf T ≠ PcIdle

-- ===== Parity: realSlot agrees between threads on the same side of the flip [proto] =====
invariant [ParitySame]
  (((pcOf T1 = PcSync ∨ pcOf T1 = PcDone) ∧ ¬ cancelled) ↔
   ((pcOf T2 = PcSync ∨ pcOf T2 = PcDone) ∧ ¬ cancelled)) →
    (if inSerial T1 then savedSlot T1 else taskTeamSlot T1) =
      (if inSerial T2 then savedSlot T2 else taskTeamSlot T2)
invariant [ParityFlip]
  ((pcOf T1 = PcSync ∨ pcOf T1 = PcDone) ∧ ¬ cancelled) →
  ¬ ((pcOf T2 = PcSync ∨ pcOf T2 = PcDone) ∧ ¬ cancelled) →
    (if inSerial T1 then savedSlot T1 else taskTeamSlot T1) =
      oneMinus (if inSerial T2 then savedSlot T2 else taskTeamSlot T2)

-- ===== Finished flags [proto] =====
invariant [FinishedPc]
  threadFinished T →
    (pcOf T = PcTasks ∨ pcOf T = PcTaskWait ∨ pcOf T = PcRelease ∨ pcOf T = PcSync ∨ pcOf T = PcDone)
invariant [LateFinished]
  (pcOf T = PcTaskWait ∨ pcOf T = PcRelease ∨ pcOf T = PcSync) → threadFinished T
invariant [PostTasksFinished]
  (pcOf primary = PcTaskWait ∨ pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨
   (pcOf primary = PcDone ∧ ¬ cancelled)) → pcOf T = PcTasks → threadFinished T
invariant [PostNoGather]
  (pcOf primary = PcTaskWait ∨ pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨
   (pcOf primary = PcDone ∧ ¬ cancelled)) → pcOf T ≠ PcGather

-- ===== Tasks: roots and pending sets [proto] =====
invariant [ScheduledRootSet] taskPhase TK ≠ TpFree → taskRootSet TK
invariant [LivePending] liveTask TK → pendingTasks (taskRoot TK) TK
invariant [FinishedNoPending] threadFinished T → ¬ pendingTasks T TK
invariant [DoneNoPending] pcOf T = PcDone → ¬ pendingTasks T TK

-- ===== Tasks: owners [repr] =====
invariant [ExecOwnerSet] taskPhase TK = TpExecuting → taskOwnerSet TK
invariant [SerialExecOwner]
  taskPhase TK = TpExecuting → serialOwnerSet TK → taskOwner TK = serialOwner TK
invariant [SerialLiveOwnerInSerial] serialOwnerSet TK → liveTask TK → inSerial (serialOwner TK)

-- ===== Tasks vs. the barrier phase [proto] =====
invariant [LiveNotPost]
  liveTask TK →
    ¬ (pcOf primary = PcTaskWait ∨ pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨
       (pcOf primary = PcDone ∧ ¬ cancelled))
invariant [LiveSlotPrimary]
  liveTask TK → ¬ serialOwnerSet TK →
    taskSlot TK = (if inSerial primary then savedSlot primary else taskTeamSlot primary)
invariant [ExecNonSerialPhase]
  taskPhase TK = TpExecuting → ¬ serialOwnerSet TK →
    (pcOf primary = PcGather ∨ pcOf primary = PcTasks ∨ pcOf primary = PcDone)

-- ===== Team slot activity of the round's slot [proto] =====
invariant [ActivePrimarySlot]
  (pcOf primary = PcGather ∨ pcOf primary = PcTasks ∨ (pcOf primary = PcDone ∧ cancelled)) →
    taskTeamActive (if inSerial primary then savedSlot primary else taskTeamSlot primary)
invariant [NotRetiredPrimarySlot]
  ¬ (pcOf primary = PcTaskWait ∨ pcOf primary = PcRelease ∨ pcOf primary = PcSync ∨
     (pcOf primary = PcDone ∧ ¬ cancelled)) →
    ¬ taskTeamRetired (if inSerial primary then savedSlot primary else taskTeamSlot primary)

-- ===== Counting: unfinished counts the threads that have not finished [proto, higher-order] =====
invariant [UnfinishedCount]
  (pcOf primary = PcGather ∨ pcOf primary = PcTasks) →
    ∃ U : Finset thread, (∀ v, v ∈ U ↔ ¬ threadFinished v) ∧
      unfinished (if inSerial primary then savedSlot primary else taskTeamSlot primary) = (U.card : Int)
invariant [ZeroAllFinished]
  (pcOf primary = PcGather ∨ pcOf primary = PcTasks) →
    unfinished (if inSerial primary then savedSlot primary else taskTeamSlot primary) = (0 : Int) →
      threadFinished T
derive [ZeroAllFinished] from [UnfinishedCount]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_UnfinishedCount (ρ : Type) (σ : Type) (thread : Type) [thread_dec_eq : DecidableEq.{1} thread]
    [thread_inhabited : Inhabited.{1} thread] (task : Type) [task_dec_eq : DecidableEq.{1} task]
    [task_inhabited : Inhabited.{1} task] (sval : Type) [sval_dec_eq : DecidableEq.{1} sval]
    [sval_inhabited : Inhabited.{1} sval] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (threadStateT : Type)
    [threadStateT_dec_eq : DecidableEq.{1} threadStateT] [threadStateT_inhabited : Inhabited.{1} threadStateT]
    [threadStateT_Enum : @threadStateT_EnumClass threadStateT] (taskPhaseT : Type)
    [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT] [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT]
    [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub)
      (fun _ _ => True)
      (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  first | inveil_smgmt | grind | (intro h; exfalso; rcases h with h | h <;> grind)

@[veil]
theorem ZeroAllFinished_derived (ρ : Type) (σ : Type) (thread : Type) [thread_dec_eq : DecidableEq.{1} thread]
    [thread_inhabited : Inhabited.{1} thread] (task : Type) [task_dec_eq : DecidableEq.{1} task]
    [task_inhabited : Inhabited.{1} task] (sval : Type) [sval_dec_eq : DecidableEq.{1} sval]
    [sval_inhabited : Inhabited.{1} sval] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (threadStateT : Type)
    [threadStateT_dec_eq : DecidableEq.{1} threadStateT] [threadStateT_inhabited : Inhabited.{1} threadStateT]
    [threadStateT_Enum : @threadStateT_EnumClass threadStateT] (taskPhaseT : Type)
    [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT] [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT]
    [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub th) →
        (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
            sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
            (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
            threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq
            taskPhaseT_inhabited taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@ZeroAllFinished ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
            sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
            (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
            threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq
            taskPhaseT_inhabited taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) := by
  unveil_named
  intro hp hz; obtain ⟨U, hU, hc⟩ := h_UnfinishedCount hp; have h0 : U.card = 0 := (by omega); have hE : U = ∅ := Finset.card_eq_zero.mp h0; have h1 := hU T; rw [hE] at h1; simpa using h1

@[veil]
theorem ThreadFinishTasks_UnfinishedCount (ρ : Type) (σ : Type) (thread : Type) [thread_dec_eq : DecidableEq.{1} thread]
    [thread_inhabited : Inhabited.{1} thread] (task : Type) [task_dec_eq : DecidableEq.{1} task]
    [task_inhabited : Inhabited.{1} task] (sval : Type) [sval_dec_eq : DecidableEq.{1} sval]
    [sval_inhabited : Inhabited.{1} sval] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (threadStateT : Type)
    [threadStateT_dec_eq : DecidableEq.{1} threadStateT] [threadStateT_inhabited : Inhabited.{1} threadStateT]
    [threadStateT_Enum : @threadStateT_EnumClass threadStateT] (taskPhaseT : Type)
    [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT] [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT]
    [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ]
    [ThreadFinishTasks_dec_0 :
      veil_delta%
        @libomp.ThreadFinishTasks._veil_dec_type_0 thread χ task sval (Finset task) pcT threadStateT taskPhaseT
          χ_rep]
    [ThreadFinishTasks_dec_1 :
      veil_delta%
        @libomp.ThreadFinishTasks._veil_dec_type_1 thread χ task taskPhaseT sval (Finset task) pcT threadStateT χ_rep
          taskPhaseT_Enum]
    [ScheduleTaskTop_dec_0 :
      veil_delta%
        @libomp.ScheduleTaskTop._veil_dec_type_0 thread χ task sval (Finset task) pcT threadStateT taskPhaseT χ_rep
          taskPhaseT_Enum] :
    ∀ (t : thread),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ThreadFinishTasks.ext ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval
          sval_dec_eq sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          ThreadFinishTasks_dec_0 ThreadFinishTasks_dec_1 ScheduleTaskTop_dec_0 t)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [UnfinishedCount, ParitySame, SlotDomain]
  classical
  intro hpc0 hts hfin hpend hser hq hex
  have hslot := h_SlotDomain t
  rw [if_pos hslot]
  intro hP
  obtain ⟨U, hU, hc⟩ := h_UnfinishedCount hP
  have hpar := h_ParitySame t th.primary (by
    intro _
    rcases hP with h | h <;> rw [hpc0, h] <;> grind)
  rw [hser] at hpar
  simp only [Bool.false_eq_true, if_false] at hpar
  have hmem : t ∈ U := (hU t).2 hfin
  have hpos := Finset.card_pos.2 ⟨t, hmem⟩
  refine ⟨U.erase t, ?_, ?_⟩
  · intro v
    rw [Finset.mem_erase, hU]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, by simpa using h2⟩
  · rw [if_pos hpar, hpar, hc, Finset.card_erase_of_mem hmem]
    omega

@[veil]
theorem PrimaryEnterBarrier_UnfinishedCount (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (task : Type)
    [task_dec_eq : DecidableEq.{1} task] [task_inhabited : Inhabited.{1} task] (sval : Type)
    [sval_dec_eq : DecidableEq.{1} sval] [sval_inhabited : Inhabited.{1} sval] (pcT : Type)
    [pcT_dec_eq : DecidableEq.{1} pcT] [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT]
    (threadStateT : Type) [threadStateT_dec_eq : DecidableEq.{1} threadStateT]
    [threadStateT_inhabited : Inhabited.{1} threadStateT] [threadStateT_Enum : @threadStateT_EnumClass threadStateT]
    (taskPhaseT : Type) [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT]
    [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT] [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@PrimaryEnterBarrier.ext ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval
        sval_dec_eq sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub)
      (@Invariants ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
        sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
        (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
        threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
        taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [SlotDomain, FinishedPc, PrimaryIdleAllEarly]
  intro hp hb hs; obtain ⟨_, hn, hr, hi, ho, -⟩ := has; obtain ⟨U, hU, hc⟩ := exists_finset_all_threads th.numThreads th.threadIdx (by omega) hr hi ho; have hSD := h_SlotDomain th.primary; have hall : ∀ v, st.threadFinished v = false := (by intro v; by_contra hv; have h1 := h_FinishedPc v (by simpa using hv); have h2 := h_PrimaryIdleAllEarly v hp; rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> grind); simp only [hSD, if_true]; refine ⟨U, fun v => ⟨fun _ => hall v, fun _ => hU v⟩, ?_⟩; simp [hs, hc]

@[veil]
theorem ThreadFinishTasksWeak_UnfinishedCount (ρ : Type) (σ : Type) (thread : Type)
    [thread_dec_eq : DecidableEq.{1} thread] [thread_inhabited : Inhabited.{1} thread] (task : Type)
    [task_dec_eq : DecidableEq.{1} task] [task_inhabited : Inhabited.{1} task] (sval : Type)
    [sval_dec_eq : DecidableEq.{1} sval] [sval_inhabited : Inhabited.{1} sval] (pcT : Type)
    [pcT_dec_eq : DecidableEq.{1} pcT] [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT]
    (threadStateT : Type) [threadStateT_dec_eq : DecidableEq.{1} threadStateT]
    [threadStateT_inhabited : Inhabited.{1} threadStateT] [threadStateT_Enum : @threadStateT_EnumClass threadStateT]
    (taskPhaseT : Type) [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT]
    [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT] [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT]
    (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ]
    [ThreadFinishTasks_dec_0 :
      veil_delta%
        @libomp.ThreadFinishTasks._veil_dec_type_0 thread χ task sval (Finset task) pcT threadStateT taskPhaseT
          χ_rep]
    [ScheduleTaskTop_dec_0 :
      veil_delta%
        @libomp.ScheduleTaskTop._veil_dec_type_0 thread χ task sval (Finset task) pcT threadStateT taskPhaseT χ_rep
          taskPhaseT_Enum] :
    ∀ (t : thread),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ThreadFinishTasksWeak.ext ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval
          sval_dec_eq sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub
          ThreadFinishTasks_dec_0 ScheduleTaskTop_dec_0 t)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [UnfinishedCount, ParitySame, SlotDomain]
  classical
  intro hpc0 hts hfin hpend hser hex
  have hslot := h_SlotDomain t
  rw [if_pos hslot]
  intro hP
  obtain ⟨U, hU, hc⟩ := h_UnfinishedCount hP
  have hpar := h_ParitySame t th.primary (by
    intro _
    rcases hP with h | h <;> rw [hpc0, h] <;> grind)
  rw [hser] at hpar
  simp only [Bool.false_eq_true, if_false] at hpar
  have hmem : t ∈ U := (hU t).2 hfin
  have hpos := Finset.card_pos.2 ⟨t, hmem⟩
  refine ⟨U.erase t, ?_, ?_⟩
  · intro v
    rw [Finset.mem_erase, hU]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.symm, by simpa using h2⟩
  · rw [if_pos hpar, hpar, hc, Finset.card_erase_of_mem hmem]
    omega

@[veil]
theorem StealTask_UnfinishedCount (ρ : Type) (σ : Type) (thread : Type) [thread_dec_eq : DecidableEq.{1} thread]
    [thread_inhabited : Inhabited.{1} thread] (task : Type) [task_dec_eq : DecidableEq.{1} task]
    [task_inhabited : Inhabited.{1} task] (sval : Type) [sval_dec_eq : DecidableEq.{1} sval]
    [sval_inhabited : Inhabited.{1} sval] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (threadStateT : Type)
    [threadStateT_dec_eq : DecidableEq.{1} threadStateT] [threadStateT_inhabited : Inhabited.{1} threadStateT]
    [threadStateT_Enum : @threadStateT_EnumClass threadStateT] (taskPhaseT : Type)
    [taskPhaseT_dec_eq : DecidableEq.{1} taskPhaseT] [taskPhaseT_inhabited : Inhabited.{1} taskPhaseT]
    [taskPhaseT_Enum : @taskPhaseT_EnumClass taskPhaseT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f)
          (State.Label.toCodomain thread task sval (Finset task) pcT threadStateT taskPhaseT __veil_f) (χ __veil_f)
          (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory thread task sval (Finset task) pcT threadStateT taskPhaseT) ρ] :
    ∀ (thief : thread) (victim : thread) (tk : task),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StealTask.ext ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub thief
          victim tk)
        (@Assumptions ρ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) ρ_sub)
        (@Invariants ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@UnfinishedCount ρ σ thread thread_dec_eq thread_inhabited task task_dec_eq task_inhabited sval sval_dec_eq
          sval_inhabited (Finset task) (@_root_.libomp.proof_inst.taskSet_dec_eq task task_dec_eq)
          (@_root_.libomp.proof_inst.taskSet_inhabited task) pcT pcT_dec_eq pcT_inhabited pcT_Enum threadStateT
          threadStateT_dec_eq threadStateT_inhabited threadStateT_Enum taskPhaseT taskPhaseT_dec_eq taskPhaseT_inhabited
          taskPhaseT_Enum (@_root_.libomp.proof_inst.ts task task_dec_eq) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [UnfinishedCount, ParitySame, SlotDomain]
  classical
  intro hne hser hpc0 hts htv hvr hph hso hsl
  have hslot := h_SlotDomain thief
  by_cases hf : st.threadFinished thief = true
  · rw [if_pos hf, if_pos hslot]
    intro hP
    obtain ⟨U, hU, hc⟩ := h_UnfinishedCount hP
    have hpar := h_ParitySame thief th.primary (by
      intro _
      rcases hP with h | h <;> rw [hpc0, h] <;> grind)
    rw [hser] at hpar
    simp only [Bool.false_eq_true, if_false] at hpar
    have hnm : thief ∉ U := by
      intro hm
      have := (hU thief).1 hm
      rw [hf] at this
      exact Bool.noConfusion this
    refine ⟨insert thief U, ?_, ?_⟩
    · intro v
      rw [Finset.mem_insert, hU]
      by_cases hv : thief = v
      · subst hv; simp
      · constructor
        · intro h
          rcases h with h | h
          · exact absurd h.symm hv
          · exact fun _ => h
        · intro h
          exact Or.inr (h hv)
    · rw [if_pos hpar, hpar, hc, Finset.card_insert_of_notMem hnm]
      push_cast
      rfl
  · rw [if_neg hf]
    intro hP
    obtain ⟨U, hU, hc⟩ := h_UnfinishedCount hP
    exact ⟨U, hU, hc⟩
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/llvm-libomp-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end libomp
