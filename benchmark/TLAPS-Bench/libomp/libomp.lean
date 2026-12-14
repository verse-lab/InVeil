import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetOfTSet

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end libomp
