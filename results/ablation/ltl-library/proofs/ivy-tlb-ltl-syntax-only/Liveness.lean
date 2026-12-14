import VeilRefinement.Frontend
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

/-! Revised translation of `ivy_examples_tlb/ivy_examples_tlb.tla`. Function and integer semantics take priority over
SMT acceptance; executable bounds belong to tests. -/
veil module ivyTLB

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type processor
type pmap
type pageEntry

enum pcLabel = {
  Boot, MainCheck, MainChoose, MainHandleInterrupt,
  InitiatorDeactivate, InitiatorLockPmap, InitiatorForSend,
  InitiatorCheckCpuPmap, InitiatorLockAction, InitiatorSetActionNeeded,
  InitiatorUnlockAction, InitiatorInterrupt, InitiatorWaitForQuiescence,
  InitiatorUpdateEntry, InitiatorMaybeRefreshOwnTlb, InitiatorUnlockPmap,
  InitiatorReactivate,
  ResponderCheck, ResponderDeactivate, ResponderLockAction,
  ResponderRefreshTlb, ResponderClearActionNeeded, ResponderUnlockAction,
  ResponderReactivate
}

function pc : processor → pcLabel
function userpmap : processor → pmap
function writepmap : processor → pmap
relation actionlock : processor → Bool
relation actionneeded : processor → Bool
relation active : processor → Bool
relation interrupt : processor → Bool
function currentcpu : processor → processor
relation plock : pmap → Bool
function tlb : processor → pageEntry
function pentry : pmap → pageEntry
relation todo : processor → processor → Bool
individual error : Bool

#gen_state

-- `userpmap`, `writepmap`, `currentcpu`, `tlb` and `pentry` are drawn from
-- arbitrary total functions in TLA+'s `Init`; `:= *` is the same choice.
after_init {
  pc P := Boot
  userpmap P := *
  writepmap P := *
  actionlock P := false
  actionneeded P := false
  active P := true
  interrupt P := false
  currentcpu P := *
  plock M := false
  tlb P := *
  pentry M := *
  todo P Q := false
  error := false
}

action BootProcessor (p : processor) (m : pmap) {
  require pc p = Boot
  require ¬ plock m
  pc p := MainCheck
  userpmap p := m
  tlb p := pentry m
}

action MainCheckTlb (p : processor) {
  require pc p = MainCheck
  pc p := MainChoose
  error := if error ∨ tlb p ≠ pentry (userpmap p) then true else false
}

action ChooseInitiator (p : processor) {
  require pc p = MainChoose
  pc p := InitiatorDeactivate
}

action SkipInitiator (p : processor) {
  require pc p = MainChoose
  pc p := MainHandleInterrupt
}

-- `pc'` reads the unprimed `interrupt[p]`, so `pc` is assigned first.
action HandleInterrupt (p : processor) {
  require pc p = MainHandleInterrupt
  if interrupt p then
    pc p := ResponderCheck
  else
    pc p := MainCheck
  interrupt p := false
}

action BeginShootdown (p : processor) (m : pmap) {
  require pc p = InitiatorDeactivate
  pc p := InitiatorLockPmap
  active p := false
  writepmap p := m
}

-- The new `todo[p]` row reads the unprimed `pc`, so it is assigned first.
action AcquirePmapLock (p : processor) {
  require pc p = InitiatorLockPmap
  require ¬ plock (writepmap p)
  todo p Q := if pc Q ≠ Boot ∧ Q ≠ p then true else false
  pc p := InitiatorForSend
  plock (writepmap p) := true
}

action SelectShootdownCpu (p : processor) (cpu : processor) {
  require pc p = InitiatorForSend
  require todo p cpu
  pc p := InitiatorCheckCpuPmap
  currentcpu p := cpu
  todo p cpu := false
}

action ExitShootdownCpuLoop (p : processor) {
  require pc p = InitiatorForSend
  require ∀ C, ¬ todo p C
  todo p Q := if pc Q ≠ Boot ∧ Q ≠ p then true else false
  pc p := InitiatorWaitForQuiescence
}

action CheckCpuPmap (p : processor) {
  require pc p = InitiatorCheckCpuPmap
  if userpmap (currentcpu p) = writepmap p then
    pc p := InitiatorLockAction
  else
    pc p := InitiatorForSend
}

action AcquireActionLockForCpu (p : processor) {
  require pc p = InitiatorLockAction
  require ¬ actionlock (currentcpu p)
  pc p := InitiatorSetActionNeeded
  actionlock (currentcpu p) := true
}

action SetActionNeeded (p : processor) {
  require pc p = InitiatorSetActionNeeded
  pc p := InitiatorUnlockAction
  actionneeded (currentcpu p) := true
}

-- `error'` reads the unprimed `actionlock`, so it is updated before the lock.
action UnlockActionForCpu (p : processor) {
  require pc p = InitiatorUnlockAction
  error := if error ∨ ¬ actionlock (currentcpu p) then true else false
  pc p := InitiatorInterrupt
  actionlock (currentcpu p) := false
}

action InterruptCpu (p : processor) {
  require pc p = InitiatorInterrupt
  pc p := InitiatorForSend
  interrupt (currentcpu p) := true
}

action WaitForCpuQuiescence (p : processor) (cpu : processor) {
  require pc p = InitiatorWaitForQuiescence
  require todo p cpu
  require ¬ active cpu ∨ userpmap cpu ≠ writepmap p
  todo p cpu := false
}

action ExitQuiescenceLoop (p : processor) {
  require pc p = InitiatorWaitForQuiescence
  require ∀ C, ¬ todo p C
  pc p := InitiatorUpdateEntry
}

action UpdatePageEntry (p : processor) (e : pageEntry) {
  require pc p = InitiatorUpdateEntry
  pc p := InitiatorMaybeRefreshOwnTlb
  pentry (writepmap p) := e
}

action MaybeRefreshOwnTlb (p : processor) {
  require pc p = InitiatorMaybeRefreshOwnTlb
  pc p := InitiatorUnlockPmap
  if userpmap p = writepmap p then
    tlb p := pentry (writepmap p)
}

-- `error'` reads the unprimed `plock`, so it is updated before the lock.
action UnlockPmap (p : processor) {
  require pc p = InitiatorUnlockPmap
  error := if error ∨ ¬ plock (writepmap p) then true else false
  pc p := InitiatorReactivate
  plock (writepmap p) := false
}

action ReactivateInitiator (p : processor) {
  require pc p = InitiatorReactivate
  pc p := MainHandleInterrupt
  active p := true
}

action CheckActionNeeded (p : processor) {
  require pc p = ResponderCheck
  if actionneeded p then
    pc p := ResponderDeactivate
  else
    pc p := MainCheck
}

action DeactivateResponder (p : processor) {
  require pc p = ResponderDeactivate
  pc p := ResponderLockAction
  active p := false
}

-- The source guards on `plock[userpmap[p]]`, not on `actionlock[p]`; the
-- `error'` disjunct is what records a double acquisition.
action AcquireResponderActionLock (p : processor) {
  require pc p = ResponderLockAction
  require ¬ plock (userpmap p)
  error := if error ∨ actionlock p then true else false
  pc p := ResponderRefreshTlb
  actionlock p := true
}

action RefreshTlbFromPmap (p : processor) {
  require pc p = ResponderRefreshTlb
  pc p := ResponderClearActionNeeded
  tlb p := pentry (userpmap p)
}

action ClearActionNeeded (p : processor) {
  require pc p = ResponderClearActionNeeded
  pc p := ResponderUnlockAction
  actionneeded p := false
}

action UnlockResponderAction (p : processor) {
  require pc p = ResponderUnlockAction
  error := if error ∨ ¬ actionlock p then true else false
  pc p := ResponderReactivate
  actionlock p := false
}

action ReactivateResponder (p : processor) {
  require pc p = ResponderReactivate
  pc p := ResponderCheck
  active p := true
}

safety [NoError] error = false

-- Step(p) is the disjunction of the actions taken by p. All of its
-- transitions change pc[p] or clear a todo[p] entry. An omitted trailing
-- argument in an action atom ranges over all values of that parameter.
-- Finite stutters between steps preserve the fairness and progress formulas.
-- Permanent stuttering at an enabled state violates a processor's weak
-- fairness. The temporal checker supplies the stuttering at deadlocks.
temporal [NonStarvation]
  (∀ p : processor,
    𝒲ℱ (BootProcessor p · ∨ MainCheckTlb p ∨ ChooseInitiator p ∨ SkipInitiator p
        ∨ HandleInterrupt p ∨ BeginShootdown p · ∨ AcquirePmapLock p
        ∨ SelectShootdownCpu p · ∨ ExitShootdownCpuLoop p ∨ CheckCpuPmap p
        ∨ AcquireActionLockForCpu p ∨ SetActionNeeded p ∨ UnlockActionForCpu p
        ∨ InterruptCpu p ∨ WaitForCpuQuiescence p · ∨ ExitQuiescenceLoop p
        ∨ UpdatePageEntry p · ∨ MaybeRefreshOwnTlb p ∨ UnlockPmap p ∨ ReactivateInitiator p
        ∨ CheckActionNeeded p ∨ DeactivateResponder p ∨ AcquireResponderActionLock p
        ∨ RefreshTlbFromPmap p ∨ ClearActionNeeded p ∨ UnlockResponderAction p
        ∨ ReactivateResponder p) ∧
    𝒮ℱ (BootProcessor p) ∧ 𝒮ℱ (AcquirePmapLock p) ∧ 𝒮ℱ (AcquireResponderActionLock p)) →
  ∀ p : processor, □ ◇ ⌜ pc p = MainCheck ∨ pc p = ResponderClearActionNeeded ⌝

invariant [TlbNoError]
  ¬ error

invariant [TlbActiveInv]
  ∀ p : processor, active p ↔ ¬ (pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction ∨ pc p = ResponderReactivate)

invariant [TlbALInv]
  ∀ c : processor, actionlock c ↔ ((pc c = ResponderRefreshTlb ∨ pc c = ResponderClearActionNeeded ∨ pc c = ResponderUnlockAction) ∨ ∃ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) ∧ currentcpu q = c)

invariant [TlbALExcl]
  ∀ q : processor, (pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction) → ¬ (pc (currentcpu q) = ResponderRefreshTlb ∨ pc (currentcpu q) = ResponderClearActionNeeded ∨ pc (currentcpu q) = ResponderUnlockAction)

invariant [TlbALUniq]
  ∀ q1 q2 : processor, (pc q1 = InitiatorSetActionNeeded ∨ pc q1 = InitiatorUnlockAction) → (pc q2 = InitiatorSetActionNeeded ∨ pc q2 = InitiatorUnlockAction) → currentcpu q1 = currentcpu q2 → q1 = q2

invariant [TlbPLInv]
  ∀ m : pmap, plock m ↔ ∃ p : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) ∧ writepmap p = m

invariant [TlbPLUniq]
  ∀ p q : processor, (pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap) → (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt ∨ pc q = InitiatorWaitForQuiescence ∨ pc q = InitiatorUpdateEntry ∨ pc q = InitiatorMaybeRefreshOwnTlb ∨ pc q = InitiatorUnlockPmap) → writepmap p = writepmap q → p = q

invariant [TlbMatchInv]
  ∀ q : processor, (pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → userpmap (currentcpu q) = writepmap q

invariant [TlbCurInv]
  ∀ q : processor, (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → pc (currentcpu q) ≠ Boot

invariant [TlbTodoInv]
  ∀ q c : processor, todo q c → pc c ≠ Boot

-- TlbPartialInv, split: each clause below is one conjunct of the source clause.
invariant [TlbPartialInv_needed]
  ∀ q : processor, (pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → actionneeded (currentcpu q)

invariant [TlbPartialInv_pc]
  ∀ q : processor, (pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → ¬ (pc (currentcpu q) = Boot ∨ pc (currentcpu q) = ResponderRefreshTlb ∨ pc (currentcpu q) = ResponderClearActionNeeded ∨ pc (currentcpu q) = ResponderUnlockAction)

-- TlbPh1Inv, split: each clause below is one conjunct of the source clause.
invariant [TlbPh1Inv_needed]
  ∀ q p : processor, (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ todo q p → ¬ (p = currentcpu q ∧ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt)) → actionneeded p

invariant [TlbPh1Inv_pc]
  ∀ q p : processor, (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ todo q p → ¬ (p = currentcpu q ∧ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt)) → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction)

invariant [TlbPh1Inv_waiting]
  ∀ q p : processor, (pc q = InitiatorForSend ∨ pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt) → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ todo q p → ¬ (p = currentcpu q ∧ (pc q = InitiatorCheckCpuPmap ∨ pc q = InitiatorLockAction ∨ pc q = InitiatorSetActionNeeded ∨ pc q = InitiatorUnlockAction ∨ pc q = InitiatorInterrupt)) → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate))

-- TlbPh2Inv, split: each clause below is one conjunct of the source clause.
invariant [TlbPh2Inv_proc_needed]
  ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p

invariant [TlbPh2Inv_proc_pc]
  ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ (pc p = Boot ∨ pc p = ResponderRefreshTlb ∨ pc p = ResponderClearActionNeeded ∨ pc p = ResponderUnlockAction)

invariant [TlbPh2Inv_proc_waiting]
  ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → (interrupt p ∨ (pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate))

invariant [TlbPh2Inv_pq_needed]
  ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ todo q p → actionneeded p

invariant [TlbPh2Inv_pq_waiting]
  ∀ q p : processor, pc q = InitiatorWaitForQuiescence → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ¬ todo q p → ((pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate) ∨ (interrupt p ∧ (pc p = MainHandleInterrupt ∨ pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate)))

-- TlbPh3Inv, split: each clause below is one conjunct of the source clause.
invariant [TlbPh3Inv_needed]
  ∀ q p : processor, pc q = InitiatorUpdateEntry → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → actionneeded p

invariant [TlbPh3Inv_waiting]
  ∀ q p : processor, pc q = InitiatorUpdateEntry → p ≠ q → pc p ≠ Boot → userpmap p = writepmap q → ((pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate) ∨ (interrupt p ∧ (pc p = MainHandleInterrupt ∨ pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate)))

invariant [TlbFreshInv]
  ∀ p : processor, pc p ≠ Boot → tlb p ≠ pentry (userpmap p) →
    pc p = ResponderRefreshTlb ∨ (pc p = InitiatorMaybeRefreshOwnTlb ∧ userpmap p = writepmap p) ∨
    (actionneeded p ∧ ((pc p = ResponderCheck ∨ pc p = ResponderDeactivate ∨ pc p = ResponderLockAction ∨ pc p = ResponderReactivate) ∨ (interrupt p ∧ (pc p = MainHandleInterrupt ∨ pc p = InitiatorLockPmap ∨ pc p = InitiatorForSend ∨ pc p = InitiatorCheckCpuPmap ∨ pc p = InitiatorLockAction ∨ pc p = InitiatorSetActionNeeded ∨ pc p = InitiatorUnlockAction ∨ pc p = InitiatorInterrupt ∨ pc p = InitiatorWaitForQuiescence ∨ pc p = InitiatorUpdateEntry ∨ pc p = InitiatorMaybeRefreshOwnTlb ∨ pc p = InitiatorUnlockPmap ∨ pc p = InitiatorReactivate))))

-- The model safety property NoError (error = false) is TlbNoError (¬ error) restated:
-- derived in one state rather than proven per action.
derive [NoError] from [TlbNoError]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module TlbLive
section
-- Plain liveness theory for ivyTLB (part 1: definitions and step lemmas)
-- pc codes: 0 Boot 1 MainCheck 2 MainChoose 3 MainHandleInterrupt 4 InitiatorDeactivate
-- 5 InitiatorLockPmap 6 InitiatorForSend 7 InitiatorCheckCpuPmap 8 InitiatorLockAction
-- 9 InitiatorSetActionNeeded 10 InitiatorUnlockAction 11 InitiatorInterrupt
-- 12 InitiatorWaitForQuiescence 13 InitiatorUpdateEntry 14 InitiatorMaybeRefreshOwnTlb
-- 15 InitiatorUnlockPmap 16 InitiatorReactivate 17 ResponderCheck 18 ResponderDeactivate
-- 19 ResponderLockAction 20 ResponderRefreshTlb 21 ResponderClearActionNeeded
-- 22 ResponderUnlockAction 23 ResponderReactivate

def tlbFr {P M : Type} (PC : ℕ → P → ℕ) (UP WP : ℕ → P → M) (CC : ℕ → P → P)
    (TD : ℕ → P → P → Bool) (PL : ℕ → M → Bool) (k : ℕ)
    (pc' : P → ℕ) (up' wp' : P → M) (cc' : P → P) (td' : P → P → Bool) (pl' : M → Bool) : Prop :=
  PC (k+1) = pc' ∧ UP (k+1) = up' ∧ WP (k+1) = wp' ∧ CC (k+1) = cc' ∧ TD (k+1) = td' ∧ PL (k+1) = pl'

def tlbStep {P M : Type} [DecidableEq P] [DecidableEq M]
    (PC : ℕ → P → ℕ) (UP WP : ℕ → P → M) (CC : ℕ → P → P) (TD : ℕ → P → P → Bool)
    (PL : ℕ → M → Bool) (AL AN AC IN : ℕ → P → Bool) (y : P) (k : ℕ) : Prop :=
  (∃ m, PC k y = 0 ∧ PL k m = false ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 1 else PC k q) (fun q => if q = y then m else UP k q) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 1 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 2 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 2 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 4 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 2 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 3 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 3 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then (if IN k y = true then 17 else 1) else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (∃ m, PC k y = 4 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 5 else PC k q) (UP k) (fun q => if q = y then m else WP k q) (CC k) (TD k) (PL k)) ∨
  (PC k y = 5 ∧ PL k (WP k y) = false ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 6 else PC k q) (UP k) (WP k) (CC k)
      (fun x c => if x = y then (if PC k c ≠ 0 ∧ c ≠ y then true else false) else TD k x c)
      (fun m => if m = WP k y then true else PL k m)) ∨
  (∃ cpu, PC k y = 6 ∧ TD k y cpu = true ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 7 else PC k q) (UP k) (WP k) (fun q => if q = y then cpu else CC k q)
      (fun x c => if x = y ∧ c = cpu then false else TD k x c) (PL k)) ∨
  (PC k y = 6 ∧ (∀ c, TD k y c = false) ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 12 else PC k q) (UP k) (WP k) (CC k)
      (fun x c => if x = y then (if PC k c ≠ 0 ∧ c ≠ y then true else false) else TD k x c) (PL k)) ∨
  (PC k y = 7 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then (if UP k (CC k y) = WP k y then 8 else 6) else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 8 ∧ AL k (CC k y) = false ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 9 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 9 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 10 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 10 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 11 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 11 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 6 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (∃ cpu, PC k y = 12 ∧ TD k y cpu = true ∧ (AC k cpu = false ∨ UP k cpu ≠ WP k y) ∧ tlbFr PC UP WP CC TD PL k
      (PC k) (UP k) (WP k) (CC k) (fun x c => if x = y ∧ c = cpu then false else TD k x c) (PL k)) ∨
  (PC k y = 12 ∧ (∀ c, TD k y c = false) ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 13 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 13 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 14 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 14 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 15 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 15 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 16 else PC k q) (UP k) (WP k) (CC k) (TD k)
      (fun m => if m = WP k y then false else PL k m)) ∨
  (PC k y = 16 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 3 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 17 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then (if AN k y = true then 18 else 1) else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 18 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 19 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 19 ∧ PL k (UP k y) = false ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 20 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 20 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 21 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 21 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 22 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 22 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 23 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k)) ∨
  (PC k y = 23 ∧ tlbFr PC UP WP CC TD PL k
      (fun q => if q = y then 17 else PC k q) (UP k) (WP k) (CC k) (TD k) (PL k))

/-- Plain enabledness of `y`'s fair action group at `k` (a disjunction of guards). -/
def tlbEn {P M : Type}
    (PC : ℕ → P → ℕ) (UP WP : ℕ → P → M) (CC : ℕ → P → P) (TD : ℕ → P → P → Bool)
    (PL : ℕ → M → Bool) (AL AC : ℕ → P → Bool) (y : P) (k : ℕ) : Prop :=
  (PC k y = 0 ∧ ∃ m, PL k m = false) ∨ PC k y = 1 ∨ PC k y = 2 ∨ PC k y = 3 ∨ PC k y = 4 ∨
  (PC k y = 5 ∧ PL k (WP k y) = false) ∨ PC k y = 6 ∨ PC k y = 7 ∨
  (PC k y = 8 ∧ AL k (CC k y) = false) ∨ PC k y = 9 ∨ PC k y = 10 ∨ PC k y = 11 ∨
  (PC k y = 12 ∧ ∃ c, TD k y c = true ∧ (AC k c = false ∨ UP k c ≠ WP k y)) ∨
  (PC k y = 12 ∧ ∀ c, TD k y c = false) ∨
  PC k y = 13 ∨ PC k y = 14 ∨ PC k y = 15 ∨ PC k y = 16 ∨ PC k y = 17 ∨ PC k y = 18 ∨
  (PC k y = 19 ∧ PL k (UP k y) = false) ∨ PC k y = 20 ∨ PC k y = 21 ∨ PC k y = 22 ∨ PC k y = 23

/-- The behaviour, in plain terms. -/
structure TlbTrace {P M : Type} [DecidableEq P] [DecidableEq M]
    (PC : ℕ → P → ℕ) (UP WP : ℕ → P → M) (CC : ℕ → P → P) (TD : ℕ → P → P → Bool)
    (PL : ℕ → M → Bool) (AL AN AC IN : ℕ → P → Bool) : Prop where
  inh : Nonempty M
  init : ∀ x, PC 0 x = 0
  range : ∀ k x, PC k x ≤ 23
  step : ∀ k, ∃ y, tlbStep PC UP WP CC TD PL AL AN AC IN y k
  wf : ∀ y k, (∀ t, k ≤ t → tlbEn PC UP WP CC TD PL AL AC y t) →
    ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t
  sfBoot : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 0 ∧ ∃ m, PL t m = false) →
    ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t
  sfLock : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 5 ∧ PL t (WP t y) = false) →
    ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t
  sfResp : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 19 ∧ PL t (UP t y) = false) →
    ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t
  invActive : ∀ k x, AC k x = true ↔ ¬ ((5 ≤ PC k x ∧ PC k x ≤ 16) ∨ (19 ≤ PC k x ∧ PC k x ≤ 23))
  invAL : ∀ k c, AL k c = true ↔ ((20 ≤ PC k c ∧ PC k c ≤ 22) ∨ ∃ q, (PC k q = 9 ∨ PC k q = 10) ∧ CC k q = c)
  invPL : ∀ k m, PL k m = true ↔ ∃ q, (6 ≤ PC k q ∧ PC k q ≤ 15) ∧ WP k q = m
  invPLUniq : ∀ k p q, (6 ≤ PC k p ∧ PC k p ≤ 15) → (6 ≤ PC k q ∧ PC k q ≤ 15) → WP k p = WP k q → p = q
  invMatch : ∀ k q, (8 ≤ PC k q ∧ PC k q ≤ 11) → UP k (CC k q) = WP k q
  invTodo : ∀ k q c, TD k q c = true → PC k c ≠ 0
  invPh2N : ∀ k q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q → AN k p = true
  invPh2W : ∀ k q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q →
    IN k p = true ∨ PC k p = 17 ∨ PC k p = 18 ∨ PC k p = 19 ∨ PC k p = 23
  invPh2P : ∀ k q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q →
    ¬ (PC k p = 0 ∨ PC k p = 20 ∨ PC k p = 21 ∨ PC k p = 22)

section TlbLiveProofs
variable {P M : Type} [DecidableEq P] [DecidableEq M]
  {PC : ℕ → P → ℕ} {UP WP : ℕ → P → M} {CC : ℕ → P → P} {TD : ℕ → P → P → Bool}
  {PL : ℕ → M → Bool} {AL AN AC IN : ℕ → P → Bool}

theorem tlbStep_frame (hs : tlbStep PC UP WP CC TD PL AL AN AC IN y k) (x : P) (hx : x ≠ y) :
    PC (k+1) x = PC k x ∧ UP (k+1) x = UP k x ∧ WP (k+1) x = WP k x ∧ CC (k+1) x = CC k x ∧
    (∀ c, TD (k+1) x c = TD k x c) := by
  unfold tlbStep tlbFr at hs
  rcases hs with ⟨m, -, -, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨m, -, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, -, h1, h2, h3, h4, h5, -⟩ | ⟨cpu, -, -, h1, h2, h3, h4, h5, -⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨cpu, -, -, -, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, -, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, -, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ |
    ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩ | ⟨-, h1, h2, h3, h4, h5, -⟩
  all_goals (rw [h1, h2, h3, h4, h5]; simp [hx])

theorem tlbStep_own (hs : tlbStep PC UP WP CC TD PL AL AN AC IN y k) :
    (PC k y = 0 → PC (k+1) y = 1) ∧
    (PC k y = 1 → PC (k+1) y = 2) ∧
    (PC k y = 2 → PC (k+1) y = 3 ∨ PC (k+1) y = 4) ∧
    (PC k y = 3 → PC (k+1) y = (if IN k y = true then 17 else 1)) ∧
    (PC k y = 4 → PC (k+1) y = 5) ∧
    (PC k y = 5 → PC (k+1) y = 6) ∧
    (PC k y = 6 → (PC (k+1) y = 7 ∧ ∃ c, TD k y c = true ∧ TD (k+1) y c = false ∧
        ∀ d, d ≠ c → TD (k+1) y d = TD k y d) ∨ (PC (k+1) y = 12 ∧ ∀ c, TD k y c = false)) ∧
    (PC k y = 7 → PC (k+1) y = 6 ∨ PC (k+1) y = 8) ∧
    (PC k y = 8 → PC (k+1) y = 9 ∧ AL k (CC k y) = false) ∧
    (PC k y = 9 → PC (k+1) y = 10) ∧
    (PC k y = 10 → PC (k+1) y = 11) ∧
    (PC k y = 11 → PC (k+1) y = 6) ∧
    (PC k y = 12 → (PC (k+1) y = 12 ∧ ∃ c, TD k y c = true ∧ TD (k+1) y c = false ∧
        ∀ d, d ≠ c → TD (k+1) y d = TD k y d) ∨ (PC (k+1) y = 13 ∧ ∀ c, TD k y c = false)) ∧
    (PC k y = 13 → PC (k+1) y = 14) ∧
    (PC k y = 14 → PC (k+1) y = 15) ∧
    (PC k y = 15 → PC (k+1) y = 16 ∧ PL (k+1) (WP k y) = false) ∧
    (PC k y = 16 → PC (k+1) y = 3) ∧
    (PC k y = 17 → PC (k+1) y = (if AN k y = true then 18 else 1)) ∧
    (PC k y = 18 → PC (k+1) y = 19) ∧
    (PC k y = 19 → PC (k+1) y = 20 ∧ PL k (UP k y) = false) ∧
    (PC k y = 20 → PC (k+1) y = 21) ∧
    (PC k y = 21 → PC (k+1) y = 22) ∧
    (PC k y = 22 → PC (k+1) y = 23) ∧
    (PC k y = 23 → PC (k+1) y = 17) ∧
    (PC k y ≠ 5 → PC k y ≠ 6 → PC k y ≠ 12 → ∀ c, TD (k+1) y c = TD k y c) ∧
    (PC k y ≠ 0 → UP (k+1) y = UP k y) ∧
    (PC k y ≠ 4 → WP (k+1) y = WP k y) := by
  unfold tlbStep tlbFr at hs
  rcases hs with ⟨m, hg, -, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨m, hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, -, h1, h2, h3, h4, h5, h6⟩ | ⟨cpu, hg, hcpu, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, hall, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, hal, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨cpu, hg, hcpu, -, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, hall, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, hpl, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩ | ⟨hg, h1, h2, h3, h4, h5, h6⟩
  all_goals (rw [h1, h2, h3, h5, h6]; simp [hg])
  all_goals (first | assumption | tauto | exact ⟨cpu, hcpu, fun h => absurd rfl h, fun d hd _ => hd⟩)
end TlbLiveProofs

/-! Part 2: ranks, edges and the liveness argument. -/

def tlbEdge (i n : Bool) (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ (b = 3 ∨ b = 4)) ∨
  (a = 3 ∧ b = (if i = true then 17 else 1)) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨
  (a = 6 ∧ (b = 7 ∨ b = 12)) ∨ (a = 7 ∧ (b = 6 ∨ b = 8)) ∨ (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 10) ∨
  (a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 6) ∨ (a = 12 ∧ (b = 12 ∨ b = 13)) ∨ (a = 13 ∧ b = 14) ∨
  (a = 14 ∧ b = 15) ∨ (a = 15 ∧ b = 16) ∨ (a = 16 ∧ b = 3) ∨
  (a = 17 ∧ b = (if n = true then 18 else 1)) ∨ (a = 18 ∧ b = 19) ∨ (a = 19 ∧ b = 20) ∨
  (a = 20 ∧ b = 21) ∨ (a = 21 ∧ b = 22) ∨ (a = 22 ∧ b = 23) ∨ (a = 23 ∧ b = 17)

/-- Responder rank of the current cpu of an initiator waiting at LockAction. -/
def tlbRhoC (a : ℕ) : ℕ := if a = 20 then 3 else if a = 21 then 2 else if a = 22 then 1 else 0

/-- Rank of a todo cpu of an initiator waiting for quiescence. -/
def tlbSigma (a : ℕ) : ℕ :=
  if a = 19 then 0 else if a = 18 then 1 else if a = 17 then 2 else if a = 23 ∨ a = 3 then 3
  else if 5 ≤ a ∧ a ≤ 16 then 4 else if a = 4 then 5 else if a = 2 then 6 else if a = 1 then 7 else 8

/-- Offsets of the shootdown loop. -/
def tlbO (a : ℕ) : ℕ :=
  if a = 6 then 5 else if a = 7 then 10 else if a = 8 then 9 else if a = 9 then 8
  else if a = 10 then 7 else 6

/-- Distance of a processor to MainCheck / ResponderClearActionNeeded. -/
def tlbG (a : ℕ) : ℕ :=
  if a = 1 ∨ a = 21 then 0 else if a = 20 ∨ a = 0 then 1 else if a = 19 then 2 else if a = 18 then 3
  else if a = 17 then 4 else if a = 3 ∨ a = 23 then 5 else if a = 22 ∨ a = 16 then 6
  else if 6 ≤ a ∧ a ≤ 15 then 7 else if a = 5 then 8 else if a = 4 then 9 else 10

theorem tlbRhoC_mono (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b) (h19 : a ≠ 19) :
    tlbRhoC b ≤ tlbRhoC a := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbRhoC_dec (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b) (hpos : 0 < tlbRhoC a) :
    tlbRhoC b < tlbRhoC a := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbRhoC_pos (a : ℕ) (hpos : 0 < tlbRhoC a) : a = 20 ∨ a = 21 ∨ a = 22 := by
  unfold tlbRhoC at hpos; split_ifs at hpos <;> (try simp at hpos) <;> omega

theorem tlbRhoC_zero (a : ℕ) (h0 : tlbRhoC a = 0) : ¬ (20 ≤ a ∧ a ≤ 22) := by
  unfold tlbRhoC at h0; split_ifs at h0 <;> (try simp at h0) <;> omega

theorem tlbSigma_mono (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b)
    (h3 : a = 3 → i = true) (hn : n = true) (h19 : a ≠ 19) (h0 : a ≠ 0) (h20 : a ≠ 20) (h21 : a ≠ 21)
    (h22 : a ≠ 22) : tlbSigma b ≤ tlbSigma a := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbSigma_dec (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b)
    (h3 : a = 3 → i = true) (hn : n = true)
    (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 17 ∨ a = 18 ∨ a = 23) : tlbSigma b < tlbSigma a := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbSigma_inact (a : ℕ) (h0 : a ≠ 0) (h20 : a ≠ 20) (h21 : a ≠ 21) (h22 : a ≠ 22) (h24 : a < 24)
    (hs : tlbSigma a = 0 ∨ tlbSigma a = 4) : a = 19 ∨ (5 ≤ a ∧ a ≤ 16) := by
  unfold tlbSigma at hs; split_ifs at hs <;> (try simp at hs) <;> omega

theorem tlbSigma_act (a : ℕ) (h0 : a ≠ 0) (h20 : a ≠ 20) (h21 : a ≠ 21) (h22 : a ≠ 22) (h24 : a < 24)
    (hs : ¬ (tlbSigma a = 0 ∨ tlbSigma a = 4)) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 17 ∨ a = 18 ∨ a = 23 := by
  unfold tlbSigma at hs; split_ifs at hs <;> (try simp at hs) <;> omega

theorem tlbG_dec (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b)
    (hh : ¬ (6 ≤ a ∧ a ≤ 15)) (h1 : a ≠ 1) (h21 : a ≠ 21) : tlbG b < tlbG a := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbO_dec (i n : Bool) (a b : ℕ) (he : tlbEdge i n a b)
    (h7 : 7 ≤ a) (h11 : a ≤ 11) : tlbO b < tlbO a ∧ 6 ≤ b ∧ b ≤ 11 := by
  unfold tlbEdge at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (cases i <;> cases n <;> first | decide | simp [tlbRhoC, tlbSigma, tlbG, tlbO] at *)

theorem tlbO_bound (a : ℕ) : tlbO a ≤ 10 ∧ 5 ≤ tlbO a := by
  unfold tlbO; split_ifs <;> omega

theorem tlb_countP_le {α : Type} (L : List α) (f g : α → Bool) (hfg : ∀ c, g c = true → f c = true) :
    L.countP g ≤ L.countP f := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons]
    by_cases hg : g a = true
    · have hf := hfg a hg
      simp [hg, hf]; omega
    · by_cases hf : f a = true
      · simp [hg, hf]; omega
      · simp [hg, hf]; omega

theorem tlb_countP_lt {α : Type} (L : List α) (f g : α → Bool) (hfg : ∀ c, g c = true → f c = true)
    (c0 : α) (hc0 : c0 ∈ L) (hf0 : f c0 = true) (hg0 : g c0 = false) :
    L.countP g < L.countP f := by
  induction L with
  | nil => simp at hc0
  | cons a L ih =>
    simp only [List.countP_cons]
    have hle := tlb_countP_le L f g hfg
    rcases List.mem_cons.mp hc0 with h0 | h0
    · subst h0
      simp [hf0, hg0]; omega
    · have := ih h0
      by_cases hg : g a = true
      · have hf := hfg a hg
        simp [hg, hf]; omega
      · by_cases hf : f a = true
        · simp [hg, hf]; omega
        · simp [hg, hf]; omega

theorem tlb_stab_aux (f : ℕ → ℕ) : ∀ n k, f k = n → (∀ t, k ≤ t → f (t+1) ≤ f t) →
    ∃ t1, k ≤ t1 ∧ ∀ t, t1 ≤ t → f t = f t1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hfk hmono
    have hle : ∀ t, k ≤ t → f t ≤ f k := by
      intro t hkt
      induction t, hkt using Nat.le_induction with
      | base => exact le_refl _
      | succ m hkm ihm => exact le_trans (hmono m hkm) ihm
    by_cases hc : ∀ t, k ≤ t → f t = f k
    · exact ⟨k, le_refl _, hc⟩
    · obtain ⟨t, hkt, hne⟩ : ∃ t, k ≤ t ∧ f t ≠ f k := by
        by_contra hcon
        exact hc (fun t hkt => by by_contra hne; exact hcon ⟨t, hkt, hne⟩)
      have hlt : f t < n := by have := hle t hkt; omega
      obtain ⟨t1, ht1, hc1⟩ := ih (f t) hlt t rfl (fun t' ht' => hmono t' (by omega))
      exact ⟨t1, by omega, hc1⟩

theorem tlb_stab (f : ℕ → ℕ) (k : ℕ) (hmono : ∀ t, k ≤ t → f (t+1) ≤ f t) :
    ∃ t1, k ≤ t1 ∧ ∀ t, t1 ≤ t → f t = f t1 :=
  tlb_stab_aux f (f k) k rfl hmono

section TlbLiveProofs2
variable {P M : Type} [DecidableEq P] [DecidableEq M]
  {PC : ℕ → P → ℕ} {UP WP : ℕ → P → M} {CC : ℕ → P → P} {TD : ℕ → P → P → Bool}
  {PL : ℕ → M → Bool} {AL AN AC IN : ℕ → P → Bool}

theorem tlbStep_edge (hs : tlbStep PC UP WP CC TD PL AL AN AC IN y k) :
    tlbEdge (IN k y) (AN k y) (PC k y) (PC (k+1) y) := by
  unfold tlbStep tlbFr at hs
  rcases hs with ⟨m, hg, -, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨m, hg, h1, -⟩ |
    ⟨hg, -, h1, -⟩ | ⟨cpu, hg, -, h1, -⟩ | ⟨hg, -, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, -, h1, -⟩ | ⟨hg, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨cpu, hg, -, -, h1, -⟩ |
    ⟨hg, -, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, -, h1, -⟩ | ⟨hg, h1, -⟩ |
    ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩ | ⟨hg, h1, -⟩
  all_goals (rw [h1]; simp only [ite_true, hg]; unfold tlbEdge; simp)
  all_goals (first | tauto | (split_ifs <;> simp))

variable (h : TlbTrace PC UP WP CC TD PL AL AN AC IN)
include h

theorem tlb_actor (k : ℕ) (x : P)
    (hch : ¬ (PC (k+1) x = PC k x ∧ UP (k+1) x = UP k x ∧ WP (k+1) x = WP k x ∧ CC (k+1) x = CC k x ∧
      ∀ c, TD (k+1) x c = TD k x c)) :
    tlbStep PC UP WP CC TD PL AL AN AC IN x k := by
  obtain ⟨y, hy⟩ := h.step k
  by_cases hxy : x = y
  · subst hxy; exact hy
  · exact absurd (tlbStep_frame hy x hxy) hch

theorem tlb_frozen (x : P) (k j : ℕ)
    (hno : ∀ t, k ≤ t → t < j → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t) :
    ∀ t, k ≤ t → t ≤ j → PC t x = PC k x ∧ UP t x = UP k x ∧ WP t x = WP k x ∧ CC t x = CC k x ∧
      ∀ c, TD t x c = TD k x c := by
  intro t hkt
  induction t, hkt using Nat.le_induction with
  | base => intro _; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hnj
    have ih' := ih (by omega)
    have hn : ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x n := hno n hkn (by omega)
    by_cases hs : (PC (n+1) x = PC n x ∧ UP (n+1) x = UP n x ∧ WP (n+1) x = WP n x ∧ CC (n+1) x = CC n x ∧
        ∀ c, TD (n+1) x c = TD n x c)
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hs
      obtain ⟨b1, b2, b3, b4, b5⟩ := ih'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, fun c => (a5 c).trans (b5 c)⟩
    · exact absurd (tlb_actor h n x hs) hn

theorem tlb_frozen_forever (x : P) (k : ℕ)
    (hno : ∀ t, k ≤ t → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t) :
    ∀ t, k ≤ t → PC t x = PC k x ∧ UP t x = UP k x ∧ WP t x = WP k x ∧ CC t x = CC k x ∧
      ∀ c, TD t x c = TD k x c := by
  intro t hkt
  exact tlb_frozen h x k t (fun t' h1 _ => hno t' h1) t hkt (le_refl _)

theorem tlb_first (x : P) (k : ℕ) (hex : ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j ∧
      PC j x = PC k x ∧ UP j x = UP k x ∧ WP j x = WP k x ∧ CC j x = CC k x ∧ ∀ c, TD j x c = TD k x c := by
  classical
  obtain ⟨j0, hj0, hs0⟩ := hex
  have hex' : ∃ n, tlbStep PC UP WP CC TD PL AL AN AC IN x (k + n) := ⟨j0 - k, by rwa [Nat.add_sub_cancel' hj0]⟩
  have hmin : ∀ t, k ≤ t → t < k + Nat.find hex' → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t := by
    intro t hkt htj hst
    have := Nat.find_min hex' (m := t - k) (by omega)
    rw [Nat.add_sub_cancel' hkt] at this
    exact this hst
  have hfz := tlb_frozen h x k (k + Nat.find hex') hmin (k + Nat.find hex') (by omega) (le_refl _)
  exact ⟨k + Nat.find hex', by omega, Nat.find_spec hex', hfz⟩

/-- `x` eventually steps if, assuming it never does, it is eventually always enabled. -/
theorem tlb_ev_of (x : P) (k : ℕ)
    (hen : (∀ t, k ≤ t → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t) →
      ∃ k1, k ≤ k1 ∧ ∀ t, k1 ≤ t → tlbEn PC UP WP CC TD PL AL AC x t) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  by_contra hno
  obtain ⟨k1, hk1, hall⟩ := hen (fun t hkt hst => hno ⟨t, hkt, hst⟩)
  obtain ⟨t, ht, hst⟩ := h.wf x k1 hall
  exact hno ⟨t, by omega, hst⟩

theorem tlb_ev_unguarded (x : P) (k : ℕ)
    (hc : PC k x = 1 ∨ PC k x = 2 ∨ PC k x = 3 ∨ PC k x = 4 ∨ PC k x = 6 ∨ PC k x = 7 ∨ PC k x = 9 ∨
      PC k x = 10 ∨ PC k x = 11 ∨ (13 ≤ PC k x ∧ PC k x ≤ 18) ∨ (20 ≤ PC k x ∧ PC k x ≤ 23)) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  apply tlb_ev_of h x k
  intro hno
  refine ⟨k, le_refl _, fun t hkt => ?_⟩
  have hpc := (tlb_frozen_forever h x k hno t hkt).1
  unfold tlbEn
  rw [hpc]
  omega

theorem tlb_UP_stable (t : ℕ) (x : P) (hx : PC t x ≠ 0) : UP (t+1) x = UP t x := by
  obtain ⟨y, hy⟩ := h.step t
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hUP, -⟩ := tlbStep_own hy
    exact hUP hx
  · exact (tlbStep_frame hy x hxy).2.1

theorem tlb_PC_same (t : ℕ) (x : P) (hx : ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t) :
    PC (t+1) x = PC t x := by
  by_contra hne
  exact hx (tlb_actor h t x (fun hh => hne hh.1))

theorem tlb_fin : ∀ t, ∃ L : List P, ∀ c, PC t c ≠ 0 → c ∈ L := by
  intro t
  induction t with
  | zero => exact ⟨[], fun c hc => absurd (h.init c) hc⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨y, hy⟩ := h.step n
    refine ⟨y :: L, fun c hc => ?_⟩
    by_cases hcy : c = y
    · subst hcy; exact List.mem_cons_self
    · have := (tlbStep_frame hy c hcy).1
      rw [this] at hc
      exact List.mem_cons_of_mem _ (hL c hc)

end TlbLiveProofs2

/-! Part 3: progress at the guarded control points, loops, release, and the main theorem. -/

section TlbLiveProofs3
variable {P M : Type} [DecidableEq P] [DecidableEq M]
  {PC : ℕ → P → ℕ} {UP WP : ℕ → P → M} {CC : ℕ → P → P} {TD : ℕ → P → P → Bool}
  {PL : ℕ → M → Bool} {AL AN AC IN : ℕ → P → Bool}
variable (h : TlbTrace PC UP WP CC TD PL AL AN AC IN)
include h

/-- An initiator at InitiatorLockAction (8) eventually steps. -/
theorem tlb_ev8 (q : P) (k : ℕ) (hq : PC k q = 8) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN q j := by
  apply tlb_ev_of h q k
  intro hno
  have hfz := tlb_frozen_forever h q k hno
  have hPCq : ∀ t, k ≤ t → PC t q = 8 := fun t ht => (hfz t ht).1.trans hq
  have hCCq : ∀ t, k ≤ t → CC t q = CC k q := fun t ht => (hfz t ht).2.2.2.1
  have hWPq : ∀ t, k ≤ t → WP t q = WP k q := fun t ht => (hfz t ht).2.2.1
  have hPLw : ∀ t, k ≤ t → PL t (WP k q) = true := by
    intro t ht; rw [h.invPL]; exact ⟨q, by rw [hPCq t ht]; omega, hWPq t ht⟩
  have hUPc : ∀ t, k ≤ t → UP t (CC k q) = WP k q := by
    intro t ht
    have := h.invMatch t q (by rw [hPCq t ht]; omega)
    rw [hCCq t ht, hWPq t ht] at this; exact this
  have hmono : ∀ t, k ≤ t → tlbRhoC (PC (t+1) (CC k q)) ≤ tlbRhoC (PC t (CC k q)) := by
    intro t ht
    by_cases hst : tlbStep PC UP WP CC TD PL AL AN AC IN (CC k q) t
    · have he := tlbStep_edge hst
      apply tlbRhoC_mono _ _ _ _ he
      intro h19
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19', -⟩ := tlbStep_own hst
      have := (h19' h19).2
      rw [hUPc t ht, hPLw t ht] at this
      exact absurd this (by simp)
    · simp [tlb_PC_same h t _ hst]
  obtain ⟨t1, ht1, hst1⟩ := tlb_stab (fun t => tlbRhoC (PC t (CC k q))) k hmono
  have hz : tlbRhoC (PC t1 (CC k q)) = 0 := by
    by_contra hnz
    have hpos : 0 < tlbRhoC (PC t1 (CC k q)) := Nat.pos_of_ne_zero hnz
    have hc := tlbRhoC_pos _ hpos
    obtain ⟨j, hj, hsj, hpcj, -⟩ := tlb_first h (CC k q) t1 (tlb_ev_unguarded h (CC k q) t1 (by omega))
    have he := tlbStep_edge hsj
    rw [hpcj] at he
    have hlt := tlbRhoC_dec _ _ _ _ he hpos
    have e1 := hst1 (j+1) (by omega)
    omega
  refine ⟨t1, ht1, fun t ht => ?_⟩
  have hzt : tlbRhoC (PC t (CC k q)) = 0 := by
    have := hst1 t ht; omega
  have hnr := tlbRhoC_zero _ hzt
  have hal : AL t (CC t q) = false := by
    rw [hCCq t (by omega)]
    cases hal : AL t (CC k q)
    · rfl
    · exfalso
      rw [h.invAL] at hal
      rcases hal with hr | ⟨q', hq', hcc⟩
      · exact hnr hr
      · have hm := h.invMatch t q' (by omega)
        rw [hcc, hUPc t (by omega)] at hm
        have := h.invPLUniq t q q' (by rw [hPCq t (by omega)]; omega) (by omega)
          (by rw [hWPq t (by omega), hm])
        subst this
        rw [hPCq t (by omega)] at hq'
        omega
  unfold tlbEn
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPCq t (by omega), hal⟩))))))))

/-- An initiator at InitiatorWaitForQuiescence (12) eventually steps. -/
theorem tlb_ev12 (q : P) (k : ℕ) (hq : PC k q = 12) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN q j := by
  apply tlb_ev_of h q k
  intro hno
  have hfz := tlb_frozen_forever h q k hno
  have hPCq : ∀ t, k ≤ t → PC t q = 12 := fun t ht => (hfz t ht).1.trans hq
  have hWPq : ∀ t, k ≤ t → WP t q = WP k q := fun t ht => (hfz t ht).2.2.1
  have hTDq : ∀ t, k ≤ t → ∀ c, TD t q c = TD k q c := fun t ht => (hfz t ht).2.2.2.2
  by_cases hempty : ∀ c, TD k q c = false
  · refine ⟨k, le_refl _, fun t ht => ?_⟩
    unfold tlbEn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨hPCq t ht, fun c => by rw [hTDq t ht]; exact hempty c⟩)))))))))))))
  obtain ⟨c, hc⟩ : ∃ c, TD k q c = true := by
    by_contra hcon
    exact hempty (fun c => by
      cases hh : TD k q c
      · rfl
      · exact absurd ⟨c, hh⟩ hcon)
  have hTDc : ∀ t, k ≤ t → TD t q c = true := fun t ht => (hTDq t ht c).trans hc
  have hPCc0 : ∀ t, k ≤ t → PC t c ≠ 0 := fun t ht => h.invTodo t q c (hTDc t ht)
  have henc : ∀ t, k ≤ t → (AC t c = false ∨ UP t c ≠ WP t q) →
      tlbEn PC UP WP CC TD PL AL AC q t := by
    intro t ht hcond
    unfold tlbEn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨hPCq t ht, c, hTDc t ht, hcond⟩))))))))))))
  have hUPc : ∀ t, k ≤ t → UP t c = UP k c := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ n hkn ih => rw [tlb_UP_stable h n c (hPCc0 n hkn), ih]
  have hinact : ∀ t, (5 ≤ PC t c ∧ PC t c ≤ 16) ∨ (19 ≤ PC t c ∧ PC t c ≤ 23) → AC t c = false := by
    intro t hin
    have hact := h.invActive t c
    cases hac : AC t c
    · rfl
    · rw [hac] at hact
      exact absurd hin (hact.mp rfl)
  by_cases hcq : c = q
  · subst hcq
    refine ⟨k, le_refl _, fun t ht => henc t ht (Or.inl (hinact t ?_))⟩
    rw [hPCq t ht]; omega
  by_cases hup : UP k c = WP k q
  swap
  · refine ⟨k, le_refl _, fun t ht => henc t ht (Or.inr ?_)⟩
    rw [hUPc t ht, hWPq t ht]; exact hup
  have hUPw : ∀ t, k ≤ t → UP t c = WP t q := fun t ht => by rw [hUPc t ht, hWPq t ht]; exact hup
  have hAN : ∀ t, k ≤ t → AN t c = true :=
    fun t ht => h.invPh2N t q c (hPCq t ht) hcq (hPCc0 t ht) (hUPw t ht)
  have hIN : ∀ t, k ≤ t → PC t c = 3 → IN t c = true := by
    intro t ht h3
    rcases h.invPh2W t q c (hPCq t ht) hcq (hPCc0 t ht) (hUPw t ht) with hi | hi | hi | hi | hi
    · exact hi
    all_goals omega
  have hNP : ∀ t, k ≤ t → ¬ (PC t c = 0 ∨ PC t c = 20 ∨ PC t c = 21 ∨ PC t c = 22) :=
    fun t ht => h.invPh2P t q c (hPCq t ht) hcq (hPCc0 t ht) (hUPw t ht)
  have hPLw : ∀ t, k ≤ t → PL t (WP k q) = true := by
    intro t ht; rw [h.invPL]; exact ⟨q, by rw [hPCq t ht]; omega, hWPq t ht⟩
  have hmono : ∀ t, k ≤ t → tlbSigma (PC (t+1) c) ≤ tlbSigma (PC t c) := by
    intro t ht
    by_cases hst : tlbStep PC UP WP CC TD PL AL AN AC IN c t
    · have he := tlbStep_edge hst
      have hn := hNP t ht
      apply tlbSigma_mono _ _ _ _ he (hIN t ht) (hAN t ht)
      · intro h19
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19', -⟩ := tlbStep_own hst
        have := (h19' h19).2
        rw [hUPc t ht, hup, hPLw t ht] at this
        exact absurd this (by simp)
      all_goals omega
    · simp [tlb_PC_same h t _ hst]
  obtain ⟨t1, ht1, hst1⟩ := tlb_stab (fun t => tlbSigma (PC t c)) k hmono
  by_cases hs04 : tlbSigma (PC t1 c) = 0 ∨ tlbSigma (PC t1 c) = 4
  · refine ⟨t1, ht1, fun t ht => henc t (by omega) (Or.inl (hinact t ?_))⟩
    have hst := hst1 t ht
    have hn := hNP t (by omega)
    have hr := h.range t c
    have hia := tlbSigma_inact (PC t c) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hst]; exact hs04)
    omega
  · exfalso
    have hn := hNP t1 ht1
    have hr := h.range t1 c
    have ha := tlbSigma_act (PC t1 c) (by omega) (by omega) (by omega) (by omega) (by omega) hs04
    obtain ⟨j, hj, hsj, hpcj, -⟩ := tlb_first h c t1 (tlb_ev_unguarded h c t1 (by omega))
    have he := tlbStep_edge hsj
    rw [hpcj] at he
    have hlt := tlbSigma_dec _ _ _ _ he (fun h3 => hIN j (by omega) (by rw [hpcj]; exact h3))
      (hAN j (by omega)) ha
    have e1 := hst1 (j+1) (by omega)
    omega

/-- The shootdown loop (6..11) reaches InitiatorWaitForQuiescence (12). -/
theorem tlb_loop1 (q : P) (L : List P) :
    ∀ n t, 6 * L.countP (TD t q) + tlbO (PC t q) = n → 6 ≤ PC t q → PC t q ≤ 11 →
      (∀ c, TD t q c = true → c ∈ L) →
      ∃ j, t ≤ j ∧ PC j q = 12 ∧ WP j q = WP t q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn h6 h11 hL
    have hev : ∃ j, t ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN q j := by
      by_cases h8 : PC t q = 8
      · exact tlb_ev8 h q t h8
      · exact tlb_ev_unguarded h q t (by omega)
    obtain ⟨j, hj, hsj, hpcj, -, hwpj, -, htdj⟩ := tlb_first h q t hev
    have he := tlbStep_edge hsj
    have hr := h.range (j+1) q
    obtain ⟨-, -, -, -, -, -, h6', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTD, -, hWP⟩ :=
      tlbStep_own hsj
    have hwp1 : WP (j+1) q = WP t q := by rw [hWP (by omega), hwpj]
    have htdeq : TD j q = TD t q := funext htdj
    by_cases h12 : PC (j+1) q = 12
    · exact ⟨j+1, by omega, h12, hwp1⟩
    by_cases hat6 : PC t q = 6
    · rcases h6' (hpcj.trans hat6) with ⟨hp7, c0, hc0, hc0', hoth⟩ | ⟨hp12, -⟩
      · have hsub : ∀ d, TD (j+1) q d = true → TD j q d = true := by
          intro d hd
          by_cases hdc : d = c0
          · subst hdc; rw [hc0'] at hd; exact absurd hd (by simp)
          · rw [← hoth d hdc]; exact hd
        have hc0L : c0 ∈ L := hL c0 (by rw [← htdj c0]; exact hc0)
        have hlt := tlb_countP_lt L (TD j q) (TD (j+1) q) hsub c0 hc0L hc0 hc0'
        rw [htdeq] at hlt
        have hob := tlbO_bound (PC t q)
        have hO7 : tlbO (PC (j+1) q) = 10 := by rw [hp7]; rfl
        have hO6 : tlbO (PC t q) = 5 := by rw [hat6]; rfl
        obtain ⟨j', hj', hp', hw'⟩ := ih (6 * L.countP (TD (j+1) q) + tlbO (PC (j+1) q)) (by omega) (j+1) rfl
          (by omega) (by omega)
          (fun d hd => hL d (by rw [← htdj d]; exact hsub d hd))
        exact ⟨j', by omega, hp', hw'.trans hwp1⟩
      · exact absurd hp12 h12
    · have hTDs : ∀ d, TD (j+1) q d = TD j q d := hTD (by omega) (by omega) (by omega)
      have htd1 : TD (j+1) q = TD t q := by funext d; rw [hTDs d, htdj d]
      rw [hpcj] at he
      have ho := tlbO_dec _ _ _ _ he (by omega) h11
      obtain ⟨j', hj', hp', hw'⟩ := ih (6 * L.countP (TD (j+1) q) + tlbO (PC (j+1) q))
        (by rw [htd1, ← hn]; omega) (j+1) rfl ho.2.1 ho.2.2
        (fun d hd => hL d (by rw [htd1] at hd; exact hd))
      exact ⟨j', by omega, hp', hw'.trans hwp1⟩

/-- The quiescence loop (12) reaches InitiatorUpdateEntry (13). -/
theorem tlb_loop2 (q : P) (L : List P) :
    ∀ n t, L.countP (TD t q) = n → PC t q = 12 → (∀ c, TD t q c = true → c ∈ L) →
      ∃ j, t ≤ j ∧ PC j q = 13 ∧ WP j q = WP t q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn h12 hL
    obtain ⟨j, hj, hsj, hpcj, -, hwpj, -, htdj⟩ := tlb_first h q t (tlb_ev12 h q t h12)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h12', -, -, -, -, -, -, -, -, -, -, -, -, -, hWP⟩ :=
      tlbStep_own hsj
    have hwp1 : WP (j+1) q = WP t q := by rw [hWP (by omega), hwpj]
    have htdeq : TD j q = TD t q := funext htdj
    rcases h12' (hpcj.trans h12) with ⟨hp, c0, hc0, hc0', hoth⟩ | ⟨hp, -⟩
    · have hsub : ∀ d, TD (j+1) q d = true → TD j q d = true := by
        intro d hd
        by_cases hdc : d = c0
        · subst hdc; rw [hc0'] at hd; exact absurd hd (by simp)
        · rw [← hoth d hdc]; exact hd
      have hc0L : c0 ∈ L := hL c0 (by rw [← htdj c0]; exact hc0)
      have hlt := tlb_countP_lt L (TD j q) (TD (j+1) q) hsub c0 hc0L hc0 hc0'
      rw [htdeq] at hlt
      obtain ⟨j', hj', hp', hw'⟩ := ih (L.countP (TD (j+1) q)) (by omega) (j+1) rfl hp
        (fun d hd => hL d (by rw [← htdj d]; exact hsub d hd))
      exact ⟨j', by omega, hp', hw'.trans hwp1⟩
    · exact ⟨j+1, by omega, hp, hwp1⟩

/-- A lock holder (6..15) eventually performs UnlockPmap. -/
theorem tlb_hold (q : P) (k : ℕ) (hk : 6 ≤ PC k q ∧ PC k q ≤ 15) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN q j ∧ PC j q = 15 ∧ WP j q = WP k q := by
  have h12 : ∃ j, k ≤ j ∧ 12 ≤ PC j q ∧ PC j q ≤ 15 ∧ WP j q = WP k q := by
    by_cases hlo : PC k q ≤ 11
    · obtain ⟨L, hL⟩ := tlb_fin h k
      obtain ⟨j, hj, hp, hw⟩ := tlb_loop1 h q L _ k rfl hk.1 hlo (fun c hc => hL c (h.invTodo k q c hc))
      exact ⟨j, hj, by omega, by omega, hw⟩
    · exact ⟨k, le_refl _, by omega, hk.2, rfl⟩
  obtain ⟨j1, hj1, hp1, hp1', hw1⟩ := h12
  have h13 : ∃ j, k ≤ j ∧ 13 ≤ PC j q ∧ PC j q ≤ 15 ∧ WP j q = WP k q := by
    by_cases he12 : PC j1 q = 12
    · obtain ⟨L, hL⟩ := tlb_fin h j1
      obtain ⟨j, hj, hp, hw⟩ := tlb_loop2 h q L _ j1 rfl he12 (fun c hc => hL c (h.invTodo j1 q c hc))
      exact ⟨j, by omega, by omega, by omega, hw.trans hw1⟩
    · exact ⟨j1, hj1, by omega, hp1', hw1⟩
  obtain ⟨j2, hj2, hp2, hp2', hw2⟩ := h13
  have step_ug : ∀ t, (PC t q = 13 ∨ PC t q = 14) → ∃ j, t ≤ j ∧ PC j q = PC t q + 1 ∧ WP j q = WP t q := by
    intro t ht
    obtain ⟨j, hj, hsj, hpcj, -, hwpj, -⟩ := tlb_first h q t (tlb_ev_unguarded h q t (by omega))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13', h14', -, -, -, -, -, -, -, -, -, -, -, hWP⟩ :=
      tlbStep_own hsj
    refine ⟨j+1, by omega, ?_, by rw [hWP (by omega), hwpj]⟩
    rcases ht with ht | ht
    · rw [h13' (hpcj.trans ht), ht]
    · rw [h14' (hpcj.trans ht), ht]
  have h15 : ∃ j, k ≤ j ∧ PC j q = 15 ∧ WP j q = WP k q := by
    by_cases e15 : PC j2 q = 15
    · exact ⟨j2, hj2, e15, hw2⟩
    by_cases e14 : PC j2 q = 14
    · obtain ⟨j, hj, hp, hw⟩ := step_ug j2 (Or.inr e14)
      exact ⟨j, by omega, by omega, hw.trans hw2⟩
    · have e13 : PC j2 q = 13 := by omega
      obtain ⟨j, hj, hp, hw⟩ := step_ug j2 (Or.inl e13)
      obtain ⟨j', hj', hp', hw'⟩ := step_ug j (Or.inr (by omega))
      exact ⟨j', by omega, by omega, hw'.trans (hw.trans hw2)⟩
  obtain ⟨j3, hj3, hp3, hw3⟩ := h15
  obtain ⟨j, hj, hsj, hpcj, -, hwpj, -⟩ := tlb_first h q j3 (tlb_ev_unguarded h q j3 (by omega))
  exact ⟨j, by omega, hsj, hpcj.trans hp3, hwpj.trans hw3⟩

/-- Every held page-map lock is eventually released. -/
theorem tlb_release (m : M) (k : ℕ) (hm : PL k m = true) : ∃ j, k ≤ j ∧ PL j m = false := by
  obtain ⟨q, hq, hw⟩ := (h.invPL k m).mp hm
  obtain ⟨j, hj, hsj, hp, hwj⟩ := tlb_hold h q k hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h15', -⟩ := tlbStep_own hsj
  have := (h15' hp).2
  rw [hwj, hw] at this
  exact ⟨j+1, by omega, this⟩

theorem tlb_free (m : M) (k : ℕ) : ∃ j, k ≤ j ∧ PL j m = false := by
  cases hm : PL k m
  · exact ⟨k, le_refl _, hm⟩
  · exact tlb_release h m k hm

theorem tlb_ev0 (x : P) (k : ℕ) (hx : PC k x = 0) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  by_contra hno
  have hno' : ∀ t, k ≤ t → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t := fun t ht hs => hno ⟨t, ht, hs⟩
  have hfz := tlb_frozen_forever h x k hno'
  obtain ⟨m0⟩ := h.inh
  obtain ⟨t, ht, hst⟩ := h.sfBoot x k (fun k' hk' => by
    obtain ⟨j, hj, hpl⟩ := tlb_free h m0 k'
    exact ⟨j, hj, (hfz j (by omega)).1.trans hx, m0, hpl⟩)
  exact hno' t ht hst

theorem tlb_ev5 (x : P) (k : ℕ) (hx : PC k x = 5) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  by_contra hno
  have hno' : ∀ t, k ≤ t → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t := fun t ht hs => hno ⟨t, ht, hs⟩
  have hfz := tlb_frozen_forever h x k hno'
  obtain ⟨t, ht, hst⟩ := h.sfLock x k (fun k' hk' => by
    obtain ⟨j, hj, hpl⟩ := tlb_free h (WP k x) k'
    exact ⟨j, hj, (hfz j (by omega)).1.trans hx, by rw [(hfz j (by omega)).2.2.1]; exact hpl⟩)
  exact hno' t ht hst

theorem tlb_ev19 (x : P) (k : ℕ) (hx : PC k x = 19) :
    ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  by_contra hno
  have hno' : ∀ t, k ≤ t → ¬ tlbStep PC UP WP CC TD PL AL AN AC IN x t := fun t ht hs => hno ⟨t, ht, hs⟩
  have hfz := tlb_frozen_forever h x k hno'
  obtain ⟨t, ht, hst⟩ := h.sfResp x k (fun k' hk' => by
    obtain ⟨j, hj, hpl⟩ := tlb_free h (UP k x) k'
    exact ⟨j, hj, (hfz j (by omega)).1.trans hx, by rw [(hfz j (by omega)).2.1]; exact hpl⟩)
  exact hno' t ht hst

/-- Every processor always eventually takes a step. -/
theorem tlb_ev (x : P) (k : ℕ) : ∃ j, k ≤ j ∧ tlbStep PC UP WP CC TD PL AL AN AC IN x j := by
  have hr := h.range k x
  by_cases h0 : PC k x = 0
  · exact tlb_ev0 h x k h0
  by_cases h5 : PC k x = 5
  · exact tlb_ev5 h x k h5
  by_cases h8 : PC k x = 8
  · exact tlb_ev8 h x k h8
  by_cases h12 : PC k x = 12
  · exact tlb_ev12 h x k h12
  by_cases h19 : PC k x = 19
  · exact tlb_ev19 h x k h19
  exact tlb_ev_unguarded h x k (by omega)

theorem tlb_main_aux (p : P) : ∀ n k, tlbG (PC k p) = n → ∃ j, k ≤ j ∧ (PC j p = 1 ∨ PC j p = 21) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn
    by_cases hg : PC k p = 1 ∨ PC k p = 21
    · exact ⟨k, le_refl _, hg⟩
    have hr := h.range k p
    by_cases hh : 6 ≤ PC k p ∧ PC k p ≤ 15
    · obtain ⟨j, hj, hsj, hp, -⟩ := tlb_hold h p k hh
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h15', -⟩ := tlbStep_own hsj
      have hp16 := (h15' hp).1
      have hk7 : tlbG (PC k p) = 7 := by
        unfold tlbG; split_ifs <;> omega
      have hlt : tlbG (PC (j+1) p) < n := by
        rw [hp16, ← hn, hk7]; decide
      obtain ⟨j', hj', hg'⟩ := ih _ hlt (j+1) rfl
      exact ⟨j', by omega, hg'⟩
    · obtain ⟨j, hj, hsj, hpcj, -⟩ := tlb_first h p k (tlb_ev h p k)
      have he := tlbStep_edge hsj
      rw [hpcj] at he
      have hlt := tlbG_dec _ _ _ _ he hh (by omega) (by omega)
      obtain ⟨j', hj', hg'⟩ := ih _ (by omega) (j+1) rfl
      exact ⟨j', by omega, hg'⟩

/-- The liveness property in plain terms. -/
theorem tlb_main (p : P) (k : ℕ) : ∃ j, k ≤ j ∧ (PC j p = 1 ∨ PC j p = 21) :=
  tlb_main_aux h p _ k rfl

end TlbLiveProofs3
end

-- lemma module TlbCode
section
theorem tlbCode_mem {L : Type} [pcLabel_EnumClass L] (x : L) :
    x ∈ [(pcLabel_EnumClass.Boot : L), (pcLabel_EnumClass.MainCheck : L), (pcLabel_EnumClass.MainChoose : L), (pcLabel_EnumClass.MainHandleInterrupt : L), (pcLabel_EnumClass.InitiatorDeactivate : L), (pcLabel_EnumClass.InitiatorLockPmap : L), (pcLabel_EnumClass.InitiatorForSend : L), (pcLabel_EnumClass.InitiatorCheckCpuPmap : L), (pcLabel_EnumClass.InitiatorLockAction : L), (pcLabel_EnumClass.InitiatorSetActionNeeded : L), (pcLabel_EnumClass.InitiatorUnlockAction : L), (pcLabel_EnumClass.InitiatorInterrupt : L), (pcLabel_EnumClass.InitiatorWaitForQuiescence : L), (pcLabel_EnumClass.InitiatorUpdateEntry : L), (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : L), (pcLabel_EnumClass.InitiatorUnlockPmap : L), (pcLabel_EnumClass.InitiatorReactivate : L), (pcLabel_EnumClass.ResponderCheck : L), (pcLabel_EnumClass.ResponderDeactivate : L), (pcLabel_EnumClass.ResponderLockAction : L), (pcLabel_EnumClass.ResponderRefreshTlb : L), (pcLabel_EnumClass.ResponderClearActionNeeded : L), (pcLabel_EnumClass.ResponderUnlockAction : L), (pcLabel_EnumClass.ResponderReactivate : L)] := by
  rcases pcLabel_EnumClass.complete x with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]

theorem tlbCode_exists {L : Type} [pcLabel_EnumClass L] :
    ∃ tag : L → ℕ, (∀ x y, tag x = tag y → x = y) ∧ (∀ x, tag x < 24) ∧
      tag (pcLabel_EnumClass.Boot : L) = 0 ∧
      tag (pcLabel_EnumClass.MainCheck : L) = 1 ∧
      tag (pcLabel_EnumClass.MainChoose : L) = 2 ∧
      tag (pcLabel_EnumClass.MainHandleInterrupt : L) = 3 ∧
      tag (pcLabel_EnumClass.InitiatorDeactivate : L) = 4 ∧
      tag (pcLabel_EnumClass.InitiatorLockPmap : L) = 5 ∧
      tag (pcLabel_EnumClass.InitiatorForSend : L) = 6 ∧
      tag (pcLabel_EnumClass.InitiatorCheckCpuPmap : L) = 7 ∧
      tag (pcLabel_EnumClass.InitiatorLockAction : L) = 8 ∧
      tag (pcLabel_EnumClass.InitiatorSetActionNeeded : L) = 9 ∧
      tag (pcLabel_EnumClass.InitiatorUnlockAction : L) = 10 ∧
      tag (pcLabel_EnumClass.InitiatorInterrupt : L) = 11 ∧
      tag (pcLabel_EnumClass.InitiatorWaitForQuiescence : L) = 12 ∧
      tag (pcLabel_EnumClass.InitiatorUpdateEntry : L) = 13 ∧
      tag (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : L) = 14 ∧
      tag (pcLabel_EnumClass.InitiatorUnlockPmap : L) = 15 ∧
      tag (pcLabel_EnumClass.InitiatorReactivate : L) = 16 ∧
      tag (pcLabel_EnumClass.ResponderCheck : L) = 17 ∧
      tag (pcLabel_EnumClass.ResponderDeactivate : L) = 18 ∧
      tag (pcLabel_EnumClass.ResponderLockAction : L) = 19 ∧
      tag (pcLabel_EnumClass.ResponderRefreshTlb : L) = 20 ∧
      tag (pcLabel_EnumClass.ResponderClearActionNeeded : L) = 21 ∧
      tag (pcLabel_EnumClass.ResponderUnlockAction : L) = 22 ∧
      tag (pcLabel_EnumClass.ResponderReactivate : L) = 23 := by
  obtain ⟨tag, htag⟩ := Veil.Enum.tags_of_distinct (pcLabel_EnumClass.distinct (pcLabel := L))
  refine ⟨tag, ?_, ?_, ?_⟩
  · intro x y hxy
    have hnd : ([(pcLabel_EnumClass.Boot : L), (pcLabel_EnumClass.MainCheck : L), (pcLabel_EnumClass.MainChoose : L), (pcLabel_EnumClass.MainHandleInterrupt : L), (pcLabel_EnumClass.InitiatorDeactivate : L), (pcLabel_EnumClass.InitiatorLockPmap : L), (pcLabel_EnumClass.InitiatorForSend : L), (pcLabel_EnumClass.InitiatorCheckCpuPmap : L), (pcLabel_EnumClass.InitiatorLockAction : L), (pcLabel_EnumClass.InitiatorSetActionNeeded : L), (pcLabel_EnumClass.InitiatorUnlockAction : L), (pcLabel_EnumClass.InitiatorInterrupt : L), (pcLabel_EnumClass.InitiatorWaitForQuiescence : L), (pcLabel_EnumClass.InitiatorUpdateEntry : L), (pcLabel_EnumClass.InitiatorMaybeRefreshOwnTlb : L), (pcLabel_EnumClass.InitiatorUnlockPmap : L), (pcLabel_EnumClass.InitiatorReactivate : L), (pcLabel_EnumClass.ResponderCheck : L), (pcLabel_EnumClass.ResponderDeactivate : L), (pcLabel_EnumClass.ResponderLockAction : L), (pcLabel_EnumClass.ResponderRefreshTlb : L), (pcLabel_EnumClass.ResponderClearActionNeeded : L), (pcLabel_EnumClass.ResponderUnlockAction : L), (pcLabel_EnumClass.ResponderReactivate : L)].map tag).Nodup := by
      rw [htag]; exact List.nodup_range'
    exact List.inj_on_of_nodup_map hnd (tlbCode_mem x) (tlbCode_mem y) hxy
  · intro x
    have hm := List.mem_map_of_mem (f := tag) (tlbCode_mem x)
    rw [htag] at hm
    simp [List.mem_range'] at hm
    omega
  · simp [List.range'] at htag
    exact htag

theorem tlbCode_iff {L : Type} (tag : L → ℕ) (hinj : ∀ x y, tag x = tag y → x = y) (x c : L) (k : ℕ)
    (hc : tag c = k) : x = c ↔ tag x = k :=
  ⟨fun hx => hx ▸ hc, fun ht => hinj _ _ (ht.trans hc.symm)⟩
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  generalize readFrom th = T
  cases T
  dsimp only
  intro hfair p0
  obtain ⟨tag, htinj, htlt, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23⟩ := tlbCode_exists (L := pcLabel)
  have e0 := fun x => tlbCode_iff tag htinj x _ _ c0
  have e1 := fun x => tlbCode_iff tag htinj x _ _ c1
  have e2 := fun x => tlbCode_iff tag htinj x _ _ c2
  have e3 := fun x => tlbCode_iff tag htinj x _ _ c3
  have e4 := fun x => tlbCode_iff tag htinj x _ _ c4
  have e5 := fun x => tlbCode_iff tag htinj x _ _ c5
  have e6 := fun x => tlbCode_iff tag htinj x _ _ c6
  have e7 := fun x => tlbCode_iff tag htinj x _ _ c7
  have e8 := fun x => tlbCode_iff tag htinj x _ _ c8
  have e9 := fun x => tlbCode_iff tag htinj x _ _ c9
  have e10 := fun x => tlbCode_iff tag htinj x _ _ c10
  have e11 := fun x => tlbCode_iff tag htinj x _ _ c11
  have e12 := fun x => tlbCode_iff tag htinj x _ _ c12
  have e13 := fun x => tlbCode_iff tag htinj x _ _ c13
  have e14 := fun x => tlbCode_iff tag htinj x _ _ c14
  have e15 := fun x => tlbCode_iff tag htinj x _ _ c15
  have e16 := fun x => tlbCode_iff tag htinj x _ _ c16
  have e17 := fun x => tlbCode_iff tag htinj x _ _ c17
  have e18 := fun x => tlbCode_iff tag htinj x _ _ c18
  have e19 := fun x => tlbCode_iff tag htinj x _ _ c19
  have e20 := fun x => tlbCode_iff tag htinj x _ _ c20
  have e21 := fun x => tlbCode_iff tag htinj x _ _ c21
  have e22 := fun x => tlbCode_iff tag htinj x _ _ c22
  have e23 := fun x => tlbCode_iff tag htinj x _ _ c23
  have gpc : ∀ (y : processor) (v : processor → pcLabel) (old : χ State.Label.pc) (q : processor),
      (χ_rep State.Label.pc).get ((χ_rep State.Label.pc).setSingle (some y, ()) v old) q =
        if q = y then v q else (χ_rep State.Label.pc).get old q := by
    intro y v old q
    erw [(χ_rep_lawful State.Label.pc).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y q]
  have gup : ∀ (y : processor) (v : processor → pmap) (old : χ State.Label.userpmap) (q : processor),
      (χ_rep State.Label.userpmap).get ((χ_rep State.Label.userpmap).setSingle (some y, ()) v old) q =
        if q = y then v q else (χ_rep State.Label.userpmap).get old q := by
    intro y v old q
    erw [(χ_rep_lawful State.Label.userpmap).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y q]
  have gwp : ∀ (y : processor) (v : processor → pmap) (old : χ State.Label.writepmap) (q : processor),
      (χ_rep State.Label.writepmap).get ((χ_rep State.Label.writepmap).setSingle (some y, ()) v old) q =
        if q = y then v q else (χ_rep State.Label.writepmap).get old q := by
    intro y v old q
    erw [(χ_rep_lawful State.Label.writepmap).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y q]
  have gcc : ∀ (y : processor) (v : processor → processor) (old : χ State.Label.currentcpu) (q : processor),
      (χ_rep State.Label.currentcpu).get ((χ_rep State.Label.currentcpu).setSingle (some y, ()) v old) q =
        if q = y then v q else (χ_rep State.Label.currentcpu).get old q := by
    intro y v old q
    erw [(χ_rep_lawful State.Label.currentcpu).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y q]
  have gpl : ∀ (m : pmap) (v : pmap → Bool) (old : χ State.Label.plock) (m' : pmap),
      (χ_rep State.Label.plock).get ((χ_rep State.Label.plock).setSingle (some m, ()) v old) m' =
        if m' = m then v m' else (χ_rep State.Label.plock).get old m' := by
    intro m v old m'
    erw [(χ_rep_lawful State.Label.plock).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ m m']
  have gtd1 : ∀ (y : processor) (v : processor → processor → Bool) (old : χ State.Label.todo) (x c : processor),
      (χ_rep State.Label.todo).get ((χ_rep State.Label.todo).setSingle (some y, none, ()) v old) x c =
        if x = y then v x c else (χ_rep State.Label.todo).get old x c := by
    intro y v old x c
    erw [(χ_rep_lawful State.Label.todo).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y x]
  have gtd2 : ∀ (y cpu : processor) (v : processor → processor → Bool) (old : χ State.Label.todo) (x c : processor),
      (χ_rep State.Label.todo).get ((χ_rep State.Label.todo).setSingle (some y, some cpu, ()) v old) x c =
        if x = y ∧ c = cpu then v x c else (χ_rep State.Label.todo).get old x c := by
    intro y cpu v old x c
    erw [(χ_rep_lawful State.Label.todo).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain, @eq_comm _ y x,
      @eq_comm _ cpu c]
  obtain ⟨PC, hPC⟩ : ∃ f : ℕ → processor → ℕ,
      ∀ t q, f t q = tag ((χ_rep State.Label.pc).get (getFrom (e (i + t)) : State χ).pc q) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨UP, hUP⟩ : ∃ f : ℕ → processor → pmap,
      ∀ t q, f t q = (χ_rep State.Label.userpmap).get (getFrom (e (i + t)) : State χ).userpmap q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨WP, hWP⟩ : ∃ f : ℕ → processor → pmap,
      ∀ t q, f t q = (χ_rep State.Label.writepmap).get (getFrom (e (i + t)) : State χ).writepmap q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨CC, hCC⟩ : ∃ f : ℕ → processor → processor,
      ∀ t q, f t q = (χ_rep State.Label.currentcpu).get (getFrom (e (i + t)) : State χ).currentcpu q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨TD, hTD⟩ : ∃ f : ℕ → processor → processor → Bool,
      ∀ t x c, f t x c = (χ_rep State.Label.todo).get (getFrom (e (i + t)) : State χ).todo x c := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ f : ℕ → pmap → Bool,
      ∀ t m, f t m = (χ_rep State.Label.plock).get (getFrom (e (i + t)) : State χ).plock m := ⟨_, fun _ _ => rfl⟩
  obtain ⟨AL, hAL⟩ : ∃ f : ℕ → processor → Bool,
      ∀ t q, f t q = (χ_rep State.Label.actionlock).get (getFrom (e (i + t)) : State χ).actionlock q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨AN, hAN⟩ : ∃ f : ℕ → processor → Bool,
      ∀ t q, f t q = (χ_rep State.Label.actionneeded).get (getFrom (e (i + t)) : State χ).actionneeded q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨AC, hAC⟩ : ∃ f : ℕ → processor → Bool,
      ∀ t q, f t q = (χ_rep State.Label.active).get (getFrom (e (i + t)) : State χ).active q := ⟨_, fun _ _ => rfl⟩
  obtain ⟨IN, hIN⟩ : ∃ f : ℕ → processor → Bool,
      ∀ t q, f t q = (χ_rep State.Label.interrupt).get (getFrom (e (i + t)) : State χ).interrupt q := ⟨_, fun _ _ => rfl⟩
  have hpost : ∀ (t : ℕ) (X : State χ), setIn X (e (i + t)) = e (i + t + 1) → getFrom (e (i + (t + 1))) = X := by
    intro t X hs
    rw [← Nat.add_assoc, ← hs]
    exact IsSubStateOf.getFrom_setIn_idempotent _ _
  have bBootProcessor : ∀ (t : ℕ) (y : processor) (m : pmap),
      BootProcessor.ext.tr ρ σ processor pmap pageEntry pcLabel χ y m th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y m h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inl ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hPC]; exact (e0 _).mp g1
    · rw [hPL]; simpa using g2
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bMainCheckTlb : ∀ (t : ℕ) (y : processor) ,
      MainCheckTlb.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [hPC]; exact (e1 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bChooseInitiator : ∀ (t : ℕ) (y : processor) ,
      ChooseInitiator.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
    · rw [hPC]; exact (e2 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bSkipInitiator : ∀ (t : ℕ) (y : processor) ,
      SkipInitiator.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))
    · rw [hPC]; exact (e2 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bHandleInterrupt : ∀ (t : ℕ) (y : processor) ,
      HandleInterrupt.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hb⟩ := h
    unfold tlbStep tlbFr
    split_ifs at hb with hc
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))
      · rw [hPC]; exact (e3 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))
      · rw [hPC]; exact (e3 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
  have bBeginShootdown : ∀ (t : ℕ) (y : processor) (m : pmap),
      BeginShootdown.ext.tr ρ σ processor pmap pageEntry pcLabel χ y m th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y m h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))
    · rw [hPC]; exact (e4 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bAcquirePmapLock : ∀ (t : ℕ) (y : processor) ,
      AcquirePmapLock.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))
    · rw [hPC]; exact (e5 _).mp g1
    · rw [hPL, hWP]; simpa using g2
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bSelectShootdownCpu : ∀ (t : ℕ) (y : processor) (cpu : processor),
      SelectShootdownCpu.ext.tr ρ σ processor pmap pageEntry pcLabel χ y cpu th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y cpu h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cpu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))
    · rw [hPC]; exact (e6 _).mp g1
    · rw [hTD]; exact g2
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bExitShootdownCpuLoop : ∀ (t : ℕ) (y : processor) ,
      ExitShootdownCpuLoop.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))
    · rw [hPC]; exact (e6 _).mp g1
    · intro c; rw [hTD]; simpa using g2 c
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bCheckCpuPmap : ∀ (t : ℕ) (y : processor) ,
      CheckCpuPmap.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hb⟩ := h
    unfold tlbStep tlbFr
    split_ifs at hb with hc
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))
      · rw [hPC]; exact (e7 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))
      · rw [hPC]; exact (e7 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
  have bAcquireActionLockForCpu : ∀ (t : ℕ) (y : processor) ,
      AcquireActionLockForCpu.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))
    · rw [hPC]; exact (e8 _).mp g1
    · rw [hAL, hCC]; simpa using g2
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bSetActionNeeded : ∀ (t : ℕ) (y : processor) ,
      SetActionNeeded.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))
    · rw [hPC]; exact (e9 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bUnlockActionForCpu : ∀ (t : ℕ) (y : processor) ,
      UnlockActionForCpu.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))
    · rw [hPC]; exact (e10 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bInterruptCpu : ∀ (t : ℕ) (y : processor) ,
      InterruptCpu.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))
    · rw [hPC]; exact (e11 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bWaitForCpuQuiescence : ∀ (t : ℕ) (y : processor) (cpu : processor),
      WaitForCpuQuiescence.ext.tr ρ σ processor pmap pageEntry pcLabel χ y cpu th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y cpu h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, g3, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cpu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))
    · rw [hPC]; exact (e12 _).mp g1
    · rw [hTD]; exact g2
    · rw [hAC, hUP, hWP]; simpa using g3
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bExitQuiescenceLoop : ∀ (t : ℕ) (y : processor) ,
      ExitQuiescenceLoop.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))
    · rw [hPC]; exact (e12 _).mp g1
    · intro c; rw [hTD]; simpa using g2 c
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bUpdatePageEntry : ∀ (t : ℕ) (y : processor) (pe : pageEntry),
      UpdatePageEntry.ext.tr ρ σ processor pmap pageEntry pcLabel χ y pe th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y pe h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))
    · rw [hPC]; exact (e13 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bMaybeRefreshOwnTlb : ∀ (t : ℕ) (y : processor) ,
      MaybeRefreshOwnTlb.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hb⟩ := h
    unfold tlbStep tlbFr
    split_ifs at hb with hc
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))
      · rw [hPC]; exact (e14 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))
      · rw [hPC]; exact (e14 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
  have bUnlockPmap : ∀ (t : ℕ) (y : processor) ,
      UnlockPmap.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))))
    · rw [hPC]; exact (e15 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bReactivateInitiator : ∀ (t : ℕ) (y : processor) ,
      ReactivateInitiator.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))))
    · rw [hPC]; exact (e16 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bCheckActionNeeded : ∀ (t : ℕ) (y : processor) ,
      CheckActionNeeded.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hb⟩ := h
    unfold tlbStep tlbFr
    split_ifs at hb with hc
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))))))
      · rw [hPC]; exact (e17 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
    · have hX := hpost t _ hb
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))))))
      · rw [hPC]; exact (e17 _).mp g1
      all_goals first
        | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
        | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true, hc]; done)
  have bDeactivateResponder : ∀ (t : ℕ) (y : processor) ,
      DeactivateResponder.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))))))
    · rw [hPC]; exact (e18 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bAcquireResponderActionLock : ∀ (t : ℕ) (y : processor) ,
      AcquireResponderActionLock.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, g2, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))))))))
    · rw [hPC]; exact (e19 _).mp g1
    · rw [hPL, hUP]; simpa using g2
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bRefreshTlbFromPmap : ∀ (t : ℕ) (y : processor) ,
      RefreshTlbFromPmap.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))))))))
    · rw [hPC]; exact (e20 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bClearActionNeeded : ∀ (t : ℕ) (y : processor) ,
      ClearActionNeeded.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))))))))))))))))))))))))
    · rw [hPC]; exact (e21 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bUnlockResponderAction : ∀ (t : ℕ) (y : processor) ,
      UnlockResponderAction.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))))))))))
    · rw [hPC]; exact (e22 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have bReactivateResponder : ∀ (t : ℕ) (y : processor) ,
      ReactivateResponder.ext.tr ρ σ processor pmap pageEntry pcLabel χ y  th (e (i + t)) (e (i + t + 1)) →
        tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t y  h
    simp only [nextSimp, substateSimp] at h
    obtain ⟨g1, hs⟩ := h
    have hX := hpost t _ hs
    unfold tlbStep tlbFr
    refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))))))))))))))))))))))))))
    · rw [hPC]; exact (e23 _).mp g1
    all_goals first
      | (funext x c; simp only [hTD, hX, gtd1, gtd2, hPC, ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]; done)
      | (funext q; simp only [hPC, hUP, hWP, hCC, hPL, hX, gpc, gup, gwp, gcc, gpl, apply_ite tag, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, hIN, hAN, hUP, hCC, hWP, ite_true, ite_false, Bool.false_eq_true]; done)
  have hrange : ∀ t x, PC t x ≤ 23 := fun t x => by
    rw [hPC]; exact Nat.le_of_lt_succ (htlt _)
  have toPC : ∀ t q (k : ℕ) (Lb : pcLabel), tag Lb = k → PC t q = k →
      (χ_rep State.Label.pc).get (getFrom (e (i + t)) : State χ).pc q = Lb :=
    fun t q k Lb hL h => htinj _ _ (((hPC t q).symm.trans h).trans hL.symm)
  have toPLf : ∀ t m, PL t m = false → ¬ (χ_rep State.Label.plock).get (getFrom (e (i + t)) : State χ).plock m = true :=
    fun t m h => by rw [← hPL, h]; simp
  have toTDt : ∀ t x c, TD t x c = true → (χ_rep State.Label.todo).get (getFrom (e (i + t)) : State χ).todo x c = true :=
    fun t x c h => by rw [← hTD]; exact h
  have toTDf : ∀ t x, (∀ c, TD t x c = false) →
      ∀ C, ¬ (χ_rep State.Label.todo).get (getFrom (e (i + t)) : State χ).todo x C = true :=
    fun t x h C => by rw [← hTD, h C]; simp
  have toALf : ∀ t c, AL t c = false → ¬ (χ_rep State.Label.actionlock).get (getFrom (e (i + t)) : State χ).actionlock c = true :=
    fun t c h => by rw [← hAL, h]; simp
  have hstep : ∀ t, ∃ y, tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro t
    have h0 := hNext t
    simp only [Lentil.action_pred] at h0
    unfold NextStep at h0
    obtain ⟨lbl, h⟩ := h0
    cases lbl
    all_goals (unfold NextTr at h; simp only at h)
    case BootProcessor y m => exact ⟨y, bBootProcessor t y m h⟩
    case MainCheckTlb y => exact ⟨y, bMainCheckTlb t y h⟩
    case ChooseInitiator y => exact ⟨y, bChooseInitiator t y h⟩
    case SkipInitiator y => exact ⟨y, bSkipInitiator t y h⟩
    case HandleInterrupt y => exact ⟨y, bHandleInterrupt t y h⟩
    case BeginShootdown y m => exact ⟨y, bBeginShootdown t y m h⟩
    case AcquirePmapLock y => exact ⟨y, bAcquirePmapLock t y h⟩
    case SelectShootdownCpu y cpu => exact ⟨y, bSelectShootdownCpu t y cpu h⟩
    case ExitShootdownCpuLoop y => exact ⟨y, bExitShootdownCpuLoop t y h⟩
    case CheckCpuPmap y => exact ⟨y, bCheckCpuPmap t y h⟩
    case AcquireActionLockForCpu y => exact ⟨y, bAcquireActionLockForCpu t y h⟩
    case SetActionNeeded y => exact ⟨y, bSetActionNeeded t y h⟩
    case UnlockActionForCpu y => exact ⟨y, bUnlockActionForCpu t y h⟩
    case InterruptCpu y => exact ⟨y, bInterruptCpu t y h⟩
    case WaitForCpuQuiescence y cpu => exact ⟨y, bWaitForCpuQuiescence t y cpu h⟩
    case ExitQuiescenceLoop y => exact ⟨y, bExitQuiescenceLoop t y h⟩
    case UpdatePageEntry y pe => exact ⟨y, bUpdatePageEntry t y pe h⟩
    case MaybeRefreshOwnTlb y => exact ⟨y, bMaybeRefreshOwnTlb t y h⟩
    case UnlockPmap y => exact ⟨y, bUnlockPmap t y h⟩
    case ReactivateInitiator y => exact ⟨y, bReactivateInitiator t y h⟩
    case CheckActionNeeded y => exact ⟨y, bCheckActionNeeded t y h⟩
    case DeactivateResponder y => exact ⟨y, bDeactivateResponder t y h⟩
    case AcquireResponderActionLock y => exact ⟨y, bAcquireResponderActionLock t y h⟩
    case RefreshTlbFromPmap y => exact ⟨y, bRefreshTlbFromPmap t y h⟩
    case ClearActionNeeded y => exact ⟨y, bClearActionNeeded t y h⟩
    case UnlockResponderAction y => exact ⟨y, bUnlockResponderAction t y h⟩
    case ReactivateResponder y => exact ⟨y, bReactivateResponder t y h⟩
  have hwfP : ∀ y k, (∀ t, k ≤ t → tlbEn PC UP WP CC TD PL AL AC y t) →
      ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro y k hen
    have hf := hfair y
    simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.weak_fairness, Lentil.strong_fairness, Lentil.always,
        Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred,
        Lentil.action_of_pred, Lentil.tl_or] at hf
    obtain ⟨hwf, -, -, -⟩ := hf
    obtain ⟨j, hj⟩ := hwf k (by
      intro j
      have hE := hen (k + j) (by omega)
      rw [Nat.add_assoc i k j]
      simp only [Lentil.enabled, Lentil.action_of_pred, Lentil.tl_or, Lentil.action_pred]
      simp only [nextSimp, substateSimp, exists_or, exists_and_left, exists_eq', and_true]
      unfold tlbEn at hE
      rcases hE with ⟨h0, m, hm⟩ | h1 | h2 | h3 | h4 | ⟨h5, hpl⟩ | h6 | h7 | ⟨h8, hal⟩ | h9 | h10 | h11 | ⟨h12, c, htd, hcond⟩ | ⟨h12, hall⟩ | h13 | h14 | h15 | h16 | h17 | h18 | ⟨h19, hpl⟩ | h20 | h21 | h22 | h23
      · exact (Or.inl (⟨toPC _ _ 0 _ c0 h0, _, m, toPLf _ _ hm, rfl⟩))
      · exact (Or.inr (Or.inl (toPC _ _ 1 _ c1 h1)))
      · exact (Or.inr (Or.inr (Or.inl (toPC _ _ 2 _ c2 h2))))
      · by_cases hc : (χ_rep State.Label.interrupt).get (getFrom (e (i + (k + j))) : State χ).interrupt y = true
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 3 _ c3 h3))))))
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 3 _ c3 h3))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 4 _ c4 h4, _, default, rfl⟩)))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 5 _ c5 h5, by rw [← hWP]; exact toPLf _ _ hpl⟩))))))))
      · by_cases hex : ∃ c, TD (k + j) y c = true
        · obtain ⟨c, hc⟩ := hex
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 6 _ c6 h6, _, c, toTDt _ _ _ hc, rfl⟩)))))))))
        · have hall : ∀ c, TD (k + j) y c = false := fun c => by
            cases hh : TD (k + j) y c
            · rfl
            · exact absurd ⟨c, hh⟩ hex
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 6 _ c6 h6, toTDf _ _ hall⟩))))))))))
      · by_cases hc : (χ_rep State.Label.userpmap).get (getFrom (e (i + (k + j))) : State χ).userpmap ((χ_rep State.Label.currentcpu).get (getFrom (e (i + (k + j))) : State χ).currentcpu y) = (χ_rep State.Label.writepmap).get (getFrom (e (i + (k + j))) : State χ).writepmap y
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 7 _ c7 h7)))))))))))
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 7 _ c7 h7)))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 8 _ c8 h8, by rw [← hCC]; exact toALf _ _ hal⟩))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 9 _ c9 h9)))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 10 _ c10 h10))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 11 _ c11 h11)))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 12 _ c12 h12, _, c, toTDt _ _ _ htd, by rw [← hAC, ← hUP, ← hWP]; simpa using hcond, rfl⟩))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 12 _ c12 h12, toTDf _ _ hall⟩)))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 13 _ c13 h13, _, default, rfl⟩))))))))))))))))))
      · by_cases hc : (χ_rep State.Label.userpmap).get (getFrom (e (i + (k + j))) : State χ).userpmap y = (χ_rep State.Label.writepmap).get (getFrom (e (i + (k + j))) : State χ).writepmap y
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 14 _ c14 h14)))))))))))))))))))
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 14 _ c14 h14)))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 15 _ c15 h15))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 16 _ c16 h16)))))))))))))))))))))
      · by_cases hc : (χ_rep State.Label.actionneeded).get (getFrom (e (i + (k + j))) : State χ).actionneeded y = true
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 17 _ c17 h17))))))))))))))))))))))
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, exists_eq', and_true]
          exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 17 _ c17 h17))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 18 _ c18 h18)))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨toPC _ _ 19 _ c19 h19, by rw [← hUP]; exact toPLf _ _ hpl⟩))))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 20 _ c20 h20)))))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 21 _ c21 h21))))))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (toPC _ _ 22 _ c22 h22)))))))))))))))))))))))))))
      · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (toPC _ _ 23 _ c23 h23)))))))))))))))))))))))))))
      )
    rw [Nat.add_assoc i k j] at hj
    refine ⟨k + j, by omega, ?_⟩
    rcases hj with ⟨m, h⟩ | h | h | h | h | ⟨m, h⟩ | h | ⟨cpu, h⟩ | h | h | h | h | h | h | ⟨cpu, h⟩ | h | ⟨pe, h⟩ | h | h | h | h | h | h | h | h | h | h
    · exact bBootProcessor _ y m h
    · exact bMainCheckTlb _ y h
    · exact bChooseInitiator _ y h
    · exact bSkipInitiator _ y h
    · exact bHandleInterrupt _ y h
    · exact bBeginShootdown _ y m h
    · exact bAcquirePmapLock _ y h
    · exact bSelectShootdownCpu _ y cpu h
    · exact bExitShootdownCpuLoop _ y h
    · exact bCheckCpuPmap _ y h
    · exact bAcquireActionLockForCpu _ y h
    · exact bSetActionNeeded _ y h
    · exact bUnlockActionForCpu _ y h
    · exact bInterruptCpu _ y h
    · exact bWaitForCpuQuiescence _ y cpu h
    · exact bExitQuiescenceLoop _ y h
    · exact bUpdatePageEntry _ y pe h
    · exact bMaybeRefreshOwnTlb _ y h
    · exact bUnlockPmap _ y h
    · exact bReactivateInitiator _ y h
    · exact bCheckActionNeeded _ y h
    · exact bDeactivateResponder _ y h
    · exact bAcquireResponderActionLock _ y h
    · exact bRefreshTlbFromPmap _ y h
    · exact bClearActionNeeded _ y h
    · exact bUnlockResponderAction _ y h
    · exact bReactivateResponder _ y h
  have hsfB : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 0 ∧ ∃ m, PL t m = false) →
      ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro y k hpre
    have hf := hfair y
    simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.weak_fairness, Lentil.strong_fairness, Lentil.always,
        Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred,
        Lentil.action_of_pred, Lentil.tl_or] at hf
    obtain ⟨-, hsb, -, -⟩ := hf
    obtain ⟨j, m, hj⟩ := hsb k (by
      intro k1
      obtain ⟨t, ht, h0, m, hm⟩ := hpre (k + k1) (by omega)
      refine ⟨t - (k + k1), ?_⟩
      have hidx : i + k + k1 + (t - (k + k1)) = i + t := by omega
      rw [hidx]
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, m, toPC _ _ 0 _ c0 h0, toPLf _ _ hm, rfl⟩)
    rw [Nat.add_assoc i k j] at hj
    exact ⟨k + j, by omega, bBootProcessor _ y m hj⟩
  have hsfL : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 5 ∧ PL t (WP t y) = false) →
      ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro y k hpre
    have hf := hfair y
    simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.weak_fairness, Lentil.strong_fairness, Lentil.always,
        Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred,
        Lentil.action_of_pred, Lentil.tl_or] at hf
    obtain ⟨-, -, hsl, -⟩ := hf
    obtain ⟨j, hj⟩ := hsl k (by
      intro k1
      obtain ⟨t, ht, h5, hpl⟩ := hpre (k + k1) (by omega)
      refine ⟨t - (k + k1), ?_⟩
      have hidx : i + k + k1 + (t - (k + k1)) = i + t := by omega
      rw [hidx]
      simp only [Lentil.enabled, nextSimp, substateSimp, exists_and_left, exists_eq', and_true]
      exact ⟨toPC _ _ 5 _ c5 h5, by rw [← hWP]; exact toPLf _ _ hpl⟩)
    rw [Nat.add_assoc i k j] at hj
    exact ⟨k + j, by omega, bAcquirePmapLock _ y hj⟩
  have hsfR : ∀ y k, (∀ k', k ≤ k' → ∃ t, k' ≤ t ∧ PC t y = 19 ∧ PL t (UP t y) = false) →
      ∃ t, k ≤ t ∧ tlbStep PC UP WP CC TD PL AL AN AC IN y t := by
    intro y k hpre
    have hf := hfair y
    simp only [Lentil.tl_forall, Lentil.tl_and, Lentil.weak_fairness, Lentil.strong_fairness, Lentil.always,
        Lentil.tl_implies, Lentil.eventually, Lentil.tl_enabled, Lentil.state_pred, Lentil.action_pred,
        Lentil.action_of_pred, Lentil.tl_or] at hf
    obtain ⟨-, -, -, hsr⟩ := hf
    obtain ⟨j, hj⟩ := hsr k (by
      intro k1
      obtain ⟨t, ht, h19, hpl⟩ := hpre (k + k1) (by omega)
      refine ⟨t - (k + k1), ?_⟩
      have hidx : i + k + k1 + (t - (k + k1)) = i + t := by omega
      rw [hidx]
      simp only [Lentil.enabled, nextSimp, substateSimp, exists_and_left, exists_eq', and_true]
      exact ⟨toPC _ _ 19 _ c19 h19, by rw [← hUP]; exact toPLf _ _ hpl⟩)
    rw [Nat.add_assoc i k j] at hj
    exact ⟨k + j, by omega, bAcquireResponderActionLock _ y hj⟩
  have hInvP : ∀ k, (∀ x, AC k x = true ↔ ¬ ((5 ≤ PC k x ∧ PC k x ≤ 16) ∨ (19 ≤ PC k x ∧ PC k x ≤ 23))) ∧
      (∀ c, AL k c = true ↔ ((20 ≤ PC k c ∧ PC k c ≤ 22) ∨ ∃ q, (PC k q = 9 ∨ PC k q = 10) ∧ CC k q = c)) ∧
      (∀ m, PL k m = true ↔ ∃ q, (6 ≤ PC k q ∧ PC k q ≤ 15) ∧ WP k q = m) ∧
      (∀ p q, (6 ≤ PC k p ∧ PC k p ≤ 15) → (6 ≤ PC k q ∧ PC k q ≤ 15) → WP k p = WP k q → p = q) ∧
      (∀ q, (8 ≤ PC k q ∧ PC k q ≤ 11) → UP k (CC k q) = WP k q) ∧
      (∀ q c, TD k q c = true → PC k c ≠ 0) ∧
      (∀ q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q → AN k p = true) ∧
      (∀ q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q →
        IN k p = true ∨ PC k p = 17 ∨ PC k p = 18 ∨ PC k p = 19 ∨ PC k p = 23) ∧
      (∀ q p, PC k q = 12 → p ≠ q → PC k p ≠ 0 → UP k p = WP k q →
        ¬ (PC k p = 0 ∨ PC k p = 20 ∨ PC k p = 21 ∨ PC k p = 22)) := by
    intro k
    have h0 := hInv k
    simp only [Lentil.state_pred] at h0
    unfold Invariants at h0
    simp only [invSimp] at h0
    obtain ⟨-, -, iAct, iAL, -, -, iPL, iPLU, iMatch, -, iTodo, -, -, -, -, -, iPh2N, iPh2P, iPh2W, -⟩ := h0
    simp only [ne_eq, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, ← hPC, ← hAC, ← hAL, ← hPL, ← hWP, ← hUP, ← hCC, ← hTD, ← hAN, ← hIN]
      at iAct iAL iPL iPLU iMatch iTodo iPh2N iPh2P iPh2W
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [iAct x]
      have := hrange k x
      constructor <;> intro h1 h2 <;> apply h1 <;> omega
    · intro c
      rw [iAL c]
      constructor
      · rintro (h | h)
        · left; omega
        · right; exact h
      · rintro (h | h)
        · left; omega
        · right; exact h
    · intro m
      rw [iPL m]
      constructor <;> rintro ⟨q, hq, hw⟩ <;> exact ⟨q, by omega, hw⟩
    · intro p q hp hq hw
      exact iPLU p q (by omega) (by omega) hw
    · intro q hq
      exact iMatch q (by omega)
    · exact iTodo
    · exact iPh2N
    · exact iPh2W
    · exact iPh2P
  have gpcAll : ∀ (v : processor → pcLabel) (old : χ State.Label.pc) (q : processor),
      (χ_rep State.Label.pc).get ((χ_rep State.Label.pc).setSingle (none, ()) v old) q = v q := by
    intro v old q
    erw [(χ_rep_lawful State.Label.pc).get_setSingle (by infer_instance_for_iterated_prod)]
    simp [fieldRepresentationSetSimpPost, State.Label.toDomain, State.Label.toCodomain]
  have hinit : ∀ x, PC 0 x = 0 := by
    intro x
    have h0 := hInit
    simp only [Lentil.state_pred] at h0
    unfold Init at h0
    simp only [nextSimp, substateSimp] at h0
    obtain ⟨x0, x1, x2, x3, x4, hs⟩ := h0
    have hX := congrArg getFrom hs
    rw [IsSubStateOf.getFrom_setIn_idempotent] at hX
    rw [hPC, Nat.add_zero, ← hX]
    simp only [gpcAll]
    exact c0
  have htr : TlbTrace PC UP WP CC TD PL AL AN AC IN :=
    { inh := ⟨default⟩, init := hinit, range := hrange, step := hstep, wf := hwfP,
      sfBoot := hsfB, sfLock := hsfL, sfResp := hsfR,
      invActive := fun k => (hInvP k).1, invAL := fun k => (hInvP k).2.1,
      invPL := fun k => (hInvP k).2.2.1, invPLUniq := fun k => (hInvP k).2.2.2.1,
      invMatch := fun k => (hInvP k).2.2.2.2.1, invTodo := fun k => (hInvP k).2.2.2.2.2.1,
      invPh2N := fun k => (hInvP k).2.2.2.2.2.2.1, invPh2W := fun k => (hInvP k).2.2.2.2.2.2.2.1,
      invPh2P := fun k => (hInvP k).2.2.2.2.2.2.2.2 }
  simp only [Lentil.always, Lentil.eventually, Lentil.state_pred]
  intro k
  obtain ⟨j, hj, hg⟩ := tlb_main htr p0 k
  refine ⟨j - k, ?_⟩
  have hidx : i + k + (j - k) = i + j := by omega
  rw [hidx]
  rw [hPC] at hg
  rcases hg with hg | hg
  · exact Or.inl ((e1 _).mpr hg)
  · exact Or.inr ((e21 _).mpr hg)

end ivyTLB
